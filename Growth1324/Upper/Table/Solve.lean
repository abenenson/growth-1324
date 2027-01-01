module

public import Growth1324.Upper.Table.Layout

@[expose] public section

/-! # The numbers that the checks receive

This code runs only while the library is compiled. It computes the columns of the first descents,
the values of survival and the values of the seven gaps, with the same functions that the kernel
evaluates later. **No proof relies on it.** All functions are ordinary functions of the table.

Three times the values are given by an equation in which they occur on both sides. The right side
is rounded down and does not decrease if the values increase. The code starts above the solution
and puts the right side in the place of the left side until nothing changes. So the equation holds
exactly for the rounded numbers. -/

namespace Growth1324.Upper.Table.Compute

/-- The forests with at most nine vertices, and the numbers of the table that are used here. -/
structure Setting where
  forests : Forests
  s : Nat
  alpha : Nat
  q : Array Nat

namespace Setting
variable (T : Setting)

def qAt (i : Nat) : Nat := T.q[i]!

/-- The fields of all forests with at most `n` vertices. -/
def fields (n : Nat) : Nat := T.forests.off[n+1]!

def descentData (n : Nat) : DescentData where
  mask := fieldRange low64 0 (T.fields n)
  layout := T.forests.layout n n
  ups := T.forests.moves n
  s := T.s
  alpha := T.alpha
  q := T.qAt

/-- The fields of the forests of size `a`, moved to the beginning. -/
def slice (a x : Nat) : Nat :=
  (x >>> (128 * T.forests.off[a]!)) % 2 ^ (128 * (T.forests.off[a+1]! - T.forests.off[a]!))

def unslice (a x : Nat) : Nat := x <<< (128 * T.forests.off[a]!)

end Setting

/-- The odd states, so that each one other than 511 comes after the state `opened i`. -/
def oddStates : Array Nat := Id.run do
  let mut r := #[511, 255]
  for j in [1:256] do
    if j < r.size then
      for i in [r[j]! / 2, r[j]! / 2 + 256] do
        if i % 2 = 1 then r := r.push i
  return r

/-- All columns with a nonzero end state: `D` for odd states, `H` for even ones. The column of the
state `i` and the number `g` has the place `8 i + g`. -/
def endColumns (T : DescentData) : Array Nat := Id.run do
  let mut C := Array.replicate 4096 0
  let mut S := Array.replicate 4096 0
  for g in [0:8] do
    for n in [0:256] do
      let k := 2 * n + 1
      if fallen n g ≠ 0 || fallen (n + 256) g ≠ 0 then
        let mut cols := []
        for r in [0:g] do
          let g' := g - 1 - r
          if fallen k g' ≠ 0 then cols := (g', fallen k g', C[8*k+g']!, S[8*k+g']!) :: cols
        let now := C
        let x := descentSum T.mask T.layout (termsBelow (fun i m => now[8*i+m]!) g cols)
        for i in [n, n + 256] do
          if fallen i g ≠ 0 then
            let v := stored T.mask T.alpha T.ups i (if g = 0 then firstClosing T.s (T.q i)
              else roundDown T.mask 26 (x * T.q i))
            C := C.set! (8 * i + g) v
            if i % 2 = 1 then S := S.set! (8 * i + g) (spread T.layout v)
  return C

/-- The columns with the end state 0, one size of forests after the other. -/
def zeroColumns (T : Setting) (C : Array Nat) : Array Nat := Id.run do
  let D := fun i g => C[8*i+g]!
  let odd := oddStates
  let mut c := Array.replicate 512 0
  for a in [0:9] do
    let W := T.descentData a
    let M := fieldRange low64 0 (T.forests.off[a+1]! - T.forests.off[a]!)
    let now := c
    -- what does not depend on the unknown values
    let fixed := (Array.range 512).map fun k => if k % 2 = 0 || a = 0 then 0 else
      T.slice a (cutSum W.layout ((now[k]!, spread W.layout now[k]!, now[0]!) ::
        termsZero (fun i => now[i]!) (startColumns W.layout D k eight)))
    let up := (Array.range 512).map fun i => if i % 2 = 1 || a = 0 then 0 else
      T.slice a (roundDown W.mask 26 (moveUp now[i]! (W.ups.getD (a - 1) []) 0 * T.alpha))
    let mut u := Array.replicate 512
      (fieldRange (if a = 0 then one60 / 2 else one60) 0 (T.forests.off[a+1]! - T.forests.off[a]!))
    for _ in [0:1000] do
      let mut changed := false
      for k in odd do
        let mut x := fixed[k]! + u[k]! * (if a = 0 then u[0]! else head c[0]!)
        if a ≠ 0 then x := x + head c[k]! * u[0]!
        for g in [0:8] do
          let y := fallen k g
          if y ≠ 0 then x := x + head (D k g) * u[y]!
        x := roundDown M 60 x
        for i in [k / 2, k / 2 + 256] do
          let v := roundDown M 26 (x * T.q[i]!) + up[i]! +
            (if a = 0 && closed i = 0 then firstClosing T.s T.q[i]! else 0)
          if v ≠ u[i]! then
            changed := true
            u := u.set! i v
      if !changed then break
    for i in [0:512] do c := c.set! i (c[i]! + T.unslice a u[i]!)
  return c

/-- The values of a gap at the 256 sites, if `G` are the arguments. The site `2 n` has the place
`n`. -/
def gapSolution (T : Setting) (M : Nat) (G : Array Nat) (fieldCount : Nat) : Array Nat := Id.run do
  let odd := oddStates
  let mut u := Array.replicate 256 (fieldRange one60 0 fieldCount)
  for _ in [0:1000] do
    let mut changed := false
    let mut t := (Array.replicate 512 0).set! 511 u[255]!
    for k in odd do
      for i in [k / 2, k / 2 + 256] do
        if i ≠ 511 then
          let ti := mix M t[k]! T.q[i]! u[closed i / 2]! (unit26 - T.q[i]!)
          if i % 2 = 1 then t := t.set! i ti else
            let v := mix M G[i/2]! T.alpha ti T.s
            if v ≠ u[i/2]! then
              changed := true
              u := u.set! (i / 2) v
    if !changed then break
  return u

/-- What the survival values need. The network has `2^14` fields. -/
structure Wide where
  mask : Nat
  guard : Nat
  wide : Nat

def Setting.wide (T : Setting) : Wide where
  mask := fieldRange low64 0 (T.fields 9)
  guard := fieldRange (2 ^ 100) 0 (T.fields 9)
  wide := fieldRange low64 0 16384

/-- The survival values at the sites, one size of forests after the other. -/
def survivalValues (T : Setting) (C c : Array Nat) : Array Nat := Id.run do
  let W := T.wide
  let mut Z := Array.replicate 256 one60
  for a in [1:10] do
    let L := T.forests.layout 9 (a - 1)
    let n := T.forests.off[a+1]! - T.forests.off[a]!
    let now := Z
    let G := (Array.range 256).map fun n => T.slice a
      (survival L W.mask W.guard W.wide (fun i => now[i/2]!)
        (siteRow L (fun i g => C[8*i+g]!) (fun i => c[i]!) (2 * n)) now[n]!).1
    let u := gapSolution T (fieldRange low64 0 n) G n
    for i in [0:256] do Z := Z.set! i (Z[i]! + T.unslice a u[i]!)
  return Z

def treeArray (t : Tree Nat) (n : Nat) : Array Nat := (Array.range n).map t.get

/-- The survival data without the masks for the prices. -/
def Setting.survivalData (T : Setting) (prices : PriceData) : SurvivalData where
  layout := T.forests.layout 9 9
  prices := prices
  mask := T.wide.mask
  ones := fieldRange 1 0 (T.fields 9)
  guard := T.wide.guard
  wide := T.wide.wide
  s := T.s
  alpha := T.alpha
  q := T.qAt

/-- The rows of the sites for the empty forest. -/
def weightRows (C c : Array Nat) : Tree (List Nat) :=
  Tree.build 8 fun n => weightRow (fun i g => C[8*i+g]!) (fun i => c[i]!) (2 * n)

/-- The upper values for the probabilities of one to nine descents. -/
def descentBounds (rows : Tree (List Nat)) : List (Tree Nat) := Id.run do
  let mut v := rows.map fun _ => one60
  let mut r := []
  for _ in [0:9] do
    v := descendUp rows v
    r := v :: r
  return r.reverse

/-- The values of the seven gaps. The gap `g` and the site `2 n` have the place `8 n + g`. -/
def gapValues (T : Setting) (W : SurvivalData) (C c Z : Array Nat) : Array Nat := Id.run do
  let C' := fun i g => C[8*i+g]!
  let c' := fun i => c[i]!
  let rows := weightRows C c
  let kappa := descentBounds rows
  let mut f := (Array.range 256).map fun n =>
    Nat.land (firstFunction W (Nat.land (survival W.layout W.mask W.guard W.wide (fun i => Z[i/2]!)
      (siteRow W.layout C' c' (2 * n)) Z[n]!).2.1 W.mask)) W.mask
  let mut Y := Array.replicate 2048 0
  for g in [1:8] do
    let u := gapSolution T W.mask f (T.fields 9)
    for n in [0:256] do Y := Y.set! (8 * n + g) u[n]!
    if g < 7 then
      let last := Tree.build 8 fun n => u[n]!
      f := treeArray (nextFunction W.mask W.ones W.guard rows kappa last) 256
  return Y

end Growth1324.Upper.Table.Compute
