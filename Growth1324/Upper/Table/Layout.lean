module

public import Growth1324.Upper.Table.Program
public import Std.Data.HashMap

@[expose] public section

/-! # The masks and shifts of the packed program

This code runs only while the library is compiled. It lists the forests, their cuts and the
places of the products, and it computes the networks that move them. **No proof relies on it.** An
error here gives a wrong mask, and then a check fails or a later proof about the mask. All
functions are ordinary functions without input or output. -/

namespace Growth1324.Upper.Table.Compute

/-! ## The forests in their order -/

/-- The forests with at most `n` vertices. The forests of size `a` begin at `off[a]`. They are
sorted by the number of trees, and then by the place of the forest `pre` without the first root. -/
structure Forests where
  off : Array Nat
  pre : Array Nat
  trees : Array Nat
  size : Array Nat
  /-- `cuts[F][j] = (I, J)`, where `J` consists of the last `j` trees of `F` -/
  cuts : Array (Array (Nat × Nat))
  /-- the word of the forest: an opening is `true` -/
  word : Array (List Bool)

def forests (n : Nat) : Forests := Id.run do
  let mut off := #[0, 1]
  let mut pre := #[0]
  let mut trees := #[0]
  let mut size := #[0]
  let mut cuts : Array (Array (Nat × Nat)) := #[#[(0, 0)]]
  let mut word : Array (List Bool) := #[[]]
  -- the forest with a given `pre` and number of trees after the first one
  let mut child : Std.HashMap (Nat × Nat) Nat := {}
  for a in [1:n+1] do
    for t in [0:a] do
      for f in [off[a-1]!:off[a]!] do
        if trees[f]! ≥ t then
          let me := pre.size
          child := child.insert (f, t) me
          let old := cuts[f]!
          let mut row : Array (Nat × Nat) := #[]
          for j in [0:t+1] do
            let (I, J) := old[j]!
            row := row.push ((child.get? (I, t - j)).getD 0, J)
          let (I, J) := old[t]!
          word := word.push (true :: word[I]! ++ false :: word[J]!)
          cuts := cuts.push (row.push (0, me))
          pre := pre.push f
          trees := trees.push (t + 1)
          size := size.push a
    off := off.push pre.size
  return { off, pre, trees, size, cuts, word }

/-- The first forest of size `a` with at least `t` trees. -/
def Forests.start (L : Forests) (a t : Nat) : Nat := Id.run do
  for f in [L.off[a]!:L.off[a+1]!] do
    if L.trees[f]! ≥ t then return f
  return L.off[a+1]!

/-- For each forest: the forest without its last leaf, and the state before the last opening,
after the opening of a parent. -/
def Forests.trimmed (L : Forests) : Array (Nat × Nat) := Id.run do
  let mut place : Std.HashMap (List Bool) Nat := {}
  for f in [0:L.pre.size] do place := place.insert L.word[f]! f
  let mut r := #[(0, 0)]
  for f in [1:L.pre.size] do
    let w := ((L.word[f]!.reverse.dropWhile (· == false)).drop 1).reverse
    let up := w.count true - w.count false
    let state := w.foldl (fun u b => if b then opened u else closed u) 1
    r := r.push ((place.get? (w ++ List.replicate up false)).getD 0, state)
  return r

/-! ## Masks -/

def low64 : Nat := 2 ^ 64 - 1
def low128 : Nat := 2 ^ 128 - 1

/-- The number `v` in the fields `lo` to `lo + n - 1`. -/
def fieldRange (v lo n : Nat) : Nat := ((2 ^ (128 * n) - 1) / low128 * v) <<< (128 * lo)

/-- The number `v` in the marked fields among the `n` fields from `lo`, by at most `k` halvings. -/
def fieldHalves (v : Nat) (marks : Array Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => if marks.getD lo false then v else 0
  | k + 1, lo, n => if n ≤ 1 then (if marks.getD lo false then v else 0) else
    let h := n / 2
    fieldHalves v marks k lo h ||| (fieldHalves v marks k (lo + h) (n - h)) <<< (128 * h)

/-- The number `v` in the marked fields. -/
def fieldSet (v : Nat) (marks : Array Bool) (lo n : Nat) : Nat :=
  fieldHalves v marks (n.log2 + 1) lo n

/-! ## Networks -/

/-- Monotone copies in fields: each pair is a target and a source, not above the target. The steps
move by `2^k` fields, large steps first. -/
def copySteps (fields : Nat) (pairs : Array (Nat × Nat)) : List (Nat × Nat × Nat) := Id.run do
  let top := pairs.foldl (fun m p => max m (p.1 - p.2)) 0
  if top = 0 then return []
  let mut steps := []
  for r in [0:top.log2+1] do
    let k := top.log2 - r
    let mut stay := Array.replicate fields false
    let mut move := Array.replicate fields false
    for (t, z) in pairs do
      let d := t - z
      let at' := z + ((d >>> (k + 1)) <<< (k + 1))
      if (d >>> k) % 2 = 1 then move := move.set! at' true else stay := stay.set! at' true
    steps := (128 <<< k, fieldSet low128 stay 0 fields, fieldSet low128 move 0 fields) :: steps
  return steps.reverse

/-- Marks of the steps of a network with `2^levels` places: `inn` before the halves, `out` after. -/
structure Marks where
  inn : Array (Array Bool)
  out : Array (Array Bool)

/-- A permutation network with `2^k` places by the usual two-colouring. `d[a]` is the target of
`a`. -/
def halves : Nat → Marks → Array Nat → Nat → Nat → Marks
  | 0, M, _, _, _ => M
  | k + 1, M, d, base, level => Id.run do
    let n := d.size
    let h := n / 2
    let mut M := M
    if n < 2 then return M
    if n = 2 then
      if d[0]! = 1 then M := { M with inn := M.inn.modify level (·.set! base true) }
      return M
    let mut src := Array.replicate n 0
    for a in [0:n] do src := src.set! d[a]! a
    let mut colour := Array.replicate n 2
    for j0 in [0:h] do
      let mut j := j0
      for _ in [0:n] do
        if colour[j]! ≠ 2 then break
        colour := colour.set! j 0
        let j2 := j ^^^ h
        colour := colour.set! j2 1
        j := d[src[j2]! ^^^ h]!
    let mut lower := Array.replicate h 0
    let mut upper := Array.replicate h 0
    for a in [0:n] do
      let t := d[a]!
      if colour[t]! = 0 then lower := lower.set! (a % h) (t % h)
      else upper := upper.set! (a % h) (t % h)
    let mut inn := M.inn[level]!
    let mut out := M.out[level]!
    for a in [0:h] do
      if colour[d[a]!]! = 1 then inn := inn.set! (base + a) true
      if colour[a]! = 1 then out := out.set! (base + a) true
    M := { M with inn := M.inn.set! level inn, out := M.out.set! level out }
    M := halves k M lower base (level + 1)
    return halves k M upper (base + h) (level + 1)

/-- A network that moves the field `a` to `d` for each pair `(a, d)`, with `2^K` fields. -/
def networkSteps (K : Nat) (pairs : Array (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let n := 2 ^ K
  let mut d := Array.replicate n n
  let mut used := Array.replicate n false
  for (a, b) in pairs do
    d := d.set! a b
    used := used.set! b true
  let mut free := 0
  for a in [0:n] do
    if d[a]! = n then
      for _ in [0:n] do
        if used[free]! then free := free + 1 else break
      d := d.set! a free
      free := free + 1
  let none' := Array.replicate K (Array.replicate n false)
  let M := halves K ⟨none', none'⟩ d 0 0
  let step := fun (level : Nat) (marks : Array Bool) =>
    (128 <<< (K - 1 - level), fieldSet low128 marks 0 n)
  let mut steps := []
  for level in [0:K] do steps := step level M.inn[level]! :: steps
  for r in [1:K] do steps := step (K - 1 - r) M.out[K-1-r]! :: steps
  return (steps.filter fun p => p.2 ≠ 0).reverse

/-- The least `K ≥ 1` with `n ≤ 2^K`. -/
def digitsFor (n : Nat) : Nat := if n ≤ 2 then 1 else (n - 1).log2 + 1

/-! ## Layouts -/

/-- The end segments of the forests of size `a - 1` that are copied to size `a`: for each number
`t` of trees the mask and the shift. -/
def Forests.move (L : Forests) (a t : Nat) : Option (Nat × Nat) :=
  let z := L.start (a - 1) t
  if a ≤ t || L.off[a]! ≤ z then none else
    some (fieldRange low64 z (L.off[a]! - z), 128 * (L.start a (t + 1) - z))

/-- The copies for the sizes 1 to `n`, by size. -/
def Forests.moves (L : Forests) (n : Nat) : List (List (Nat × Nat)) :=
  (List.range n).map fun a => (List.range (a + 1)).filterMap fun t => L.move (a + 1) t

/-- The layout for the sums over the cuts of all forests with at most `top` vertices. The forests
in `L` have at most `most` vertices, and so do the copies one size higher. -/
def Forests.layout (L : Forests) (most top : Nat) : Layout := Id.run do
  let width := fun a => L.off[top+1-a]! - 1
  let count := fun a => L.off[a+1]! - L.off[a]!
  let mut base := #[0]
  let mut total := 0
  for a in [1:top] do
    base := base.push total
    total := total + count a * width a
  let K := digitsFor total
  let mut starts : Array (Nat × Nat) := #[]
  for I in [1:L.off[top]!] do
    let a := L.size[I]!
    starts := starts.push (base[a]! + (I - L.off[a]!) * width a, I - 1)
  let mut parts := []
  for a in [1:top] do
    parts := (fieldRange low64 base[a]! (count a * width a), fieldRange low64 0 (width a)) :: parts
  let mut place := 0
  let mut routes : Array (Nat × Nat) := #[]
  let mut blocks : Array (List (Nat × Bool × Nat)) := Array.replicate (top + 1) []
  for j in [1:top] do
    let mut mine := []
    for b in [j+1:top+1] do
      let first := L.start b (j + 1)
      let last := L.off[b+1]!
      for f in [first:last] do
        let (I, J) := L.cuts[f]![j]!
        let a := L.size[I]!
        routes := routes.push (base[a]! + (I - L.off[a]!) * width a + J - 1, place + f - first)
      let up := decide (first ≥ place)
      mine := (fieldRange low128 place (last - first), up,
        128 * (if up then first - place else place - first)) :: mine
      place := place + (last - first)
    blocks := blocks.set! j mine.reverse
  let mut levels := []
  for t in [0:min (top + 1) most] do
    let mut keep := 0
    for b in [1:top+1] do
      let z := L.start b (t + 1)
      keep := keep + fieldRange low64 z (L.off[b+1]! - z)
    let moves := (List.range (min (top + 1) most)).filterMap fun a => L.move (a + 1) t
    levels := ⟨blocks.getD (t + 1) [], keep, moves⟩ :: levels
  return {
    copies := if total = 0 then [] else copySteps (2 ^ K) starts
    parts := parts.reverse
    network := if total = 0 then [] else networkSteps K routes
    levels := levels }

/-- The masks for the prices. `price i` is the price at the state `i`. -/
def Forests.prices (L : Forests) (price : Nat → Nat) (digits : Nat) : PriceData := Id.run do
  let n := L.pre.size
  let trimmed := L.trimmed
  -- all nonempty forests, sorted by the forest without the last leaf
  let mut groups : Array (List Nat) := Array.replicate n []
  for f in [1:n] do groups := groups.modify trimmed[f]!.1 (f :: ·)
  let mut order : Array Nat := #[]
  for a in [0:n] do
    for f in groups[a]!.reverse do order := order.push f
  let K := digitsFor n
  let mut copies := #[]
  let mut routes := #[]
  for k in [0:order.size] do
    let f := order[k]!
    copies := copies.push (k, trimmed[f]!.1)
    routes := routes.push (k, f)
  let digit := fun k => fieldSet low64
    ((Array.range n).map fun f => f != 0 && (price trimmed[f]!.2 >>> k) % 2 == 1) 0 n
  return {
    copies := copySteps (2 ^ K) copies
    network := networkSteps K routes
    digits := (List.range digits).map digit
    nonempty := fieldRange low64 1 (n - 1) }

end Growth1324.Upper.Table.Compute
