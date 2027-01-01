module

@[expose] public section

/-! # The packed program

A *long number* holds one value for each forest, in fields of 128 bits. The forests stand in the
order of their size, and field 0 belongs to the empty forest. Values are multiples of `2^(-60)`,
the numbers of the table multiples of `2^(-26)`. For a fixed state every step of the calculation
is the same for all forests, so one multiplication treats all of them.

This file contains only plain functions on `Nat`, lists and binary trees. The kernel evaluates
them in the modules with the checks. It evaluates `Nat.add`, `Nat.mul`, `Nat.land` and so on with
fast arithmetic, so the functions are written with these names.

The modules in `Equations` prove what the program computes. -/

namespace Growth1324.Upper.Table

/-! ## Binary trees -/

/-- A list of values that is read by the binary digits of the index, the last digit first. A leaf
that stands higher in the tree gives the same value for all indices below it. -/
inductive Tree (α : Type) where
  | leaf (x : α)
  | node (l r : Tree α)

namespace Tree
variable {α β γ : Type}

def get : Tree α → Nat → α
  | leaf x, _ => x
  | node l r, i => cond (Nat.beq (Nat.mod i 2) 0) (l.get (Nat.div i 2)) (r.get (Nat.div i 2))

def map (f : α → β) : Tree α → Tree β
  | leaf x => leaf (f x)
  | node l r => node (l.map f) (r.map f)

/-- The tree with the values `f 0, …, f (2^n - 1)`. -/
def build : Nat → (Nat → α) → Tree α
  | 0, f => leaf (f 0)
  | n + 1, f => node (build n fun i => f (Nat.mul 2 i)) (build n fun i => f (Nat.succ (Nat.mul 2 i)))

/-- Two trees of the same shape, value by value. -/
def zip (f : α → β → γ) : Tree α → Tree β → Tree γ
  | leaf x, t => leaf (f x (t.get 0))
  | node l r, leaf y => node (zip f l (leaf y)) (zip f r (leaf y))
  | node l r, node l' r' => node (zip f l l') (zip f r r')

def all (p : α → Bool) : Tree α → Bool
  | leaf x => p x
  | node l r => and (l.all p) (r.all p)

end Tree

/-! ## States

A state is a number below 512. Its digits say which of the last nine openings are pending. -/

/-- The state after an opening. -/
def opened (i : Nat) : Nat := Nat.mod (Nat.succ (Nat.mul 2 i)) 512

/-- The state after a closing: the lowest digit 1 is removed. -/
def closed (i : Nat) : Nat := Nat.land i (Nat.sub i 1)

/-- The state after a word with `g` pairs and one more closing. -/
def fallen (i g : Nat) : Nat := Nat.mod (Nat.shiftLeft (closed i) g) 512

/-! ## Fields -/

/-- The unit of the table, `2^26`. -/
def unit26 : Nat := 67108864

/-- The number 1 as a value, `2^60`. -/
def one60 : Nat := 1152921504606846976

/-- Divide by `2^k`, round down in every field, and keep the fields that `M` marks. -/
def roundDown (M k x : Nat) : Nat := Nat.land (Nat.shiftRight x k) M

/-- The value of the empty forest. -/
def head (x : Nat) : Nat := Nat.land x 18446744073709551615

/-- `x ≤ y` in every field. `E` has the digit `2^100` in every field, which shows the result. -/
def fieldsLe (E x y : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add y E) x) E) E

/-- `x·a + z·b`, where `a` and `b` are numbers of the table. -/
def mix (M x a z b : Nat) : Nat := roundDown M 26 (Nat.add (Nat.mul x a) (Nat.mul z b))

/-! ## Moving fields -/

/-- One step of a network: the fields that `A` marks change places with those `k` bits higher. -/
def exchange (k A x : Nat) : Nat :=
  let t := Nat.land (Nat.xor (Nat.shiftRight x k) x) A
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t k)

def route : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | p :: r, x => route r (exchange p.1 p.2 x)

/-- One copying step: the fields that `A` marks stay, and those that `B` marks are moved up. -/
def copyStep (k A B x : Nat) : Nat := Nat.add (Nat.land x A) (Nat.shiftLeft (Nat.land x B) k)

def stretch : List (Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | p :: r, x => stretch r (copyStep p.1 p.2.1 p.2.2 x)

/-- Add to `v` the marked parts of `x`, each moved up. -/
def moveUp (x : Nat) : List (Nat × Nat) → Nat → Nat
  | [], v => v
  | p :: l, v => moveUp x l (Nat.add v (Nat.shiftLeft (Nat.land x p.1) p.2))

/-- Add to `v` the marked parts of `x`, each moved up (`true`) or down. -/
def moveHome (x : Nat) : List (Nat × Bool × Nat) → Nat → Nat
  | [], v => v
  | p :: l, v => moveHome x l (Nat.add v
      (cond p.2.1 (Nat.shiftLeft (Nat.land x p.1) p.2.2) (Nat.shiftRight (Nat.land x p.1) p.2.2)))

/-! ## Sums over the cuts of a forest -/

/-- What belongs to a number `t` of trees: the places of the products for the cuts `F = IJ` in
which `J` has `t + 1` trees, the mask of the forests with more than `t` trees, and the end
segments of the forests with at least `t` trees, which are copied one size higher. -/
structure Level where
  blocks : List (Nat × Bool × Nat)
  keep : Nat
  moves : List (Nat × Nat)

/-- The masks and shifts for the sums over the cuts of all forests up to a certain size. -/
structure Layout where
  /-- moves each forest `I` to the place where its products begin -/
  copies : List (Nat × Nat × Nat)
  /-- for each size of `I` the mask of these places, and the mask of the possible `J` -/
  parts : List (Nat × Nat)
  /-- moves the products to blocks, one for each size of `F` and number of trees of `J` -/
  network : List (Nat × Nat)
  /-- numbers of trees in decreasing order -/
  levels : List Level

/-- All products of a stretched column `S` and a column `V`, without the empty forest. -/
def products (V S : Nat) : List (Nat × Nat) → Nat → Nat
  | [], z => z
  | p :: r, z => products V S r (Nat.add z (Nat.mul (Nat.land S p.1) (Nat.land V p.2)))

def spread (L : Layout) (C : Nat) : Nat := stretch L.copies (Nat.shiftRight C 128)

/-- The products for the cuts with two nonempty parts. The terms are a column for `I`, the same
one stretched, and a column for `J`. -/
def innerCuts (L : Layout) : List (Nat × Nat × Nat) → Nat → Nat
  | [], z => z
  | p :: r, z => innerCuts L r (products (Nat.shiftRight p.2.2 128) p.2.1 L.parts z)

/-- The products for the cuts with an empty part. -/
def outerCuts : List (Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | p :: r, x => outerCuts r (Nat.add (Nat.add x (Nat.mul p.2.2 (head p.1)))
      (Nat.mul (Nat.sub p.1 (head p.1)) (head p.2.2)))

def bringHome (y : Nat) : List Level → Nat → Nat
  | [], v => v
  | l :: r, v => bringHome y r (moveHome y l.blocks v)

/-- For all forests `F` the sum of the products of two columns over all cuts `F = IJ`, added up
over the terms. -/
def cutSum (L : Layout) (ts : List (Nat × Nat × Nat)) : Nat :=
  bringHome (route L.network (innerCuts L ts 0)) L.levels (outerCuts ts 0)

/-! ## First descents -/

/-- From the values `D` to the values `H`, by size: `H = α H' + D`, where `H'` belongs to the
forest without its first root. -/
def climb (M alpha : Nat) : List (List (Nat × Nat)) → Nat → Nat
  | [], x => x
  | l :: r, x => climb M alpha r (Nat.add x (roundDown M 26 (Nat.mul (moveUp x l 0) alpha)))

/-- For the state `k` the columns `D k g` with a nonzero end state: `g`, the end state, the column
and the stretched column. -/
def startColumns (L : Layout) (D : Nat → Nat → Nat) (k : Nat) :
    List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | g :: r => cond (Nat.beq (fallen k g) 0) (startColumns L D k r)
      ((g, fallen k g, D k g, spread L (D k g)) :: startColumns L D k r)

/-- The terms with `g' < g`. -/
def termsBelow (H : Nat → Nat → Nat) (g : Nat) :
    List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | p :: r => cond (Nat.blt p.1 g)
      ((p.2.2.1, p.2.2.2, H p.2.1 (Nat.sub (Nat.sub g 1) p.1)) :: termsBelow H g r) []

/-- The terms for the end state 0. -/
def termsZero (h : Nat → Nat) : List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | p :: r => (p.2.2.1, p.2.2.2, h p.2.1) :: termsZero h r

/-- The rounded sum over all cuts, before the factor `q i`. -/
def descentSum (M : Nat) (L : Layout) (ts : List (Nat × Nat × Nat)) : Nat :=
  roundDown M 60 (cutSum L ts)

/-- The value `D i 0`: one closing. -/
def firstClosing (s qi : Nat) : Nat := Nat.shiftLeft (Nat.mul s (Nat.sub unit26 qi)) 8

/-- The column that is stored for a state `i`: `D` for an odd state, `H` for an even one. -/
def stored (M alpha : Nat) (ups : List (List (Nat × Nat))) (i x : Nat) : Nat :=
  cond (Nat.beq (Nat.mod i 2) 0) (climb M alpha ups x) x

/-- What the first descents need besides the columns. -/
structure DescentData where
  mask : Nat
  layout : Layout
  ups : List (List (Nat × Nat))
  s : Nat
  alpha : Nat
  q : Nat → Nat

def eight : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The columns `C i g` with a nonzero end state are the ones that the sums `X` give. -/
def endsOK (T : DescentData) (C : Nat → Nat → Nat) (i : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p :: r => and (cond (Nat.beq (fallen i p.1) 0) true
      (Nat.beq (stored T.mask T.alpha T.ups i (cond (Nat.beq p.1 0) (firstClosing T.s (T.q i))
        (roundDown T.mask 26 (Nat.mul p.2 (T.q i))))) (C i p.1))) (endsOK T C i r)

/-- The same for the column with the end state 0. -/
def zeroOK (T : DescentData) (c : Nat → Nat) (i X : Nat) : Bool :=
  Nat.beq (stored T.mask T.alpha T.ups i (Nat.add (roundDown T.mask 26 (Nat.mul X (T.q i)))
    (cond (Nat.beq (closed i) 0) (firstClosing T.s (T.q i)) 0))) (c i)

/-- The equations for the first descents from the two states `i` with `opened i = k`. `C i g` is
the column with the end state `fallen i g ≠ 0`, and `c i` the column with the end state 0. -/
def descentOK (T : DescentData) (C : Nat → Nat → Nat) (c : Nat → Nat) (k : Nat) : Bool :=
  let cols := startColumns T.layout C k eight
  let sums := eight.map fun g => (g, descentSum T.mask T.layout (termsBelow C g cols))
  let last := descentSum T.mask T.layout ((c k, spread T.layout (c k), c 0) :: termsZero c cols)
  let i := Nat.div k 2
  let j := Nat.add i 256
  and (and (endsOK T C i sums) (zeroOK T c i last)) (and (endsOK T C j sums) (zeroOK T c j last))

/-! ## Survival -/

/-- The row of the first descents from the site `i`: the end state, the column and the stretched
column. The first entry has the end state 0. -/
def siteRow (L : Layout) (C : Nat → Nat → Nat) (c : Nat → Nat) (i : Nat) :
    List (Nat × Nat × Nat) :=
  (0, c i, spread L (c i)) :: (startColumns L C i eight).map fun p => p.2

/-- The products for `I = ∅`. -/
def emptyCuts (Z : Nat → Nat) : List (Nat × Nat × Nat) → Nat → Nat
  | [], x => x
  | p :: r, x => emptyCuts Z r (Nat.add x (Nat.mul (Z p.1) (head p.2.1)))

def rowTerms (Z : Nat → Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | p :: r => (p.2.1, p.2.2, Z p.1) :: rowTerms Z r

/-- The partial sums by the number `t` of trees, in decreasing order. `R` is the sum over the cuts
so far, `v` collects the arguments of the gap one size higher, `g` is the last partial sum with
the guard digits, and `ok` says that no subtraction went below zero. -/
def partialSums (E y A Z : Nat) : List Level → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | [], _, v, g, ok => (v, g, ok)
  | l :: r, R, v, _, ok =>
    let R' := Nat.add R (moveHome y l.blocks 0)
    let g := Nat.sub (Nat.sub Z (Nat.land A l.keep)) R'
    partialSums E y A Z r R' (moveUp g l.moves v) g (and ok (Nat.beq (Nat.land g E) E))

/-- For the site `i`: the arguments of the gap for all forests, the survival values `U` with the
guard digits `E`, and the tests of the subtractions. `W` masks all fields of the network. -/
def survival (L : Layout) (M E W : Nat) (Z : Nat → Nat) (row : List (Nat × Nat × Nat)) (Zi : Nat) :
    Nat × Nat × Bool :=
  let y := roundDown W 60 (route L.network (innerCuts L (rowTerms Z row) 0))
  partialSums E y (roundDown M 60 (emptyCuts Z row 0)) (Nat.add Zi E) L.levels 0 one60 0 true

/-- The value at the state `i` of a token and a gap, from the values `Y` of a gap at the sites:
`T i = q i · T (opened i) + (1 - q i) · Y (closed i)`. Nine openings lead to the state 511. -/
def token (M : Nat) (q Y : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => Y 510
  | n + 1, i => mix M (token M q Y n (opened i)) (q i) (Y (closed i)) (Nat.sub unit26 (q i))

/-- `Y i = α · G + s · T i`: the equation for the values of a gap with the argument `G`. -/
def gapOK (M s alpha : Nat) (Yi G Ti : Nat) : Bool := Nat.beq (mix M G alpha Ti s) Yi

/-- Multiply the fields by the prices, one binary digit after the other. -/
def pay (x : Nat) : List Nat → Nat → Nat → Nat
  | [], _, v => v
  | b :: r, k, v => pay x r (Nat.succ k) (Nat.add v (Nat.shiftLeft (Nat.land x b) k))

/-- What the prices need: copies and network that bring the value of the forest without its last
leaf to each forest, the masks of the digits of the prices, and the mask without field 0. -/
structure PriceData where
  copies : List (Nat × Nat × Nat)
  network : List (Nat × Nat)
  digits : List Nat
  nonempty : Nat

/-- What survival and the gaps need besides the columns. -/
structure SurvivalData where
  layout : Layout
  prices : PriceData
  mask : Nat
  ones : Nat
  guard : Nat
  wide : Nat
  s : Nat
  alpha : Nat
  q : Nat → Nat

/-- The first function plus `1/2`, with the guard digits: `U B - r · U A + 2^34 + 2^59`. -/
def firstFunction (T : SurvivalData) (U : Nat) : Nat :=
  let p := T.prices
  Nat.sub (Nat.add (Nat.add (Nat.land U p.nonempty) (Nat.mul 576460769483292672 T.ones)) T.guard)
    (roundDown T.mask 26
      (pay (Nat.land (route p.network (stretch p.copies U)) p.nonempty) p.digits 0 0))

/-- A function plus `1/2` lies between 0 and 1. The argument has the guard digits. -/
def between (T : SurvivalData) (f : Nat) : Bool :=
  and (Nat.beq (Nat.land f T.guard) T.guard)
    (fieldsLe T.guard (Nat.land f T.mask) (Nat.mul one60 T.ones))

/-- The checks for the site `i`: the values `Z i` of survival satisfy their equation, no
subtraction goes below zero, the first function plus `1/2` lies between 0 and 1, and the values
`Y i` of the first gap satisfy theirs. -/
def survivalOK (T : SurvivalData) (C : Nat → Nat → Nat) (c Z Y : Nat → Nat) (i : Nat) : Bool :=
  let r := survival T.layout T.mask T.guard T.wide Z (siteRow T.layout C c i) (Z i)
  let f := firstFunction T (Nat.land r.2.1 T.mask)
  and (and r.2.2 (gapOK T.mask T.s T.alpha (Z i) r.1 (token T.mask T.q Z 9 i)))
    (and (between T f)
      (gapOK T.mask T.s T.alpha (Y i) (Nat.land f T.mask) (token T.mask T.q Y 9 i)))

/-! ## The gaps -/

/-- The probabilities of the end states `fallen i g ≠ 0`. They come first, because `fallen i g`
stays 0 once it is 0. -/
def weights (C : Nat → Nat → Nat) (i : Nat) : List Nat → List Nat
  | [] => []
  | g :: r => cond (Nat.beq (fallen i g) 0) [] (head (C i g) :: weights C i r)

/-- The row of the site `i` for the empty forest: first the probability of the end state 0. -/
def weightRow (C : Nat → Nat → Nat) (c : Nat → Nat) (i : Nat) : List Nat :=
  head (c i) :: weights C i eight

def sameList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: r, y :: r' => and (Nat.beq x y) (sameList r r')
  | _, _ => false

def Tree.left {α : Type} : Tree α → Tree α
  | .leaf x => .leaf x
  | .node l _ => l

def Tree.right {α : Type} : Tree α → Tree α
  | .leaf x => .leaf x
  | .node _ r => r

/-- The value of a leaf. -/
def Tree.value : Tree Nat → Nat
  | .leaf x => x
  | .node _ _ => 0

/-- The functions `n ↦ v (2^g n)` for `g = 0, …, m - 1`. -/
def shifts : Nat → Tree Nat → List (Tree Nat)
  | 0, _ => []
  | m + 1, v => v :: shifts m v.left

def rowSum : List (Tree Nat) → List Nat → Nat → Nat
  | t :: ts, w :: ws, x => rowSum ts ws (Nat.add x (Nat.mul t.value w))
  | _, _, x => x

/-- Go through the rows of all sites `2 n` and through the functions `ts` at the same time. The
rows follow the digits of `n`, and the functions the digits of `n` without its lowest digit 1.
`found` says that this digit has been passed. -/
def sumRows (f : Nat → Nat) : Tree (List Nat) → Bool → List (Tree Nat) → Tree Nat
  | .leaf ws, _, ts => .leaf (f (rowSum ts ws 0))
  | .node l r, found, ts => .node (sumRows f l found (ts.map Tree.left))
      (sumRows f r true (cond found (ts.map Tree.right) (ts.map Tree.left)))

/-- One first descent: a function at the sites goes to the sum over the end states, and `f`
rounds it. The site `2 n` has the place `n`. -/
def descend (f : Nat → Nat) (rows : Tree (List Nat)) (v : Tree Nat) : Tree Nat :=
  sumRows f rows false (.leaf (v.get 0) :: shifts 8 v)

/-- The upper values for the probabilities of `j` descents, multiples of `2^(-60)`. -/
def descendUp (rows : Tree (List Nat)) (v : Tree Nat) : Tree Nat :=
  descend (fun x => Nat.succ (Nat.shiftRight x 60)) rows v

/-- `1 + κ/2 + 2^20 - z` in every field, with the guard digit. The guard digit is larger than any
`z`, so no field borrows from the next one. -/
def lowered (ones k z : Nat) : Nat :=
  Nat.sub (Nat.mul (Nat.add (Nat.shiftRight k 1) 1267650600229382323001311100928) ones) z

/-- The maximum of `y` and `x` in every field. `x` has the guard digits and `y` has not. -/
def larger (E y x : Nat) : Nat :=
  let d := Nat.sub x y
  let e := Nat.land d E
  Nat.add y (Nat.land d (Nat.sub e (Nat.shiftRight e 100)))

/-- The maximum over the numbers of descents: `v` is the last power, `b` the maximum so far. -/
def maxima (M ones E : Nat) (rows : Tree (List Nat)) :
    List (Tree Nat) → Tree Nat → Tree Nat → Tree Nat
  | [], _, b => b
  | k :: r, v, b =>
    let v' := descend (roundDown M 60) rows v
    maxima M ones E rows r v' (Tree.zip (larger E) b (Tree.zip (lowered ones) k v'))

/-- From the values `Y` of a gap to the next function plus `1/2`. -/
def nextFunction (M ones E : Nat) (rows : Tree (List Nat)) (kappa : List (Tree Nat))
    (Y : Tree Nat) : Tree Nat :=
  Tree.zip (fun y b => Nat.sub (Nat.add y b) (Nat.mul 1152921504590069760 ones)) Y
    (maxima M ones E rows kappa Y (Y.map fun _ => Nat.mul one60 ones))

/-- The equation `Y = α f + s T` for all sites below the state `k`, where `t` is the value of `T`
at `k`. Each state is visited once. -/
def tokensOK (M s alpha : Nat) (q : Nat → Nat) (Y f : Tree Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, k, t =>
    let visit := fun i =>
      let ti := mix M t (q i) (Y.get (Nat.div (closed i) 2)) (Nat.sub unit26 (q i))
      cond (Nat.beq (Nat.mod i 2) 0)
        (gapOK M s alpha (Y.get (Nat.div i 2)) (f.get (Nat.div i 2)) ti)
        (tokensOK M s alpha q Y f n i ti)
    and (visit (Nat.div k 2)) (visit (Nat.add (Nat.div k 2) 256))

/-- The equation for all sites. The states other than 511 all lie below 255. -/
def allTokensOK (M s alpha : Nat) (q : Nat → Nat) (Y f : Tree Nat) : Bool :=
  tokensOK M s alpha q Y f 8 255
    (mix M (Y.get 255) (q 255) (Y.get 127) (Nat.sub unit26 (q 255)))

/-- One part of the forests: masks for its fields, and the distance to its first field. -/
structure Range where
  mask : Nat
  ones : Nat
  guard : Nat
  shift : Nat

def Range.of (R : Range) (Y : Nat → Nat) : Tree Nat :=
  Tree.build 8 fun n => roundDown R.mask R.shift (Y (Nat.mul 2 n))

/-- One gap for one part of the forests. From the values `Y` of a gap follows the next function.
It plus `1/2` lies between 0 and 1, and the values `Y'` of the next gap satisfy their equation. -/
def stepOK (R : Range) (s alpha : Nat) (q : Nat → Nat) (rows : Tree (List Nat))
    (kappa : List (Tree Nat)) (Y Y' : Nat → Nat) : Bool :=
  let f := nextFunction R.mask R.ones R.guard rows kappa (R.of Y)
  and (f.all fun x => fieldsLe R.guard x (Nat.mul one60 R.ones))
    (allTokensOK R.mask s alpha q (R.of Y') f)

/-- The last gap for one part of the forests: the last function is at most 0 for all nonempty
forests. `N` marks their fields. -/
def lastOK (R : Range) (N : Nat) (rows : Tree (List Nat)) (kappa : List (Tree Nat))
    (Y : Nat → Nat) : Bool :=
  (nextFunction R.mask R.ones R.guard rows kappa (R.of Y)).all fun x =>
    fieldsLe R.guard (Nat.land x N) (Nat.mul 576460752303423488 R.ones)

end Growth1324.Upper.Table
