module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts
public import Growth1324.Lower.Finite.Prices.Cuts.CutDigits

/-! # A whole row from the tails of its columns: definitions and statements

The convolutions use grid addresses and entries. The store statements also read packed words. `p` is one
endpoint, `Box.lo` or `Box.hi`, as in `Growth1324.Lower.Finite.Prices.Cuts.CutDigits`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole
open Finset

/-! ## Shared definitions -/

section
variable (g : Grid) (p : Box → ℕ) (i : ℕ)

/-- The last letter of a row. -/
def letter : ℕ := width (g.row i).key (g.row i).key.length

/-- The same test as in `Grid.result` and `Grid.cut`. -/
def full : Bool := width (g.row i).key (g.row i).key.length == (g.row i).key.length

/-- The increment of prefix `k` in column `r`. -/
def inc (k r : ℕ) : ℕ := p (g.get ((g.row i).x k) r).last

/-- The total of prefix `k` in column `r`. -/
def pre (k r : ℕ) : ℕ := p (g.get ((g.row i).x k) r).total

/-- The total of tail `k` in column `l`. -/
def suf (k l : ℕ) : ℕ := p (g.get ((g.row i).y k) l).total

/-- The change of `suf` when column `l` loses its first letter. -/
def rise (k l : ℕ) : ℕ := suf g p i k l - suf g p i k ((g.col l).x 1)

/-- The full convolution for a right column `r` and a left column `l`. -/
def pair (r l : ℕ) : ℕ :=
  ∑ k ∈ range ((g.row i).key.length+1), inc g p i k r * suf g p i ((g.row i).key.length-k) l

/-- The same convolution with `rise` in the place of `suf`. -/
def change (r l : ℕ) : ℕ :=
  ∑ k ∈ range ((g.row i).key.length+1), inc g p i k r * rise g p i ((g.row i).key.length-k) l

/-- All cuts of column `j` except the cut at its end. -/
def early (j : ℕ) : ℕ :=
  ∑ v ∈ range (g.col j).key.length, pair g p i ((g.col j).x v) ((g.col j).y v)

/-- All cuts of column `j`, with nothing left out. -/
def numer (j : ℕ) : ℕ := early g p i j + pair g p i 0 j

end

/-- The plan of the columns. It is data, and one closed test compares it with the addresses. -/
structure Plan where
  /-- The column without its first letter. -/
  tail : ℕ → ℕ
  /-- Inner cuts where dropping the first letter of the left column gives the corresponding left column of the tail. -/
  turns : ℕ → List ℕ

/-- What the test of the plan must give. No field mentions an entry of the chart. -/
structure Plan.Fits (q : Plan) (g : Grid) : Prop where
  size : ∀ j < g.breadth, (g.col j).key.length ≤ 18
  reads : ∀ j < g.breadth, ∀ v ≤ (g.col j).key.length,
    (g.col j).x v < g.breadth ∧ (g.col j).y v < g.breadth
  start : ∀ j < g.breadth, (g.col j).x 0 = j ∧ (g.col j).y 0 = 0
  stop : ∀ j < g.breadth, (g.col j).x (g.col j).key.length = 0 ∧
    (g.col j).y (g.col j).key.length = j
  tail : ∀ j < g.breadth, 0 < (g.col j).key.length →
    q.tail j = (g.col j).x 1 ∧ (g.col (q.tail j)).key.length+1 = (g.col j).key.length
  distinct : ∀ j < g.breadth, (q.turns j).Nodup
  inner : ∀ j < g.breadth, ∀ v ∈ q.turns j, 1 ≤ v ∧ v < (g.col j).key.length
  right : ∀ j < g.breadth, ∀ v, 1 ≤ v → v < (g.col j).key.length →
    (g.col j).x v = (g.col (q.tail j)).x (v-1)
  same : ∀ j < g.breadth, ∀ v, 1 ≤ v → v < (g.col j).key.length → v ∉ q.turns j →
    (g.col j).y v = (g.col (q.tail j)).y (v-1)
  turn : ∀ j < g.breadth, ∀ v ∈ q.turns j,
    (g.col ((g.col j).y v)).x 1 = (g.col (q.tail j)).y (v-1)

/-- What the test of the cut fields of row `i` must give. -/
structure RowFits (g : Grid) (i : ℕ) : Prop where
  empty : (g.row 0).key = []
  pos : 0 < (g.row i).key.length
  size : (g.row i).key.length ≤ 18
  last_le : letter g i ≤ (g.row i).key.length
  reads : ∀ k ≤ (g.row i).key.length, (g.row i).x k < g.height ∧ (g.row i).y k < g.height
  start : (g.row i).x 0 = 0 ∧ (g.row i).y 0 = 0
  stop : (g.row i).x (g.row i).key.length = i
  /-- The product that the checker leaves out needs this field. -/
  whole : full g i = true → (g.row i).y (g.row i).key.length = i
  flat : ∀ k, letter g i ≤ k → k ≤ (g.row i).key.length →
    (g.row i).y k = (g.row i).y (letter g i)
  chain : ∀ k < (g.row i).key.length, (g.row ((g.row i).x (k+1))).key.length = k+1 ∧
    (g.row ((g.row i).x (k+1))).x k = (g.row i).x k

/-- What the tests of the words must give for the rows that row `i` reads. -/
structure Loaded (g : Grid) (q : Plan) (i : ℕ) : Prop where
  small : ∀ k ≤ (g.row i).key.length, ∀ r < g.breadth,
    Bound (g.get ((g.row i).x k) r).total ∧ Bound (g.get ((g.row i).x k) r).last ∧
    Bound (g.get ((g.row i).y k) r).total
  climb : ∀ p : Box → ℕ, p = Box.lo ∨ p = Box.hi → ∀ k < (g.row i).key.length,
    ∀ r < g.breadth, pre g p i k r + inc g p i (k+1) r = pre g p i (k+1) r
  grow : ∀ p : Box → ℕ, p = Box.lo ∨ p = Box.hi → ∀ j < g.breadth, ∀ v ∈ q.turns j,
    ∀ k ≤ (g.row i).key.length,
      suf g p i k ((g.col ((g.col j).y v)).x 1) ≤ suf g p i k ((g.col j).y v)

/-- Row zero of the store repeats column zero. This is tested once for the chart. -/
def RowZero (g : Grid) (s : Store) : Prop :=
  ∀ j < g.breadth, s.total 0 j = box (s.zero (g.axis j))

/-! ## The telescope over the tails of the columns -/

def EarlyZero : Prop := ∀ (g : Grid) (q : Plan) (p : Box → ℕ) (i j : ℕ), q.Fits g →
  j < g.breadth → (g.col j).key.length = 0 → j = 0 ∧ early g p i j = 0

def EarlyStep : Prop := ∀ (g : Grid) (q : Plan) (p : Box → ℕ) (i j : ℕ),
  p = Box.lo ∨ p = Box.hi → q.Fits g → Loaded g q i → j < g.breadth →
  0 < (g.col j).key.length →
    early g p i j = early g p i (q.tail j) + pair g p i j 0 +
      ((q.turns j).map fun v ↦ change g p i ((g.col j).x v) ((g.col j).y v)).sum

/-! ## The sum of the increments -/

/-- Equal tails share one product with a total. -/
def PairShort : Prop := ∀ (g : Grid) (q : Plan) (p : Box → ℕ) (i r l : ℕ),
  p = Box.lo ∨ p = Box.hi → RowFits g i → Loaded g q i → r < g.breadth → l < g.breadth →
    pair g p i r l =
      (∑ k ∈ range (letter g i), inc g p i ((g.row i).key.length-k) r * suf g p i k l) +
        pre g p i ((g.row i).key.length-letter g i) r * suf g p i (letter g i) l

/-! ## The coefficient of the ordinary checker -/

/-- In a row satisfying `RowFits`, the checker omits one product, plus another if the row is full. -/
def Coefficient : Prop := ∀ (g : Grid) (q : Plan) (p : Box → ℕ) (i j : ℕ),
  p = Box.lo ∨ p = Box.hi → q.Fits g → RowFits g i → Loaded g q i → j < g.breadth →
    p (g.extracted i j) + p (g.get i j).last * p (g.get 0 0).total +
      (if full g i then p (g.get 0 0).total * p (g.get i j).total else 0) = numer g p i j

/-- The room that the lanes need. -/
def NumerBound : Prop := ∀ (g : Grid) (q : Plan) (p : Box → ℕ) (i j : ℕ),
  p = Box.lo ∨ p = Box.hi → q.Fits g → RowFits g i → Loaded g q i → j < g.breadth →
    numer g p i j ≤ 361*(cap*cap)

/-! ## Row zero and the stored differences -/

def StoreTotal : Prop := ∀ (g : Grid) (s : Store), RowZero g s → ∀ i j, j < g.breadth →
  ((s.on g).get i j).total = s.total i j

def StoreLast : Prop := ∀ (g : Grid) (s : Store) (i j : ℕ), i ≠ 0 →
  let t := s.total i j
  let u := s.total ((g.row i).x ((g.row i).key.length-1)) j
  ((s.on g).get i j).last = ⟨t.lo-u.lo,t.hi-u.hi⟩

/-- The field `Loaded.climb` from the order of the stored totals along the prefixes. -/
def StoreClimb : Prop := ∀ (g : Grid) (s : Store) (i : ℕ), RowZero g s → RowFits g i →
  (∀ k < (g.row i).key.length, ∀ r < g.breadth,
    (s.total ((g.row i).x k) r).lo ≤ (s.total ((g.row i).x (k+1)) r).lo ∧
    (s.total ((g.row i).x k) r).hi ≤ (s.total ((g.row i).x (k+1)) r).hi) →
  ∀ p : Box → ℕ, p = Box.lo ∨ p = Box.hi → ∀ k < (g.row i).key.length, ∀ r < g.breadth,
    pre (s.on g) p i k r + inc (s.on g) p i (k+1) r = pre (s.on g) p i (k+1) r

end Domino.Checker.Direct.Chart.Whole
