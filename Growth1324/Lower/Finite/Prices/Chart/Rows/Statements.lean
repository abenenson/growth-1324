module

public import Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart
public import Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements
public import Growth1324.Lower.Finite.Prices.Chart.Tails.Statements

/-! # From the test of some rows to the region: definitions and statements

These statements follow from those of `Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements` and `Growth1324.Lower.Finite.Prices.Chart.Tails.Statements`.
The end is the region of `Growth1324.Lower.Finite.Prices.Layout.StripSound`, so `Region.rows` and `Grid.verify_of` apply as before.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole

/-! ## Layout of the lanes -/

/-- Layout constants for a four-class arrangement with 192-bit cells and 768-bit lanes.
`Rowwise.quotients` tests the endpoints separately in 32 lanes of 384 bits each. -/
def cellBits : ℕ := 192
def laneBits : ℕ := 768
def halfBits : ℕ := 384
/-- The block of column `j`. A block has four words of 64 columns. -/
def block (j : ℕ) : ℕ := j / 256
/-- The lane of column `j` in its block. This is `LaneDeal` with `C = 4` and `Q = 64`. -/
def slot (j : ℕ) : ℕ := j % 256 / 4 + 64*(j % 4)
/-- The row test allows divisors up to `2^100` and requires remainders strictly below each divisor. -/
def slack : ℕ := 100

/-! ## One cell -/

section
variable (g : Grid) (h : Params) (p : Box → ℕ) (i j : ℕ)

/-- The divisor for the endpoint `p`. The lower quotient uses the lower root, and the upper quotient
uses the upper root. -/
def divisor : ℕ := h.g - (if full g i then 2 else 1) * p h.root

/-- The numerator, plus the previous prefix total times the chosen root endpoint in a full row. -/
def gross : ℕ := numer g p i j +
  (if full g i then pre g p i ((g.row i).key.length-1) j * p h.root else 0)

/-- The claimed quotient times its divisor, with the products that the checker leaves out. All terms
are added, so the test has one subtraction for each endpoint. -/
def claimed : ℕ := p (g.get i j).last * (divisor g h p i + p h.root) +
  (if full g i then p (g.get i j).total * p h.root else 0)

end

/-- What the packed tests must give in one column. -/
structure CellFits (g : Grid) (h : Params) (i j : ℕ) : Prop where
  small : Grid.fits (g.data i j) = true
  low : claimed g h Box.lo i j ≤ gross g h Box.lo i j ∧
    gross g h Box.lo i j - claimed g h Box.lo i j < divisor g h Box.lo i
  high : gross g h Box.hi i j ≤ claimed g h Box.hi i j ∧
    claimed g h Box.hi i j - gross g h Box.hi i j < divisor g h Box.hi i

/-- The products read the stored corner and the divisor reads the parameters, so the two must be
equal. -/
def Corner (g : Grid) (h : Params) : Prop := (g.get 0 0).total = h.root

/-- `TreeChart.corner_test` closes the test `Grid.corner` for the shared chart. -/
def CornerOf : Prop := ∀ (g : Grid) (h : Params),
  g.corner h = true → g.axis 0 = 0 → Corner g h

/-- One cell of the ordinary checker, from `Coefficient`, `FloorIff` and `CeilIff`. -/
def CellOf : Prop := ∀ (g : Grid) (h : Params) (q : Plan) (i j : ℕ), Corner g h → q.Fits g →
  RowFits g i → Loaded g q i → i ≠ 0 → j < g.breadth → CellFits g h i j → g.cell h i j = true

/-! ## The tests -/

/-- The three tests. The first two do not depend on the rows and are closed once. -/
structure Tests where
  /-- The plan against the addresses of the columns. -/
  plan : Grid → Plan → Bool
  /-- Row zero against column zero. -/
  zero : Grid → Store → Bool
  /-- The rows `a, …, b-1` in all columns. -/
  rows : Grid → Params → Plan → Store → ℕ → ℕ → Bool

def PlanOf (t : Tests) : Prop := ∀ (g : Grid) (q : Plan), t.plan g q = true → q.Fits g

def ZeroOf (t : Tests) : Prop := ∀ (g : Grid) (s : Store), t.zero g s = true → RowZero g s

/-- Given the plan, row zero, corner and starting conditions, a passing range gives `RowFits`, `Loaded` and `CellFits` at each covered cell. -/
def RowsOf (t : Tests) : Prop := ∀ (g : Grid) (h : Params) (q : Plan) (s : Store) (a b : ℕ),
  0 < a → (g.row 0).key = [] → q.Fits g → RowZero g s → Corner (s.on g) h →
  t.rows g h q s a b = true → ∀ i, a ≤ i → i < b →
    RowFits (s.on g) i ∧ Loaded (s.on g) q i ∧ ∀ j < g.breadth, CellFits (s.on g) h i j

/-! ## The region -/

def RegionOfRows (t : Tests) : Prop := ∀ (g : Grid) (h : Params) (q : Plan) (s : Store)
  (a b : ℕ), 0 < a → (s.on g).corner h = true → g.axis 0 = 0 →
  t.plan g q = true → t.zero g s = true → t.rows g h q s a b = true →
    (s.on g).Region h a b 0 g.breadth

end Domino.Checker.Direct.Chart.Whole

namespace Domino.Motif.TreeChart
open Checker.Direct.Chart

/-- The form in which a packed range enters `Region.rows` and `Grid.verify_of`. -/
def RangeGoal (a b : ℕ) : Prop := shared.Region MenuPage.config a b 0 2498

/-- The statement for the rows 3313 to 3320. -/
def LateGoal : Prop := RangeGoal 3313 3321

end Domino.Motif.TreeChart
