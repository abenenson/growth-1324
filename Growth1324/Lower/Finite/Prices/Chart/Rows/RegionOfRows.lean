module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests
public import Growth1324.Lower.Finite.Prices.Chart.Rows.OneRow

/-! # From the test of some rows to the region

`tests size` is the triple of tests of the interface, and `region_of_rows` is its last statement. The
function `size` is a hint for the lengths of the columns; `sizesOk` tests it.

`row_from` and `rows_from` assemble the test of a range from parts, so that each closed computation can
stand in its own declaration.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes

variable {g : Grid} {h : Params} {q : Plan} {size : ℕ → ℕ} {s : Store} {p : Box → ℕ} {i j : ℕ}

/-! ## One cell -/

theorem corner_of : CornerOf := by
  intro g h ok axis
  simp only [Grid.corner,Grid.agrees,Bool.and_eq_true,Nat.beq_eq] at ok
  have e : (g.get 0 0).total = (g.data (g.axis 0) 0).total := rfl
  rw [Corner,e,axis]
  exact congrArg₂ Box.mk ok.2.1.1.1 ok.2.1.1.2

/-- What the ordinary checker divides. -/
def dividend (g : Grid) (h : Params) (p : Box → ℕ) (i j : ℕ) : ℕ := p (g.extracted i j) +
  if full g i then pre g p i ((g.row i).key.length-1) j * p h.root else 0

/-- The products that the checker leaves out stand on both sides of the test. -/
def omitted (g : Grid) (h : Params) (p : Box → ℕ) (i j : ℕ) : ℕ := p (g.get i j).last * p h.root +
  if full g i then p (g.get i j).total * p h.root else 0

theorem gross_split (hp : p = Box.lo ∨ p = Box.hi) (corner : Corner g h) (plan : q.Fits g)
    (fits : RowFits g i) (loaded : Loaded g q i) (hj : j < g.breadth) :
    gross g h p i j = dividend g h p i j + omitted g h p i j := by
  have c := coefficient g q p i j hp plan fits loaded hj
  rw [corner] at c
  rw [gross,dividend,omitted,← c]
  cases full g i
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
  · simp only [ite_true]
    ring

theorem claimed_split : claimed g h p i j =
    p (g.get i j).last * divisor g h p i + omitted g h p i j := by
  rw [claimed,omitted,Nat.mul_add,Nat.add_assoc]

theorem result_last : (g.result h i j).last =
    ⟨dividend g h Box.lo i j / divisor g h Box.lo i,
      ceilDiv (dividend g h Box.hi i j) (divisor g h Box.hi i)⟩ := by
  change (if full g i then (g.extracted i j).add
      ((g.get ((g.row i).x ((g.row i).key.length-1)) j).total.mul h.root) else g.extracted i j).quot
    (h.den (full g i)) = _
  rw [dividend,dividend,divisor,divisor]
  cases full g i
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.one_mul]
    rfl
  · simp only [ite_true,Nat.two_mul]
    rfl

theorem cell_of : CellOf := by
  intro g h q i j corner plan fits loaded ne hj ok
  have up (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) :
      pre g p i ((g.row i).key.length-1) j + p (g.get i j).last = p (g.get i j).total := by
    have c := loaded.climb p hp ((g.row i).key.length-1) (Nat.sub_lt fits.pos Nat.one_pos) j hj
    rw [Nat.sub_add_cancel fits.pos,inc,pre,pre,fits.stop] at c
    exact c
  have low := ok.low
  have high := ok.high
  rw [gross_split (.inl rfl) corner plan fits loaded hj,claimed_split,Nat.add_sub_add_right] at low
  rw [gross_split (.inr rfl) corner plan fits loaded hj,claimed_split,Nat.add_sub_add_right] at high
  have lo : dividend g h Box.lo i j / divisor g h Box.lo i = (g.get i j).last.lo :=
    (floorIff _ _ _ (Nat.zero_lt_of_lt low.2)).mpr ⟨Nat.le_of_add_le_add_right low.1,low.2⟩
  have hi : ceilDiv (dividend g h Box.hi i j) (divisor g h Box.hi i) = (g.get i j).last.hi :=
    (ceilIff _ _ _ (Nat.zero_lt_of_lt high.2)).mpr ⟨Nat.le_of_add_le_add_right high.1,high.2⟩
  have last := result_last (g := g) (h := h) (i := i) (j := j)
  rw [lo,hi] at last
  have total (p : Box → ℕ) (hp : p = Box.lo ∨ p = Box.hi) : p (g.result h i j).total =
      pre g p i ((g.row i).key.length-1) j + p (g.result h i j).last := by
    rcases hp with rfl|rfl <;> rfl
  rw [Grid.cell_iff]
  refine ⟨ok.small,?_⟩
  rw [← Grid.get_pos ne]
  simp only [Grid.agrees,Bool.and_eq_true,Nat.beq_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [total Box.lo (.inl rfl),last]; exact (up Box.lo (.inl rfl)).symm
  · rw [total Box.hi (.inr rfl),last]; exact (up Box.hi (.inr rfl)).symm
  · rw [last]
  · rw [last]

/-! ## The tests -/

/-- The tests of the interface. -/
noncomputable def tests (size : ℕ → ℕ) : Tests where
  plan := planOk
  zero := zeroOk
  rows := fun g h q s a b ↦ rowsOk g h q size s a b

theorem plan_tests (size : ℕ → ℕ) : PlanOf (tests size) := fun _ _ ok ↦ plan_of ok

theorem zero_tests (size : ℕ → ℕ) : ZeroOf (tests size) := fun _ _ ok ↦ zero_of ok

theorem row_of (plan : q.Fits g) (zero : RowZero g s) (empty : (g.row 0).key = []) (step : s.step = 64)
    (wide : 0 < g.breadth) (sizes : Sizes g q size) (corner : Corner (s.on g) h)
    (ok : rowOk g h q size s i = true) :
    RowFits (s.on g) i ∧ Loaded (s.on g) q i ∧ ∀ j < g.breadth, CellFits (s.on g) h i j := by
  simp only [rowOk,atNat_eq,Bool.and_eq_true,Grid.every_iff] at ok
  obtain ⟨⟨⟨⟨⟨cuts,lines⟩,turns⟩,low⟩,high⟩,words⟩ := ok
  have r := ready_of plan zero empty step wide cuts lines turns
  refine ⟨fits_on r.fits,r.loaded,fun j hj ↦ ?_⟩
  refine cells_of r sizes corner (Nat.le_of_ble_eq_true low) (Nat.le_of_ble_eq_true high) hj ?_
  have w := words (j/64) (count_lt hj)
  rcases Nat.mod_two_eq_zero_or_one j with e|e
  · rw [e]; exact w.1
  · rw [e]; exact w.2

theorem rows_tests (size : ℕ → ℕ) : RowsOf (tests size) := by
  intro g h q s a b _ empty plan zero corner ok i ai ib
  change rowsOk g h q size s a b = true at ok
  rw [rowsOk,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Grid.every_iff] at ok
  obtain ⟨⟨⟨step,wide⟩,sizes⟩,rows⟩ := ok
  have x := rows (i-a) (Nat.sub_lt_sub_right ai ib)
  rw [atNat_eq,show Nat.add a (i-a) = i from Nat.add_sub_of_le ai] at x
  exact row_of plan zero empty (Nat.eq_of_beq_eq_true step) (Nat.blt_eq.mp wide) (sizes_of sizes) corner x

/-! ## The region -/

theorem region_of_rows (size : ℕ → ℕ) : RegionOfRows (tests size) := by
  intro g h q s a b pos corner axis plan zero rows i ai ib j _ hj
  have fits := plan_tests size g q plan
  have empty : (g.row 0).key = [] := by
    simp only [Grid.corner,Bool.and_eq_true] at corner
    exact List.isEmpty_iff.mp corner.1.1.1.2
  have root := corner_of (s.on g) h corner axis
  have x := rows_tests size g h q s a b pos empty fits (zero_tests size g s zero) root rows i ai ib
  exact cell_of (s.on g) h q i j root (plan_on fits) x.1 x.2.1 (by omega) hj (x.2.2 j hj)

/-! ## Parts of the test -/

/-- The tests of the turns in one column. -/
noncomputable def turnAt (g : Grid) (q : Plan) (s : Store) (m w i j : Nat) : Bool :=
  (q.turns j).all fun v ↦ atNat ((g.col j).y v) fun l ↦
    riseOk g s false m w i l && riseOk g s true m w i l

/-- The quotients of one word. -/
noncomputable def wordAt (g : Grid) (h : Params) (q : Plan) (size : Nat → Nat) (s : Store) (m w i b : Nat) :
    Bool := quotients g h q size s m w i b 0 && quotients g h q size s m w i b 1

/-- A test that starts with the length and the last letter of row `i`. -/
def inRow (g : Grid) (i : Nat) (f : Nat → Nat → Bool) : Bool :=
  atNat (g.row i).key.length fun m ↦ atNat (letter g i) fun w ↦ f m w

theorem inRow_eq (f : ℕ → ℕ → Bool) : inRow g i f = f (g.row i).key.length (letter g i) := by
  rw [inRow,atNat_eq,atNat_eq]

/-- The addresses, the words and the divisors of a row. -/
def frontOk (g : Grid) (h : Params) (s : Store) (i m w : Nat) : Bool :=
  cutsOk g m w i && linesOk g s m w i &&
    (Nat.ble (dividing h false m w) (Nat.pow 2 100) && Nat.ble (dividing h true m w) (Nat.pow 2 100))

theorem inRow_join {f : ℕ → ℕ → ℕ → Bool} {a m n : ℕ} (left : inRow g i (fun k w ↦ part (f k w) a m) = true)
    (right : inRow g i (fun k w ↦ part (f k w) (a+m) n) = true) :
    inRow g i (fun k w ↦ part (f k w) a (m+n)) = true := by
  rw [inRow_eq] at *
  exact part_join left right

theorem row_from (first : inRow g i (frontOk g h s i) = true)
    (turns : inRow g i (fun m w ↦ part (turnAt g q s m w i) 0 g.breadth) = true)
    (words : inRow g i (fun m w ↦ part (wordAt g h q size s m w i) 0 (wordCount g.breadth)) = true) :
    rowOk g h q size s i = true := by
  rw [inRow_eq] at first turns words
  have t : turnsOk g q s (g.row i).key.length (letter g i) i = true := by
    refine Grid.every_iff.mpr fun j hj ↦ ?_
    exact part_iff.mp turns j (Nat.zero_le _) (by omega)
  have u := part_all words
  rw [frontOk,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at first
  rw [rowOk,atNat_eq,atNat_eq,first.1.1,first.1.2,t,first.2.1,first.2.2]
  exact u

theorem rows_from {a b : ℕ} (step : Nat.beq s.step 64 = true) (wide : Nat.blt 0 g.breadth = true)
    (sizes : sizesOk g q size = true) (rows : ∀ i, a ≤ i → i < b → rowOk g h q size s i = true) :
    rowsOk g h q size s a b = true := by
  rw [rowsOk,step,wide,sizes]
  refine Grid.every_iff.mpr fun i hi ↦ ?_
  rw [atNat_eq]
  have lt : i < b-a := hi
  exact rows (a+i) (Nat.le_add_right _ _) (by omega)

end Domino.Checker.Direct.Chart.Whole.Rowwise
