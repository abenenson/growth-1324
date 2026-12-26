module

public import Growth1324.Lower.Analytic.Turn.Grid.DecimalGrid
public import Growth1324.Lower.Analytic.Turn.Grid.SixEntries

/-! # Checked division by a compact cell of either sign

The quotient `Cell.divide` accepts a divisor only when its lower end is positive. Here
both signs are flipped otherwise. With both input flags true, a strictly negative divisor is accepted with
outward rounding. A divisor cell that touches or straddles zero sets the flag to
false. -/
@[expose] public section
namespace Domino.Motif.Eight.Compact.Cell

variable {p : ℕ} {x y : Cell p} {a b : ℝ}

/-! ## 1. The operation and its flag -/

/-- The cell lies strictly on one side of zero. -/
abbrev Safe (y : Cell p) : Prop := 0 < y.lo ∨ y.hi < 0

/-- Same branch as `SCell` division. The flag of `Cell.divide` is kept in both branches. -/
def divideSigned (x y : Cell p) : Cell p :=
  if 0 < y.lo then x.divide y else (-x).divide (-y)

private theorem flag {u v : Bool} {P : Prop} [Decidable P] :
    (u && v && decide P) = true ↔ u = true ∧ v = true ∧ P := by
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,and_assoc]

/-- The flag says exactly this: both inputs are valid and the divisor has a strict sign. -/
theorem divideSigned_ok :
    (x.divideSigned y).ok = true ↔ x.ok = true ∧ y.ok = true ∧ y.Safe := by
  unfold divideSigned
  by_cases h : 0 < y.lo
  · rw [ite_eq_left h]
    change (x.ok && y.ok && decide (0 < y.lo)) = true ↔ _
    exact flag.trans ⟨fun v ↦ ⟨v.1,v.2.1,Or.inl h⟩,fun v ↦ ⟨v.1,v.2.1,h⟩⟩
  rw [ite_eq_right h]
  change (x.ok && y.ok && decide (0 < -y.hi)) = true ↔ _
  exact flag.trans ⟨fun v ↦ ⟨v.1,v.2.1,Or.inr (neg_pos.mp v.2.2)⟩,
    fun v ↦ ⟨v.1,v.2.1,neg_pos.mpr (Or.resolve_left v.2.2 h)⟩⟩

/-- Guard for one divisor. It is the flag of the checked reciprocal, so the guard and the
division cannot test different things. -/
def signFlag (y : Cell p) : Bool := ((one : Cell p).divideSigned y).ok

theorem signFlag_iff : y.signFlag = true ↔ y.ok = true ∧ y.Safe :=
  divideSigned_ok.trans ⟨fun v ↦ v.2,fun v ↦ ⟨rfl,v⟩⟩

/-! ## 2. Fail closed -/

/-- A divisor cell that touches or straddles zero is refused for every numerator. -/
theorem divideSigned_touch (l : y.lo ≤ 0) (u : 0 ≤ y.hi) : (x.divideSigned y).ok = false := by
  refine Bool.eq_false_iff.mpr fun v ↦ ?_
  rcases (divideSigned_ok.mp v).2.2 with h|h
  · exact absurd h (not_lt.mpr l)
  exact absurd h (not_lt.mpr u)

/-- An invalid numerator stays invalid. -/
theorem divideSigned_left (h : x.ok = false) : (x.divideSigned y).ok = false :=
  Bool.eq_false_iff.mpr fun v ↦ Bool.eq_false_iff.mp h (divideSigned_ok.mp v).1

/-- An invalid divisor stays invalid, whatever its ends are. -/
theorem divideSigned_right (h : y.ok = false) : (x.divideSigned y).ok = false :=
  Bool.eq_false_iff.mpr fun v ↦ Bool.eq_false_iff.mp h (divideSigned_ok.mp v).2.1

/-! ## 3. Agreement with `Cell.divide` -/

/-- On a positive divisor this is `Cell.divide`, field for field. -/
theorem divideSigned_pos (h : 0 < y.lo) : x.divideSigned y = x/y :=
  show (if 0 < y.lo then x.divide y else (-x).divide (-y)) = x.divide y from ite_eq_left h

/-- On every other divisor it is `Cell.divide` of the two negated cells. -/
theorem divideSigned_neg (h : ¬ 0 < y.lo) : x.divideSigned y = (-x)/(-y) :=
  show (if 0 < y.lo then x.divide y else (-x).divide (-y)) = (-x).divide (-y) from
    ite_eq_right h

/-- The two ends for a divisor that is not positive. For a strictly negative divisor every floor
has a positive denominator, so the lower end rounds down and the upper end rounds up. -/
theorem divideSigned_ends (h : ¬ 0 < y.lo) :
    (x.divideSigned y).lo =
        min ((-x.hi)*scale p/(-y.hi)) ((-x.hi)*scale p/(-y.lo)) ∧
      (x.divideSigned y).hi = -min (x.lo*scale p/(-y.hi)) (x.lo*scale p/(-y.lo)) := by
  rw [divideSigned_neg h]
  refine ⟨rfl,?_⟩
  change -min ((-(-x.lo))*scale p/(-y.hi)) ((-(-x.lo))*scale p/(-y.lo)) = _
  rw [neg_neg]

theorem neg_neg_cell (x : Cell p) : -(-x) = x := by
  obtain ⟨l,h,k⟩ := x
  change (⟨-(-l),-(-h),k⟩ : Cell p) = ⟨l,h,k⟩
  rw [neg_neg,neg_neg]

/-- Negating both cells changes nothing, on every ordered divisor with a strict sign. -/
theorem divideSigned_neg_neg (o : y.lo ≤ y.hi) (d : y.Safe) :
    (-x).divideSigned (-y) = x.divideSigned y := by
  rcases d with l|u
  · have n : ¬ 0 < (-y).lo := by
      change ¬ 0 < -y.hi
      exact not_lt.mpr (neg_nonpos.mpr (l.le.trans o))
    rw [divideSigned_neg n,divideSigned_pos l,neg_neg_cell,neg_neg_cell]
  have n : 0 < (-y).lo := by
    change 0 < -y.hi
    exact neg_pos.mpr u
  rw [divideSigned_pos n,divideSigned_neg (not_lt.mpr (o.trans u.le))]

/-! ## 4. What a real number in the cell gives -/

theorem Holds.ordered (h : y.Holds b) : y.lo ≤ y.hi := by
  have e : (y.lo:ℝ) ≤ (y.hi:ℝ) := h.1.trans h.2
  exact_mod_cast e

/-- The sign is read from the cell. It is a conclusion, never an input. -/
theorem Holds.sign (h : y.Holds b) (d : y.Safe) :
    (0 < y.lo ∧ 0 < b) ∨ (y.hi < 0 ∧ b < 0) := by
  rcases d with l|u
  · exact Or.inl ⟨l,h.pos l⟩
  have n : 0 < (-y).lo := by
    change 0 < -y.hi
    exact neg_pos.mpr u
  exact Or.inr ⟨u,neg_pos.mp (h.neg.pos n)⟩

theorem Holds.ne (h : y.Holds b) (d : y.Safe) : b ≠ 0 :=
  Or.elim (h.sign d) (fun v ↦ v.2.ne') (fun v ↦ v.2.ne)

/-- If the divisor cell can hold zero, the quotient is refused. -/
theorem divideSigned_zero (h : y.Holds 0) : (x.divideSigned y).ok = false :=
  Bool.eq_false_iff.mpr fun v ↦ h.ne (divideSigned_ok.mp v).2.2 rfl

/-! ## 5. Agreement with the signed division of `Pilot.Grid`

`Pilot.Grid` tests `hi < 0` first and this file tests `0 < lo` first. The branches coincide on an
ordered cell with a strict sign. The flags coincide on every cell. -/

/-- A cell at precision 60, read as a `Pilot.Grid`. -/
def toGrid (x : Cell 60) : Pilot.Grid := ⟨x.lo,x.hi,x.ok⟩

theorem grid_quotient (u v : Pilot.Grid) :
    u/v = if v.hi < 0 then (-u).positiveDiv (-v) else u.positiveDiv v := rfl

theorem toGrid_divideSigned {x y : Cell 60} (o : y.lo ≤ y.hi) (d : y.Safe) :
    toGrid (x.divideSigned y) = toGrid x/toGrid y := by
  rw [grid_quotient]
  by_cases l : 0 < y.lo
  · have n : ¬ (toGrid y).hi < 0 := not_lt.mpr (l.le.trans o)
    rw [ite_eq_right n,divideSigned_pos l]
    rfl
  have n : (toGrid y).hi < 0 := Or.resolve_left d l
  rw [ite_eq_left n,divideSigned_neg l]
  rfl

theorem toGrid_flag {x y : Cell 60} : (toGrid x/toGrid y).ok = (x.divideSigned y).ok := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ divideSigned_ok.symm)
  rw [grid_quotient]
  by_cases u : (toGrid y).hi < 0
  · rw [ite_eq_left u]
    change (x.ok && y.ok && decide (0 < -y.hi)) = true ↔ _
    exact flag.trans ⟨fun v ↦ ⟨v.1,v.2.1,Or.inr u⟩,fun v ↦ ⟨v.1,v.2.1,neg_pos.mpr u⟩⟩
  rw [ite_eq_right u]
  change (x.ok && y.ok && decide (0 < y.lo)) = true ↔ _
  exact flag.trans ⟨fun v ↦ ⟨v.1,v.2.1,Or.inl v.2.2⟩,
    fun v ↦ ⟨v.1,v.2.1,Or.resolve_right v.2.2 u⟩⟩

/-- A second route to soundness at precision 60, through `Holds.divide`. -/
theorem Holds.divideSigned_pilot {x y : Cell 60} (h : x.Holds a) (k : y.Holds b)
    (v : (x.divideSigned y).ok = true) : (x.divideSigned y).Holds (a/b) := by
  have g : (toGrid x/toGrid y).Holds (a/b) :=
    Pilot.Grid.Holds.divide (x := toGrid x) (y := toGrid y) h k (toGrid_flag.trans v)
  rw [← toGrid_divideSigned k.ordered (divideSigned_ok.mp v).2.2] at g
  exact g

end Domino.Motif.Eight.Compact.Cell

/-! ## 6. Soundness, with the flag retained -/

namespace Domino.Motif.Eight.Spatial

variable {p : ℕ} {a b : Compact.Cell p} {r s : ℝ}

/-- `Bound` contains the flag, so the conclusion says that the quotient is valid as well. -/
theorem Bound.divideSigned (h : Bound a r) (k : Bound b s) (d : b.Safe) :
    Bound (a.divideSigned b) (r/s) := by
  by_cases l : 0 < b.lo
  · rw [Compact.Cell.divideSigned_pos l]
    exact h.div k l
  have n : 0 < (-b).lo := by
    change 0 < -b.hi
    exact neg_pos.mpr (Or.resolve_left d l)
  rw [Compact.Cell.divideSigned_neg l,← neg_div_neg_eq r s]
  exact h.neg.div k.neg n

/-- The flag of the result is the only test. Validity of the inputs, the strict sign and the
nonvanishing follow from that flag and the enclosures. The theorem returns the quotient bound and `s ≠ 0`. -/
theorem divideChecked (h : a.Holds r) (k : b.Holds s) (v : (a.divideSigned b).ok = true) :
    Bound (a.divideSigned b) (r/s) ∧ s ≠ 0 := by
  obtain ⟨i,j,d⟩ := Compact.Cell.divideSigned_ok.mp v
  exact ⟨Bound.divideSigned ⟨i,h⟩ ⟨j,k⟩ d,k.ne d⟩

end Domino.Motif.Eight.Spatial
