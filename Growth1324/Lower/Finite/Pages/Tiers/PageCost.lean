module

public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound
public import Growth1324.Lower.Finite.Pages.Tiers.ShortWords

/-! # Matched arms for a whole-page cost test

All arms read the same column record and prove the same real statement.
This module fixes the arms and their meaning. It contains no
measurement and no data. The panel is supplied later as synthetic
literals.
-/
@[expose] public section
namespace Domino.Tier.Cost
open Domino.Tier

/-- One page. `Seated` relates `score` to the signed score when the latter lies within 32 units of zero. -/
structure Panel where
  cols : ℕ
  col : ℕ → Column
  signed : ℕ → ℕ → ℤ
  page : ℕ → Column.Pages
  miss : ℕ → List ℕ

namespace Panel
variable (P : Panel)

/-- The present reader on one lane, with Horner steps and six squarings. -/
def oldLane (j i : ℕ) : Bool :=
  let x := P.col j
  Nat.ble (P.signed j i).natAbs 320000000000000000 &&
    Nat.ble (x.c * x.budget i * Checker.expGrid (P.signed j i) + tick * x.debit i)
      (tick * x.credit i)

/-- The present reader on every lane. -/
def armOld : Bool := upto P.cols fun j ↦ upto (P.col j).n (P.oldLane j)

/-- The precise tier on every lane, with no bulk test. -/
def armPrecise (w : Wide) : Bool :=
  upto P.cols fun j ↦ upto (P.col j).n fun i ↦ (P.col j).narrow w i || P.oldLane j i

/-- Bulk row tests with listed exceptions. -/
def armTier (t : Short) (w : Wide) : Bool :=
  upto P.cols fun j ↦ (P.col j).accept t w (P.page j) (P.miss j) (P.oldLane j)

/-- Work of the tiered arm that must be charged to it. -/
def bill (t : Short) (w : Wide) (l : Ladder) : Bool :=
  w.check l && t.check w &&
    upto P.cols fun j ↦
      Nat.beq (P.page j).credit (pack ((P.col j).k+1) (P.col j).credit (P.col j).n) &&
      Nat.beq (P.page j).debit (pack ((P.col j).k+1) (P.col j).debit (P.col j).n)

/-- Total length of the exception lists, counting repetitions. The claimed rate is
`exceptions / lanes`, computed on the panel and never assumed. -/
def exceptions := ((List.range P.cols).map fun j ↦ (P.miss j).length).sum
def lanes := ((List.range P.cols).map fun j ↦ (P.col j).n).sum

/-- At most one lane in a hundred. A hypothesis about data, not a theorem. -/
def bulkRate : Bool := Nat.ble (100 * P.exceptions) P.lanes

def Meaning : Prop := ∀ j < P.cols, ∀ i < (P.col j).n, (P.col j).Priced i

structure Seated : Prop where
  score : ∀ j < P.cols, ∀ i, (P.signed j i).natAbs ≤ 320000000000000000 →
    ((P.col j).score i : ℝ)/tick - 32 = (P.signed j i : ℝ)/tick

variable {P}

theorem oldLane_sound (seat : P.Seated) {j i : ℕ} (hj : j < P.cols)
    (ok : P.oldLane j i = true) : (P.col j).Priced i := by
  obtain ⟨r,p⟩ := Bool.and_eq_true_iff.mp ok
  have range := Nat.le_of_ble_eq_true r
  have h := Nat.le_of_ble_eq_true p
  have u := Checker.expGrid_sound _ range
  rw [show Checker.scale = tick by norm_num [Checker.scale, tick], le_div_iff₀ tick_pos] at u
  have c : ((P.col j).c:ℝ) * (P.col j).budget i * Checker.expGrid (P.signed j i) +
      tick * (P.col j).debit i ≤ tick * (P.col j).credit i := by exact_mod_cast h
  unfold Column.Priced
  rw [seat.score j hj i range]
  apply le_of_mul_le_mul_left _ tick_pos
  calc
    (tick:ℝ) * ((P.col j).c * (P.col j).budget i * Real.exp ((P.signed j i:ℝ)/tick) +
        (P.col j).debit i) =
        (P.col j).c * (P.col j).budget i * (Real.exp ((P.signed j i:ℝ)/tick) * tick) +
          tick * (P.col j).debit i := by ring
    _ ≤ (P.col j).c * (P.col j).budget i * Checker.expGrid (P.signed j i) +
          tick * (P.col j).debit i :=
      add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) le_rfl
    _ ≤ _ := c

theorem armOld_sound (seat : P.Seated) (ok : P.armOld = true) : P.Meaning :=
  fun _ hj _ hi ↦ oldLane_sound seat hj (upto_true (upto_true ok hj) hi)

theorem armPrecise_sound (seat : P.Seated) {w : Wide} (hw : w.Above)
    (ok : P.armPrecise w = true) : P.Meaning := fun j hj i hi ↦ by
  rcases Bool.or_eq_true_iff.mp (upto_true (upto_true ok hj) hi) with h|h
  · exact (P.col j).narrow_sound hw h
  · exact oldLane_sound seat hj h

/-- Given `Seated`, the bill and the column fit bounds, acceptance implies `Meaning`. -/
theorem armTier_sound (seat : P.Seated) {t : Short} {w : Wide} {l : Ladder}
    (paid : P.bill t w l = true) (fit : ∀ j < P.cols, (P.col j).Fits t)
    (ok : P.armTier t w = true) : P.Meaning := fun j hj i hi ↦ by
  simp only [bill, Bool.and_eq_true] at paid
  have hw := Wide.above paid.1.1
  have v := Bool.and_eq_true_iff.mp (upto_true paid.2 hj)
  exact (P.col j).accept_sound (Short.above hw paid.1.2) hw
    ⟨Nat.eq_of_beq_eq_true v.1,Nat.eq_of_beq_eq_true v.2⟩ (fit j hj)
    (fun _ _ h ↦ oldLane_sound seat hj h) (upto_true ok hj) hi

end Panel
end Domino.Tier.Cost
