module

public import Growth1324.Lower.Finite.Pages.Grid.IntegerMeaning
public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound

/-! # The real price inequality of one lane

The present reader and its unrolled copy both prove `Paid`. The arithmetic step
is stated over real variables, apart from the constants of the reader.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

noncomputable section

theorem D_pos : (0:ℝ) < (D:ℝ) := Nat.cast_pos.mpr unit_pos

/-- The real price inequality of one lane. -/
def Paid (r q s : ℕ) (z : ℤ) : Prop := (r:ℝ) * D * Real.exp ((z:ℝ)/D) + q ≤ s

theorem price_step {r d e E q s : ℝ} (hr : 0 ≤ r) (u : e * d ≤ E) (h : r * E + q ≤ s) :
    r * d * e + q ≤ s := by
  have m := mul_le_mul_of_nonneg_left u hr
  have c : r * d * e = r * (e * d) := by ring
  rw [c]
  linarith

theorem paid_of_le {r q s : ℕ} {z : ℤ} (hz : z.natAbs ≤ 32*D) (h : r * expUp z + q ≤ s) :
    Paid r q s z := by
  have u := Checker.expGrid_sound z (hz.trans_eq range_eq)
  rw [← unit_eq, ← expUp_eq, le_div_iff₀ D_pos] at u
  have c : ((r * expUp z + q : ℕ):ℝ) ≤ (s:ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_add, Nat.cast_mul] at c
  unfold Paid
  exact price_step (Nat.cast_nonneg r) u c

theorem old_paid {r q s : ℕ} {z : ℤ} (ok : oldTest r q s z = true) : Paid r q s z :=
  paid_of_le (old_iff.mp ok).1 (old_iff.mp ok).2

theorem fast_paid {r q s : ℕ} {z : ℤ} (ok : fastTest r q s z = true) : Paid r q s z := by
  rw [fast_eq] at ok
  exact old_paid ok

end
end Domino.Shard
