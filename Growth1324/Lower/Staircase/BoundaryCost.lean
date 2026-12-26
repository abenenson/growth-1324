module

public import Growth1324.Lower.Staircase.CellCount
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring

/-! # Finite staircase estimates and removal of boundary costs -/
@[expose] public section
namespace Domino
open Filter Topology Finset
noncomputable section
attribute [local instance] fintypePerm

theorem growth_pos : 0 < stanleyWilf1324 := zero_lt_one.trans one_lt_growth

private theorem start (k : ℕ) : 1 ≤ Nat.card (Grid k k true) := by
  have : Nonempty (Grid k k true) :=
    ⟨⟨Equiv.refl _,fun _ _ _ _ ab bc _ _ _ ca ↦ (ab.trans bc).asymm ca,
      fun _ _ _ ab bc _ _ ca ↦ (ab.trans bc).asymm ca, fun _ _ _ ij _ ↦ ij⟩⟩
  exact Nat.card_pos

/-- Lower count for one period, with a free shuffle on both sides. -/
def period (m k : ℕ) := (m+k).choose m ^ 2 * catalan m

theorem stairs (m k r : ℕ) :
    period m k ^ r ≤ Nat.card (Grid (k+(m+k)*r) k true) := by
  induction r with
  | zero => simpa using start k
  | succ r ih =>
    let n := k+(m+k)*r
    have h := transfer (m := m) (show k ≤ n by unfold n; omega) false
    have g := transfer (m := k) (show m ≤ m+n by omega) true
    change _ * Nat.card (Grid n k true) ≤ Nat.card (Grid (m+n) m false) at h
    change _ * Nat.card (Grid (m+n) m false) ≤ _ at g
    rw [Nat.mul_succ, show k + ((m+k)*r + (m+k)) = k+(m+n) by unfold n; omega]
    refine le_trans ?_ g
    rw [Nat.add_comm k m, ← Nat.choose_symm_add]
    calc
      _ = (m+k).choose m * 1 * ((m+k).choose m * catalan m * period m k ^ r) := by
        rw [pow_succ]
        unfold period
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mono_cell k true))
        ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (catalan_cell m)) ih).trans h)

/-- Remove a fixed multiplicative boundary charge by repetition. -/
theorem remove_boundary {a b C : ℝ} (hb : 0 < b) (h : ∀ r : ℕ, a^r ≤ C*b^r) :
    a ≤ b := by
  by_contra! bad
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt C ((one_lt_div hb).mpr bad)
  rw [div_pow, lt_div_iff₀ (pow_pos hb r)] at hr
  exact hr.not_ge (h r)

/-- Each pair of sizes gives a lower bound independently. -/
theorem period_le (m k : ℕ) : (period m k : ℝ) ≤ stanleyWilf1324 ^ (m+k) := by
  apply remove_boundary (C := stanleyWilf1324 ^ k) (pow_pos growth_pos _)
  intro r
  rw [← pow_mul, ← pow_add, ← Nat.cast_pow]
  exact le_trans (Nat.cast_le.mpr ((stairs m k r).trans (grid_le true))) (avCount_le_pow _)

/-- Polynomial prefactors disappear in an exponential estimate. -/
theorem remove_polynomial {a b C : ℝ} {d : ℕ} (hb : 0 < b)
    (h : ∀ n : ℕ, 0 < n → a^n ≤ C*(n:ℝ)^d*b^n) : a ≤ b := by
  by_contra! bad
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d ((one_lt_div hb).mpr bad)).const_mul C
  rw [mul_zero] at t
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and (t.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num)))).exists
  change C * ((n:ℝ)^d / (a/b)^n) < 1 at small
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (div_pos (hb.trans bad) hb) _), one_mul,
    div_pow, lt_div_iff₀ (pow_pos hb _)] at small
  exact small.not_ge (h n hn)

end
end Domino
