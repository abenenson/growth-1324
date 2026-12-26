import Growth1324.Upper.Rounding.Dual.RowBound

/-! Nearest rounding on signed fields and a maximum over an eventually fixed orbit. -/
noncomputable section
namespace Folded.Error
open Function Finset Packed

/-- One exact unit contains this many internal ticks. -/
def scale : ℝ := 2^70

/-- Errors measured in internal ticks. -/
def err (x : ℝ) (u : ℤ) := |scale * x - (u : ℝ)|

/-- Includes shift zero. Ties go up even on negative inputs. -/
theorem nearest (t : ℕ) (x : ℤ) :
    |(x : ℝ) / 2^t - (rd t .nearest x : ℝ)| ≤ 1/2 := by
  have h := nearest_spec t x
  have h₁ : -(2:ℝ)^t < 2 * ((rd t .nearest x : ℝ) * 2^t - x) := by
    exact_mod_cast h.1
  have h₂ : 2 * ((rd t .nearest x : ℝ) * 2^t - x) ≤ 2^t := by
    exact_mod_cast h.2
  have p : (0:ℝ) < 2^t := pow_pos (by norm_num) _
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ p, sub_le_iff_le_add, div_le_iff₀ p]
  constructor <;> linarith only [h₁,h₂]

/-- Binding to a dyadic probability. The analytic endpoint is inclusive. -/
def Weight (q : ℝ) (a : ℕ) : Prop := q = (a : ℝ) / 2^30 ∧ q ≤ 3/4

theorem mix_round {q : ℝ} {a : ℕ} (h : Weight q a) (u v : ℤ) :
    |q * u + (1-q) * v - (rd 30 .nearest (mix a u v) : ℝ)| ≤ 1/2 := by
  obtain ⟨rfl,h⟩ := h
  have ha : (a : ℝ) ≤ 1073741824 := by linarith only [h]
  have hq : a ≤ Q := by norm_num [Q]; exact_mod_cast ha
  have eq : (mix a u v : ℝ) / 2^30 =
      (a : ℝ) / 2^30 * u + (1-(a : ℝ) / 2^30) * v := by
    unfold mix
    push_cast [Nat.cast_sub hq]
    norm_num [Q]
    ring
  rw [← eq]
  exact nearest _ _

/-- A single open/close update, before any assumption about the size of the open error. -/
theorem local_step {q : ℝ} {a : ℕ} (h : Weight q a) (hq : 0 ≤ q)
    (x y : ℝ) (u v : ℤ) (hy : err y v ≤ 9/16) :
    err (q*x + (1-q)*y) (rd 30 .nearest (mix a u v)) ≤
      q * err x u + (1-q) * (9/16) + 1/2 := by
  have hr := abs_le.mp (mix_round h u v)
  have hb := abs_le.mp (le_refl (err x u))
  have hc := abs_le.mp hy
  have hp : 0 ≤ 1-q := by linarith only [h.2]
  apply abs_le.mpr
  constructor
  · linarith only [hr.1, mul_le_mul_of_nonneg_left hb.1 hq,
      mul_le_mul_of_nonneg_left hc.1 hp]
  · linarith only [hr.2, mul_le_mul_of_nonneg_left hb.2 hq,
      mul_le_mul_of_nonneg_left hc.2 hp]

theorem at_max {q m : ℝ} (hq : q ≤ 3/4)
    (h : m ≤ q*m + (1-q)*(9/16) + 1/2) : m ≤ 41/16 := by
  by_contra! bad
  have hp := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr bad.le)
  linarith only [bad,hp,h,hq]

/-- The orbit itself is finite. No enumeration or global order on the state type is needed. -/
theorem contraction {S : Type} (f : S → S) (E q : S → ℝ)
    (lo : ∀ z, 0 ≤ q z) (hi : ∀ z, q z ≤ 3/4)
    (step : ∀ z, E z ≤ 9/16 ∨ E z ≤ q z * E (f z) + (1-q z)*(9/16) + 1/2)
    (z : S) (fixed : f (f^[10] z) = f^[10] z) : E z ≤ 41/16 := by
  let g := fun i : ℕ => E (f^[i] z)
  obtain ⟨k,hk,hm⟩ := exists_max_image (range 11) g ⟨0, by decide⟩
  refine (hm 0 (by decide)).trans ?_
  have next : E (f (f^[k] z)) ≤ g k := by
    by_cases ht : k = 10
    · subst k
      rw [fixed]
    rw [← iterate_succ_apply' f k z]
    exact hm (k+1) (mem_range.mpr (by have := mem_range.mp hk; omega))
  rcases step (f^[k] z) with h | h
  · exact h.trans (by norm_num)
  exact at_max (hi (f^[k] z)) (h.trans (add_le_add_left
    (add_le_add_left (mul_le_mul_of_nonneg_left next (lo (f^[k] z))) _) _))

end Folded.Error
