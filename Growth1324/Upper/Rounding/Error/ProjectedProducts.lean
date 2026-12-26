import Growth1324.Upper.Rounding.Error.Contraction

/-! Exact local bindings for both projected dot products and the final residual addition. -/
noncomputable section
namespace Folded.Error
open Finset

variable {K : Type} [Fintype K]

/-- A coefficient is obtained from an exact dyadic numerator by one nearest shift. -/
def Coefficient (x : ℝ) (c : ℤ) : Prop :=
  ∃ (t : ℕ) (p : ℤ), (p : ℝ) / 2^t = 2^90 * x ∧ c = Packed.rd t .nearest p

/-- Exact dot product with the rounded coefficients at scale 2^130, then rounded to the internal scale. -/
def Product (φ x : Vec K) (u : ℤ) : Prop :=
  ∃ (c : K → ℤ) (raw : ℤ), (∀ j, Coefficient (x j) (c j)) ∧
    (raw : ℝ) = 2^40 * ∑ j, φ j * c j ∧ u = Packed.rd 60 .nearest raw

theorem mass_bound (φ : Vec K) (hk : Fintype.card K ≤ 26) (h : ∀ j, |φ j| ≤ 4) :
    ∑ j, |φ j| ≤ 104 := by
  refine (sum_le_sum (s := univ) (fun j _ => h j)).trans ?_
  have ht : (Fintype.card K : ℝ) ≤ 26 := by exact_mod_cast hk
  simp only [sum_const, card_univ, nsmul_eq_mul]
  linarith only [ht]

theorem coefficient_error {x : ℝ} {c : ℤ} (h : Coefficient x c) :
    |2^90*x - (c : ℝ)| ≤ 1/2 := by
  obtain ⟨t,p,hp,rfl⟩ := h
  rw [← hp]
  exact nearest _ _

theorem product_error {φ x : Vec K} {u : ℤ}
    (hφ : ∑ j, |φ j| ≤ 104) (h : Product φ x u) : err (dot φ x) u ≤ 9/16 := by
  obtain ⟨c,raw,hc,hr,rfl⟩ := h
  have hd : |2^90 * dot φ x - ∑ j, φ j * c j| ≤ 52 := by
    rw [dot, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ j, |φ j| * (1/2)) (sum_le_sum fun j _ => ?_) ?_
    · rw [mul_left_comm, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (coefficient_error (hc j)) (abs_nonneg _)
    rw [← sum_mul]
    linarith only [hφ]
  have ht := abs_le.mp (nearest 60 raw)
  unfold err scale
  rw [hr] at ht
  rw [abs_le] at hd ⊢
  constructor <;> linarith only [hd.1, hd.2, ht.1, ht.2]

/-- Exact numerator from the profile, at the same denominator as the opening weights. -/
def alpha : ℚ := 424128020 / 2^30

def combine (u p : ℤ) := Packed.rd 30 .nearest ((Packed.base 30 - 424128020) * u) + p

theorem actual_alpha :
    (605:ℝ)/1000 < 1-(alpha : ℝ) ∧
    1/2 + (1-(alpha : ℝ))*(41/16) + 9/16 < 262/100 := by
  norm_num [alpha]

theorem residual_error {x y : ℝ} {u p : ℤ}
    (hx : err x u ≤ 41/16) (hy : err y p ≤ 9/16) :
    err ((1-(alpha : ℝ))*x + y) (combine u p) ≤ 3 := by
  have hp : 0 ≤ 1-(alpha : ℝ) := by norm_num [alpha]
  have hz := abs_le.mp (nearest 30 ((Packed.base 30 - 424128020)*u))
  have hu := abs_le.mp hx
  have hv := abs_le.mp hy
  have hl := mul_le_mul_of_nonneg_left hu.1 hp
  have hh := mul_le_mul_of_nonneg_left hu.2 hp
  unfold err combine
  rw [Int.cast_add, abs_le]
  norm_num [Packed.base, alpha] at hz hl hh ⊢
  constructor <;> linarith only [hz.1,hz.2,hl,hh,hv.1,hv.2]

end Folded.Error
