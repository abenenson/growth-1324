module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Two-point reduction for the entropy chord

At the mean class index, replace the negative square by its affine
tangent at the actual mean penalty difference. It suffices to check
this linear test on two-point laws of the same mean. The proof pairs
opposite deviations directly and also treats a law of zero spread.
-/
@[expose] public section
namespace Domino.Transport
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] (p : ι → ℝ)

/-- Unnormalized expectation with explicitly supplied coefficients. -/
def avg (v : ι → ℝ) := ∑ i, p i * v i

/-- Entry of the homogeneous quadratic with a chord affine in its second input. -/
def entry (u B C r : ι → ℝ) (k γ : ℝ) (i j : ι) :=
  k - (B i + C i*u j) - γ*r i*r j

private theorem separate (u f : ι → ℝ) (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (test : ∀ i j (a b : ℝ), 0 ≤ a → 0 ≤ b →
      a*(u i-avg p u)+b*(u j-avg p u) = 0 → 0 ≤ a*f i+b*f j) :
    0 ≤ avg p f := by
  let m := avg p u
  let L := fun i ↦ max 0 (m-u i)
  let R := fun i ↦ max 0 (u i-m)
  have hl (i : ι) : 0 ≤ L i := le_max_left _ _
  have hr (i : ι) : 0 ≤ R i := le_max_left _ _
  have bal : avg p L = avg p R := by
    have h (i : ι) : L i - R i = m - u i := by
      unfold L R
      rcases le_total m (u i) with h|h
      · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
        ring
      rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),sub_zero]
    rw [← sub_eq_zero,avg,avg,← sum_sub_distrib]
    simp only [← mul_sub,h]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,tot,one_mul,m,avg,sub_self]
  rcases lt_or_ge 0 (avg p L) with pos|zero
  · let l := fun i ↦ if u i ≤ m then f i else 0
    let r := fun i ↦ if u i ≤ m then 0 else f i
    have pair (i j : ι) : 0 ≤ R j*l i+L i*r j := by
      by_cases hi : u i ≤ m
      · by_cases hj : u j ≤ m
        · simp [R,r,hj]
        simp only [l,r,ite_eq_left hi,ite_eq_right hj]
        apply test i j _ _ (hr j) (hl i)
        change R j*(u i-m)+L i*(u j-m) = 0
        rw [show R j = u j-m from max_eq_right (sub_nonneg.mpr (le_of_not_ge hj)),
          show L i = m-u i from max_eq_right (sub_nonneg.mpr hi)]
        ring
      simp [l,L,hi,max_eq_left (sub_nonpos.mpr (le_of_not_ge hi))]
    have h : 0 ≤ avg p l * avg p R + avg p L * avg p r := by
      simp only [avg,sum_mul,mul_sum,← sum_add_distrib]
      refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
      exact (mul_nonneg (mul_nonneg (nn i) (nn j)) (pair j i)).trans_eq (by ring)
    have split : avg p l + avg p r = avg p f := by
      rw [avg,avg,avg,← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold l r
      split <;> simp
    rw [← bal,mul_comm (avg p l),← mul_add,split] at h
    exact nonneg_of_mul_nonneg_right h pos
  refine sum_nonneg fun i _ ↦ ?_
  rcases (nn i).eq_or_lt with e|hi
  · rw [← e,zero_mul]
  have z : u i = m := by
    by_contra he
    rcases lt_or_gt_of_ne he with h|h
    · exact (mul_pos hi (lt_max_of_lt_right (sub_pos.mpr h))).not_ge
        ((single_le_sum (f := fun j ↦ p j * L j)
          (fun j _ ↦ mul_nonneg (nn j) (hl j)) (mem_univ i)).trans zero)
    rw [bal] at zero
    exact (mul_pos hi (lt_max_of_lt_right (sub_pos.mpr h))).not_ge
      ((single_le_sum (f := fun j ↦ p j * R j)
        (fun j _ ↦ mul_nonneg (nn j) (hr j)) (mem_univ i)).trans zero)
  simpa using test i i (p i) 0 hi.le le_rfl (by simp [z,m])

/-- Diagonal and doubled off-diagonal tests. Squaring is only required
for a negative cross term. -/
def Pairs (D : ι → ι → ℝ) : Prop :=
  (∀ i, 0 ≤ D i i) ∧
    ∀ i j, 0 ≤ D i j + D j i ∨ (D i j + D j i)^2 ≤ 4*D i i*D j j

omit [Fintype ι] in
private theorem quadratic {D : ι → ι → ℝ} (h : Pairs D) (i j : ι) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a^2*D i i + b^2*D j j + a*b*(D i j + D j i) := by
  have nn := add_nonneg (mul_nonneg (sq_nonneg a) (h.1 i)) (mul_nonneg (sq_nonneg b) (h.1 j))
  rcases h.2 i j with ok|check
  · exact add_nonneg nn (mul_nonneg (mul_nonneg ha hb) ok)
  have sq : (a*b*(D i j + D j i))^2 ≤ (a^2*D i i + b^2*D j j)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left check (sq_nonneg (a*b)),
      sq_nonneg (a^2*D i i - b^2*D j j)]
  nlinarith only [sq,nn]

/-- The corner tests imply the entropy chord bound for every probability vector.
No discretization of these probabilities or their first moment is used. -/
theorem two_point (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (u B C r : ι → ℝ) (k γ : ℝ) (hg : 0 ≤ γ) (h : Pairs (entry u B C r k γ)) :
    0 ≤ k - avg p (fun i ↦ B i + C i*avg p u) - γ*(avg p r)^2 := by
  let m := avg p u
  let R := avg p r
  let f := fun i ↦ k - (B i + C i*m) - γ*(2*R*r i - R^2)
  have eq : avg p f = k - avg p (fun i ↦ B i + C i*avg p u) - γ*(avg p r)^2 := by
    have e (i : ι) : p i*f i =
        p i*k - p i*(B i+C i*m) - γ*(2*R*(p i*r i)-p i*R^2) := by unfold f; ring
    rw [avg]
    simp only [e,sum_sub_distrib,← sum_mul,← mul_sum,tot,one_mul]
    change k - avg p (fun i ↦ B i + C i*m) - γ*(2*R*R-R^2) = _
    unfold m R
    ring
  rw [← eq]
  refine separate p u f nn tot fun i j a b ha hb center ↦ ?_
  rcases (add_nonneg ha hb).eq_or_lt with zero|pos
  · rw [show a = 0 by linarith,show b = 0 by linarith]
    simp
  have bound := quadratic h i j a b ha hb
  have sq := mul_nonneg hg (sq_nonneg ((a+b)*R - (a*r i + b*r j)))
  refine nonneg_of_mul_nonneg_right ((add_nonneg bound sq).trans_eq ?_) pos
  unfold entry f m
  linear_combination -(a*C i + b*C j) * center

private theorem between {l h x A B γ c : ℝ} (lo : l ≤ x) (hi : x ≤ h) (hc : c ≤ γ)
    (p : 0 ≤ c*l^2-B-γ*(l-A)^2) (q : 0 ≤ c*h^2-B-γ*(h-A)^2) :
    0 ≤ c*x^2-B-γ*(x-A)^2 := by
  rcases (lo.trans hi).eq_or_lt with e|e
  · rwa [show x = l by linarith]
  have pos := sub_pos.mpr e
  have curv := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) pos.le)
    (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
  refine nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hi) p) (mul_nonneg (sub_nonneg.mpr lo) q)) curv).trans_eq ?_) pos
  ring

/-- For `0 ≤ γ` and `c ≤ γ`, both endpoint tests suffice throughout the multiplier interval.
B and C are the intercept and slope of the chord upper bound. -/
theorem interval (nn : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (u B C a : ι → ℝ) (l h x γ c : ℝ) (hg : 0 ≤ γ) (hc : c ≤ γ)
    (lo : l ≤ x) (hi : x ≤ h)
    (testL : Pairs (entry u B C (fun i ↦ l-a i) (c*l^2) γ))
    (testH : Pairs (entry u B C (fun i ↦ h-a i) (c*h^2) γ)) :
    γ*(x-avg p a)^2 ≤ c*x^2 - ∑ i, p i * ∑ j, p j * (B i + C i * u j) := by
  have e (z : ℝ) : avg p (fun i ↦ z-a i) = z-avg p a := by
    simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,tot,one_mul]
  have poly (i : ι) : ∑ j, p j * (B i + C i * u j) = B i + C i*avg p u := by
    simp only [avg,mul_add,sum_add_distrib,← sum_mul,mul_left_comm (p _) (C i),← mul_sum,
      tot,one_mul]
  have pl := two_point p nn tot u B C _ _ γ hg testL
  have ph := two_point p nn tot u B C _ _ γ hg testH
  rw [e] at pl ph
  simp only [poly]
  exact sub_nonneg.mp (between lo hi hc pl ph)

end
end Domino.Transport
