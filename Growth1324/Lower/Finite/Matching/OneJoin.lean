module

public import Growth1324.Lower.Finite.Matching.ReversePairing

/-! # A one-interface variational inequality

Evaluate each side in its own reference law. The tilted law is
needed only on this pair. A potential on a common projection of
the two samples cancels because both marginals survive the tilt.
-/
@[expose] public section
namespace Domino.Reverse
open Finset Real
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
variable (A : Stream α k) (B : Stream β k) (c : ℝ)

def revenue (F : ℕ → α → β → ℝ) :=
  ∑ i ∈ range k, ∑ x, ∑ y, A.mass x * B.mass y * factor A B c i x y *
    (F i x y - log (factor A B c i x y))

def expectation (F : α → β → ℝ) := ∑ x, ∑ y, joint A B c x y * F x y

def gross (L : α → ℝ) (R : β → ℝ) (F : ℕ → α → β → ℝ) (x : α) (y : β) :=
  L x + R y + ∑ i ∈ range k, F i x y

theorem expect_shift (L : α → ℝ) (R : β → ℝ) (F : α → β → ℝ) :
    expectation A B c (fun x y ↦ L x + R y + F x y) =
      (∑ x, A.mass x * L x) + (∑ y, B.mass y * R y) + expectation A B c F := by
  simp only [expectation,mul_add,sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ joint A B c x y * R y)]
  simp only [← sum_mul,left_mass,right_mass]

theorem tangent_bound (hc : 0 ≤ c) (hu : c < 16/15) {C : ℝ} (hC : 0 < C)
    (W : α → β → ℝ)
    (bound : (∑ x, ∑ y, A.mass x * B.mass y * exp (W x y)) ≤ C) :
    expectation A B c (fun x y ↦ W x y - log (block A B c 0 k x y)) ≤ log C := by
  have point (x : α) (y : β) :
      joint A B c x y * (W x y - log (block A B c 0 k x y) - log C + 1) ≤
        A.mass x * B.mass y * exp (W x y) / C := by
    have hb : 0 < block A B c 0 k x y :=
      prod_pos fun _ hi ↦ factor_pos A B c hc hu (mem_Ico.mp hi).2 x y
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (joint_nonneg A B c hc hu x y)).trans_eq ?_
    rw [joint,exp_sub,exp_sub,exp_log hC,exp_log hb]
    field_simp
  have le := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) fun y _ ↦ point x y
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,
    div_eq_mul_inv,total_mass,one_mul] at le
  have h := (div_le_iff₀ hC).mpr (show (∑ x, ∑ y, A.mass x * B.mass y * exp (W x y)) ≤
    1 * C by rwa [one_mul])
  rw [div_eq_mul_inv] at h
  unfold expectation
  simp only [mul_sub,sum_sub_distrib]
  linarith only [le,h]
/-- For visible scores and admissible tilt, equal mean log potentials and the exponential bound give a total payoff at most `log C`. -/
theorem balance (hc : 0 ≤ c) (hu : c < 16/15) {C : ℝ} (hC : 0 < C)
    (L : α → ℝ) (R : β → ℝ) (F : ℕ → α → β → ℝ)
    (hf : ∀ i < k, ∀ y, Seen A (i+1) (fun x ↦ F i x y))
    (hg : ∀ i < k, ∀ x, Seen B (k-i) (F i x))
    {P : α → ℝ} {Q : β → ℝ} (hp : ∀ x, 0 < P x) (hq : ∀ y, 0 < Q y)
    (same : (∑ x, A.mass x * log (P x)) = ∑ y, B.mass y * log (Q y))
    (bound : (∑ x, ∑ y, A.mass x * B.mass y * exp (gross (k := k) L R F x y) *
      Q y / P x) ≤ C) :
    (∑ x, A.mass x * L x) + (∑ y, B.mass y * R y) + revenue A B c F ≤ log C := by
  let W (x : α) (y : β) := L x - log (P x) + (R y + log (Q y)) + ∑ i ∈ range k, F i x y
  have h : (∑ x, ∑ y, A.mass x * B.mass y * exp (W x y)) ≤ C := by
    refine le_trans (le_of_eq ?_) bound
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [show W x y = gross (k := k) L R F x y + log (Q y) - log (P x) by
      unfold W gross; ring,exp_sub,exp_add,exp_log (hp x),exp_log (hq y)]
    ring
  have e := tangent_bound A B c hc hu hC W h
  unfold W at e
  simp only [add_sub_assoc] at e
  rw [expect_shift] at e
  have p := payoff A B c hc hu F hf hg
  unfold revenue
  rw [← p]
  simp only [expectation,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at e ⊢
  linarith only [e,same]

end
end Domino.Reverse
