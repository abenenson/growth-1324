module

public import Growth1324.Lower.Finite.Blocks.Columns.PricedStack

/-! # A positive potential from finite stacks

For p > 0 and K ≥ 0, a mass bound A Cⁿ with A ≥ 0 and C > 0 gives a positive
supersolution with twice the exponential rate. Only a finite sum of
paths is needed. The factor two costs a constant per interface
independently of the number of units in each column.
-/
@[expose] public section
namespace Domino.Transfer.Walk
open Finset Real
noncomputable section

variable {α : Type} [Fintype α] (p : α → ℝ) (K : α → α → ℝ)

def mass (n : ℕ) :=
  ∑ v : Fin (n+1) → α, (∏ i, p (v i)) * ∏ i : Fin n, K (v i.castSucc) (v i.succ)

def step (x y : α) := K x y * p y

def tail (n : ℕ) (x : α) :=
  ∑ v : Fin n → α, ∏ i : Fin n, step p K ((Fin.cons x v : Fin (n+1) → α) i.castSucc) (v i)

def potential (C : ℝ) (n : ℕ) (x : α) :=
  ∑ i ∈ range (n+1), tail p K i x / (2*C)^i

private theorem cons {n : ℕ} (f : (Fin (n+1) → α) → ℝ) :
    ∑ v, f v = ∑ x : α, ∑ v : Fin n → α, f (Fin.cons x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)) f,Fintype.sum_prod_type]
  rfl

theorem start (n : ℕ) : mass p K n = ∑ x, p x * tail p K n x := by
  rw [mass,cons]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [tail,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,step,prod_mul_distrib]
  ring

theorem shift (n : ℕ) (x : α) :
    tail p K (n+1) x = ∑ y, step p K x y * tail p K n y := by
  rw [tail,cons]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [tail,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ]

theorem potential_eq {C : ℝ} (hc : 0 < C) (n : ℕ) (x : α) :
    ∑ y, step p K x y * potential p K C n y =
      (2*C) * (potential p K C (n+1) x - 1) := by
  unfold potential
  rw [sum_range_succ']
  simp only [show tail p K 0 x = 1 by simp [tail],pow_zero,div_one,add_sub_cancel_right,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shift,pow_succ,Finset.sum_div,mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  field_simp

variable {p K} {C A : ℝ}

theorem tail_nn (hp : ∀ x, 0 < p x) (hk : ∀ x y, 0 ≤ K x y) (n : ℕ) (x : α) :
    0 ≤ tail p K n x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ mul_nonneg (hk _ _) (hp _).le

theorem potential_pos (hp : ∀ x, 0 < p x) (hk : ∀ x y, 0 ≤ K x y) (hc : 0 < C)
    (n : ℕ) (x : α) : 0 < potential p K C n x := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i ↦ tail p K i x / (2*C)^i)
    (fun i _ ↦ div_nonneg (tail_nn hp hk i x) (by positivity))
    (mem_range.mpr (Nat.succ_pos n)))
  simp [tail]

theorem positive_test (hp : ∀ x, 0 < p x) (hk : ∀ x y, 0 ≤ K x y)
    (ha : 0 ≤ A) (hc : 0 < C) (bound : ∀ n, mass p K n ≤ A * C^n) :
    ∃ H : α → ℝ, (∀ x, 0 < H x) ∧ ∀ x, (∑ y, K x y * p y * H y) ≤ 2*C * H x := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ x, A / p x) (by norm_num : (1:ℝ) < 2)
  refine ⟨potential p K C n,potential_pos hp hk hc n,?_⟩
  intro x
  have le : A / p x ≤ (2:ℝ)^(n+1) := by
    have t := single_le_sum (f := fun y ↦ A / p y)
      (fun y _ ↦ div_nonneg ha (hp y).le) (mem_univ x)
    exact (t.trans hn.le).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have last : tail p K (n+1) x / (2*C)^(n+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul,mul_pow]
    apply le_of_mul_le_mul_left _ (hp x)
    have h := bound (n+1)
    rw [start] at h
    refine le_trans (single_le_sum (f := fun y ↦ p y * tail p K (n+1) y)
      (fun y _ ↦ mul_nonneg (hp y).le (tail_nn hp hk _ y)) (mem_univ x)) (h.trans ?_)
    rw [← mul_assoc,mul_comm (p x)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp x)).mp le) (by positivity)
  change (∑ y, step p K x y * potential p K C n y) ≤ _
  rw [potential_eq p K hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold potential
  rw [sum_range_succ]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl last)

end
end Domino.Transfer.Walk
