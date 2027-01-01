module

public import Growth1324.Forest.Entropy.Maps
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Data.Fin.Tuple.Finset

@[expose] public section

/-! Finite entropy and the stationary block rate.

The two marginal identities play different roles. Removing the first letter gives the
chain rule increment. Removing the last letter lets us compare two successive increments.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace Growth1324.Forest.Entropy

variable {A : Type*} [Fintype A]

/-- Consistent stationary laws on all prefix lengths, including the empty word. -/
structure Stationary (P : ∀ n : ℕ, (Fin n → A) → ℝ) : Prop where
  nonneg : ∀ n w, 0 ≤ P n w
  mass : ∀ n, ∑ w, P n w = 1
  dropFirst : ∀ n (w : Fin n → A), ∑ a, P (n + 1) (Fin.cons a w) = P n w
  dropLast : ∀ n (w : Fin n → A), ∑ a, P (n + 1) (Fin.snoc w a) = P n w

/-- Entropy of the initial letter given its next s letters. -/
def h (P : ∀ n : ℕ, (Fin n → A) → ℝ) (s : ℕ) : ℝ :=
  cond (fun (w : Fin s → A) a => P (s + 1) (Fin.cons a w))

variable {P : ∀ n : ℕ, (Fin n → A) → ℝ}

theorem Stationary.h_nonneg (hp : Stationary P) (s : ℕ) : 0 ≤ h P s :=
  cond_nonneg (fun _ _ => hp.nonneg _ _)

theorem Stationary.H_empty (hp : Stationary P) : H (P 0) = 0 := by
  have hm := hp.mass 0
  rw [Fintype.sum_unique] at hm
  rw [H, Fintype.sum_unique, hm, Real.negMulLog_one]

theorem Stationary.H_succ (hp : Stationary P) (s : ℕ) :
    H (P (s + 1)) = H (P s) + h P s := by
  let r := fun (w : Fin s → A) a => P (s + 1) (Fin.cons a w)
  have hj : H (P (s + 1)) = joint r := by
    unfold H
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => A)),
      Fintype.sum_prod_type_right]
    rfl
  rw [hj, chain_rule]
  simp only [r, hp.dropFirst, h]

theorem Stationary.h_zero (hp : Stationary P) : h P 0 = H (P 1) := by
  simpa only [hp.H_empty, zero_add] using (hp.H_succ 0).symm

theorem Stationary.h_zero_letter (hp : Stationary P) :
    h P 0 = H (fun a => P 1 (fun _ => a)) := by
  rw [hp.h_zero]
  unfold H
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => A)),
    Fintype.sum_prod_type_right, Fintype.sum_unique]
  refine sum_congr rfl fun a _ => ?_
  have he : (Fin.consEquiv (fun _ : Fin 1 => A)) (a, default) = fun _ => a := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp
  rw [he]

theorem Stationary.h_succ_le (hp : Stationary P) (s : ℕ) :
    h P (s + 1) ≤ h P s := by
  unfold h cond
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s + 1) => A)),
    Fintype.sum_prod_type_right]
  refine sum_le_sum fun w _ => ?_
  let r := fun (b a : A) => P (s + 2) (Fin.cons a (Fin.snoc w b))
  have hr (b a : A) : 0 ≤ r b a := hp.nonneg _ _
  have hm (a : A) : ∑ b, r b a = P (s + 1) (Fin.cons a w) := by
    simp only [r, Fin.cons_snoc_eq_snoc_cons, hp.dropLast]
  exact (sum_row_le hr).trans_eq (congrArg row (funext hm))

theorem Stationary.h_antitone (hp : Stationary P) : Antitone (h P) :=
  antitone_nat_of_succ_le hp.h_succ_le

theorem Stationary.H_eq_sum (hp : Stationary P) (T : ℕ) :
    H (P T) = ∑ s ∈ range T, h P s := by
  induction T with
  | zero => simpa using hp.H_empty
  | succ T ih => rw [hp.H_succ, ih, sum_range_succ]

theorem Stationary.h_tendsto (hp : Stationary P) :
    Tendsto (h P) atTop (𝓝 (⨅ s, h P s)) := by
  apply tendsto_atTop_ciInf hp.h_antitone
  refine ⟨0, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hp.h_nonneg s

theorem Stationary.block_rate (hp : Stationary P) :
    Tendsto (fun T : ℕ => H (P T) / (T : ℝ)) atTop (𝓝 (⨅ s, h P s)) := by
  simpa only [hp.H_eq_sum, div_eq_inv_mul] using hp.h_tendsto.cesaro

end Growth1324.Forest.Entropy
