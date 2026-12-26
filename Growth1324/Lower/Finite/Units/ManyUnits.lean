module

public import Growth1324.Lower.Finite.Units.MixedUnit
public import Mathlib.Algebra.BigOperators.Fin

/-! # Independent units in generation order -/
@[expose] public section
namespace Domino.Transport.Batch
open Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (w : Batch α ι) {m : ℕ}

def law (v : Fin m → α) := ∏ i, w.p (v i)
def tape (v : Fin m → α) := (List.ofFn v).flatMap w.word

theorem cons_sum (f : (Fin (m+1) → α) → ℝ) :
    ∑ v, f v = ∑ x : α, ∑ v : Fin m → α, f (Fin.cons x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) ↦ α)) f,Fintype.sum_prod_type]
  rfl

theorem law_cons (a : α) (v : Fin m → α) :
    w.law (Fin.cons a v : Fin (m+1) → α) = w.p a * w.law v := by
  simp only [law,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem tape_cons (a : α) (v : Fin m → α) :
    w.tape (Fin.cons a v : Fin (m+1) → α) = w.word a ++ w.tape v := by
  simp only [tape,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.flatMap_cons]

theorem law_norm (m : ℕ) : ∑ v : Fin m → α, w.law v = 1 := by
  induction m with
  | zero => simp [law]
  | succ m ih =>
    rw [cons_sum]
    simp only [law_cons,← mul_sum,ih,mul_one,w.norm]

theorem law_nn (v : Fin m → α) : 0 ≤ w.law v := prod_nonneg fun _ _ ↦ w.nonneg _

theorem quiet (m : ℕ) : Quiet (w.law (m := m)) w.tape (rounded w.z) := by
  induction m with
  | zero =>
    intro i G
    simp [tape,onMark]
  | succ m ih =>
    intro i G
    have h := Quiet.append (show Quiet w.p w.word (rounded w.z) from w.past)
      ih (w.law_norm m) i G
    rw [Fintype.sum_prod_type] at h
    rw [cons_sum]
    simp only [law_cons,tape_cons]
    exact h

theorem samples (hm : 0 < w.mean) (F : ι × Bool → ℝ) (m i : ℕ) :
    (∑ v : Fin m → α, w.law v * onMark F (w.tape v) i) =
      (w.source hm).obs (fun a t ↦ onMark F (w.word a) t) m i := by
  induction m generalizing i with
  | zero => simp [tape,onMark,Reverse.Words.obs]
  | succ m ih =>
    rw [cons_sum,Reverse.Words.obs]
    refine sum_congr rfl fun a _ ↦ ?_
    change _ = w.p a * (if i < (w.word a).length then _ else _)
    simp only [law_cons,tape_cons,mul_assoc,← mul_sum]
    by_cases h : i < (w.word a).length
    · simp only [ite_eq_left h,onMark,List.getElem?_append_left h,← sum_mul,
        law_norm,one_mul]
    rw [ite_eq_right h,← ih]
    simp only [onMark,List.getElem?_append_right (le_of_not_gt h)]
    rfl

end
end Domino.Transport.Batch
