module

public import Growth1324.Lower.Finite.Blocks.Colors.ReversedColors

/-! # Cost of keeping one window of colors

A delay before the first retained mark and the tail after the last
retained mark cost one factor per omitted color. This estimates a
single choice inside the full sum and requires no bound on how many
choices yield that word.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset Real
noncomputable section

variable {ι : Type} {σ : ℝ}

def chosen (σ : ℝ) (d k : ℕ) (u : List ι) (F : List ι → ℝ) :=
  if d+k ≤ u.length then σ^(u.length-k) * F ((u.drop d).take k) else 0

def scoreAt (B : Prices ι) (u v : List ι) (i j : ℕ) :=
  match u[i]?, v[j]? with
  | some a, some b => B.score a b
  | _, _ => 0

def windowScore (B : Prices ι) (d e k : ℕ) (u v : List ι) :=
  ∑ i ∈ range k, scoreAt B u v (d+i) (e+(k-1-i))

theorem offered_nn (hs : 0 ≤ σ) (u : List ι) {F : List ι → ℝ}
    (hf : ∀ v, 0 ≤ F v) : 0 ≤ offered σ u F := by
  induction u generalizing F with
  | nil => exact hf _
  | cons _ _ ih => exact ih (fun _ ↦ add_nonneg (mul_nonneg hs (hf _)) (hf _))

theorem chosen_le (hs : 0 ≤ σ) (u : List ι) (d k : ℕ) {F : List ι → ℝ}
    (hf : ∀ v, 0 ≤ F v) : chosen σ d k u F ≤ offered σ u F := by
  rw [chosen]
  split
  · rename_i h
    induction u generalizing d k F with
    | nil =>
      simp only [List.length_nil] at h
      simp [offered]
    | cons i u ih =>
      rw [offered]
      have hh (w : List ι) : 0 ≤ σ * F w + F (i::w) :=
        add_nonneg (mul_nonneg hs (hf _)) (hf _)
      rw [List.length_cons] at h ⊢
      cases d with
      | succ d =>
        refine le_trans ?_ (ih d k hh (by omega))
        rw [List.drop_succ_cons,show u.length+1-k = u.length-k+1 by omega,pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf _)) (pow_nonneg hs _)
      | zero =>
        cases k with
        | zero =>
          refine le_trans ?_ (ih 0 0 hh (by omega))
          simp only [List.take_zero,Nat.sub_zero,pow_succ,mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf _)) (pow_nonneg hs _)
        | succ k =>
          refine le_trans ?_ (ih 0 k hh (by omega))
          simp only [List.drop_zero,List.take_succ_cons,Nat.add_sub_add_right]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (mul_nonneg hs (hf _))) (pow_nonneg hs _)
  · exact offered_nn hs u hf

theorem duel_score (B : Prices ι) (u v : List ι) (h : u.length = v.length) :
    duel B u v = exp (∑ i ∈ range u.length, scoreAt B u v i (u.length-1-i)) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    simp [duel,sync]
  | append_singleton u a ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp at h
      rw [duel,List.reverse_append,List.reverse_singleton,List.singleton_append,sync,← duel,ih v h]
      simp only [List.length_append,List.length_singleton,sum_range_succ,Nat.add_sub_cancel,
        Nat.sub_self,exp_add]
      rw [mul_comm]
      congr 2
      · exact sum_congr rfl fun i hi ↦ by
          have lt := mem_range.mp hi
          rw [scoreAt,scoreAt,List.getElem?_append_left lt,
            show u.length - i = u.length - 1 - i + 1 by omega,List.getElem?_cons_succ]
      · simp [scoreAt]

theorem window_eq (B : Prices ι) (d e k : ℕ) (u v : List ι)
    (hu : d+k ≤ u.length) (hv : e+k ≤ v.length) :
    duel B ((u.drop d).take k) ((v.drop e).take k) = exp (windowScore B d e k u v) := by
  have h : ((u.drop d).take k).length = k := by
    rw [List.length_take,List.length_drop]; omega
  have l : ((v.drop e).take k).length = k := by
    rw [List.length_take,List.length_drop]; omega
  rw [duel_score _ _ _ (h.trans l.symm),h,windowScore]
  refine congrArg exp (sum_congr rfl fun i hi ↦ ?_)
  have t := mem_range.mp hi
  rw [scoreAt,scoreAt,List.getElem?_take_of_lt t,
    List.getElem?_take_of_lt (show k-1-i < k by omega),List.getElem?_drop,List.getElem?_drop]

def markValue (B : Prices ι) (σ : ℝ) (u v : List ι) :=
  offered σ u (fun w ↦ offered σ v (duel B w))

theorem markValue_nn (B : Prices ι) (hs : 0 ≤ σ) (u v : List ι) :
    0 ≤ markValue B σ u v :=
  offered_nn hs _ (fun _ ↦ offered_nn hs _ (fun _ ↦ sync_nn _ _ _))

theorem markValue_ge (B : Prices ι) (hs : 0 ≤ σ) (d e k : ℕ) (u v : List ι)
    (hu : d+k ≤ u.length) (hv : e+k ≤ v.length) :
    σ^(u.length-k+(v.length-k)) * exp (windowScore B d e k u v) ≤ markValue B σ u v := by
  have left := chosen_le hs u d k (F := fun w ↦ offered σ v (duel B w))
    (fun _ ↦ offered_nn hs _ (fun _ ↦ sync_nn _ _ _))
  rw [chosen,ite_eq_left hu] at left
  refine le_trans ?_ left
  rw [pow_add,mul_assoc,← window_eq B d e k u v hu hv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
  have right := chosen_le hs v e k (F := duel B ((u.drop d).take k)) (fun _ ↦ sync_nn _ _ _)
  rwa [chosen,ite_eq_left hv] at right

end
end Domino.Checker.Direct.Cuts.Jump
