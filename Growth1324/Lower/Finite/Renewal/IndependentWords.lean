module

public import Growth1324.Lower.Finite.Renewal.MixedRecords

/-! # Concatenating independent words

Condition on the entire first word only when the requested position
belongs to the second. On the first interval the weight of the
second word sums to one. No positive length assumption is made.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset
noncomputable section

variable {α β ι κ : Type} [Fintype α] [Fintype β]

def Quiet (p : α → ℝ) (w : α → List ι) (U : ι → ℝ) :=
  ∀ (i : ℕ) (G : List ι → ℝ), ∑ x, p x * (onMark U (w x) i * G ((w x).take i)) = 0

theorem Quiet.append {p : α → ℝ} {q : β → ℝ} {w : α → List ι} {v : β → List ι}
    {U : ι → ℝ} (l : Quiet p w U) (r : Quiet q v U) (hq : ∑ b, q b = 1) :
    Quiet (fun x : α × β ↦ p x.1 * q x.2) (fun x ↦ w x.1 ++ v x.2) U := by
  intro i G
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) (l i G)
  by_cases h : i < (w a).length
  · simp only [onMark,List.getElem?_append_left h,List.take_append_of_le_length h.le,
      ← sum_mul,← mul_sum,hq,mul_one]
  have e := r (i-(w a).length) (fun u ↦ G (w a ++ u))
  have t := le_of_not_gt h
  simp only [onMark,List.getElem?_append_right t,List.getElem?_eq_none t,zero_mul,mul_zero,
    List.take_append,List.take_of_length_le t,mul_assoc,← mul_sum]
  exact mul_eq_zero_of_right _ e

theorem join_avg (p : α → ℝ) (q : β → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (F : α → ℝ) (G : β → ℝ) :
    avg (fun x : α × β ↦ p x.1 * q x.2) (fun x ↦ F x.1 + G x.2) =
      avg p F + avg q G := by
  simp only [avg,Fintype.sum_prod_type,mul_add,sum_add_distrib]
  congr 1
  · simp only [← sum_mul,← mul_sum,hq,mul_one]
  simp only [mul_assoc,← mul_sum,← sum_mul,hp,one_mul]

variable [Fintype ι] [Fintype κ] (w : Batch α ι) (v : Batch β κ)

def pair : Batch (α × β) (ι ⊕ κ) where
  p x := w.p x.1 * v.p x.2
  nonneg x := mul_nonneg (w.nonneg _) (v.nonneg _)
  norm := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,v.norm,mul_one,w.norm]
  word x := ((w.word x.1).map (tag Sum.inl)) ++ ((v.word x.2).map (tag Sum.inr))
  z := Sum.elim w.z v.z
  s := Sum.elim w.s v.s
  site := by rintro (i|j); exact w.site i; exact v.site j
  flux := Sum.elim w.flux v.flux
  nn := by rintro (i|j); exact w.nn i; exact v.nn j
  centered := by
    rw [avg,Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) w.centered v.centered).trans (add_zero _)
  orth := by
    rw [avg,Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) w.orth v.orth).trans (add_zero _)
  visit := by
    intro F
    have e (x : List (ι × Bool)) (y : List (κ × Bool)) :
        traceSum F (x.map (tag Sum.inl) ++ y.map (tag Sum.inr)) =
          traceSum (fun a ↦ F (tag Sum.inl a)) x + traceSum (fun b ↦ F (tag Sum.inr b)) y := by
      simp only [traceSum,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    simp only [e]
    rw [join_avg w.p v.p w.norm v.norm
      (fun x ↦ traceSum (fun a ↦ F (tag Sum.inl a)) (w.word x))
      (fun y ↦ traceSum (fun b ↦ F (tag Sum.inr b)) (v.word y)),w.visit,v.visit,split_draw,split_draw,split_draw]
    conv_rhs => rw [avg,Fintype.sum_sum_type]
    rfl
  past := by
    have l : Quiet w.p (fun a ↦ (w.word a).map (tag Sum.inl))
        (rounded (Sum.elim w.z v.z)) := tag_past w Sum.inl _ (fun _ ↦ rfl)
    have r : Quiet v.p (fun a ↦ (v.word a).map (tag Sum.inr))
        (rounded (Sum.elim w.z v.z)) := tag_past v Sum.inr _ (fun _ ↦ rfl)
    exact l.append r v.norm

end
end Domino.Transport.Batch
