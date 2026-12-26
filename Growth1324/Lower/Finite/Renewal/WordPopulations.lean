module

public import Growth1324.Lower.Finite.Renewal.StationaryMatch

/-! # Unnormalized word populations

The flux of each label is its expected number of occurrences before
the rounding outcome at each occurrence is taken into account. No division by the mean is needed. Thus a
component of a mixture may consist entirely of empty words.
-/
@[expose] public section
namespace Domino.Transport
open Finset
noncomputable section

variable {α β ι κ : Type}

def traceSum (F : ι → ℝ) (w : List ι) := (w.map F).sum

def onMark (F : ι → ℝ) (w : List ι) (i : ℕ) :=
  match w[i]? with
  | none => 0
  | some a => F a

structure Batch (α ι : Type) [Fintype α] [Fintype ι] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  norm : ∑ a, p a = 1
  word : α → List (ι × Bool)
  z : ι → ℝ
  s : ι → ℝ
  site : ∀ i, s i ∈ scores
  flux : ι → ℝ
  nn : ∀ i, 0 ≤ flux i
  centered : avg flux (fun i ↦ response (z i)) = 0
  orth : avg flux (fun i ↦ s i * response (z i)) = 0
  visit : ∀ F : ι × Bool → ℝ, avg p (fun a ↦ traceSum F (word a)) =
    avg (augmented flux z) F
  past : ∀ (i : ℕ) (G : List (ι × Bool) → ℝ),
    avg p (fun a ↦ onMark (rounded z) (word a) i * G ((word a).take i)) = 0

namespace Gibbs.Network
variable {N : ℕ} [Fintype ι] {d : Network N ι}

def emit : Gap N → List (Draw N ι) → List (Event N ι)
  | _, [] => []
  | j, a::w => ((j,a.1),a.2) :: emit a.1.1 w

omit [Fintype ι] in
theorem emit_take (j : Gap N) (w : List (Draw N ι)) (i : ℕ) :
    emit j (w.take i) = (emit j w).take i := by
  induction w generalizing j i with
  | nil => simp [emit]
  | cons a w ih => cases i <;> simp [emit,ih]

omit [Fintype ι] in
theorem emit_trace (j : Gap N) (w : List (Draw N ι)) (F : Event N ι → ℝ) :
    traceSum F (emit j w) = record (fun k a ↦ F ((k,a.1),a.2)) j w := by
  induction w generalizing j with
  | nil => simp [traceSum,emit,record]
  | cons a w ih =>
    rw [emit,record_cons,← ih]
    simp [traceSum]

theorem emit_read (j : Gap N) (w : List (Draw N ι)) (i : ℕ) :
    onMark (rounded d.offset) (emit j w) i = observe d.U j w i := by
  induction w generalizing j i with
  | nil => simp [onMark,emit,observe]
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [onMark,emit,List.getElem?_cons_succ,observe] using ih a.1.1 i

def Tests.batch (h : d.Tests) (j : Gap N) : Batch (Path N ι) (Label N ι) where
  p w := d.law j w.val
  nonneg w := h.law_nn _ _
  norm := (path_sum (d.law j)).trans (h.all_words N j (Nat.le_of_lt_succ j.isLt))
  word w := emit j w.val
  z := d.offset
  s := d.pivotAt
  site a := (d.pivot_spec a.1).1
  flux := d.population j 1
  nn := h.pop_nn j one_pos
  centered := by simpa using d.pop_center j 1 (fun _ ↦ 1)
  orth := d.pop_center j 1 d.pivot
  visit := by
    intro F
    unfold avg
    simp only [emit_trace]
    rw [path_sum (fun w ↦ d.law j w * record (fun k a ↦ F ((k,a.1),a.2)) j w),
      h.occupation _ N j (Nat.le_of_lt_succ j.isLt)]
    simp only [avg,Fintype.sum_prod_type,prob,augmented,population,offset,div_one,mul_sum]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ ?_
    ring
  past := by
    intro i G
    have e := h.cancel d.centered j N (Nat.le_of_lt_succ j.isLt) i (fun w ↦ G (emit j w))
    rw [← path_sum] at e
    simpa only [avg,emit_read,emit_take] using e

end Gibbs.Network
end
end Domino.Transport
