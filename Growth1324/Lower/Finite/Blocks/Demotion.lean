module

public import Growth1324.Lower.Finite.Blocks.PiecewiseSums

/-! # Demotion by a weighted sum over subsequences

Sum over all choices of removed marks. A removed raw mark has the
weight of its ordinary jump times t ≥ 0. At a small root, for nonnegative tests this costs
at most (1+t) for each available vertex. This counts removal choices
even when different choices leave the same visible word.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

def eraseMarks (μ : Code → ℝ) : List Code → Test → ℝ
  | [], F => F []
  | a::l, F => eraseMarks μ l (fun w ↦ μ a * F w + F (a :: w))

def penalty (z d t : ℝ) (a : Code) := t * direct z d a []

def removal (z d t : ℝ) (p : Code) := act z d p (penalty z d t)

variable {g : ℕ} {r t : ℝ} {μ : Code → ℝ}

theorem erase_linear (μ : Code → ℝ) (l : List Code) (a : ℝ) (F G : Test) :
    eraseMarks μ l (fun w ↦ a * F w + G w) =
      a * eraseMarks μ l F + eraseMarks μ l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons c l ih =>
    simp only [eraseMarks]
    rw [← ih]
    congr 1
    funext w
    ring

theorem erase_mul (μ : Code → ℝ) (l : List Code) (a : ℝ) (F : Test) :
    eraseMarks μ l (fun w ↦ a * F w) = a * eraseMarks μ l F := by
  induction l generalizing F with
  | nil => rfl
  | cons c l ih =>
    simp only [eraseMarks]
    rw [← ih]
    congr 1
    funext w
    ring

theorem erase_mono {ν : Code → ℝ} (h : ∀ a, 0 ≤ μ a) (le : ∀ a, μ a ≤ ν a)
    (l : List Code) {F G : Test} (hf : ∀ w, 0 ≤ F w) (e : ∀ w, F w ≤ G w) :
    eraseMarks μ l F ≤ eraseMarks ν l G := by
  induction l generalizing F G with
  | nil => exact e _
  | cons a l ih =>
    exact ih (fun w ↦ add_nonneg (mul_nonneg (h _) (hf w)) (hf _))
      (fun w ↦ add_le_add (mul_le_mul (le a) (e w) (hf w) ((h a).trans (le a))) (e _))

theorem erase_pos (h : ∀ a, 0 ≤ μ a) (l : List Code) {F : Test} (hf : ∀ w, 0 ≤ F w) :
    0 ≤ eraseMarks μ l F := by
  induction l generalizing F with
  | nil => exact hf _
  | cons a l ih => exact ih (fun w ↦ add_nonneg (mul_nonneg (h a) (hf w)) (hf _))

theorem penalty_nn (hr : SmallRoot g r) (ht : 0 ≤ t) (a : Code) :
    0 ≤ penalty (rate g) (den g r) t a :=
  mul_nonneg ht (div_nonneg (Wider.retain_nn ..) (positive hr).2.le)

theorem erase_push (hr : SmallRoot g r) (ht : 0 ≤ t) (a : Code) (l : List Code)
    {F : Test} (hf : ∀ w, 0 ≤ F w) :
    push (rate g) (den g r) a (fun w ↦ eraseMarks (penalty (rate g) (den g r) t) w F) l ≤
      (1+t) * eraseMarks (penalty (rate g) (den g r) t) l (push (rate g) (den g r) a F) := by
  rw [push,eraseMarks,← erase_linear,← erase_mul]
  refine erase_mono (penalty_nn hr ht) (fun _ ↦ le_rfl) l
    (fun w ↦ add_nonneg (mul_nonneg
      (div_nonneg (Wider.retain_nn ..) (positive hr).2.le) (hf w))
      (add_nonneg (mul_nonneg (penalty_nn hr ht _) (hf w)) (hf _))) ?_
  intro w
  unfold push penalty
  linarith only [mul_nonneg ht (hf (a::w))]

theorem demote (hr : SmallRoot g r) (ht : 0 ≤ t) (p : Code) {F : Test} (hf : ∀ w, 0 ≤ F w) :
    read (rate g) (den g r) p (fun w ↦ eraseMarks (penalty (rate g) (den g r) t) w F) ≤
      (1+t)^p.length * read (rate g) (den g r) p F := by
  have ht' : 1 ≤ 1+t := le_add_of_nonneg_right ht
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf generalizing F with
  | h p ih =>
    rw [read_last,read_last _ _ p F,eraseMarks,mul_add,mul_sum]
    refine add_le_add (le_mul_of_one_le_left (hf _) (one_le_pow₀ ht')) ?_
    refine sum_le_sum fun x hx ↦ ?_
    have hs := (shorter hx).2
    refine (read_mono hr _ (fun l ↦ erase_push hr ht _ l hf)).trans ?_
    rw [read_mul]
    refine (mul_le_mul_of_nonneg_left (ih _ hs (push_pos hr hf _))
      (zero_le_one.trans ht')).trans ?_
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' hs)
      (read_pos hr _ (push_pos hr hf _))

theorem erase_append (μ : Code → ℝ) (xs ys : List Code) (F : Test) :
    eraseMarks μ (xs ++ ys) F =
      eraseMarks μ xs (fun u ↦ eraseMarks μ ys (fun v ↦ F (u ++ v))) := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,eraseMarks,ih,eraseMarks]
    simp only [List.cons_append,erase_linear]

theorem visits_demote (hr : SmallRoot g r) (ht : 0 ≤ t) (l : List Forest)
    {F : Test} (hf : ∀ w, 0 ≤ F w) :
    visits (rate g) (den g r) l (fun w ↦ eraseMarks (penalty (rate g) (den g r) t) w F) ≤
      (1+t)^nodes (combine l) * read (rate g) (den g r) (Motif.Context.code (combine l)) F := by
  have h := visits_le hr l (fun w ↦ erase_pos (penalty_nn hr ht) w hf)
  have e := demote hr ht (Motif.Context.code (combine l)) hf
  rw [Motif.Context.code_length] at e
  exact h.trans e

end
end Domino.Checker.Direct.Cuts.Jump
