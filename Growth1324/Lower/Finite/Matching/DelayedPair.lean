module

public import Growth1324.Lower.Finite.Matching.RandomDelay

/-! # Two reversed windows of delayed words

The law at either index can differ from the stationary mark law because
the stream is finite. Bound the error for a joint test, then sum over
the window without any independence assumption between positions.
-/
@[expose] public section
namespace Domino.Reverse.Words
open Finset
noncomputable section

variable {α : Type} [Fintype α] (w : Words α)

/-- The average of a joint payoff in independent, size-biased words. -/
def target (f : α → ℕ → α → ℕ → ℝ) :=
  w.stationary fun a i ↦ w.stationary (f a i)

/-- Expected payoff at two positions of independent streams with initial delays. -/
def pair (f : α → ℕ → α → ℕ → ℝ) (m i j : ℕ) :=
  w.padded (fun a t ↦ w.padded (f a t) m j) m i

/-- Skip `cap` positions at the start of each stream and pair the next `k` positions in reverse order. -/
def window (f : α → ℕ → α → ℕ → ℝ) (m k : ℕ) :=
  ∑ i ∈ range k, w.pair f m (w.cap+i) (w.cap+(k-1-i))

private theorem average_le {ι : Type} {s : Finset ι} {p u : ι → ℝ} {M : ℝ}
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a ∈ s, p a = 1)
    (hu : ∀ a ∈ s, |u a| ≤ M) : |∑ a ∈ s, p a * u a| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ s, p a * M := sum_le_sum fun a ha ↦ by
      rw [abs_mul,abs_of_nonneg (hp _)]
      exact mul_le_mul_of_nonneg_left (hu a ha) (hp _)
    _ = _ := by rw [← sum_mul,ht,one_mul]

private theorem bounded {f : α → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a j, j < w.len a → |f a j| ≤ M) (m t : ℕ) : |w.padded f m t| ≤ M := by
  have h (n i : ℕ) : |w.obs f n i| ≤ M := by
    induction n generalizing i with
    | zero => simpa [obs] using hM
    | succ n ih =>
      rw [obs]
      apply average_le w.nn w.total
      intro a _
      split
      · exact hf _ _ (by assumption)
      exact ih _
  exact average_le w.delay_nonneg w.delay_total fun _ _ ↦ h _ _

private theorem stationary_le {f g : α → ℕ → ℝ} {M : ℝ}
    (hf : ∀ a j, j < w.len a → |f a j - g a j| ≤ M) :
    |w.stationary f - w.stationary g| ≤ M := by
  rw [stationary,stationary,← sub_div,abs_div,abs_of_pos w.mean_pos,div_le_iff₀ w.mean_pos]
  simp only [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm,mean,sum_mul]
  refine sum_le_sum fun a _ ↦ ?_
  rw [abs_mul,abs_of_nonneg (w.nn a),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (w.nn _)
  simpa using sum_le_sum (s := range (w.len a)) (fun j hj ↦ hf a j (mem_range.mp hj))

/-- No factor proportional to the number of possible histories enters the bound. -/
theorem pair_error {f : α → ℕ → α → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a t, t < w.len a → ∀ b u, u < w.len b → |f a t b u| ≤ M)
    (m i j : ℕ) (hi : w.cap ≤ i+1) (hj : w.cap ≤ j+1)
    (r : ℝ) (hr : 0 < r) (gi : (i:ℝ)+r ≤ m*w.mean) (gj : (j:ℝ)+r ≤ m*w.mean) :
    |w.pair f m i j - w.target f| ≤ 2 * (M * (m*w.variance / r^2)) := by
  let g := fun a t ↦ w.padded (f a t) m j
  have h1 := w.padded_error (f := g) hM
    (fun a t ht ↦ w.bounded hM (hf a t ht) _ _) m i hi r hr gi
  have h2 : |w.stationary g - w.target f| ≤ M * (m*w.variance / r^2) :=
    w.stationary_le fun a t ht ↦ w.padded_error hM (hf a t ht) m j hj r hr gj
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Uniform total error against k times the stationary two-word payoff. -/
theorem window_error {f : α → ℕ → α → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a t, t < w.len a → ∀ b u, u < w.len b → |f a t b u| ≤ M)
    (m k : ℕ) (r : ℝ) (hr : 0 < r) (gap : ((w.cap+k:ℕ):ℝ)+r ≤ m*w.mean) :
    |w.window f m k - k*w.target f| ≤ k * (2 * (M * (m*w.variance / r^2))) := by
  have g (i : ℕ) (hi : i ≤ k) : ((w.cap+i:ℕ):ℝ)+r ≤ m*w.mean :=
    (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_left hi _)) r).trans gap
  have eq (x : ℝ) : (k:ℝ) * x = ∑ _ ∈ range k, x := by simp
  rw [window,eq,eq (2 * _),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have := mem_range.mp hi
  exact w.pair_error hM hf m _ _ (by omega) (by omega) r hr
    (g _ (by omega)) (g _ (by omega))

end
end Domino.Reverse.Words
