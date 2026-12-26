module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Stationary mark sampling by a bounded initial delay

Choose a dummy prefix of length j with probability Pr(N > j) / E[N],
independently of the real words. For an arbitrary bounded observation of a
marked position past the possible delays, the deviation is bounded by the observation bound times the
probability of exhausting the finite stream. This uses only finite sums,
even for periodic lengths or words with no marks.
-/
@[expose] public section
namespace Domino.Reverse
open Finset
noncomputable section

/-- A law on finite words with a uniform bound on the number of marks. -/
structure Words (α : Type) [Fintype α] where
  p : α → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  len : α → ℕ
  cap : ℕ
  bound : ∀ a, len a ≤ cap
  positive : 0 < ∑ a, p a * (len a : ℝ)

namespace Words
variable {α : Type} [Fintype α] (w : Words α)

/-- Mean number of marks in a word. -/
def mean := ∑ a, w.p a * (w.len a : ℝ)

/-- Observation at zero-based position t in m independent words, zero after exhaustion. -/
def obs (f : α → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, t => ∑ a, w.p a * (if t < w.len a then f a t else obs f m (t-w.len a))

/-- Delay probabilities, supported strictly below cap. -/
def delay (j : ℕ) := (∑ a, w.p a * (if j < w.len a then 1 else 0)) / w.mean

/-- Average at a uniformly sampled marked position of a size-biased word. -/
def stationary (f : α → ℕ → ℝ) :=
  (∑ a, w.p a * ∑ j ∈ range (w.len a), f a j) / w.mean

/-- Observation including the random delay, for positions after the dummy prefix. -/
def padded (f : α → ℕ → ℝ) (m t : ℕ) :=
  ∑ j ∈ range w.cap, w.delay j * w.obs f m (t-j)

/-- Expected contribution gained by adding a last word, through position t. -/
def gain (f : α → ℕ → ℝ) (m t : ℕ) :=
  ∑ i ∈ range (t+1), (w.obs f (m+1) i - w.obs f m i)

theorem mean_pos : 0 < w.mean := w.positive

theorem delay_nonneg (j : ℕ) : 0 ≤ w.delay j := by
  apply div_nonneg _ w.mean_pos.le
  exact sum_nonneg fun a _ ↦ mul_nonneg (w.nn a) (by split <;> simp)

private theorem mix (u : ℕ → ℝ) :
    ∑ j ∈ range w.cap, w.delay j * u j =
      (∑ a, w.p a * ∑ j ∈ range (w.len a), u j) / w.mean := by
  simp only [delay,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter]
  rw [show (range w.cap).filter (· < w.len a) = range (w.len a) by
    ext j
    have := w.bound a
    simp only [mem_filter,mem_range]
    omega,mul_sum]

theorem delay_total : ∑ j ∈ range w.cap, w.delay j = 1 := by
  simpa [mean,w.positive.ne'] using w.mix (fun _ ↦ 1)

private theorem split_word (u v : ℕ → ℝ) (n t : ℕ) (hn : n ≤ t+1) :
    (∑ i ∈ range (t+1), if i < n then u i else v (i-n)) +
      (∑ j ∈ range n, v (t-j)) =
    (∑ j ∈ range n, u j) + ∑ i ∈ range (t+1), v i := by
  have hn' : n + (t+1-n) = t+1 := Nat.add_sub_of_le hn
  have left : (∑ i ∈ range (t+1), if i < n then u i else v (i-n)) =
      (∑ j ∈ range n, u j) + ∑ i ∈ range (t+1-n), v i := by
    conv_lhs => arg 1; rw [← hn']
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun _ h ↦ ite_eq_left (mem_range.mp h)
    simp
  have right : (∑ j ∈ range n, v (t-j)) =
      ∑ i ∈ range n, v (t+1-n+i) := by
    rw [← sum_range_reflect (fun i ↦ v (t+1-n+i)) n]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj
    congr 1
    omega
  rw [left,right,add_assoc,← sum_range_add,Nat.sub_add_cancel hn]

/-- For `cap ≤ t+1`, the stationary average minus the padded average is the gain divided by the mean mark count. -/
theorem padding_identity (f : α → ℕ → ℝ) (m t : ℕ) (ht : w.cap ≤ t+1) :
    w.padded f m t + w.gain f m t / w.mean = w.stationary f := by
  rw [padded,w.mix,stationary,← add_div,gain,sum_sub_distrib]
  congr 1
  simp only [obs]
  rw [sum_comm (s := range (t+1)) (t := univ)]
  have eq := congrArg (fun c ↦ c * ∑ i ∈ range (t+1), w.obs f m i) w.total
  simp only [sum_mul,one_mul] at eq
  rw [← eq,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← mul_sum,← mul_sub,← mul_add]
  congr 1
  linarith only [split_word (f a) (w.obs f m) (w.len a) t ((w.bound a).trans ht)]

/-- Probability that the position is actually present. -/
def live := w.obs (fun _ _ ↦ 1)

private theorem step_le {f : α → ℕ → ℝ} {M : ℝ}
    (hf : ∀ a j, j < w.len a → |f a j| ≤ M) (m t : ℕ) :
    |w.obs f (m+1) t - w.obs f m t| ≤ M * (w.live (m+1) t - w.live m t) := by
  unfold live
  induction m generalizing t with
  | zero =>
    simp only [obs,sub_zero,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg (w.nn a),mul_left_comm M]
    split
    · simpa using mul_le_mul_of_nonneg_left (hf a t (by assumption)) (w.nn a)
    simp
  | succ m ih =>
    simp only [obs.eq_2 w _ t]
    simp only [← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
    split
    · simp
    rw [← mul_sub,abs_mul,abs_of_nonneg (w.nn a),← mul_sub,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (ih _) (w.nn a)

/-- Variance of the mark count of one word. -/
def variance := ∑ a, w.p a * ((w.len a : ℝ) - w.mean)^2

theorem variance_nonneg : 0 ≤ w.variance :=
  sum_nonneg fun a _ ↦ mul_nonneg (w.nn a) (sq_nonneg _)

private theorem shift (z : ℝ) :
    ∑ a, w.p a * (z + (w.len a - w.mean))^2 = z^2 + w.variance := by
  have h : (∑ a, w.p a * (w.len a - w.mean)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total,one_mul]
    exact sub_self _
  have e (a : α) : w.p a * (z + (w.len a - w.mean))^2 =
      w.p a * z^2 + (2*z) * (w.p a * (w.len a - w.mean)) +
      w.p a * (w.len a - w.mean)^2 := by ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,w.total,h,mul_zero,add_zero,one_mul,variance]

private theorem shortage_aux (r : ℝ) (hr : 0 ≤ r) (m t : ℕ) :
    r^2 * (1 - w.live m t) ≤ m*w.variance + (m*w.mean - t - r)^2 := by
  induction m generalizing t with
  | zero =>
    simp only [live,obs,Nat.cast_zero,zero_mul,zero_add,sub_zero,mul_one]
    nlinarith [show (0:ℝ) ≤ t by positivity]
  | succ m ih =>
    let z := ((m+1:ℕ):ℝ)*w.mean - t - r
    let u (a : α) := if t < w.len a then 1 else w.live m (t-w.len a)
    have eq : w.live (m+1) t = ∑ a, w.p a * u a := by rw [live,obs]; rfl
    calc
      _ = ∑ a, w.p a * (r^2 * (1 - u a)) := by
        rw [eq]
        simp only [mul_left_comm (w.p _) (r^2),← mul_sum,mul_sub,mul_one,
          sum_sub_distrib,← sum_mul,w.total,one_mul]
      _ ≤ ∑ a, w.p a * (m*w.variance + (z + (w.len a - w.mean))^2) := by
        refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (w.nn a)
        unfold u
        split
        · simp only [sub_self,mul_zero]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) w.variance_nonneg) (sq_nonneg _)
        · rename_i ht
          have e : z + (w.len a - w.mean) = m*w.mean - ((t-w.len a:ℕ):ℝ) - r := by
            rw [Nat.cast_sub (by omega)]
            unfold z
            push_cast
            ring
          rw [e]
          exact ih _
      _ = _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul,w.total,one_mul,w.shift]
        unfold z
        push_cast
        ring

/-- Finite Chebyshev estimate. No independence between positions within a word is used. -/
theorem shortage (m t : ℕ) (r : ℝ) (hr : 0 < r) (ht : (t:ℝ)+r ≤ m*w.mean) :
    1 - w.live m t ≤ m*w.variance / r^2 := by
  let d := (m:ℝ)*w.mean - t
  have hd : r ≤ d := by unfold d; linarith
  have pos := hr.trans_le hd
  have h := w.shortage_aux d pos.le m t
  rw [show (m:ℝ)*w.mean - t - d = 0 from sub_self _,zero_pow (by decide),add_zero] at h
  apply (le_div_iff₀ (pow_pos hr 2)).mpr
  rcases le_total 0 (1-w.live m t) with le|le
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hd 2) le).trans h
  exact (mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg _)).trans
    (mul_nonneg (Nat.cast_nonneg _) w.variance_nonneg)

/-- Uniform finite-horizon error bound for every bounded observable. -/
theorem padded_error {f : α → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a j, j < w.len a → |f a j| ≤ M)
    (m t : ℕ) (ht : w.cap ≤ t+1) (r : ℝ) (hr : 0 < r) (gap : (t:ℝ)+r ≤ m*w.mean) :
    |w.padded f m t - w.stationary f| ≤ M * (m*w.variance / r^2) := by
  let one : α → ℕ → ℝ := fun _ _ ↦ 1
  have eg : |w.gain f m t| ≤ M * w.gain one m t := by
    unfold gain
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ w.step_le hf _ _)
  have es : w.stationary one = 1 := by
    simp [stationary,one,mean,w.positive.ne']
  have e := w.padding_identity one m t ht
  rw [es] at e
  have miss : 1 - w.padded one m t ≤ m*w.variance / r^2 := by
    rw [padded]
    calc
      _ = ∑ j ∈ range w.cap, w.delay j * (1 - w.live m (t-j)) := by
        simp only [mul_sub,mul_one,sum_sub_distrib,w.delay_total,one,live]
      _ ≤ ∑ j ∈ range w.cap, w.delay j * (m*w.variance / r^2) := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (w.shortage _ _ r hr ?_) (w.delay_nonneg _)
        exact (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le t j)) r).trans gap
      _ = _ := by rw [← sum_mul,w.delay_total,one_mul]
  rw [← w.padding_identity f m t ht,← sub_sub,sub_self,zero_sub,abs_neg,abs_div,
    abs_of_pos w.mean_pos]
  refine (div_le_div_of_nonneg_right eg w.mean_pos.le).trans ?_
  rw [mul_div_assoc,show w.gain one m t / w.mean = 1 - w.padded one m t by linarith]
  exact mul_le_mul_of_nonneg_left miss hM

end Words
end
end Domino.Reverse
