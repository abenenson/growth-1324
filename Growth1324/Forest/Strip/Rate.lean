module

public import Growth1324.Forest.Strip.Skew
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! After taking logs, the header and both rounding errors contribute
at most a constant plus log n. This also bounds the normalized logarithms
at width and piece length one, as required for Fekete's lemma. -/

namespace Growth1324.Forest.Strip
open Growth1324 Real Filter Topology

noncomputable section

variable {n D t : ℕ}

theorem real_pos (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast a_pos n

theorem rounded (x y : ℕ) (hy : 0 < y) :
    ((x/y + 1 : ℕ) : ℝ) ≤ (x : ℝ)/y + 1 ∧
    ((x ⌈/⌉ y : ℕ) : ℝ) ≤ (x : ℝ)/y + 1 := by
  have pos : 0 < (y : ℝ) := by exact_mod_cast hy
  constructor
  · push_cast
    apply add_le_add _ le_rfl
    apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self x y
  · rw [← div_self pos.ne', ← add_div, le_div_iff₀ pos]
    exact_mod_cast (show (x ⌈/⌉ y)*y ≤ x+y by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))

def rate (D t : ℕ) : ℝ := log 4 / D + 2 * log (B D t).card / t

def overhead (D t : ℕ) : ℝ := log D + log 2 + log (B D t).card

def upper (D t n : ℕ) : ℝ := rate D t + overhead D t / n + log n / n

theorem log_four : log 4 = 2 * log 2 := by
  have h := Real.log_pow 2 2
  norm_num at h
  exact h

theorem log_estimate (hn : 0 < n) (hd : 0 < D) (ht : 0 < t) :
    log (a n) ≤ rate D t * n + overhead D t + log n := by
  have b := B_pos hd ht
  have bp : 0 < ((B D t).card : ℝ) := by exact_mod_cast b
  have lb : 0 ≤ log (B D t).card := Real.log_nonneg (by exact_mod_cast b)
  have f : (a n : ℝ) ≤ (D:ℝ)*n * (2:ℝ)^(2*n/D+1) *
      ((B D t).card : ℝ)^((2*n) ⌈/⌉ t) := by exact_mod_cast finite_bound hn hd ht
  have g := Real.log_le_log (real_pos n) f
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at g
  have r := (rounded (2*n) D hd).1
  have s := (rounded (2*n) t ht).2
  apply g.trans
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right r
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))))
    (mul_le_mul_of_nonneg_right s lb)).trans_eq
  rw [rate, overhead, log_four]
  push_cast
  ring

theorem normalized_bound (hd : 0 < D) (ht : 0 < t) (n : ℕ) :
    log (a n) / n ≤ upper D t n := by
  by_cases hn : 0 < n
  · have h : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [upper,div_le_iff₀ h,add_mul,add_mul,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
    exact log_estimate hn hd ht
  · obtain rfl : n = 0 := by omega
    have l : 0 ≤ log (B D t).card := Real.log_nonneg (by exact_mod_cast B_pos hd ht)
    have f : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
    simp only [upper, Nat.cast_zero, div_zero, add_zero,rate]
    positivity

theorem upper_limit (D t : ℕ) : Tendsto (upper D t) atTop (𝓝 (rate D t)) := by
  have l : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  unfold upper
  simpa only [add_zero] using
    ((tendsto_const_nhds (x := rate D t)).add
      (tendsto_const_div_atTop_nhds_zero_nat (overhead D t))).add l

def loss (n : ℕ) := -log (a n)

theorem loss_subadditive : Subadditive loss := by
  intro m n
  have e : (a m : ℝ) * a n ≤ a (m+n) := by exact_mod_cast supermul m n
  have h := Real.log_le_log (mul_pos (real_pos m) (real_pos n)) e
  rw [log_mul (real_pos m).ne' (real_pos n).ne'] at h
  unfold loss
  rw [← neg_add]
  exact neg_le_neg h

theorem loss_bounded : BddBelow (Set.range (fun n : ℕ => loss n / n)) := by
  obtain ⟨b,h⟩ := (upper_limit 1 1).bddAbove_range
  refine ⟨-b,?_⟩
  rintro _ ⟨n,rfl⟩
  change -b ≤ -log (a n) / n
  rw [neg_div]
  exact neg_le_neg ((normalized_bound Nat.one_pos Nat.one_pos n).trans (h ⟨n,rfl⟩))

end
end Growth1324.Forest.Strip
