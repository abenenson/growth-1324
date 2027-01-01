module

public import Growth1324.Forest.Strip.Rate

@[expose] public section

/-!
# Greedy strip count and ordinary growth

`mem_B` characterizes the finite collection on raw tracks. For positive
sizes `finite_bound` uses only the start, first size, a single cut string
and fixed-length pieces. See `a_zero` for the empty permutation.

`ordinary_growth` collects the limit and comparison for the same growth
constant. The individual conclusions use the explicit real number `L`.
-/

namespace Growth1324.Forest.Strip
open Growth1324 Real Filter Topology

noncomputable section

/-- The growth rate of 1324-avoiding permutations. By `root_limit`, the
`n`-th roots of the counts converge to this number. -/
def L : ℝ := exp (-loss_subadditive.lim)

theorem L_pos : 0 < L := exp_pos _

theorem log_limit : Tendsto (fun n : ℕ => log (a n) / n) atTop (𝓝 (log L)) := by
  rw [L, log_exp]
  simpa only [loss,neg_div,neg_neg] using (loss_subadditive.tendsto_lim loss_bounded).neg

theorem root_eq (n : ℕ) :
    (a n : ℝ) ^ (1 / (n : ℝ)) = exp (log (a n) / n) := by
  rw [rpow_def_of_pos (real_pos n),one_div,div_eq_mul_inv]

/-- The nth roots of the 1324-avoider counts converge to `L` as n tends to infinity. -/
theorem root_limit :
    Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp log_limit
  rw [Real.exp_log L_pos] at h
  exact h.congr (fun n => (root_eq n).symm)

theorem normalized_le {n : ℕ} (hn : 0 < n) : log (a n) / n ≤ log L := by
  have h := loss_subadditive.lim_le_div loss_bounded hn.ne'
  rw [loss,neg_div] at h
  rw [L,log_exp]
  exact le_neg.mpr h

/-- For every natural n, including zero, the length-n avoider count is at most `L ^ n`. -/
theorem a_le_pow (n : ℕ) : (Growth1324.a n : ℝ) ≤ L^n := by
  cases n with
  | zero => simp [a_zero]
  | succ n =>
    have hn : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
    apply (Real.log_le_log_iff (real_pos _) (pow_pos L_pos _)).mp
    rw [log_pow,mul_comm]
    exact (div_le_iff₀ hn).mp (normalized_le (Nat.succ_pos n))

theorem one_le_L : 1 ≤ L := by
  have h : (1:ℝ) ≤ a 1 := by exact_mod_cast a_pos 1
  exact h.trans (by simpa only [pow_one] using a_le_pow 1)

/-- The supremum of the nth roots of the avoider counts over positive lengths n is `L`. -/
theorem root_supremum :
    IsLUB ((fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) '' Set.Ici 1) L := by
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    change 0 < n at hn
    exact (root_eq n).le.trans ((Real.exp_le_exp_of_le (normalized_le hn)).trans_eq (exp_log L_pos))
  · intro b hb
    apply le_of_tendsto root_limit
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hb ⟨n,hn,rfl⟩

/-- For positive strip width D and piece length t, the logarithm of the growth rate
is at most `log 4 / D + 2 log |B D t| / t`. -/
theorem log_strip_bound {D t : ℕ} (hd : 0 < D) (ht : 0 < t) :
    log L ≤ log 4 / D + 2 * log (B D t).card / t :=
  le_of_tendsto_of_tendsto' log_limit (upper_limit D t) (normalized_bound hd ht)

theorem ordinary_growth :
    ∃ L : ℝ, 0 < L ∧ 1 ≤ L ∧
      Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      (∀ n, 0 < Growth1324.a n ∧ (Growth1324.a n : ℝ) ≤ L^n) ∧
      ∀ D t : ℕ, 0 < D → 0 < t →
        log L ≤ log 4 / D + 2 * log (B D t).card / t :=
  ⟨L,L_pos,one_le_L,root_limit,fun n => ⟨a_pos n,a_le_pow n⟩,fun _ _ => log_strip_bound⟩

end
end Growth1324.Forest.Strip
