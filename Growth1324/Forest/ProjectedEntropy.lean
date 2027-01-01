module

public import Growth1324.Forest.ProjectedEntropy.Lengths
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-! # Projection entropy and attainment

For either row, the delete map includes its output length. Its entropy
rate is half the rate of the law seen at a retained letter. The cost
of revealing the internal lengths gives continuous upper bounds on the
conditional rate, before imposing equality of the two row laws.
-/

noncomputable section
open Filter Topology Real Finset
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable (P : uniformLaws) (i : Fin 2)

/-- For P in `uniformLaws`, either row i and positive T and s, the entropy of the projected
T-letter window is at least T/2 times the rate of the conditioned row law.
It is at most T/(2s) times that law's s-letter entropy plus `log (T + 1) + 2s log 2`. -/
theorem window_bounds {T s : ℕ} (ht : 0 < T) (hs : 0 < s) :
    T / 2 * rate (Q P i) ≤ H (imageLaw P i T) ∧
    H (imageLaw P i T) ≤ log (T + 1 : ℝ) + 2 * s * log 2 +
      (T / 2 / s : ℝ) * H (table (Q P i) s) := by
  refine ⟨lower P i ht, (upper P i T s).trans (add_le_add ?_ ?_)⟩
  · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [h]
  have hr := arrays (stationary_Q P i)
  conv_rhs => rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < s), hr.H_eq_sum, mul_comm]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range s) (fun j hj ↦ hr.h_antitone (mem_range.mp hj).le))

def difference (P : Law 4) (i : Fin 2) : ℝ := rate P - rate (Q P i) / 2

/-- Four times the entropy rate of the word less twice that of row `i`.
For admissible laws both rows give the same score. -/
def score (P : Law 4) (i : Fin 2) : ℝ := 4 * rate P - 2 * rate (Q P i)

def approxRate (i : Fin 2) (T : ℕ) (P : uniformLaws) : ℝ :=
  (residual P i T + log (T + 1 : ℝ)) / T

theorem residual_rate :
    Tendsto (fun T : ℕ ↦ residual P i T / T) atTop (𝓝 (difference P i)) := by
  simp_rw [residual_eq, sub_div]
  exact (block_rate P.property.1).sub (projected_rate P i)

theorem continuous_approxRate (T : ℕ) : Continuous (approxRate i T) := by
  unfold approxRate
  simp_rw [residual_eq]
  exact (((continuous_H.comp ((continuous_table 4 T).comp continuous_subtype_val)).sub
    (continuous_H.comp ((continuous_image i T).comp continuous_subtype_val))).add
      continuous_const).div_const _

theorem approxRate_limit :
    Tendsto (fun T ↦ approxRate i T P) atTop (𝓝 (difference P i)) := by
  simpa only [approxRate, add_div, add_zero] using (residual_rate P i).add length_limit

theorem difference_le {T : ℕ} (hT : 0 < T) : difference P i ≤ approxRate i T P := by
  apply le_of_tendsto ((residual_rate P i).comp (multiples hT))
  filter_upwards [eventually_gt_atTop 0] with k hk
  change residual P i (k*T) / ((k*T : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, div_le_iff₀ (by positivity : (0:ℝ) < k * (T:ℝ))]
  refine (residual_bound i P k T).trans_eq ?_
  unfold approxRate
  field_simp

theorem upperSemicontinuous_difference :
    UpperSemicontinuous (fun R : uniformLaws ↦ difference R i) := by
  intro R b hb
  obtain ⟨T, hp, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((approxRate_limit R i).eventually (gt_mem_nhds hb))).exists
  filter_upwards [(continuous_approxRate i T).continuousAt.eventually (gt_mem_nhds h)] with S hS
  exact (difference_le S i hp).trans_lt hS

/-- For either fixed row the score is upper semicontinuous on `uniformLaws`,
before imposing grouping, closing or row agreement. -/
theorem upperSemicontinuous_score :
    UpperSemicontinuous (fun R : uniformLaws ↦ score R i) := by
  intro R b hb
  have h : difference R i < b / 4 := by
    unfold difference
    unfold score at hb
    linarith only [hb]
  filter_upwards [upperSemicontinuous_difference i R (b / 4) h] with S hS
  change difference S i < b / 4 at hS
  change score S i < b
  unfold score
  unfold difference at hS
  linarith only [hS]

/-- If `matching` is nonempty, then for either choice of row i some law in
`matching` maximizes the score computed with that row over all matching laws. -/
theorem attained (hne : matching.Nonempty) :
    ∃ R ∈ matching, IsMaxOn (fun S : domain ↦ score S i) matching R := by
  let _ : CompactSpace domain := isCompact_iff_compactSpace.mp compact_domain
  have hc : UpperSemicontinuous (fun S : domain ↦ score S i) := by
    simpa only [Function.comp_def, toUniform] using
      (upperSemicontinuous_score i).comp continuous_toUniform
  exact UpperSemicontinuousOn.exists_isMaxOn hne closed_matching.isCompact
    (hc.upperSemicontinuousOn matching)

end Growth1324.Forest.ProjectedEntropy
