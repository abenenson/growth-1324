module

public import Growth1324.Forest.ProjectedEntropy.Pool

@[expose] public section

/-! Finite window inequalities and the entropy rate of the delete map. -/

noncomputable section
open Finset Real Filter Topology
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable {T s : ℕ} (P : uniformLaws) (i : Fin 2)

theorem code_cost (hT : 0 < T) (hs : 0 < s) :
    ∃ q : Word 2 s → ℝ, (∀ w, 0 ≤ q w) ∧ (∑ w, q w ≤ T) ∧
      (∀ g : Word 2 s → ℝ, (∀ w, 0 < q w → g w ≤ max (-log (q w)) 0) →
        Affordable (imageLaw P i T) i g) := by
  obtain ⟨p, hp, hm, cover⟩ := window_code (image_nonneg P i) (image_total P i T) i s
  let q (w : Word 2 s) := ∑ o ∈ range T, p o w
  refine ⟨q, fun w ↦ sum_nonneg fun _ _ ↦ hp _ _, ?_, ?_⟩
  · unfold q
    rw [sum_comm]
    exact (sum_le_sum fun o _ ↦ hm o).trans (by simp)
  intro g hg N x hpos l hl
  have e : edge i T x 0 = 0 := by simp [edge, rank]
  obtain ⟨o, ho, _, rest⟩ := cover N 0 l (l+s) x (by omega) (by rw [zero_add]; omega)
    (fun j hj ↦ by rw [zero_add]; exact hpos j hj)
  simp only [e, max_eq_left (Nat.zero_le l), zero_add] at rest
  have le : p o (win s (stream i x) l) ≤ q (win s (stream i x) l) :=
    single_le_sum (fun a _ ↦ hp a _) (mem_range.mpr (by omega))
  refine (hg _ (rest.1.trans_le le)).trans (max_le ?_ ?_)
  · exact (neg_le_neg (log_le_log rest.1 le)).trans rest.2
  exact sum_nonneg fun _ _ ↦ charge_nn (image_nonneg P i) (image_total P i T) _ _ _ _ _

theorem lower_window (hT : 0 < T) (hs : 0 < s) :
    T / 2 * H (table (Q P i) s) ≤ T / 2 * log T +
      (T + s - 1 : ℝ) * H (imageLaw P i T) := by
  classical
  obtain ⟨q, hn, hm, hc⟩ := code_cost P i hT hs
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have supp (w : Word 2 s) (hw : 0 < table (Q P i) s w) : 0 < q w := by
    by_contra bad
    let B := (T + s - 1 : ℝ) * H (imageLaw P i T)
    let d := (T : ℝ) / 2 * table (Q P i) s w
    have hd : 0 < d := mul_pos (by positivity) hw
    obtain ⟨c, h⟩ := exists_gt (B / d)
    let g : Word 2 s → ℝ := fun v ↦ if v = w then c else 0
    have ha : Affordable (imageLaw P i T) i g := by
      apply hc
      intro v hv
      have ne : v ≠ w := fun e ↦ bad (e ▸ hv)
      simpa only [g, ite_eq_right ne] using le_max_right (-log (q v)) 0
    have hle : d*c ≤ B := by
      simpa [g, mul_ite, d, B, mul_assoc] using pool P i hT hs ha
    exact (not_lt.mpr hle) (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp h)
  have h := cost_bound (nonneg (Q P i)) (total (Q P i) s) hn ht hm
    (fun w ↦ -log (q w)) (fun w hw ↦ ⟨supp w hw, le_rfl⟩)
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ T / 2)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (pool P i hT hs (hc (fun w ↦ -log (q w)) (fun _ _ ↦ le_max_left _ _)))

theorem lower (hT : 0 < T) : T / 2 * rate (Q P i) ≤ H (imageLaw P i T) := by
  let A := H (imageLaw P i T)
  let B := (T : ℝ) / 2 * log T + (T - 1 : ℝ) * A
  have ht : Tendsto (fun s : ℕ ↦ A + B / s) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop B)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (block_rate (stationary_Q P i))) ht
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← mul_div_assoc, div_le_iff₀ hs', add_mul, div_mul_cancel₀ _ hs'.ne']
  unfold B A
  linarith only [lower_window P i hT hs]

theorem length_limit :
    Tendsto (fun T : ℕ ↦ log (T + 1 : ℝ) / T) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℕ ↦ (T : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht

/-- For any law in `uniformLaws` and either row i, the entropy of the projected window per
input letter converges to half the entropy rate of the row law conditioned on starting
in row i. The two row laws need not agree. -/
theorem projected_rate :
    Tendsto (fun T : ℕ ↦ H (imageLaw P i T) / T) atTop (𝓝 (rate (Q P i) / 2)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with T hT
    refine ha.trans_le ((le_div_iff₀ (by positivity : (0:ℝ) < T)).mpr ?_)
    linarith only [lower P i hT]
  intro b hb
  have hh : Tendsto (fun s ↦ Entropy.h (table (Q P i)) s / 2) atTop
      (𝓝 (rate (Q P i) / 2)) := (arrays (stationary_Q P i)).h_tendsto.div_const 2
  obtain ⟨s, hs⟩ := (hh.eventually (gt_mem_nhds hb)).exists
  let c := Entropy.h (table (Q P i)) s / 2
  have ht : Tendsto (fun T : ℕ ↦ log (T + 1 : ℝ) / T + s * log 2 / T + c) atTop (𝓝 c) := by
    simpa using (length_limit.add (tendsto_natCast_atTop_atTop.const_div_atTop (s * log 2))).add
      (tendsto_const_nhds (x := c))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hs)] with T hT h
  refine lt_of_le_of_lt ?_ h
  apply (div_le_iff₀ (by positivity : (0:ℝ) < T)).mpr
  unfold c
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity : (T:ℝ) ≠ 0),
    div_mul_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)]
  linarith only [upper P i T s]

end Growth1324.Forest.ProjectedEntropy
