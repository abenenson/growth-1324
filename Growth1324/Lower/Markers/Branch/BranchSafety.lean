module

public import Growth1324.Lower.Markers.Branch.OneSidedLimits

/-! # Branch safety from stationarity and the strict endpoint pivot -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t a : ℝ}

theorem Regular.branch_continuousAt (h : Regular T Y w) (hs : s ∈ Ioo 0 w) :
    ContinuousAt (fun r ↦ (r,T r,Y r)) s :=
  continuousAt_id.prodMk ((h.interior s hs).1.continuousAt.prodMk
    (h.interior s hs).2.1.continuousAt)

/-- At the first possible failure we know the elimination identity only
strictly to the left. Stationarity at the point itself supplies continuity. -/
theorem Regular.first_exit_eq (h : Regular T Y w) (hs : s ∈ Ioo 0 w)
    (stat : critical kernel8 (s,T s,Y s) = (s,0,0))
    (left : ∀ r ∈ Ioo 0 s, kernel8 (r,T r,Y r) = physicalK T Y r) :
    kernel8 (s,T s,Y s) = physicalK T Y s := by
  have d := differentiable_of_stationary hs.1 (h.interior s hs).2.2.1 stat
  have p := h.physicalK_continuousOn.continuousAt (Ioo_mem_nhds hs.1 hs.2)
  have l : Tendsto (fun r ↦ kernel8 (r,T r,Y r)) (𝓝[<] s) (𝓝 (kernel8 (s,T s,Y s))) :=
    d.continuousAt.tendsto.comp (h.branch_continuousAt hs).continuousWithinAt.tendsto
  refine tendsto_nhds_unique l (p.continuousWithinAt.tendsto.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
  exact (left r hr).symm

theorem safe_of_min_pos (ht : 0 < T s) (hi : T s ≤ 1/5) (hp : 0 < branchMin T Y s) :
    safeAt s (T s) (Y s) :=
  (safeAt_iff_pair s _ ht hi).2
    ⟨(lt_min_iff.mp hp).1.ne',(lt_min_iff.mp hp).2.ne'⟩

theorem Regular.branch_positive (h : Regular T Y w)
    (origin : Tendsto (fun r ↦ (r,T r,Y r)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ r ∈ Ioo 0 w, critical kernel8 (r,T r,Y r) = (r,0,0))
    (small : w ≤ 1) (upper : T w ≤ 1/5) (ct : ContinuousWithinAt T (Iio w) w)
    (hs : s ∈ Ioo 0 w) : 0 < branchMin T Y s := by
  have hi {r : ℝ} (hr : r ∈ Ioo 0 w) := (h.upper ct hr).trans_le upper
  have c : ContinuousOn (branchMin T Y) (Ioo 0 w) := by
    intro r hr
    exact branchMin_limit (h.branch_continuousAt hr).continuousWithinAt.tendsto
      (h.interior r hr).2.2.1.le (hi hr).le
  by_contra! bad
  obtain ⟨x,hx,hz,before⟩ := first_branch_exit c (branchMin_origin origin) hs bad
  have ht := (h.interior x hx).2.2.1
  unfold branchMin at hz
  rcases min_eq_iff.mp hz with ⟨zero,le⟩|⟨zero,_⟩
  · -- Failure of the value denominator alone contradicts the pivot comparison.
    exact (simple_pos_of_safe4 ht (hi hx).le (zero ▸ le : 0 ≤ safe4 x (T x) (Y x))).ne' zero
  · -- Failure of the coupled denominator would give a jump in the kernel.
    apply (h.junk_strict hx (hx.2.le.trans small) (hi hx) zero).ne
    apply h.first_exit_eq hx (stat x hx)
    intro r hr
    have iw : r ∈ Ioo 0 w := ⟨hr.1,hr.2.trans hx.2⟩
    exact h.kernel_at iw (iw.2.le.trans small) (hi iw)
      (safe_of_min_pos (h.interior r iw).2.2.1 (hi iw).le (before r hr))

theorem Turn.branch_safe (h : Turn T Y w D) :
    ∀ s ∈ Ioo 0 w, safeAt s (T s) (Y s) := by
  intro s hs
  have c := h.flat.continuousWithinAt
  exact safe_of_min_pos (h.interior s hs).2.2.1 ((h.regular.upper c hs).le.trans h.upper)
    (h.regular.branch_positive h.origin h.stat h.small h.upper c hs)

/-- The non-strict bound requires no endpoint safety statement. -/
theorem Regular.endpoint_pivot_nonneg (h : Regular T Y w)
    (origin : Tendsto (fun r ↦ (r,T r,Y r)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ r ∈ Ioo 0 w, critical kernel8 (r,T r,Y r) = (r,0,0))
    (pos : 0 < w) (small : w ≤ 1) (upper : T w ≤ 1/5)
    (ct : ContinuousWithinAt T (Iio w) w) (cy : ContinuousWithinAt Y (Iio w) w) :
    0 ≤ safe4 w (T w) (Y w) := by
  obtain ⟨b,hb⟩ := exists_between pos
  have ht := (h.interior b hb).2.2.1.trans (h.upper ct hb)
  have lift : Tendsto (fun r ↦ (r,T r,Y r)) (𝓝[<] w) (𝓝 (w,T w,Y w)) :=
    (continuousWithinAt_id.prodMk (ct.prodMk cy)).tendsto
  apply ge_of_tendsto ((safe4_continuousAt (w,T w,Y w) ht.le upper).tendsto.comp lift)
  filter_upwards [Ioo_mem_nhdsLT pos] with r hr
  exact (lt_min_iff.mp (h.branch_positive origin stat small upper ct hr)).2.le

theorem Regular.full_pivot_le (h : Regular T Y w)
    (origin : Tendsto (fun r ↦ (r,T r,Y r)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ r ∈ Ioo 0 w, critical kernel8 (r,T r,Y r) = (r,0,0))
    (pos : 0 < w) (small : w ≤ 1) (upper : T w ≤ 1/5)
    (ct : ContinuousWithinAt T (Iio w) w) (cy : ContinuousWithinAt Y (Iio w) w) :
    chosen.x * T w * (1 + k (T w)) * Y w ≤ 1 := by
  obtain ⟨b,hb⟩ := exists_between pos
  have ht := (h.interior b hb).2.2.1.trans (h.upper ct hb)
  have hn := h.endpoint_pivot_nonneg origin stat pos small upper ct cy
  rwa [safe4_eq w _ ht upper,le_div_iff₀ (branch_u_pos ht upper),zero_mul,sub_nonneg] at hn

theorem Turn.endpoint_safe4_pos (h : Turn T Y w D) : 0 < safe4 w (T w) (Y w) := by
  have hn := h.regular.endpoint_pivot_nonneg h.origin h.stat h.pos h.small h.upper
    h.flat.continuousWithinAt h.slope.continuousWithinAt
  exact lt_of_le_of_ne hn (Ne.symm h.safe.2.2.2)

theorem Turn.simple_pivot (h : Turn T Y w D) : 0 < 1 - chosen.x * T w * Y w := by
  have e := simple_pos_of_safe4 h.size_pos h.upper h.endpoint_safe4_pos.le
  unfold simpleDen at e
  linarith only [e]

theorem Turn.full_pivot (h : Turn T Y w D) :
    chosen.x * T w * (1 + k (T w)) * Y w < 1 := by
  have hp := h.endpoint_safe4_pos
  rwa [safe4_eq w _ h.size_pos h.upper,lt_div_iff₀ (branch_u_pos h.size_pos h.upper),
    zero_mul,sub_pos] at hp

theorem Turn.full_block_den_pos (h : Turn T Y w D) :
    0 < (fullBlock (w,T w,Y w)).den (T w * Y w) := by
  rw [← safe4_block w _ h.size_pos h.upper]
  exact h.endpoint_safe4_pos

theorem FP_of_branch (h : Turn T Y w D) :
    chosen.x * T w * (1 + k (T w)) * Y w < 1 := h.full_pivot

end
end Domino.Motif.Eight
