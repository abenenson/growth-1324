module

public import Growth1324.Lower.Markers.Branch.DenominatorZero

/-! # Interior continuity, the two one-sided limits and first exit -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t a : ℝ}

theorem Regular.physicalK_continuousOn (h : Regular T Y w) :
    ContinuousOn (physicalK T Y) (Ioo 0 w) := by
  suffices c : ContinuousOn (fun r ↦ chosen.cs r (T r) * (baseValue (T r) - Y r))
      (Ioo 0 w) from c.congr (fun _ hs ↦ h.kernel hs)
  intro x hx
  obtain ⟨b,xb,bw⟩ := exists_between hx.2
  have hb : b ∈ Ioo 0 w := ⟨hx.1.trans xb,bw⟩
  have ct := (h.interior x hx).1.continuousAt
  have cy := (h.interior x hx).2.1.continuousAt
  have c : ContinuousOn baseValue (Icc 0 (T b)) := by
    refine continuousOn_tsum (f := fun p t ↦ t ^ size p * reference p)
      (fun _ ↦ by fun_prop) ((h.physical hb).unmarked hb.1.le (h.interior b hb).2.2.1.le) ?_
    intro p t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) (reference_nn p))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (reference_nn p)
  have cb := c.continuousAt (Icc_mem_nhds (h.interior x hx).2.2.1 (h.strict hx hb xb))
  have csx : ContinuousAt (fun r ↦ chosen.cs r (T r)) x :=
    (ct.const_mul _).mul ((continuousAt_const.div continuousAt_id hx.1.ne').const_add _)
  exact (csx.mul ((cb.comp ct).sub cy)).continuousWithinAt

/-- Continuity uses only the empty-coordinate denominator, including at size zero. -/
theorem safe4_continuousAt (z : Point) (lo : 0 ≤ z.2.1) (hi : z.2.1 ≤ 1/5) :
    ContinuousAt (fun y : Point ↦ safe4 y.1 y.2.1 y.2.2) z := by
  have ct : ContinuousAt (fun y : Point ↦ y.2.1) z := by fun_prop
  have cu : ContinuousAt (fun y : Point ↦ u y.2.1) z :=
    (u_smooth (t := fun y : Point ↦ y.2.1) (by fun_prop) lo hi).continuousAt
  have ne : simpleDen z.2.1 (u z.2.1) ≠ 0 := by
    rcases lo.eq_or_lt with e|e
    · simp [← e,simpleDen]
    exact (simple_u_pos e hi).ne'
  have cq : ContinuousAt (fun y : Point ↦
      simpleQ y.2.1 (u y.2.1) (lastEmpty y.2.1) (wholeEmpty y.2.1)) z := by
    unfold simpleQ
    refine ContinuousAt.div ?_ ?_ ne
    · unfold lastEmpty wholeEmpty
      fun_prop
    · unfold simpleDen
      fun_prop
  simp only [safe4,q0,coupled_expand,last_empty,whole_empty]
  exact (continuousAt_const.sub (ct.mul cq)).sub
    ((ct.mul (show ContinuousAt (fun y : Point ↦ y.2.2) z by fun_prop)).mul
      ((ct.mul (show ContinuousAt (fun y : Point ↦ lastEmpty y.2.1) z by
        unfold lastEmpty; fun_prop)).const_add _))

def branchMin (T Y : ℝ → ℝ) (s : ℝ) :=
  min (simpleDen (T s) (Y s)) (safe4 s (T s) (Y s))

theorem branchMin_limit {l : Filter ℝ} {z : Point}
    (h : Tendsto (fun s ↦ (s,T s,Y s)) l (𝓝 z))
    (lo : 0 ≤ z.2.1) (hi : z.2.1 ≤ 1/5) :
    Tendsto (branchMin T Y) l
      (𝓝 (min (simpleDen z.2.1 z.2.2) (safe4 z.1 z.2.1 z.2.2))) := by
  have c : ContinuousAt (fun y : Point ↦ simpleDen y.2.1 y.2.2) z := by
    unfold simpleDen
    fun_prop
  exact (c.tendsto.comp h).min ((safe4_continuousAt z lo hi).tendsto.comp h)

theorem branchMin_origin (h : Tendsto (fun s ↦ (s,T s,Y s)) (𝓝[>] 0) (𝓝 startPoint)) :
    Tendsto (branchMin T Y) (𝓝[>] 0) (𝓝 1) := by
  simpa only [startPoint,safe4,coupledDen,simpleDen,zero_mul,sub_zero,mul_one,min_self]
    using branchMin_limit h (by exact le_rfl) (by change (0 : ℝ) ≤ 1/5; norm_num)

/-- Compactness on a truncated interval gives a first exit, even when the
functions have unrelated values at zero. The left limit forces equality. -/
theorem first_branch_exit {f : ℝ → ℝ}
    (c : ContinuousOn f (Ioo 0 w)) (o : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hs : s ∈ Ioo 0 w) (bad : f s ≤ 0) :
    ∃ x ∈ Ioo 0 w, f x = 0 ∧ ∀ r ∈ Ioo 0 x, 0 < f r := by
  have ev : {r | 0 < f r} ∈ 𝓝[>] (0 : ℝ) := o.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨b,hb,hpos⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  have bs : b < s := lt_of_not_ge fun le ↦ bad.not_gt (hpos ⟨hs.1,le⟩)
  have sub : Icc b s ⊆ Ioo 0 w := Icc_subset_Ioo hb hs.2
  let S := {x ∈ Icc b s | f x ≤ 0}
  have cl : IsClosed S := isClosed_Icc.isClosed_le (c.mono sub) continuousOn_const
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset cl fun _ h ↦ h.1
  obtain ⟨x,hx,least⟩ := cp.exists_isLeast ⟨s,⟨bs.le,le_rfl⟩,bad⟩
  have before : ∀ r ∈ Ioo 0 x, 0 < f r := by
    intro r hr
    rcases le_total r b with rb|br
    · exact hpos ⟨hr.1,rb⟩
    exact lt_of_not_ge fun e ↦ hr.2.not_ge (least ⟨⟨br,hr.2.le.trans hx.1.2⟩,e⟩)
  have ix := sub hx.1
  have atx := c.continuousAt (Ioo_mem_nhds ix.1 ix.2)
  refine ⟨x,ix,le_antisymm hx.2 ?_,before⟩
  apply ge_of_tendsto (atx.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x)))
  filter_upwards [Ioo_mem_nhdsLT ix.1] with r hr
  exact (before r hr).le

end
end Domino.Motif.Eight
