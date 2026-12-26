module

public import Growth1324.Lower.Analytic.Endpoint.RootIsolation

/-! # Zero-marker recovery and isolation of a simple endpoint site -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D l r : ℝ}

/-- Recover the endpoint anchor from the scalar data on the stationary branch. -/
theorem Turn.base_formula (h : Turn T Y w D) :
    baseValue (T w) = Y w + kernel8 (w,T w,Y w) / chosen.cs w (T w) := by
  have k := kernel8_smooth (x := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have lhs := k.1.continuousAt.tendsto.comp h.lift.continuousWithinAt.tendsto
  have idw : ContinuousWithinAt (fun x : ℝ ↦ x) (Iio w) w := continuousWithinAt_id
  have csw : ContinuousWithinAt (fun x ↦ chosen.cs x (T x)) (Iio w) w :=
    (h.flat.continuousWithinAt.const_mul _).mul
      ((continuousWithinAt_const.div idw h.pos.ne').const_add _)
  have rhs := (csw.mul (h.left_base.sub h.slope.continuousWithinAt)).tendsto
  have eq : kernel8 (w,T w,Y w) = chosen.cs w (T w) * (baseValue (T w)-Y w) := by
    refine tendsto_nhds_unique lhs (rhs.congr' ?_)
    filter_upwards [h.near,h.kernel_eq] with x hx he
    exact ((he.trans (h.regular.kernel hx.1))).symm
  have pos : 0 < chosen.cs w (T w) :=
    mul_pos (mul_pos x_pos h.size_pos) (by have := h.pos; positivity)
  rw [eq,mul_div_cancel_left₀ _ pos.ne']
  ring

/-- The site is a zero of the actual endpoint divisor. Its derivative is nonzero,
so both anchor cancellation and the divided derivative recurrence apply. -/
theorem Turn.isolate_site (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (k : Option ℕ) (hl : 0 < l) (lr : l ≤ r) (hr : r < w)
    (piv : ∀ s ∈ Icc l r, (siteBlock k (T w) s).Pivots)
    (rise : ∀ s ∈ Ioo l r, 0 < deriv (siteDiv k (T w)) s)
    (low : siteDiv k (T w) l < 0) (high : 0 < siteDiv k (T w) r) :
    ∃ s ∈ Ioo l r, siteDiv k (T w) s = 0 ∧ deriv (siteDiv k (T w)) s ≠ 0 ∧
      (∀ u ∈ Icc l r, siteDiv k (T w) u = 0 → u = s) ∧
      ∀ a c, anchored k true (node c a) (T w) =
        chosen.J s (T w) ((siteBlock k (T w) s).solve (sourceVector k a c s (T w)) 0) /
          chosen.cs s (T w) := by
  have sub (s : ℝ) (hs : s ∈ Icc l r) : s ∈ Ioo 0 w :=
    ⟨hl.trans_le hs.1,hs.2.trans_lt hr⟩
  have ct : ContinuousOn (siteDiv k (T w)) (Icc l r) := by
    intro s hs
    have j := h.end_block o (sub s hs) k
    have d : AnalyticAt ℝ (siteDiv k (T w)) s :=
      (redDiv_analytic (T w) (sub s hs).1).sub (analytic_J (j.solve (piv s hs) zeroSix 1) (T w))
    exact d.continuousAt.continuousWithinAt
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc lr ct
    (show 0 ∈ Icc (siteDiv k (T w) l) (siteDiv k (T w) r) from ⟨low.le,high.le⟩)
  have lt : s ∈ Ioo l r := by
    refine ⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩
    · exact fun a ↦ low.ne ((congrArg (siteDiv k (T w)) a).trans e)
    exact fun a ↦ high.ne (e.symm.trans (congrArg (siteDiv k (T w)) a))
  have mono := strictMonoOn_of_deriv_pos (convex_Icc _ _) ct (by rwa [interior_Icc])
  exact ⟨s,lt,e,(rise s lt).ne',fun u hu he ↦ mono.injOn hu hs (he.trans e.symm),
    fun a c ↦ h.end_cancel o (sub s hs) k a c (piv s hs) e⟩

end
end Domino.Motif.Eight
