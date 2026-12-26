module

public import Growth1324.Lower.Markers.States.StateBounds
public import Growth1324.Lower.Markers.Branch.RectangleContinuation

/-! # An anchor-free upper bound from the positive endpoint divisor -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

def cutRead (z : Point) (b : ℝ) :=
  let m := frozenBlock (some 0) z
  m.rhs z.1 (fullW z) b / m.divisor z.1

/-- Keep the evaluation marker fixed. Rewrite the point once, before
expanding the frozen block in either the numerator or the denominator. -/
theorem Turn.cut_center_limit (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    Tendsto (fun x ↦ (six allCount cutCount x (T x)).val) (𝓝[<] w)
      (𝓝 (cutRead (w,T w,Y w) (cutAnchor (T w)))) := by
  let eval : Point → ℝ := fun z ↦
    (frozenBlock (some 0) z).rhs w (fullW z) (cutAnchor (T w)) /
      (frozenBlock (some 0) z).divisor w
  have lim : Tendsto (fun x ↦ (six allCount cutCount x (T x)).val) (𝓝[<] w)
      (𝓝 (eval (tangent w (T w) (Y w) D w))) := (h.cut_pair o).limit
  rw [tangent_center] at lim
  exact lim

/-- Identify the endpoint sum itself. A left limit alone does not justify
replacing a series by its value at the boundary. -/
theorem Turn.cut_mass_eq (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    cutMass w (T w) = cutRead (w,T w,Y w) (cutAnchor (T w)) := by
  have rawSum := h.endpoint_raw o (N := allCount) le_rfl (G := cutCount)
    (fun a ↦ (abs_of_nonneg (cut_range a).1).le) (small_marker h.pos.le le_rfl)
  have v : HasSum (fun p ↦ term p w (T w) * cutCount p.1)
      (cutRead (w,T w,Y w) (cutAnchor (T w))) := by
    refine endpoint_sum (f := fun x p ↦ term p x (T x)*cutCount p.1)
      (fun p ↦ mul_nonneg (term_range p h.pos.le le_rfl h.size_pos.le le_rfl).1
        (cut_range p.1).1) ?_ (h.cut_center_limit o) ?_
    · intro p
      exact ((((h.flat.continuousWithinAt.tendsto.pow _).mul_const _).mul
        ((marker_cont p.2.mirror).continuousWithinAt.tendsto))).mul_const _
    filter_upwards [h.near] with x hx
    constructor
    · apply (h.regular.total_pair (cut_weight cut_range) hx.1
        (small_marker hx.1.1.le le_rfl)).congr_fun
      intro p
      unfold term
      ring
    intro p
    have e := term_range p hx.1.1.le hx.1.2.le (h.interior x hx.1).2.2.1.le
      (h.regular.upper h.flat.continuousWithinAt hx.1).le
    exact ⟨mul_nonneg e.1 (cut_range _).1,mul_le_mul_of_nonneg_right e.2 (cut_range _).1⟩
  unfold cutMass
  rw [← total_of_raw rawSum.hasSum]
  apply HasSum.tsum_eq
  apply slice_sum cutCount (T w)
  exact v.congr_fun fun _ ↦ mul_right_comm _ _ _

theorem Turn.cut_envelope (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (positive : 0 < (frozenBlock (some 0) (w,T w,Y w)).divisor w) :
    cutMass w (T w) ≤ cutRead (w,T w,Y w) 0 := by
  have b : 0 ≤ cutAnchor (T w) :=
    tsum_nonneg fun p ↦ mul_nonneg (mul_nonneg (pow_nonneg h.size_pos.le _)
      (reference_nn p)) (cut_range _).1
  have c : 0 < chosen.cs w (T w) :=
    mul_pos (mul_pos x_pos h.size_pos) (by have := h.pos; positivity)
  rw [h.cut_mass_eq o]
  apply div_le_div_of_nonneg_right _ positive.le
  unfold Block.rhs
  rw [mul_zero,sub_zero]
  exact sub_le_self _ (mul_nonneg c.le b)

namespace Trajectory

variable {m : Menu} (f : Frozen m)

theorem actual_cut_envelope :
    cutMass actual.marker actual.point.2.1 ≤ cutRead actual.point 0 :=
  rebuilt_turn.cut_envelope actual.cert.off
    (lt_trans (by norm_num : (0:ℝ) < 9/100) (BlockDiv.ranges actual.cert.widePoint 0).1)

/-- Uniform in s. The majorant needs neither a zero bracket nor estimates
of the promoted anchors or their source. -/
theorem actual_weighted_bound (hs : s ∈ Icc 0 actual.marker) :
    |stateSum f s actual.point.2.1| ≤ tollMass f * cutRead actual.point 0 :=
  rebuilt_turn.stateSum_bound f actual.cert.off hs actual_cut_envelope
/-- At an interior marker, combine the visible source box with the weighted state bound to control both errors. -/
theorem actual_enclosure (hs : s ∈ Ioo 0 actual.marker) {B E : Six}
    (src : VisibleBox B (weightedB₁ f s actual.point.2.1) E) :
    ErrorBounds f s actual.point.2.1 B (visibleBudget s actual.point.2.1 E)
      (|siteRatio s actual.point.2.1| * (tollMass f * cutRead actual.point 0)) :=
  rebuilt_turn.enclose_cut f actual.cert.off hs src actual_cut_envelope

theorem exact_source_zero (s t : ℝ) :
    |sourceError f s t (weightedB₁ f s t)| ≤ 0 := by
  apply le_of_eq
  rw [sourceError,sub_self,map_zero,abs_zero]

theorem actual_exact_source (hs : s ∈ Ioo 0 actual.marker) :
    ErrorBounds f s actual.point.2.1 (weightedB₁ f s actual.point.2.1) 0
      (|siteRatio s actual.point.2.1| * (tollMass f * cutRead actual.point 0)) :=
  rebuilt_turn.enclose_state f actual.cert.off hs (exact_source_zero f s actual.point.2.1)
    (actual_weighted_bound f (Ioo_subset_Icc_self hs))

end Trajectory
end
end Domino.Motif.Eight
