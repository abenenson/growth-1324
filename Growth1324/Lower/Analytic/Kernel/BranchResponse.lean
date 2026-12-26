module

public import Growth1324.Lower.Analytic.Kernel.ResponseMap

/-! # The signed response on the stationary branch -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {m : Menu} (f : Frozen m) (b : ℝ) {T Y : ℝ → ℝ} {w D x : ℝ}

/-- The analytic variation system holds for the actual signed sums. -/
theorem Regular.variation (h : Regular T Y w) (hx : x ∈ Ioo 0 w) (sm : x ≤ 1)
    (hi : T x < 1/5) (safe : safeAt x (T x) (Y x)) :
    Variation x (T x) (lastSix x (T x)) (wholeSix x (T x))
      ((directSix f b x (T x)).scale (T x)⁻¹)
      (six allCount (fun _ ↦ 1) x (T x)) (six blueCount (fun _ ↦ 1) x (T x))
      (six blueCount chosen.blue x (T x))
      (six allCount (mark f b) x (T x)) (six blueCount (mark f b) x (T x))
      (six blueCount (inserted f b) x (T x))
      (total allCount (fun _ ↦ 1) (T x) (chosen.marker 0))
      (total allCount (mark f b) (T x) (chosen.marker 0)) := by
  have k := h.marked_blue f b hx hx.1.le le_rfl
  refine ⟨?_,h.red weight_one hx hx.1 le_rfl,h.blue hx hx.1.le le_rfl,
    h.weighted_list hx hx.1 le_rfl sm hi,h.red (weight_mark f b) hx hx.1 le_rfl,k,
    markedQ_eq (h.interior x hx).2.2.1 k (h.direct_eq f b hx hx.1 le_rfl sm hi)⟩
  rw [h.value hx,h.empty_value hx hi.le x]
  exact safe

/-- Stationary cancellation computes the marked sum from the direct source
alone. No marked unknown or root-site evaluation occurs on the right. -/
theorem Turn.map_pair (h : Turn T Y w D) (hx : x ∈ Ioo 0 w)
    (safe : safeAt x (T x) (Y x)) :
    HasSum (fun q ↦ T x ^ size q * reference q * mark f b q.1)
      (responseMap ((x,T x,Y x),pack (directSix f b x (T x)))) := by
  have sm := hx.2.le.trans h.small
  have hi := (h.regular.upper h.flat.continuousWithinAt hx).trans_le h.upper
  have k := h.regular.variation f b hx sm hi safe
  have t := k.kick
  rw [k.empty_shift,h.regular.empty_value hx hi.le x,h.regular.value hx] at t
  have u := h.regular.total_pair (weight_mark f b) hx (small_marker le_rfl hx.1.le)
  simp only [marker_zero,mul_one] at u
  have a := (Prod.mk.inj (Prod.mk.inj (h.stat x hx)).2).1
  rw [tilt_cancel (x := ((x,T x,Y x),pack (directSix f b x (T x))))
    hx.1 sm (h.interior x hx).2.2.1 hi.le safe a
    (v := (six allCount (mark f b) x (T x)).val)
    (b := total allCount (mark f b) (T x) (chosen.marker 0)) ?_]
  · exact u
  have e := k.dRed.value
  have j : chosen.J x (T x) (six blueCount (mark f b) x (T x)) -
      chosen.H x (T x) * (six allCount (mark f b) x (T x)).val =
      chosen.cs x (T x) * (total allCount (mark f b) (T x) (chosen.marker 0) -
        (six allCount (mark f b) x (T x)).val) := by
    linear_combination -e
  rw [j] at t
  exact t
/-- At a safe interior point with `p (T x) ≤ x`, the response map on the direct sources agrees with the red-root response. -/
theorem Turn.map_response (h : Turn T Y w D) (hx : x ∈ Ioo 0 w)
    (safe : safeAt x (T x) (Y x)) (hp : p (T x) ≤ x) :
    responseMap ((x,T x,Y x),pack (directSix f b x (T x))) = response f b (T x) := by
  have hi := (h.regular.upper h.flat.continuousWithinAt hx).le.trans h.upper
  exact (h.map_pair f b hx safe).unique (h.regular.response_pair f b hx hi hp)

/-- Only the six direct sources have to be supplied with left derivatives.
The total derivative of the marked response is determined by the branch slope. -/
def responseSlope (w t y D : ℝ) (P V : Packed) :=
  fderiv ℝ responseMap ((w,t,y),P) ((1,0,D),V)

theorem Turn.response_deriv (h : Turn T Y w D) {P : ℝ → Packed} {V : Packed}
    (dp : HasDerivWithinAt P V (Iio w) w) :
    HasDerivWithinAt (fun x ↦ responseMap ((x,T x,Y x),P x))
      (responseSlope w (T w) (Y w) D (P w) V) (Iio w) w := by
  have a := response_smooth (x := ((w,T w,Y w),P w)) h.pos h.small h.size_pos h.upper h.safe
  exact (a.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt_of_eq
    w (h.lift.prodMk dp) rfl

/-- Scalar chart and direct-source derivative criterion for the actual signed law.
The zero-marker equation was already used during stationary cancellation. -/
theorem Turn.heavy_direct (h : Turn T Y w D) {z : ℝ}
    (hz : 0 < z) (hb : b < f.baseline z (T w))
    {P : ℝ → Packed} {V : Packed}
    (eval : ∀ᶠ x in 𝓝[<] w, P x = pack (directSix f b x (T x)))
    (dp : HasDerivWithinAt P V (Iio w) w)
    (pos : 0 < responseSlope w (T w) (Y w) D (P w) V) :
    ¬ f.Small z := by
  refine h.regular.heavy_of_slope h.pos h.flat f hz hb _ ?_ (h.response_deriv dp) pos
  filter_upwards [h.near,eval] with x hx e
  rw [e]
  exact (h.map_pair f b hx.1 hx.2.2).tsum_eq.symm

end
end Domino.Motif.Eight
