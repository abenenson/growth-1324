module

public import Growth1324.Lower.Analytic.Turn.Graph.StationarySection

/-! # A uniform marker gain for the reduced slope -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {x y : Point}

/-- Positive denominators put the feedback term in increasing form. -/
theorem feedbackMono (hx : x ∈ domain) (hy : y ∈ domain) (h : x ≤ y) :
    part false F x * part true G x / (-part false G x) ≤
    part false F y * part true G y / (-part false G y) := by
  have a := domain_rect hx
  have b := domain_rect hy
  have neg : part false G y < 0 := (Gz_neg WideTime.path hy).trans (by norm_num)
  exact div_le_div₀ (mul_nonneg (ordered_remainder.Fz b) (Gs_nonneg b))
    (mul_le_mul (Fz_mono a b h) (Gs_mono a b h) (Gs_nonneg a) (ordered_remainder.Fz b))
    (neg_pos.mpr neg) (neg_le_neg (ordered_remainder.Gz a b h))

theorem slopeProduct (hx : x ∈ domain) (hy : y ∈ domain) (h : x ≤ y) :
    M x + 2 * chosen.ell * (T y * S y - T x * S x) ≤ M y := by
  exact Station.slopeGain (domain_rect hx) (domain_rect hy) h
    ((Gz_neg WideTime.path hy).trans (by norm_num))

/-- The upper clock controls the gain even when the lower clock is zero. -/
theorem slopeGain (hx : x ∈ domain) (hy : y ∈ domain) (h : x ≤ y) :
    M x + 2 * (T y * chosen.ell) * (S y - S x) ≤ M y := by
  have a : 0 ≤ chosen.ell := le_trans (by norm_num) ell_lower.le
  have b : 0 ≤ S x := hx.1.1
  have c : T x ≤ T y := h.2.1
  have d := mul_nonneg (mul_nonneg a b) (sub_nonneg.mpr c)
  linarith only [slopeProduct hx hy h,d]

theorem slopeGap (hx : x ∈ domain) (hy : y ∈ domain) (h : x ≤ y)
    (ht : tlo ≤ T y) (hs : 1/10^27 ≤ S y - S x) :
    M x + 20/10^29 < M y := by
  have a : 1/10 < T y * chosen.ell :=
    topTime.2.2.1.trans_le (mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) ell_lower.le))
  have b : 0 < 2 * (T y * chosen.ell) := mul_pos (by norm_num) (lt_trans (by norm_num) a)
  have c : 20/10^29 < 2 * (T y * chosen.ell) * (1/10^27) := by
    linarith only [a]
  exact lt_of_lt_of_le (add_lt_add_right (c.trans_le (mul_le_mul_of_nonneg_left hs b.le)) _)
    (Trajectory.slopeGain hx hy h)

end
end Domino.Motif.Eight.Trajectory
