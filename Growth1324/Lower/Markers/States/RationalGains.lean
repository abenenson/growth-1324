module

public import Growth1324.Lower.Markers.States.VisibleOrder
public import Growth1324.Lower.Markers.States.RedZeroPin
public import Growth1324.Lower.Markers.States.SecondDivisor

/-! # Rational gains at three slices, and the tightened real bracket

The fixed slices are `19/100`, `7/20` and `487/1000`. We first bound gains and use exact sources at
those slices. Source error enters later and separately. -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t : ℝ}

/-- At or below the red zero the gain is at most a number that depends on the marker only. -/
theorem Turn.gain_low (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (le : s ≤ p (T w)) : siteRatio s (T w) ≤ -(s/(chosen.x*(1+s))) := by
  rw [siteRatio,div_le_iff₀ (h.site_cs_pos hs),neg_mul,cs_unit hs.1]
  exact h.below_red o hs le (some 0)

theorem cs_le (hs : 0 < s) {t₁ : ℝ} (ht : t ≤ t₁) :
    chosen.cs s t ≤ chosen.x*t₁*(1+1/s) := by
  have q : 0 ≤ 1+1/s := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht x_pos.le) q

theorem le_cs (hs : 0 < s) {t₀ : ℝ} (ht : t₀ ≤ t) :
    chosen.x*t₀*(1+1/s) ≤ chosen.cs s t := by
  have q : 0 ≤ 1+1/s := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht x_pos.le) q

end
end Domino.Motif.Eight

namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {f : ℝ → Point} {w D : ℝ}

/-- At `19/100` the estimate `-38000/172907` from `Turn.gain_low` is rounded up to `-219/1000`. -/
theorem FirstCrossing.gain_low (h : FirstCrossing f w D) :
    siteRatio (19/100) (size8 f w) ≤ -(219/1000) := by
  have a := h.turn.gain_low h.off h.left_mem h.left_pin.le
  have n : 219/1000 ≤ (19/100)/(chosen.x*(1+19/100)) := by norm_num [chosen]
  linarith only [a,n]

/-- Lower side at `19/100`. The secant weights need this side. -/
theorem FirstCrossing.gain_low_floor (h : FirstCrossing f w D) :
    -(9/25) ≤ siteRatio (19/100) (size8 f w) := by
  rw [siteRatio,le_div_iff₀ (h.turn.site_cs_pos h.left_mem)]
  have a := h.low_floor
  have b := le_cs (s := 19/100) (by norm_num) h.numbers.2.2.1
  have n : 4/5 ≤ chosen.x*(177/1000)*(1+1/(19/100)) := by norm_num [chosen]
  linarith only [a,b,n]

theorem FirstCrossing.gain_near (h : FirstCrossing f w D) :
    1/50 ≤ siteRatio (7/20) (size8 f w) := by
  rw [siteRatio,le_div_iff₀ (h.turn.site_cs_pos (h.right_inside h.near_mem))]
  have a := h.near_floor h.near_mem
  have b := cs_le (s := 7/20) (by norm_num) h.numbers.2.2.2
  have n : chosen.x*(178/1000)*(1+1/(7/20)) ≤ 1/2 := by norm_num [chosen]
  linarith only [a,b,n]

theorem FirstCrossing.gain_far (h : FirstCrossing f w D) :
    6/25 ≤ siteRatio (487/1000) (size8 f w) := by
  rw [siteRatio,le_div_iff₀ (h.turn.site_cs_pos (h.right_inside h.far_mem))]
  have a := h.far_floor
  have b := cs_le (s := 487/1000) (by norm_num) h.numbers.2.2.2
  have n : chosen.x*(178/1000)*(1+1/(487/1000)) ≤ 2/5 := by norm_num [chosen]
  linarith only [a,b,n]

/-! ## The bracket with exact sources -/

variable {m : Menu} (g : Frozen m)

/-- The read of the exact weighted source at a slice. -/
def exactRead (g : Frozen m) (s t : ℝ) : ℝ := readBeta s t (weightedB₁ g s t)

/-- `Turn.betaV_box`, with every sign premise discharged at the first crossing. -/
theorem FirstCrossing.beta_box (h : FirstCrossing f w D) {r : ℝ} (hr : r ∈ Ico (7/20) w)
    {B C : Six} (u : SeenLE B (weightedB₁ g (19/100) (size8 f w)))
    (v : SeenLE (weightedB₁ g r (size8 f w)) C) :
    betaV g (size8 f w) ∈
      Icc (readBeta (19/100) (size8 f w) B) (readBeta r (size8 f w) C) :=
  h.turn.betaV_box g h.off h.left_mem (h.right_inside hr) h.left_sign (h.right hr) u v

theorem FirstCrossing.exact_box (h : FirstCrossing f w D) {r : ℝ} (hr : r ∈ Ico (7/20) w) :
    betaV g (size8 f w) ∈
      Icc (exactRead g (19/100) (size8 f w)) (exactRead g r (size8 f w)) :=
  h.beta_box g hr (SeenLE.refl _) (SeenLE.refl _)

/-- Lower bound on `betaV` from the inequality `exactRead ≤ 0.781 * betaV` at `19/100`. -/
theorem FirstCrossing.beta_low (h : FirstCrossing f w D) :
    1000*exactRead g (19/100) (size8 f w) ≤ 781*betaV g (size8 f w) := by
  have a := h.turn.betaV_low g h.off h.left_mem h.gain_low (by norm_num)
  unfold exactRead
  linarith only [a]

/-- Upper bound on `betaV` from the inequality `1.02 * betaV ≤ exactRead` at `7/20`. -/
theorem FirstCrossing.beta_near (h : FirstCrossing f w D) :
    51*betaV g (size8 f w) ≤ 50*exactRead g (7/20) (size8 f w) := by
  have a := h.turn.betaV_high g h.off (h.right_inside h.near_mem) h.gain_near (by norm_num)
  unfold exactRead
  linarith only [a]

/-- Upper bound on `betaV` from the inequality `1.24 * betaV ≤ exactRead` at `487/1000`. -/
theorem FirstCrossing.beta_far (h : FirstCrossing f w D) :
    31*betaV g (size8 f w) ≤ 25*exactRead g (487/1000) (size8 f w) := by
  have a := h.turn.betaV_high g h.off (h.right_inside h.far_mem) h.gain_far (by norm_num)
  unfold exactRead
  linarith only [a]

/-- Secant through `19/100` and `7/20`. -/
theorem FirstCrossing.beta_secant_near (h : FirstCrossing f w D) :
    19*betaV g (size8 f w) ≤
      exactRead g (19/100) (size8 f w) + 18*exactRead g (7/20) (size8 f w) := by
  have a := h.turn.betaV_secant g h.off h.left_mem (h.right_inside h.near_mem) (by norm_num)
    h.gain_low_floor (by norm_num) h.gain_near (by norm_num)
  unfold exactRead
  linarith only [a]

/-- Secant through `19/100` and `487/1000`. -/
theorem FirstCrossing.beta_secant_far (h : FirstCrossing f w D) :
    5*betaV g (size8 f w) ≤
      2*exactRead g (19/100) (size8 f w) + 3*exactRead g (487/1000) (size8 f w) := by
  have a := h.turn.betaV_secant g h.off h.left_mem (h.right_inside h.far_mem) (by norm_num)
    h.gain_low_floor (by norm_num) h.gain_far (by norm_num)
  unfold exactRead
  linarith only [a]

/-- Candidate sources with stated budgets. Nothing is absorbed into the gains. -/
theorem FirstCrossing.beta_secant_sources (h : FirstCrossing f w D) {B C : Six} {ε η : ℝ}
    (x : |sourceError g (19/100) (size8 f w) B| ≤ ε)
    (y : |sourceError g (7/20) (size8 f w) C| ≤ η) :
    19*betaV g (size8 f w) ≤
      (readBeta (19/100) (size8 f w) B+ε) + 18*(readBeta (7/20) (size8 f w) C+η) := by
  have a := h.turn.betaV_secant_sources g h.off h.left_mem (h.right_inside h.near_mem)
    (by norm_num) h.gain_low_floor (by norm_num) h.gain_near (by norm_num) x y
  linarith only [a]

end
end Domino.Motif.Eight.Trajectory
