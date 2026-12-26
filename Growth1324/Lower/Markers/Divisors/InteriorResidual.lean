module

public import Growth1324.Lower.Markers.Divisors.WeightedChannel

/-! # Residual at an arbitrary interior marker at the exact endpoint size -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Finset Set Checker.Direct.Cuts
noncomputable section

variable {m : Menu} (f : Frozen m) {T Y : ℝ → ℝ} {w D s t : ℝ}

def stateSum (s t : ℝ) : ℝ :=
  tollSum f fun d u ↦ (stateA (some d) true u s t).val

def siteRatio (s t : ℝ) : ℝ := siteDiv (some 0) t s / chosen.cs s t

def sourceError (s t : ℝ) (B : Six) : ℝ :=
  readMap s t (pack B - pack (weightedB₁ f s t))

theorem Turn.site_cs_pos (h : Turn T Y w D) (hs : s ∈ Ioo 0 w) :
    0 < chosen.cs s (T w) :=
  mul_pos (mul_pos x_pos h.size_pos) (by have := hs.1; positivity)

theorem Turn.slice_residual (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (d : ℕ) (u : Forest) (hu : u ≠ nil) :
    readMap s (T w) (pack (sliceB s (T w) d u)) =
      anchored (some d) true u (T w) +
        siteRatio s (T w) * (stateA (some d) true u s (T w)).val := by
  cases u with
  | nil => exact (hu rfl).elim
  | node c a =>
    have p := h.site_pivots o (hs.2.le.trans h.small) (some d)
    have e := (siteBlock (some d) (T w) s).residual p (h.end_red o hs _ true (node c a))
      (h.end_transfer o hs _ a c)
    change chosen.J s (T w) ((siteBlock (some 0) (T w) s).solve (sliceB s (T w) d (node c a)) 0)
        - chosen.cs s (T w) * anchored (some d) true (node c a) (T w) =
      siteDiv (some 0) (T w) s * (stateA (some d) true (node c a) s (T w)).val at e
    rw [readMap_apply]
    change readBeta s (T w) (sliceB s (T w) d (node c a)) = _
    rw [readBeta,siteRatio,div_mul_eq_mul_div₀,div_eq_iff (h.site_cs_pos hs).ne',
      add_mul,div_mul_cancel₀ _ (h.site_cs_pos hs).ne']
    linear_combination e

theorem Turn.weighted_residual (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) :
    readBeta s (T w) (weightedB₁ f s (T w)) - betaV f (T w) =
      siteRatio s (T w) * stateSum f s (T w) := by
  rw [sub_eq_iff_eq_add',weightedB₁,← readMap_apply,toll_map,
    toll_congr f (h.slice_residual o hs)]
  simp only [betaV,stateSum,tollSum,smul_eq_mul,mul_add,sum_add_distrib,mul_sum,
    mul_left_comm (siteRatio s (T w))]
/-- At an interior marker the read error splits into a source error and a site ratio times the state sum. -/
theorem Turn.two_errors (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (B : Six) :
    readBeta s (T w) B - betaV f (T w) =
      sourceError f s (T w) B + siteRatio s (T w) * stateSum f s (T w) := by
  rw [← h.weighted_residual f o hs,sourceError,map_sub,readMap_apply,readMap_apply]
  exact (sub_add_sub_cancel _ _ _).symm

theorem Turn.slice_exact_iff (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) :
    readBeta s (T w) (weightedB₁ f s (T w)) = betaV f (T w) ↔
      siteDiv (some 0) (T w) s = 0 ∨ stateSum f s (T w) = 0 := by
  rw [← sub_eq_zero,h.weighted_residual f o hs,mul_eq_zero,siteRatio,div_eq_zero_iff]
  simp only [(h.site_cs_pos hs).ne',or_false]

theorem Turn.other_source_at_zero (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (hz : siteDiv (some 0) (T w) s = 0) (a : ℝ) :
    readBeta s (T w) (weightedB₁ f a (T w)) = betaV f (T w) ↔
      pack (weightedB₁ f a (T w)) - pack (weightedB₁ f s (T w)) ∈
        LinearMap.ker (readMap s (T w)) := by
  rw [← sub_eq_zero,h.two_errors f o hs,siteRatio,hz,zero_div,zero_mul,add_zero]
  rfl

end
end Domino.Motif.Eight
