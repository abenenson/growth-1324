module

public import Growth1324.Lower.Analytic.Endpoint.SignedExpansion
public import Growth1324.Lower.Analytic.Crossing.TwoRateRow

/-! # Signed rate enclosures and a strict test at the reciprocal target -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

open Finset
variable {m : Menu} (f : Frozen m)
variable {T Y : ℝ → ℝ} {w D : ℝ}

def reciprocal8 : ℝ := 1000000/11000001

def beta8 (t : ℝ) := f.baseline reciprocal8 t - 1/10^8

theorem beta8_strict (t : ℝ) : beta8 f t < f.baseline reciprocal8 t := by
  exact sub_lt_self _ (by norm_num)

/-- Signed derivatives pay their own interval errors. No independence or sign
assumption is made on the two events in a row. -/
theorem Turn.slope_floor (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hw : w < 1)
    (L : ℕ → Forest → ℝ) (K : ℝ)
    (rows : ∀ d u, Listed f d u →
      let v := fun c ↦ deriv (itemAlong (tangent w (T w) (Y w) D) c u d) w
      L d u ≤ (f.rates d).toll u * v true + (f.rates d).adjust u * v false)
    (head : K ≤ deriv (knownAlong f (beta8 f (T w)) (tangent w (T w) (Y w) D)) w) :
    (∑ d ∈ range 5, ∑ u ∈ (f.rates d).support, L d u) + K ≤
      endpointSlope f (beta8 f (T w)) w (T w) (Y w) D := by
  rw [h.signed_slope f _ o hw]
  exact add_le_add (sum_le_sum fun d hd ↦ sum_le_sum fun u hu ↦ rows d u ⟨hd,hu⟩) head

/-- The target debit is paid before the signed test. -/
theorem Turn.strict_test (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hw : w < 1)
    (L : ℕ → Forest → ℝ) (K : ℝ)
    (rows : ∀ d u, Listed f d u →
      let v := fun c ↦ deriv (itemAlong (tangent w (T w) (Y w) D) c u d) w
      L d u ≤ (f.rates d).toll u * v true + (f.rates d).adjust u * v false)
    (head : K ≤ deriv (knownAlong f (beta8 f (T w)) (tangent w (T w) (Y w) D)) w)
    (paid : 0 < (∑ d ∈ range 5, ∑ u ∈ (f.rates d).support, L d u) + K) :
    ¬ f.Small reciprocal8 := by
  exact h.heavy_frozen f _ o (by norm_num [reciprocal8]) (beta8_strict f _)
    (paid.trans_le (h.slope_floor f o hw L K rows head))

end
end Domino.Motif.Eight
