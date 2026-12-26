module

public import Growth1324.Lower.Markers.Divisors.ObservedCoordinates

/-! # Bounds from the cut series, independent of the promoted anchor -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Finset Set Checker.Direct.Cuts
noncomputable section

variable {m : Menu} (f : Frozen m) {T Y : ℝ → ℝ} {w D s t : ℝ}

/-- One majorant at the endpoint, without a site, source, toll or anchor input. -/
def cutMass (w t : ℝ) := ∑' p, weighed allCount cutCount (chosen.marker w) t p

theorem Turn.state_range (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) (d : ℕ) (u : Forest) :
    (stateA (some d) true u s (T w)).val ∈ Icc 0 (cutMass w (T w)) := by
  have sum := h.endpoint_raw o (N := allCount) le_rfl (label_bound (some d) true u)
    (small_marker hs.1 hs.2)
  have top := h.endpoint_raw o (N := allCount) le_rfl (G := cutCount)
    (fun a ↦ (abs_of_nonneg (cut_range a).1).le) (small_marker h.pos.le le_rfl)
  change total allCount (labelObs (some d) true u) (T w) (chosen.marker s) ∈ _
  rw [total_of_raw sum.hasSum]
  have rawpos (p : Pair) : 0 ≤ raw allCount (T w) p :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h.size_pos.le _) (mass_pos _).le)
      (mass_pos _).le) (Nat.cast_nonneg _)
  constructor
  · apply tsum_nonneg
    intro p
    exact mul_nonneg (mul_nonneg (rawpos p) (v_range true u d p.1).1)
      (zero_le_one.trans (marker_mono hs.1 hs.2 p.2).1)
  apply hasSum_le _ sum.hasSum top.hasSum
  intro p
  obtain ⟨one,le⟩ := marker_mono hs.1 hs.2 p.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (v_range true u d p.1).2 (rawpos p))
    le (zero_le_one.trans one) (mul_nonneg (rawpos p) (cut_range _).1)

def tollMass : ℝ := ∑ d ∈ range 5, ∑ u ∈ (f.rates d).support, |(f.rates d).toll u|

/-- Signed sums need absolute tolls. This constructor also admits sharper
bounds proved separately for each supported state. -/
def rowBudget (U : ℕ → Forest → ℝ) :=
  ∑ d ∈ range 5, ∑ u ∈ (f.rates d).support, |(f.rates d).toll u| * U d u

theorem stateSum_le_rows (s t : ℝ) (U : ℕ → Forest → ℝ)
    (bound : ∀ d ∈ range 5, ∀ u ∈ (f.rates d).support,
      |(stateA (some d) true u s t).val| ≤ U d u) :
    |stateSum f s t| ≤ rowBudget f U := by
  simp only [stateSum,tollSum,smul_eq_mul,rowBudget]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound d hd u hu) (abs_nonneg _)

theorem Turn.stateSum_bound (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Icc 0 w) {U : ℝ} (hu : cutMass w (T w) ≤ U) :
    |stateSum f s (T w)| ≤ tollMass f * U := by
  have b := stateSum_le_rows f s (T w) (fun _ _ ↦ U) (by
    intro d _ u _
    have r := h.state_range o hs d u
    rw [abs_of_nonneg r.1]
    exact r.2.trans hu)
  simpa only [tollMass,rowBudget,sum_mul] using b

/-- Both error channels remain inspectable even when their sum vanishes. -/
structure ErrorBounds (s t : ℝ) (B : Six) (source offRoot : ℝ) : Prop where
  source_le : |sourceError f s t B| ≤ source
  offRoot_le : |siteRatio s t * stateSum f s t| ≤ offRoot
  encloses : betaV f t ∈ Icc (readBeta s t B - (source + offRoot))
    (readBeta s t B + (source + offRoot))

theorem Turn.enclose_state (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {B : Six} {ε M : ℝ}
    (src : |sourceError f s (T w) B| ≤ ε)
    (states : |stateSum f s (T w)| ≤ M) :
    ErrorBounds f s (T w) B ε (|siteRatio s (T w)| * M) := by
  have off : |siteRatio s (T w) * stateSum f s (T w)| ≤ |siteRatio s (T w)| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left states (abs_nonneg _)
  refine ⟨src,off,?_⟩
  have k := (abs_add_le _ _).trans (add_le_add src off)
  rw [← h.two_errors f o hs B,abs_le] at k
  constructor <;> linarith only [k.1,k.2]

/-- Input bounds concern only the four visible source coordinates and
the cut series at w. There is no solve for X and no division by the site divisor. -/
theorem Turn.enclose_cut (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {B E : Six} (src : VisibleBox B (weightedB₁ f s (T w)) E)
    {U : ℝ} (hu : cutMass w (T w) ≤ U) :
    ErrorBounds f s (T w) B (visibleBudget s (T w) E)
      (|siteRatio s (T w)| * (tollMass f * U)) :=
  h.enclose_state f o hs (src.bound _ _) (h.stateSum_bound f o (Ioo_subset_Icc_self hs) hu)

/-- Substituting the inferred state into the same slice reproduces the guess when the ratio is nonzero. -/
def inferredState (read guess ratio : ℝ) := (read - guess) / ratio

theorem circular_returns_guess (read guess : ℝ) {ratio : ℝ} (hr : ratio ≠ 0) :
    read - ratio * inferredState read guess ratio = guess := by
  rw [inferredState,mul_div_cancel₀ _ hr,sub_sub_cancel]

theorem Turn.circular_state_iff (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (nz : siteDiv (some 0) (T w) s ≠ 0) (guess : ℝ) :
    inferredState (readBeta s (T w) (weightedB₁ f s (T w))) guess (siteRatio s (T w)) =
      stateSum f s (T w) ↔ guess = betaV f (T w) := by
  have p : siteRatio s (T w) ≠ 0 := div_ne_zero nz (h.site_cs_pos hs).ne'
  rw [inferredState,div_eq_iff p,mul_comm,← h.weighted_residual f o hs,sub_right_inj]

end
end Domino.Motif.Eight
