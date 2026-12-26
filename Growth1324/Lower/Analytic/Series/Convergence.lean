module

public import Growth1324.Lower.Analytic.Series.ForestSeries
public import Mathlib.Data.Nat.Choose.Bounds

/-! # A convergence neighborhood for the actual series

The pure red bound on each forest absorbs the shuffle factor at size
weights `|t| ≤ 1/10` when the marker satisfies `|s| ≤ 1`. This gives a local sum independently of any
analytic branch proposed for its value.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Finset
noncomputable section

theorem shuffles_bound (p : Pair) : shuffles p ≤ (2 : ℝ) ^ size p := by
  have e : Nat.card (Shuffle (nodes p.1) (nodes p.2) (nodes p.2)) ≤ 2 ^ size p := by
    rw [Nat.card_eq_fintype_card, shuffle_card le_rfl]
    exact Nat.choose_le_two_pow _ _
  unfold shuffles multiplicity
  exact_mod_cast (Nat.card_le_card_of_injective _ Subtype.val_injective).trans e

def oneSide (s t : ℝ) (R : Forest) := t ^ nodes R * mass R * chosen.marker s R

variable {s t : ℝ}

theorem oneSide_nn (hs : 0 ≤ s) (ht : 0 ≤ t) (R : Forest) : 0 ≤ oneSide s t R := by
  exact mul_nonneg (mul_nonneg (pow_nonneg ht _) (mass_pos _).le)
    (zero_le_one.trans (marker_mono hs le_rfl R).1)

theorem pure_forest (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (oneSide s t) := by
  have k := converges ht ht' (start_pos nil) hs hs'
  have h : Summable (fun n ↦ ∑ R ∈ degree n, oneSide s t R) := by
    refine Summable.congr k fun n ↦ ?_
    rw [coefficient]
    refine sum_congr rfl fun R hR ↦ ?_
    rw [oneSide, (degree_iff _ _).mp hR]
  have a := oneSide_nn hs ht
  refine summable_of_sum_le (c := ∑' n, ∑ R ∈ degree n, oneSide s t R) a fun u ↦ ?_
  refine le_trans ?_ (h.sum_le_tsum (u.image nodes) fun _ _ ↦ sum_nonneg fun R _ ↦ a R)
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem nodes)]
  refine sum_le_sum fun n _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun R _ _ ↦ a R)
  exact fun R hR ↦ (degree_iff _ _).mpr (mem_filter.mp hR).2

theorem reflected_pure (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/5) :
    Summable (fun R : Forest ↦ oneSide s t R.mirror) := by
  exact (pure_forest hs hs' ht ht').comp_injective
    (show Function.Injective Forest.mirror from fun _ _ e ↦
      by simpa using congrArg Forest.mirror e)

theorem abs_marker (s : ℝ) (R : Forest) :
    |chosen.marker s R| ≤ chosen.marker |s| R := by
  induction R with
  | nil => simp [marker]
  | node c R _ ih =>
    rw [marker, marker, abs_mul]
    have l : |chosen.factor s c| ≤ chosen.factor |s| c := by
      unfold Weights.factor
      exact (abs_add_le _ _).trans_eq (by rw [abs_one, abs_mul, abs_of_pos (slope c)])
    exact mul_le_mul l ih (abs_nonneg _) ((abs_nonneg _).trans l)

theorem origin_estimate (s t : ℝ) (p : Pair) :
    ‖term p s t‖ ≤ oneSide 0 (2*|t|) p.1.mirror * oneSide |s| (2*|t|) p.2.mirror := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (reference_nn p)]
  unfold reference
  calc
    _ ≤ |t| ^ size p * ((2:ℝ) ^ size p * mass p.1.mirror * mass p.2.mirror) *
        chosen.marker |s| p.2.mirror :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (shuffles_bound p) (mass_pos _).le)
          (mass_pos _).le) (pow_nonneg (abs_nonneg _) _))
        (abs_marker _ _) (abs_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (mul_nonneg (mul_nonneg (by positivity) (mass_pos _).le) (mass_pos _).le))
    _ = _ := by
      simp only [oneSide, marker_zero, nodes_mirror, size, pow_add, mul_pow]
      ring

theorem origin_sum (hs : |s| ≤ 1) (ht : |t| ≤ 1/10) :
    Summable (fun p ↦ term p s t) := by
  have a : 0 ≤ 2*|t| := by positivity
  have b : 2*|t| ≤ 1/5 := by linarith
  have h := (reflected_pure le_rfl zero_le_one a b).mul_of_nonneg
    (reflected_pure (abs_nonneg _) hs a b)
    (fun _ ↦ oneSide_nn le_rfl a _) (fun _ ↦ oneSide_nn (abs_nonneg _) a _)
  exact h.of_norm_bounded (origin_estimate s t)

/-- Direct definition for testing a proposed branch near the origin. -/
def localValue (s t : ℝ) := ∑' p, term p s t

open Filter Topology Set in
theorem Regular.of_local {T Y : ℝ → ℝ} {w : ℝ} (ht : ContinuousAt T 0) (h0 : T 0 = 0)
    (ha : ∀ x ∈ Ioo 0 w, AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧ 0 < T x ∧ 0 < deriv T x)
    (eq : ∀ᶠ x in 𝓝[>] 0, Y x = localValue x (T x)) :
    Regular T Y w := by
  have a : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 1 :=
    (continuous_abs.tendsto _).eventually (gt_mem_nhds (by norm_num))
  have b : ∀ᶠ x in 𝓝 (0 : ℝ), |T x| < 1/10 :=
    ht.abs.tendsto.eventually (gt_mem_nhds (by norm_num [h0]))
  refine ⟨ha, ?_⟩
  filter_upwards [eq, (a.and b).filter_mono nhdsWithin_le_nhds] with x hx h
  rw [Physical, hx]
  exact (origin_sum h.1.le h.2.le).hasSum

end
end Domino.Motif.Eight
