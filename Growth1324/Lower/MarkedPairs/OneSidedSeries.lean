module

public import Growth1324.Lower.MarkedPairs.BranchIdentities
public import Growth1324.Lower.MarkedPairs.ScoredPaths
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # One-sided generating functions give the critical slopes

Only the endpoint and a sequence of interior evaluations are needed.
The quotient is taken after summing. No derivative is passed through
an infinite sum at the boundary.
-/
@[expose] public section
namespace Domino.Motif
open Filter Topology Transfer
noncomputable section

structure Curve where
  T : ℝ → ℝ
  w : ℝ
  y : ℕ → ℝ
  below : ∀ r, y r < w
  approach : Tendsto y atTop (𝓝[<] w)
  pos : 0 < T w
  nn : ∀ r, 0 ≤ T (y r)
  upper : ∀ r, T (y r) ≤ T w
  flat : HasDerivWithinAt T 0 (Set.Iio w) w

variable (c : Curve)

def Curve.q (r : ℕ) := c.T (c.y r) / c.T c.w
def Curve.s (r : ℕ) := (c.w - c.y r)⁻¹

theorem Curve.stationary :
    Tendsto (fun r ↦ c.s r * (1-c.q r)) atTop (𝓝 0) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp :
    c.w ∉ Set.Iio c.w)).mp c.flat
  have e := (h.comp c.approach).div_const (c.T c.w)
  rw [zero_div] at e
  refine e.congr' (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [Function.comp_apply,slope_def_field,Curve.q,Curve.s,
    ← neg_sub c.w (c.y r), div_neg]
  have := c.pos
  have hn := sub_pos.mpr (c.below r)
  field_simp
  ring

variable {ι : Type} {n : ι → ℕ} {w : ι → ℝ}

/-- A marked series with coefficients `w i * mark i` and exponents `n i`.
The witnessing function can be the closed expression for a marked source. -/
structure Series (c : Curve) (n : ι → ℕ) (w mark : ι → ℝ) (D : ℝ) where
  f : ℝ → ℝ
  endpoint : HasSum (fun i ↦ c.T c.w ^ n i * w i * mark i) (f c.w)
  interior : ∀ r, HasSum (fun i ↦ c.T (c.y r) ^ n i * w i * mark i) (f (c.y r))
  deriv : HasDerivWithinAt f D (Set.Iio c.w) c.w

def Curve.reference (n : ι → ℕ) (w : ι → ℝ) (i : ι) := c.T c.w ^ n i * w i

theorem Series.slope {c : Curve} {u : ι → ℝ} {D : ℝ} (e : Series c n w u D) :
    Slope n (c.reference n w) c.q c.s u D := by
  have sum (r : ℕ) : HasSum
      (fun i ↦ c.reference n w i * (u i * (1-c.q r ^ n i))) (e.f c.w - e.f (c.y r)) := by
    convert e.endpoint.sub (e.interior r) using 1
    funext i
    rw [Curve.reference,Curve.q,div_pow]
    have := c.pos
    field_simp
  refine ⟨fun r ↦ (sum r).summable,?_⟩
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp :
    c.w ∉ Set.Iio c.w)).mp e.deriv
  refine (h.comp c.approach).congr' (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [Function.comp_apply,slope_def_field,(sum r).tsum_eq,Curve.s,
    ← neg_sub c.w (c.y r),← neg_sub (e.f c.w) (e.f (c.y r)),neg_div_neg_eq,div_eq_inv_mul]

/-- The data needed outside the generating function evaluation. -/
structure Trial (g : ℝ) (n : ι → ℕ) (μ : ι → ℝ) where
  d : ℕ
  K : ℕ
  tag : ι → Fin d → ℕ
  cap : ∀ i j, tag i j < K * max 1 (n i)
  groups : ∀ m a (u : Finset ι), (∀ i ∈ u, n i = m ∧ tag i = a) →
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ t : ℕ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
        Nonempty (Block g⁻¹ (∑ i ∈ u, μ i) B C k r t)

end
end Domino.Motif

namespace Domino
open Motif
noncomputable section

/-- A change of weights at a stationary parameter. The reference series
and the finite trial use weights related by the exponential factor in `trialWeight`. -/
structure C17Certificate (g : ℝ) where
  positive : 0 < g
  curve : Curve
  Object : Type
  size : Object → ℕ
  coeff : Object → ℝ
  nn : ∀ i, 0 ≤ coeff i
  slope : ℝ
  pos : 0 < slope
  total : Series curve size coeff (fun i ↦ (size i:ℝ)) slope
  l : ℕ
  base : ℝ
  cost : Fin l → ℝ
  density : Fin l → ℝ
  mark : Fin l → Object → ℝ
  laws : ∀ a, Series curve size coeff (mark a) (density a * slope)
  test : 0 < base + ∑ a, cost a * density a
  trial : Trial g size (trialWeight size (curve.reference size coeff) base cost mark)

def C17Certificate.scored {g : ℝ} (h : C17Certificate g) : ScoredCertificate g where
  positive := h.positive
  Object := h.Object
  n := h.size
  w := h.curve.reference h.size h.coeff
  nn i := mul_nonneg (pow_nonneg h.curve.pos.le _) (h.nn i)
  q := h.curve.q
  s := h.curve.s
  qn r := div_nonneg (h.curve.nn r) h.curve.pos.le
  qu r := (div_le_one h.curve.pos).mpr (h.curve.upper r)
  sn r := inv_nonneg.mpr (sub_nonneg.mpr (h.curve.below r).le)
  stationary := h.curve.stationary
  N := h.slope
  pos := h.pos
  total := h.total.slope
  l := h.l
  c := h.base
  cost := h.cost
  density := h.density
  mark := h.mark
  laws a := (h.laws a).slope
  test := h.test
  d := h.trial.d
  K := h.trial.K
  tag := h.trial.tag
  cap := h.trial.cap
  groups := h.trial.groups

/-- A marked witness certifies the ordinary growth lower bound at its target. -/
theorem C17Certificate.soundness {target : ℝ} (cert : C17Certificate target) :
    target ≤ stanleyWilf1324 := by
  exact scored_soundness cert.scored

theorem c17_soundness {g : ℝ} (h : C17Certificate g) : g ≤ stanleyWilf1324 :=
  h.soundness

end
end Domino
