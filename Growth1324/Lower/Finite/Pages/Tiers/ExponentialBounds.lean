module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Diagonal rational bounds for the exponential on a short interval

One quotient has a nonnegative derivative. Odd orders give upper bounds
for `exp u`, and order four gives an upper bound for `exp (-u)`. The
numerators are kept as polynomials of degree at most five with explicit
coefficients.
-/
@[expose] public section
namespace Domino.Tier
noncomputable section
open Set

/-- With `M > 0` and `N 0 = M 0`, a nonnegative derivative of `(N/M) * exp (-σ u)` gives `N/M ≥ exp (σ u)` on `[0,h]`. -/
theorem hull {N M N' M' : ℝ → ℝ} {σ h u : ℝ}
    (dN : ∀ u, HasDerivAt N (N' u) u) (dM : ∀ u, HasDerivAt M (M' u) u)
    (pos : ∀ u ∈ Icc 0 h, 0 < M u)
    (gap : ∀ u ∈ Icc 0 h, 0 ≤ N' u * M u - N u * M' u - σ * (N u * M u))
    (start : N 0 = M 0) (hu : u ∈ Icc 0 h) :
    M u * Real.exp (σ * u) ≤ N u := by
  let F : ℝ → ℝ := fun u ↦ N u * Real.exp (-σ * u) / M u
  have d (u : ℝ) (hu : u ∈ Icc 0 h) :
      HasDerivAt F (((N' u * Real.exp (-σ * u) + N u * (Real.exp (-σ * u) * (-σ * 1))) * M u -
        N u * Real.exp (-σ * u) * M' u) / M u ^ 2) u :=
    ((dN u).mul (((hasDerivAt_id' u).const_mul (-σ)).exp)).div (dM u) (pos u hu).ne'
  have mono : MonotoneOn F (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun u hu ↦ (d u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu' := interior_subset hu
    rw [(d u hu').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have e : (N' u * Real.exp (-σ * u) + N u * (Real.exp (-σ * u) * (-σ * 1))) * M u -
        N u * Real.exp (-σ * u) * M' u =
        Real.exp (-σ * u) * (N' u * M u - N u * M' u - σ * (N u * M u)) := by ring
    rw [e]
    exact mul_nonneg (Real.exp_pos _).le (gap u hu')
  have z : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, hu.1.trans hu.2⟩
  have m : F 0 ≤ F u := mono z hu hu.1
  have one : F 0 = 1 := by
    change N 0 * Real.exp (-σ * 0) / M 0 = 1
    rw [mul_zero, Real.exp_zero, mul_one, start, div_self (pos 0 z).ne']
  rw [one] at m
  change 1 ≤ N u * Real.exp (-σ * u) / M u at m
  rw [le_div_iff₀ (pos u hu), one_mul] at m
  calc
    M u * Real.exp (σ * u) ≤ N u * Real.exp (-σ * u) * Real.exp (σ * u) :=
      mul_le_mul_of_nonneg_right m (Real.exp_pos _).le
    _ = N u := by
      rw [mul_assoc, ← Real.exp_add, show -σ * u + σ * u = 0 by ring, Real.exp_zero, mul_one]

/-- A quintic with explicit coefficients. -/
def poly (a b c d e f u : ℝ) : ℝ := a + b*u + c*u^2 + d*u^3 + e*u^4 + f*u^5
def slope (b c d e f u : ℝ) : ℝ := b + 2*c*u + 3*d*u^2 + 4*e*u^3 + 5*f*u^4

theorem poly_deriv (a b c d e f u : ℝ) :
    HasDerivAt (poly a b c d e f) (slope b c d e f u) u := by
  have h := (((((hasDerivAt_const u a).add ((hasDerivAt_id' u).const_mul b)).add
    ((hasDerivAt_pow 2 u).const_mul c)).add ((hasDerivAt_pow 3 u).const_mul d)).add
    ((hasDerivAt_pow 4 u).const_mul e)).add ((hasDerivAt_pow 5 u).const_mul f)
  exact HasDerivAt.congr_deriv (f := poly a b c d e f) h (by
    unfold slope
    norm_num
    ring)

/-- Order one: the ratio read directly from the residual tick. -/
theorem upper1 {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : (2-u) * Real.exp u ≤ 2+u := by
  have h := hull (N := poly 2 1 0 0 0 0) (M := poly 2 (-1) 0 0 0 0) (σ := 1)
    (poly_deriv 2 1 0 0 0 0) (poly_deriv 2 (-1) 0 0 0 0)
    (fun u hu ↦ by unfold poly; linarith [hu.2])
    (fun u _ ↦ (by positivity : (0:ℝ) ≤ u^2).trans_eq (by unfold slope poly; ring))
    (by unfold poly; ring) hu
  rw [one_mul] at h
  unfold poly at h
  calc
    _ = (2 + -1*u + 0*u^2 + 0*u^3 + 0*u^4 + 0*u^5) * Real.exp u := by ring
    _ ≤ _ := h
    _ = _ := by ring

private theorem small {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ u^2 ∧ 0 ≤ u^3 ∧ 0 ≤ u^4 ∧ 0 ≤ u^5 ∧ u^3 ≤ 1 ∧ u^5 ≤ 1 :=
  ⟨pow_nonneg hu.1 _, pow_nonneg hu.1 _, pow_nonneg hu.1 _, pow_nonneg hu.1 _,
    pow_le_one₀ hu.1 hu.2, pow_le_one₀ hu.1 hu.2⟩

/-- Order three. The gap is exactly `u^6`. -/
theorem upper3 {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (120 - 60*u + 12*u^2 - u^3) * Real.exp u ≤ 120 + 60*u + 12*u^2 + u^3 := by
  have h := hull (N := poly 120 60 12 1 0 0) (M := poly 120 (-60) 12 (-1) 0 0) (σ := 1)
    (poly_deriv 120 60 12 1 0 0) (poly_deriv 120 (-60) 12 (-1) 0 0)
    (fun u hu ↦ by
      obtain ⟨a,b,c,d,e,f⟩ := small hu
      unfold poly
      linarith [hu.1, hu.2])
    (fun u _ ↦ (by positivity : (0:ℝ) ≤ u^6).trans_eq (by unfold slope poly; ring))
    (by unfold poly; ring) hu
  rw [one_mul] at h
  unfold poly at h
  calc
    _ = (120 + -60*u + 12*u^2 + -1*u^3 + 0*u^4 + 0*u^5) * Real.exp u := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Order five. The gap is exactly `u^10`. -/
theorem upper5 {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (30240 - 15120*u + 3360*u^2 - 420*u^3 + 30*u^4 - u^5) * Real.exp u ≤
      30240 + 15120*u + 3360*u^2 + 420*u^3 + 30*u^4 + u^5 := by
  have h := hull (N := poly 30240 15120 3360 420 30 1)
    (M := poly 30240 (-15120) 3360 (-420) 30 (-1)) (σ := 1)
    (poly_deriv 30240 15120 3360 420 30 1) (poly_deriv 30240 (-15120) 3360 (-420) 30 (-1))
    (fun u hu ↦ by
      obtain ⟨a,b,c,d,e,f⟩ := small hu
      unfold poly
      linarith [hu.1, hu.2])
    (fun u _ ↦ (by positivity : (0:ℝ) ≤ u^10).trans_eq (by unfold slope poly; ring))
    (by unfold poly; ring) hu
  rw [one_mul] at h
  unfold poly at h
  calc
    _ = (30240 + -15120*u + 3360*u^2 + -420*u^3 + 30*u^4 + -1*u^5) * Real.exp u := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Order four turns around. It bounds the reciprocal step from above, and
its gap is exactly `u^8`. An even order must never accept a price. -/
theorem lower4 {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1680 + 840*u + 180*u^2 + 20*u^3 + u^4) * Real.exp (-u) ≤
      1680 - 840*u + 180*u^2 - 20*u^3 + u^4 := by
  have h := hull (N := poly 1680 (-840) 180 (-20) 1 0) (M := poly 1680 840 180 20 1 0) (σ := -1)
    (poly_deriv 1680 (-840) 180 (-20) 1 0) (poly_deriv 1680 840 180 20 1 0)
    (fun u hu ↦ by
      obtain ⟨a,b,c,d,e,f⟩ := small hu
      unfold poly
      linarith [hu.1, hu.2])
    (fun u _ ↦ (by positivity : (0:ℝ) ≤ u^8).trans_eq (by unfold slope poly; ring))
    (by unfold poly; ring) hu
  rw [neg_one_mul] at h
  unfold poly at h
  calc
    _ = (1680 + 840*u + 180*u^2 + 20*u^3 + 1*u^4 + 0*u^5) * Real.exp (-u) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- A quartic upper bound with constant denominator 96 for `0 ≤ u ≤ 1`, suitable for
use with packed lanes. -/
theorem quartic {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    96 * Real.exp u ≤ 96 + 96*u + 48*u^2 + 16*u^3 + 5*u^4 := by
  have h := Real.exp_bound' hu.1 hu.2 (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

end
end Domino.Tier
