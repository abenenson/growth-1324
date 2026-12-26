module

public import Growth1324.Lower.Analytic.Branch.StartingRegion
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The stationary system in marker, size and value coordinates

`critical_unique` uses triangularity on the coordinate axes. The size
derivative of the kernel at the origin need not be computed.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Topology Set
noncomputable section

/-- Coordinates are marker, size weight, and value in this order. -/
abbrev Point := ℝ × ℝ × ℝ

def startPoint : Point := (0,0,1)

def partialA (K : Point → ℝ) (z : Point) := fderiv ℝ K z (0,0,1)

def partialS (K : Point → ℝ) (z : Point) := fderiv ℝ K z (1,0,0)

/-- First stationary equation with marker denominators cleared. -/
def firstEq (K : Point → ℝ) (z : Point) :=
  chosen.x * z.2.1 * (1+z.1) + z.1 * partialA K z

/-- Second stationary equation with the other coordinates held fixed. -/
def secondEq (K : Point → ℝ) (z : Point) :=
  K z + z.1 * (1+z.1) * partialS K z

def critical (K : Point → ℝ) (z : Point) : Point := (z.1, firstEq K z, secondEq K z)

variable {K : Point → ℝ} {z : Point}

theorem partial_smooth (hk : ContDiffAt ℝ 2 K z) (v : Point) :
    ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ K y v) z := by
  exact (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem critical_smooth (hk : ContDiffAt ℝ 2 K z) :
    ContDiffAt ℝ 1 (critical K) z := by
  have a : ContDiffAt ℝ 1 (partialA K) z := partial_smooth hk _
  have b : ContDiffAt ℝ 1 (partialS K) z := partial_smooth hk _
  have c : ContDiffAt ℝ 1 K z := hk.of_le (by norm_num)
  unfold critical firstEq secondEq
  fun_prop

theorem partial_origin (hk : ContDiffAt ℝ 2 K startPoint)
    (h0 : ∀ a, K (0,0,a) = 1-a) : partialA K startPoint = -1 := by
  have e := ((hasDerivAt_const (1:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (1:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (1:ℝ))))
  have d := (hk.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 1 e rfl
  refine d.unique ?_
  simpa only [Function.comp_def, h0] using
    (show HasDerivAt (fun a : ℝ ↦ 1-a) (-1) 1 from (hasDerivAt_id' _).const_sub 1)

private theorem critical_null (hk : ContDiffAt ℝ 2 K startPoint)
    (h0 : ∀ a, K (0,0,a) = 1-a) (v : Point)
    (hv : fderiv ℝ (critical K) startPoint v = 0) : v = 0 := by
  let f (r : ℝ) : Point := startPoint + r • v
  have a : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add startPoint
  have b := ((critical_smooth hk).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 a (by simp [f])
  rw [hv] at b
  have e := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 b
  have u : v.1 = 0 := by
    have d : HasDerivAt (fun r : ℝ ↦ r * v.1) 0 0 := by
      simpa [Function.comp_def, critical, startPoint, f] using e
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.1).unique d
  have r := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 b
  have t : v.2.1 = 0 := by
    have d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 r
    have g : HasDerivAt (fun y : ℝ ↦ chosen.x * (y * v.2.1)) 0 0 := by
      simpa [Function.comp_def, critical, firstEq, startPoint, f, u] using d
    have k := (((hasDerivAt_id' (0:ℝ)).mul_const v.2.1).const_mul chosen.x).unique g
    exact (mul_eq_zero.mp (by simpa using k : chosen.x * v.2.1 = 0)).resolve_left x_pos.ne'
  have q : v.2.2 = 0 := by
    have d := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 r
    have g : HasDerivAt (fun y : ℝ ↦ 1 - (1 + y * v.2.2)) 0 0 := by
      have p (y : ℝ) : f y = (0,0,1+y*v.2.2) := by
        ext <;> simp [f, startPoint, u, t]
      simpa [Function.comp_def, critical, secondEq, p, h0] using d
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const v.2.2).const_add 1).const_sub 1).unique g
  exact Prod.ext u (Prod.ext t q)

/-- For a common marker, the actual and predicted stationary pairs agree whenever both are
sufficiently close to the same zero-size solution. -/
theorem critical_unique (hk : ContDiffAt ℝ 2 K startPoint)
    (h0 : ∀ a, K (0,0,a) = 1-a) :
    ∃ U ∈ 𝓝 startPoint, InjOn (critical K) U := by
  let L := fderiv ℝ (critical K) startPoint
  have i : Function.Injective L := by
    intro a b e
    exact sub_eq_zero.mp (critical_null hk h0 _ ((map_sub L a b).trans (sub_eq_zero.mpr e)))
  have j := LinearMap.surjective_of_injective (f := L.toLinearMap) i
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr j)
  have d : HasStrictFDerivAt (critical K) (E : Point →L[ℝ] Point) startPoint :=
    (critical_smooth hk).hasStrictFDerivAt_fderiv one_ne_zero
  let e := d.toOpenPartialHomeomorph _
  exact ⟨e.source, e.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source, e.injOn⟩

/-- Differentiate the physical equation at fixed size weight. The unknown
marker derivative disappears exactly at a zero of the first equation. -/
theorem second_of_first {s t b d : ℝ} {A : ℝ → ℝ}
    (hk : DifferentiableAt ℝ K (s,t,A s)) (ha : HasDerivAt A d s)
    (eq : ∀ᶠ y in 𝓝 s, chosen.x*t*(1+y)*(A y-b) + y*K (y,t,A y) = 0)
    (first : firstEq K (s,t,A s) = 0) : secondEq K (s,t,A s) = 0 := by
  have u := hasDerivAt_id' s
  have p := u.prodMk ((hasDerivAt_const s t).prodMk ha)
  have c := hk.hasFDerivAt.comp_hasDerivAt_of_eq s p rfl
  have k : HasDerivAt (fun y ↦ K (y,t,A y))
      (partialS K (s,t,A s) + d * partialA K (s,t,A s)) s := by
    have v : (1,0,d) = ((1,0,0) : Point) + d • ((0,0,1) : Point) := by
      ext <;> simp
    rw [v, map_add, map_smul, smul_eq_mul] at c
    exact c
  have l := ((((u.const_add 1).const_mul (chosen.x*t)).mul
    (ha.sub_const b)).add (u.mul k))
  have a := l.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq eq)
  have e := eq.self_of_nhds
  simp only [firstEq] at first
  simp only [secondEq]
  linear_combination (1+s) * a - e - (1+s) * d * first

end
end Domino.Motif.Eight
