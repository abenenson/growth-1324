module

public import Growth1324.Lower.Analytic.Endpoint.SimpleSite

/-! # Linear response in the six signed sources -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

/-- Pull the scale on a source vector into its perturbation parameter. -/
theorem tilt_scale (z : Point) (P : Packed) (a r : ℝ) :
    tilt (z,a • P) (0,r) = tilt (z,P) (0,r*a) := by
  have sc : ((unpack (a • P)).scale z.2.1⁻¹).scale r =
      ((unpack P).scale z.2.1⁻¹).scale (r*a) := by
    simp only [unpack,Six.scale,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    congr 1 <;> ring
  have sh : r * emptyShift z.2.1 (u z.2.1) (lastSix z.1 z.2.1) (wholeSix z.1 z.2.1)
      ((unpack (a • P)).scale z.2.1⁻¹) =
      r*a * emptyShift z.2.1 (u z.2.1) (lastSix z.1 z.2.1) (wholeSix z.1 z.2.1)
        ((unpack P).scale z.2.1⁻¹) := by
    simp only [emptyShift,unpack,Six.scale,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  simp only [tilt,kick,offset,sc,sh]

variable {z : Point}

theorem tilt_diff (sm : z.1 ≤ 1) (lo : 0 < z.2.1) (hi : z.2.1 ≤ 1/5)
    (safe : safeAt z.1 z.2.1 z.2.2) (P : Packed) :
    DifferentiableAt ℝ (tilt (z,P)) 0 := by
  have k := (tilt_smooth (x := (z,P)) sm lo hi safe).comp (0 : ℝ × ℝ)
    (contDiffAt_const.prodMk contDiffAt_id)
  exact k.differentiableAt (by norm_num)

theorem response_scale (sm : z.1 ≤ 1) (lo : 0 < z.2.1) (hi : z.2.1 ≤ 1/5)
    (safe : safeAt z.1 z.2.1 z.2.2) (P : Packed) (a : ℝ) :
    responseMap (z,a • P) = a * responseMap (z,P) := by
  have i := hasDerivAt_id' (0 : ℝ)
  have j := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have l := (tilt_diff sm lo hi safe (a • P)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (j.prodMk i) rfl
  have r := (tilt_diff sm lo hi safe P).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (j.prodMk (i.mul_const a)) (by simp; rfl)
  have e := l.unique (r.congr_of_eventuallyEq (Eventually.of_forall (tilt_scale z P a)))
  rw [one_mul,show ((0,a) : ℝ × ℝ) = a • (0,1) by ext <;> simp,map_smul,smul_eq_mul] at e
  unfold responseMap
  rw [e,mul_div_assoc]

/-- A homogeneous differentiable function equals its differential at zero.
Here this supplies additivity without expanding any triangular solve. -/
def sourceForm (z : Point) : Packed →L[ℝ] ℝ :=
  fderiv ℝ (fun P : Packed ↦ responseMap (z,P)) 0

theorem sourceForm_apply (hs : 0 < z.1) (sm : z.1 ≤ 1) (lo : 0 < z.2.1)
    (hi : z.2.1 ≤ 1/5) (safe : safeAt z.1 z.2.1 z.2.2) (P : Packed) :
    sourceForm z P = responseMap (z,P) := by
  have k := (response_smooth (x := (z,0)) hs sm lo hi safe).comp (0 : Packed)
    (contDiffAt_const.prodMk contDiffAt_id)
  have d : DifferentiableAt ℝ (fun Q : Packed ↦ responseMap (z,Q)) 0 :=
    k.differentiableAt one_ne_zero
  have i := hasDerivAt_id' (0 : ℝ)
  have l := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (i.smul_const P) (by simp)
  have e := l.unique ((i.mul_const (responseMap (z,P))).congr_of_eventuallyEq
    (Eventually.of_forall (response_scale sm lo hi safe P)))
  rw [one_smul,one_mul] at e
  exact e

end
end Domino.Motif.Eight
