module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.OrderedChords
public import Growth1324.Lower.Analytic.Turn.Station.SecondPartials

/-! # Quadratic support at stationary value roots, in either orientation -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


variable {x y : Point}

theorem Ordered.upF_dir (h : Ordered 2 remainder) (hx : x ∈ rect) (a b : ℝ) :
    fderiv ℝ upF x (a,0,b) =
      fderiv ℝ F x (a,0,b) + a - 2*T x*chosen.ell*S x*a := by
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  have k := (((h.station hx).1.differentiableAt.hasFDerivAt).add s).sub
    (((t.mul_const chosen.ell).mul s).mul s)
  unfold upF
  erw [k.fderiv]
  simp [ds,dt']
  ring

theorem Ordered.upG_dir (h : Ordered 2 remainder) (hx : x ∈ rect) (a b : ℝ) :
    fderiv ℝ upG x (a,0,b) = fderiv ℝ G x (a,0,b) + b := by
  have z : HasFDerivAt Y dy x := dy.hasFDerivAt
  unfold upG
  erw [(((h.station hx).2.1.differentiableAt.hasFDerivAt).add z).fderiv]
  rfl

theorem Ordered.Fz (h : Ordered 2 remainder) (hx : x ∈ rect) : 0 ≤ part false F x := by
  have e := (h.up.1.2 false).base.nn x hx
  change 0 ≤ fderiv ℝ upF x (0,0,1) at e
  change 0 ≤ fderiv ℝ F x (0,0,1)
  simpa only [h.upF_dir hx, add_zero,mul_zero,sub_zero] using e

theorem Ordered.Gz (h : Ordered 2 remainder) : MonotoneOn (part false G) rect := by
  intro x hx y hy l
  have e := (h.up.2.2 false).base.mono hx hy l
  change fderiv ℝ upG x (0,0,1) ≤ fderiv ℝ upG y (0,0,1) at e
  rw [h.upG_dir hx,h.upG_dir hy] at e
  exact le_of_add_le_add_right e

/-- Chord comparison on the actual residual zero set. The two scalar
mean values are independent. No division by the marker increment occurs. -/
theorem Ordered.support8 (h : Ordered 2 remainder)
    (hx : x ∈ rect) (hy : y ∈ rect) (same : x.2.1 = y.2.1)
    (ord : x ≤ y ∨ y ≤ x) (gx : G x = 0) (gy : G y = 0) (neg : part false G x < 0) :
    F x + M x*(S y-S x) + T x*chosen.ell*(S y-S x)^2 ≤ F y := by
  have diff : y-x = (S y-S x,0,Y y-Y x) :=
    Prod.ext rfl (Prod.ext (sub_eq_zero.mpr same.symm) rfl)
  have f := h.up.1.chord hx hy same ord
  have g := h.up.2.chord hx hy same ord
  rw [diff,h.upF_dir hx,fixed_linear] at f
  rw [diff,h.upG_dir hx,fixed_linear] at g
  unfold upG at g
  rw [gx,gy] at g
  have lower : -(part true G x * (S y-S x)) / part false G x ≤ Y y-Y x := by
    rw [div_le_iff_of_neg neg]
    linarith only [g]
  have j := mul_le_mul_of_nonneg_left lower (h.Fz hx)
  have r : part false F x * (-(part true G x * (S y-S x)) / part false G x) =
      -(part false F x * part true G x / part false G x) * (S y-S x) := by ring
  rw [r] at j
  unfold upF at f
  rw [show T y = T x from same.symm] at f
  unfold M
  linarith only [f,j]

end
end Domino.Motif.Eight.Station
