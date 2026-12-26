module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.AllSuffixes
public import Growth1324.Lower.Analytic.Slope.Turn.ResponseBounds

/-! # One step of the packed evaluator at the line

The marked sums stop short of the turn, so the equations of the other three sites do
not hold at the line. They are not needed there. The stopped rows are curves of `exactModel` along `axisLine`, and
`exactModel` is the recursion itself. The row identities hold at every marker. The packed enclosures below require the site and input hypotheses. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual axisLine)
noncomputable section
set_option maxRecDepth 4096

/-- At no depth the code of a label is its undepthed code. -/
theorem labelFour_none (c : Bool) (u : Forest) : labelFour none c u = uFour c u := rfl

/-- The exact row of `u` along the axis line. -/
def rowL (k : Option ℕ) (u : Forest) (y : ℝ) : Triple := exactModel (axisLine y) k u

theorem rowL_W (k : Option ℕ) (a c : Forest) (y : ℝ) :
    (rowL k (.node c a) y).W = ((rowL k a y).A.cat (rowL none c y).K).scale τ := rfl

theorem rowL_A (k : Option ℕ) (a c : Forest) (y : ℝ) :
    (rowL k (.node c a) y).A = Eight.reroot y τ (anchored k false (.node c a) τ) (rowL k (.node c a) y).W := rfl

theorem rowL_K (k : Option ℕ) (a c : Forest) (y : ℝ) : (rowL k (.node c a) y).K =
    ((rowL k (.node c a) y).W.scale chosen.x).plus
      ((((rowL k a y).A.cat (lastLocal (lastPrices (uEvent false c)) y τ)).plus
        (wholeLocal (wholePrices (labelObs k false (.node c a))) y τ)).scale τ) := rfl

section Site
variable (P : PackLaws) {n m : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (hm : m ≤ n)
include P Z hm

/-- Division by the red divisor. The curve is a quotient by definition, so no sign is asked here. -/
theorem value_line {inv : Pk} (hi : Rel n m s inv fun y ↦ (redDiv τ y)⁻¹) {A : ℝ → Six} {v r : ℝ} {W : V6} {b : Pk}
    (hW : VecRel (Rel n m s) W (lift A)) (hb : Rel 1 1 r b fun _ ↦ v) :
    Rel n m s (valueAt z inv (z.J W) b) fun y ↦ (chosen.J y τ (A y)-chosen.cs y τ*v)/redDiv τ y := by
  have e := rest_rel P Z hm (J_rel P Z hm hW) hb
  have w := P.tight (P.mul Z.small hm (P.tight e) hi)
  unfold valueAt
  rw [Pk.strict_eq,Z.p]
  exact P.congr w (.of_eq (funext fun y ↦ (div_eq_mul_inv _ _).symm))

theorem state_line {inv : Pk} (hi : Rel n m s inv fun y ↦ (redDiv τ y)⁻¹) {A : ℝ → Six} {v r : ℝ} {W : V6} {b : Pk}
    (hW : VecRel (Rel n m s) W (lift A)) (hb : Rel 1 1 r b fun _ ↦ v) :
    VecRel (Rel n m s) (z.fill W (valueAt z inv (z.J W) b))
      (lift fun y ↦ (Eight.reroot y τ v (A y)).scale τ) :=
  fill_rel P Z hm hW (value_line P Z hm hi hW hb)

theorem join_line {k : Option ℕ} {a c : Forest} {T C : V6}
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (rowL k a y).A.scale τ))
    (hC : VecRel (Rel n m s) C (lift fun y ↦ (rowL none c y).K)) :
    VecRel (Rel n m s) (catV z.p T C) (lift fun y ↦ (rowL k (.node c a) y).W) := by
  rw [Z.p]
  refine vec_near P (A := fun y ↦ ((rowL k a y).A.scale τ).cat (rowL none c y).K)
    (vec_cat P Z.small hm hT hC) (.of_eq (funext fun y ↦ ?_))
  rw [rowL_W]
  exact cat_out _ _ _

/-- The parent vector without the last tightening. The stopped row uses this form. -/
theorem parent_line {k : Option ℕ} {a c : Forest} {W T : V6} {L H : Option V6}
    (hW : VecRel (Rel n m s) W (lift fun y ↦ (rowL k (.node c a) y).W))
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (rowL k a y).A.scale τ))
    (hL : May n m s L fun y ↦ lastLocal (lastPrices (uEvent false c)) y τ)
    (hH : May n m s H fun y ↦ (wholeLocal (wholePrices (labelObs k false (.node c a))) y τ).scale τ) :
    VecRel (Rel n m s) (also z (more z (scaleV z.p z.x W) T L) H) (lift fun y ↦ (rowL k (.node c a) y).K) := by
  have w : VecRel (Rel n m s) (scaleV (par n) z.x W)
      (lift fun y ↦ (rowL k (.node c a) y).W.scale chosen.x) :=
    vec_scale P Z.small hm (P.weaken Z.x hm) hW
  have q : VecRel (Rel n m s) (more z (scaleV z.p z.x W) T L)
      (lift fun y ↦ ((rowL k (.node c a) y).W.scale chosen.x).plus
        (((rowL k a y).A.scale τ).cat (lastLocal (lastPrices (uEvent false c)) y τ))) := by
    cases L with
    | none =>
      change VecRel (Rel n m s) (scaleV z.p z.x W) _
      rw [Z.p]
      refine vec_near P w (.of_eq (funext fun y ↦ ?_))
      rw [show lastLocal (lastPrices (uEvent false c)) y τ = zeroSix from hL y,cat_none,plus_none]
    | some V =>
      change VecRel (Rel n m s) (plusV z.p (scaleV z.p z.x W) (catV z.p T V)) _
      rw [Z.p]
      exact vec_plus P hm w (vec_cat P Z.small hm hT hL)
  have r : VecRel (Rel n m s) (also z (more z (scaleV z.p z.x W) T L) H)
      (lift fun y ↦ (((rowL k (.node c a) y).W.scale chosen.x).plus
        (((rowL k a y).A.scale τ).cat (lastLocal (lastPrices (uEvent false c)) y τ))).plus
          ((wholeLocal (wholePrices (labelObs k false (.node c a))) y τ).scale τ)) := by
    cases H with
    | none =>
      refine vec_near P q (.of_eq (funext fun y ↦ ?_))
      rw [show (wholeLocal (wholePrices (labelObs k false (.node c a))) y τ).scale τ = zeroSix from hH y,
        plus_none]
    | some V =>
      have j := vec_plus P hm q hH
      rw [← Z.p] at j
      exact j
  refine vec_near P r (.of_eq (funext fun y ↦ ?_))
  rw [parent_out,rowL_K]
end Site

end
end Domino.Motif.Eight.Arith.Pack
