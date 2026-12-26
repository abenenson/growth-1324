module

public import Growth1324.Lower.Analytic.Labels.Slices.ThreeMarkers

/-! # Hostile and positive controls for the three slices

Requires `autoImplicit = false`.
The closed evaluations below were worked by hand. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Outward rounding -/

/-- POSITIVE. Rounding the three fine divisors gives exactly the three coarse literals. -/
theorem down_coarse : (down det3500).cell = coarse3500 ∧ (down det1900).cell = coarse1900 ∧
    (down det4870).cell = coarse4870 := by
  decide +kernel

/-- HOSTILE. One unit of inward rounding at the near slice is refused. -/
theorem inward_refused :
    nest20 det3500.cell ⟨-1776029532607632605,-1776029532607632602,true⟩ = false := by
  decide +kernel

/-! ## 2. Price tests -/

/-- POSITIVE. The promoted leaf is seen in the leaf, the path and the pair. The exact leaf only once. -/
theorem leaf_tests : uFour true leaf = ⟨0,1,1,1⟩ ∧ uFour false leaf = ⟨0,1,0,0⟩ := by
  decide +kernel

/-- POSITIVE. On the four test forests the empty label at depth `d` is the gate `d+1`. This is the
finite shadow of `gate_step`, which carries one depth row to the next. -/
theorem gate_chain : ∀ d < 5, vFour false .nil d = gateFour (d+1) := by
  decide +kernel

/-- HOSTILE. The gate of the same depth is a different test, so the row index cannot be dropped. -/
theorem gate_shift : vFour false .nil 0 ≠ gateFour 0 := by
  decide +kernel

/-! ## 3. The base law -/

/-- HOSTILE. Under the certificate, divisor and positivity hypotheses below, zero cannot serve as `A`. -/
theorem zero_refused {d : Cert} (bot : 1 ≤ baseValue actual.point.2.1) (g : d.Good)
    {Q : Vec Num} {D : Num} (ok : d.detCheck Q D = true) (nz : redDiv actual.point.2.1 d.real ≠ 0)
    (a : 0 < d.wideA.empty.cell.lo) (q : 0 < Q.empty.cell.lo) :
    ¬BaseLaw d.real zeroSix (blueAt d.real) := by
  intro h
  have v := Cert.vectors bot g ok
  have x : 0 < (fullAt d.real).empty := Promoted.guard_pos v.2.empty a
  have y : 0 < (blueAt d.real).empty := Promoted.guard_pos v.1.empty q
  have e := (base_forces g.inside nz h).1
  have z : (zeroSix).empty = 0 := rfl
  rw [z,zero_mul] at e
  exact (mul_pos x y).ne e

/-! ## 4. The guards -/

/-- HOSTILE. The red divisor cell with endpoints −1 and 1 and a true flag closes the gate. -/
theorem open_red_refused (z : Site (SCell 20)) (e : z.red.div = ⟨⟨-1,1,true⟩⟩) :
    Signed.slicePass z = false := by
  have r : z.red.div.cell.signFlag = false := by
    rw [e]
    decide +kernel
  simp only [Signed.slicePass,r,Bool.false_and]

/-! ## 5. The anchor premise -/

/-- HOSTILE. For `N` containing the empty label, the zero table fails `AnchorCells N`. The guards would
not notice it, because `pass_site` reads no anchor. The premise is a real obligation. -/
theorem dummy_refused {N : Finset Forest} (h : .nil ∈ N) :
    ¬AnchorCells N (fun _ _ _ ↦ (0 : SCell 20)) := by
  intro a
  have b : Bound (0 : SCell 20).cell (anchored none false .nil actual.point.2.1) :=
    a none trivial false .nil h
  have u : anchored none false .nil actual.point.2.1*(Compact.scale 20 : ℝ) ≤ ((0 : ℤ) : ℝ) :=
    b.mem.2
  rw [Int.cast_zero] at u
  exact (mul_pos anchor_unit_pos (Compact.Cell.pos 20)).not_ge u

end
end Domino.Motif.Eight.Arith.Det
