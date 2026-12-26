module

public import Growth1324.Lower.Analytic.Slope.Turn.TurnData
public import Growth1324.Lower.Analytic.Labels.Values.ValuesAtZero

/-! # The one closed evaluation of the turn site, and its anchor table

`turn_ok` is a kernel computation and not a premise. The five pieces are separate, so a failure after a
change of the constants identifies the failing group of guards. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Arith
noncomputable section
set_option maxRecDepth 4096

theorem turn_frame : Det.frameTest fixedJet turnMarker jetTest = true := by
  decide +kernel
theorem turn_solves : turnFrame.solves jetTest turnValue = true := by
  decide +kernel
theorem turn_red : jetTest turnFrame.red.div = true := by
  decide +kernel
theorem turn_plain : blockTest none = true := by
  decide +kernel
theorem turn_deep : blockTest (some 0) = true := by
  decide +kernel

theorem turn_ok : turnTest = true :=
  Bool.and_eq_true_iff.mpr ⟨turn_frame,Bool.and_eq_true_iff.mpr ⟨turn_solves,
    Bool.and_eq_true_iff.mpr ⟨turn_red,Bool.and_eq_true_iff.mpr ⟨turn_plain,turn_deep⟩⟩⟩⟩

/-- The anchor table rounds `cellOf` outward to 20 digits, using root cells for false and the two divisor zeros for true. -/
def fedTable (j : ℕ) (D : Det.Data) : Det.AnchorTable := fun k c u ↦ Det.down (Det.cellOf j D k c u)

/-- `AnchorCells` from the label-free check, for labels with at most `j` vertices. -/
theorem fedCells {j : ℕ} {D : Det.Data} (ok : D.check j = true) {N : Finset Forest}
    (small : ∀ u ∈ N, Checker.Direct.Cuts.nodes u ≤ j) : Det.AnchorCells N (fedTable j D) :=
  fun _ n c u hu ↦ Det.down_sound (Det.cell_sound ok n c u (small u hu))

end
end Domino.Motif.Eight.Trajectory
