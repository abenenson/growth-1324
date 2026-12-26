module

public import Growth1324.Lower.Analytic.Turn.Leaf.KernelBounds

/-! # Malformed programs and corrupted spatial certificates -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- An out-of-range reference must fail even when its fallback equals the proposal. -/
theorem malformed :
    compute env12 [] (.prev 0) = one ∧
    accepts env12 [.prev 0] [one] = false ∧
    accepts env31 [.prev 1, .src .weight] [one, wtJ 31 2490] = false ∧
    accepts env12 [.src .weight] [] = false ∧
    accepts env31 [] [one] = false := by
  decide +kernel

theorem referenceOrder :
    step env12 [LeafTop.prior12.tree, LeafTop.prior12.last, LeafTop.prior12.value]
      (.add (.prev 0) increment) LeafTop.prior12.pair = false ∧
    accepts env31 [.sub (.prev 0) (.src .weight), .src .weight]
      [flat Compact.Cell.zero, wtJ 31 2490] = true := by
  decide +kernel

theorem wrongCoefficient :
    step (inputs row12 pure12 cut12 {factors12 with b1 := factors12.c1}) []
      firstRow LeafTop.prior12.value = false ∧
    step (inputs row31 pure31 cut31 {factors31 with a1 := factors31.b1}) []
      firstRow LeafTop.prior31.value = false := by
  decide +kernel

/-- Both mutated jets are valid intervals. Exact comparison must still reject them. -/
theorem wrongMixed :
    let v := LeafTop.prior12.value
    let w := LeafTop.prior31.value
    let a := {v with sz := {v.sz with hi := v.sz.hi + 1}}
    let b := {w with sz := w.zz}
    valid a = true ∧ valid b = true ∧
    step env12 [] firstRow a = false ∧ step env31 [] firstRow b = false := by
  decide +kernel

theorem badCells :
    let v := LeafTop.prior12.value
    let a := {v with sz := {v.sz with ok := false}}
    let b := {v with ss := {v.ss with lo := v.ss.hi + 1}}
    let c := {v with v := {v.v with ok := false}}
    accepts (fun _ : Input ↦ a) [.src .plain] [a] = false ∧
    accepts (fun _ : Input ↦ b) [.src .plain] [b] = false ∧
    accepts (fun _ : Input ↦ c) [.src .marked] [c] = false := by
  decide +kernel

end Domino.Motif.Eight.JetExpr
