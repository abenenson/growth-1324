module

public import Growth1324.Lower.Analytic.Turn.Leaf.PredecessorProgram

/-! # Certified predecessor table at 12 decimal places -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def env12 := inputs row12 pure12 cut12 factors12

theorem value12 : step env12 [] firstRow LeafTop.prior12.value = true := by
  decide +kernel

theorem last12 : step env12 [LeafTop.prior12.value]
    (.add (.prev 0) increment) LeafTop.prior12.last = true := by
  decide +kernel

theorem tree12 : step env12 [LeafTop.prior12.last, LeafTop.prior12.value]
    (.add (.prev 0) (.mul (affine .c0 .c1) (.src .plain))) LeafTop.prior12.tree = true := by
  decide +kernel

theorem pair12 : step env12 [LeafTop.prior12.tree, LeafTop.prior12.last, LeafTop.prior12.value]
    (.add (.prev 1) increment) LeafTop.prior12.pair = true := by
  decide +kernel

theorem accepted12 : accepts env12 program (table LeafTop.prior12) = true := by
  simp only [accepts, program, table, value12, last12, tree12, pair12, Bool.and_self]

theorem facts12 {x : Point} (h : x ∈ wide) : LeafTop.PriorFacts x LeafTop.prior12 := by
  exact priorSound (inputSound (fits12 h) (cuts12 h) (sources12 h).1) accepted12

end Domino.Motif.Eight.JetExpr
