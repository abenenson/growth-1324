module

public import Growth1324.Lower.Analytic.Turn.Leaf.PredecessorProgram

/-! # Certified predecessor table at 31 decimal places -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def env31 := inputs row31 pure31 cut31 factors31

theorem value31 : step env31 [] firstRow LeafTop.prior31.value = true := by
  decide +kernel

theorem last31 : step env31 [LeafTop.prior31.value]
    (.add (.prev 0) increment) LeafTop.prior31.last = true := by
  decide +kernel

theorem tree31 : step env31 [LeafTop.prior31.last, LeafTop.prior31.value]
    (.add (.prev 0) (.mul (affine .c0 .c1) (.src .plain))) LeafTop.prior31.tree = true := by
  decide +kernel

theorem pair31 : step env31 [LeafTop.prior31.tree, LeafTop.prior31.last, LeafTop.prior31.value]
    (.add (.prev 1) increment) LeafTop.prior31.pair = true := by
  decide +kernel

theorem accepted31 : accepts env31 program (table LeafTop.prior31) = true := by
  simp only [accepts, program, table, value31, last31, tree31, pair31, Bool.and_self]

theorem facts31 {x : Point} (h : x ∈ seed) : LeafTop.PriorFacts x LeafTop.prior31 := by
  exact priorSound (inputSound (fits31 h) (cuts31 h) (sources31 h).1) accepted31

end Domino.Motif.Eight.JetExpr
