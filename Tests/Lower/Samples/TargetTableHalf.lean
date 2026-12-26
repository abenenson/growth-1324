module

public import Growth1324.Lower.Markers.Join.CommonLaw
public import Growth1324.Lower.Markers.Join.TargetMargin
public import Growth1324.Lower.Analytic.Slope.Test.SlopeTest
public import Growth1324.Lower.Markers.Join.AnalyticHalf
public import Tests.Lower.Samples.TargetTableJoin

/-! # The finite half on the bracket roster

`Growth1324.Lower.Markers.Cells.SourceBounds` encloses only the promoted part of the endpoint
slope. For the split of the full slope into promoted, stopped and head parts, see
sections 2 and 3 of `Growth1324.Lower.Markers.Join.AnalyticHalf`.
Sections 4 and 5 of that module describe the slope packet and the split law for
`P.law`.

The shared data, ranges and site tables and their laws remain premises. This file
contains no unconditional bound. -/
@[expose] public section

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu}

variable {P : LawPacket m}

/-! ## The finite half used by the split law -/

/-- The finite half on the bracket roster. Its price test and its scores are already proved in
`Tests.Lower.Samples.TargetTableJoin`, so only the shared data, the ranges and the 80 sites stay open. -/
def bracketHalf {A : Assignment m (Chart.menu Chart.Bracket.reprs Chart.Bracket.legal)}
    (Z : Shared P A (Chart.xCoord (ps := Chart.Bracket.reprs))
      (Chart.yCoord (ps := Chart.Bracket.reprs)) Join.grid root8)
    (inside : ∀ i, RangeLaw (Z.xN i) (Z.yN i))
    (tables : Fin 80 → SiteTable (Fin Chart.Bracket.reprs.length))
    (laws : ∀ a, SiteLaw Z a (tables a)) :
    Finite80 P A (Chart.xCoord (ps := Chart.Bracket.reprs))
      (Chart.yCoord (ps := Chart.Bracket.reprs)) root8 where
  shared := Z
  test := bracket_test
  score := bracket_score
  range := inside
  tables := tables
  laws := laws

end
end Domino.Motif.Bind
