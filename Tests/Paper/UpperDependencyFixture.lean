import Growth1324.Upper.Bound
import Tests.Paper.Definitions

/- Upper negative control only, checked from a separate module. -/
namespace PaperDependency.Fixture

open Filter Topology

private theorem byReceipts : Domino.stanleyWilf1324 ≤ 1 / (PaperUpper.x : ℝ) := by
  obtain ⟨L, lim⟩ := Growth1324.exists_limit
  have endpoint : L ≤ 11999 / 1000 :=
    Growth1324.limit_le_of_exists
      (GaugeMask.endpoint _ _ _ _ (PacketJoin.real_evidence
        (RealTables.checks (RealTables.open_of_windows
          Growth1324.Upper.Data.RowWindows.Facts.upto384)))).2 lim
  rw [Growth1324.roots_eq_domino] at lim
  rw [tendsto_nhds_unique lim Domino.tendsto_ordinary] at endpoint
  calc
    Domino.stanleyWilf1324 ≤ 11999 / 1000 := endpoint
    _ = 1 / (PaperUpper.x : ℝ) := by norm_num [PaperUpper.x]

private opaque hiddenUpper : Domino.stanleyWilf1324 ≤ 1 / (PaperUpper.x : ℝ) :=
  byReceipts

/-- An intentionally inadmissible endpoint for the upper criterion. -/
def upper : PLift (Domino.stanleyWilf1324 ≤ 1 / (PaperUpper.x : ℝ)) :=
  ⟨hiddenUpper⟩

end PaperDependency.Fixture
