module

public import Growth1324.Lower.Check.SiteTables
public import Growth1324.Lower.Check.CommonReciprocal
public import Growth1324.Lower.Finite.Prices.Bounds.RationalTarget
public import Tests.Lower.Samples.TargetTableSound
public import Growth1324.Lower.FiniteHalf

/-! # The tables at the exact target 11.000001

This file checks the bracket menu at the target rate and denominator.
It also gives the score of a pair of representatives as the sum of the two
coordinate products. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Trajectory
noncomputable section

/-! ## Fixed inputs at the target -/

/-- The bracket is already stated at 1000000/11000001. -/
theorem bracket_test :
    (Chart.menu Chart.Bracket.reprs Chart.Bracket.legal).Checked
      (Cuts.rate Join.grid) (den Join.grid root8) := by
  rw [den_eq root_ok,rate_frac,inv_div]
  exact Chart.Bracket.ordered

theorem bracket_score (i j : Fin Chart.Bracket.reprs.length) :
    (Chart.menu Chart.Bracket.reprs Chart.Bracket.legal).score i j =
      Chart.xCoord i*Chart.xCoord j+Chart.yCoord i*Chart.yCoord j :=
  Chart.score_eq Chart.Bracket.legal i j

end
end Domino.Motif.Bind
