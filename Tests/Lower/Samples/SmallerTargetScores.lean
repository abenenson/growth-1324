module

public import Growth1324.Lower.JoiningCell.Integers.MixedDifference
public import Tests.Lower.Samples.SmallerTarget
public import Growth1324.Lower.JoiningCell.Products

/-! # The short witness and its real inequalities

For any solution of the joint recurrence at the specified small root, compare the endpoint
sums with the real exponential, including both intermediate floor divisions.
-/
@[expose] public section

namespace Domino.Witness10947
open Checker.Direct

/-- The first 45 score bounds for a solution at the specified small root. -/
theorem short_scores {w : Values} {r : ℝ}
    (law : Recurrence w (1094700*(unit/100000)) r)
    (root : SmallRoot (1094700*(unit/100000)) r) :
    Scores w (1094700*(unit/100000)) r short :=
  checked_scores (rs := bands) law root short_ok.1 short_ok.2

end Domino.Witness10947
