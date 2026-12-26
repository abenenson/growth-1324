module

public import Growth1324.Lower.JoiningCell.Products
public import Tests.Lower.Samples.SmallerTargetScores
public import Mathlib.Analysis.Real.Sqrt
public import Growth1324.Lower.JoiningCell.RealSolution

/-! # Existence of the real table and the short score theorem

Every nontrivial evaluation reads strictly shorter entries. Iterating the
update therefore stabilizes at each argument, including on unlisted codes.
-/
@[expose] public section

namespace Domino.Witness10947
open Checker.Direct

theorem short_real :
    let g := 1094700*(unit/100000)
    Scores (Values.solution g (small g)) g (small g) short :=
  short_scores (Values.solves _ _) (small_ok (by decide))

end Domino.Witness10947
