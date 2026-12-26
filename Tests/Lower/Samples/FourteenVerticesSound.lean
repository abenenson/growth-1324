module

public import Growth1324.Lower.Finite.Prices.Packing.SharedRowsCorrect
public import Tests.Lower.Samples.FourteenVertices
public import Growth1324.Lower.Finite.Prices.Layout.OrderedPrices
public import Tests.Lower.Samples.NineShapesPrices

/-! # Real enclosures for all entries of the length-fourteen slice -/
@[expose] public section
namespace Domino.Checker.Direct.Chart.Slice
open Cuts Cuts.Jump
noncomputable section

theorem verified : board.verify config = true := (board.cached_eq config).symm.trans accepted

theorem root : SmallRoot config.g (small config.g) := small_ok (by decide)

theorem enclosed {i j : ℕ} (hi : i < 39) (hj : j < 26) :
    (board.get i j).Holds (Values.solution config.g (small config.g))
      (first i).key (second j).key :=
  (Grid.valid verified).get_ok (Values.solves _ _) (params_valid target root) hi hj

theorem legal (i : Fin reprs.length) : Whole (reprs.get i).1 := by
  simpa only [Bool.and_eq_true,beq_iff_eq,Whole,Normal] using
    List.all_eq_true.mp complete _ (List.get_mem reprs i)

end
end Domino.Checker.Direct.Chart.Slice
