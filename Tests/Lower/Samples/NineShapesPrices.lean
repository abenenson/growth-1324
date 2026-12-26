module

public import Growth1324.Lower.Finite.Prices.Layout.ChartLayout
public import Tests.Lower.Samples.TableFormat
public import Growth1324.Lower.Finite.Blocks.RepresentativePrices
public import Growth1324.Lower.Finite.Prices.Layout.OrderedPrices

/-! # A verified rectangular chart supplies all ordered prices

The source is checked only on the triangular part of the square.
The real paired kernel is symmetric, as is the coordinate dot
product. The result uses the price interface of the deletion and
backward renewal proofs.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

variable {ps : List (Code × Mark)} {g : Grid} {h : Params}
    {r : ℝ} {x y : Code → ℕ}

theorem legal_pruned (i : Fin Pruned.marks.length) : Whole (Pruned.marks.get i).1 := by
  simpa only [ShortEleven.valid,Bool.and_eq_true,beq_iff_eq,Whole,Normal] using
    List.all_eq_true.mp Pruned.complete _ (List.get_mem Pruned.marks i)

/-- All 81 ordered comparisons, with prices from the changed menu. -/
theorem ordered :
    (menu Pruned.marks legal_pruned).Checked (100000/1100001)
      (1100001/100000 - joint (100000/1100001) [] []) := by
  have root : SmallRoot ShortEleven.config.g (small ShortEleven.config.g) := small_ok (by decide)
  have h := scores root (params_valid ShortEleven.target root) accepted reprice legal_pruned
  have eq : rate ShortEleven.config.g = 100000/1100001 := by
    norm_num [rate,ShortEleven.config,unit]
  rwa [den_eq root,eq,inv_div] at h

end
end Domino.Checker.Direct.Chart
