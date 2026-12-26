module

public import Growth1324.Lower.Finite.Prices.Bounds.PaymentTests
public import Tests.Lower.Samples.LowerBounds
public import Growth1324.Lower.Finite.Prices.Packing.SharedColumns

/-! # Share path counts and mixed terms at canonical column keys

The index only suggests a normal form for an argument. The comparison
in `fetch` also permits evaluation on profiles outside the grid.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

namespace Slice

/-- At lengths 2 through 12 the two columns differ in penultimate width.
Any mistake in this shortcut either falls back in fetch or fails a cache read. -/
def column (p : Code) :=
  let n := p.length
  if n == 14 then 25 else if width p (n-1) == n-1 then n+n-1 else n+n-2

def book : Ledger :=
  ⟨fun j ↦ (second j).key,column,board.cache (fun p ↦ axis (column p)) column,config⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem quick : book.verify (reprs.take 8) offer = true := by decide +kernel

theorem sixth : book.eval (second 11).key (second 11).key =
    some (offer 11 11) := by decide +kernel

theorem deepest : book.eval (second 25).key (second 25).key =
    some (offer 25 25) := by decide +kernel

theorem reject_inflation :
    book.verify reprs (fun i j ↦ offer i j + 1) = false := by decide +kernel

theorem toFourteen : book.block reprs offer 0 14 = true := by decide +kernel

theorem toTwenty : book.block reprs offer 14 6 = true := by decide +kernel

theorem toTwentyThree : book.block reprs offer 20 3 = true := by decide +kernel

theorem toTwentyFive : book.block reprs offer 23 2 = true := by decide +kernel

theorem lastColumn : book.block reprs offer 25 1 = true := by decide +kernel

end Slice
end Domino.Checker.Direct.Chart
