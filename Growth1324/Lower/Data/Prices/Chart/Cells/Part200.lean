module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! The chart cells, 64 columns a record. Part 200. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Chart.Cells

noncomputable def part200 : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Chart/Cells/Part200.bin" 1 192 640 0 640 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Chart.Cells
