module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! Codes and addresses of the chart columns. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Chart

noncomputable def Cols : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Chart/Cols.bin" 1 9 2498 0 2498 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Chart
