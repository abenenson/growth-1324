module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! Codes and addresses of the chart rows. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Chart

noncomputable def Rows : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Chart/Rows.bin" 1 9 3321 0 3321 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Chart
