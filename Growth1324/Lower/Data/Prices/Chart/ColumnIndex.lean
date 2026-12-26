module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! The chart column of each code. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Chart

noncomputable def ColIndex : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Chart/ColIndex.bin" 2 1 2498 0 2498 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Chart
