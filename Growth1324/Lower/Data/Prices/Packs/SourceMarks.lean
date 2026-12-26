module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! Budgets and coordinates of the sources, 64 a record. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Shards

noncomputable def Partners : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Shards/Partners.bin" 1 246 38 0 38 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Shards
