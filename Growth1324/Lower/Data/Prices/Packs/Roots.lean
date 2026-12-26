module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! Columns and gains of the 2,475 root parts, 2,496 lanes in each word. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data

noncomputable def PriceParts : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/PriceParts.bin" 1 4056 2 0 2 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data
