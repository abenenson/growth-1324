module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! The quotes, 32 a record. Part 11. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Quotes

noncomputable def part11 : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/Quotes/Part011.bin" 1 40 3072 0 3072 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data.Quotes
