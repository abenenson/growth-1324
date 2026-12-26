module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! The parts and weights of the 2,400 codes. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data

noncomputable def PriceLines : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/PriceLines.bin" 1 27 2400 0 2400 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data
