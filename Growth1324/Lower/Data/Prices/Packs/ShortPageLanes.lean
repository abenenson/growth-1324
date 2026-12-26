module

public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
meta import Growth1324.Shared.TableCommands

/-! The lanes of the short pages that leave the bulk test, as bits. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data

noncomputable def ShortLists : Domino.Checker.Direct.Chart.Bank :=
  rawBank% "raw/Growth1324/Lower/Data/ShortLists.bin" 1 1 2363 0 2363 Domino.Checker.Direct.Chart.Bank.fork Domino.Checker.Direct.Chart.Bank.slot

end Growth1324.Lower.Data
