module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 57344 to 59999 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites14_0 : Bank := rawBank% "raw/lanes/sites-14-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites14_1 : Bank := rawBank% "raw/lanes/sites-14-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites14_2 : Bank := rawBank% "raw/lanes/sites-14-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites14_3 : Bank := rawBank% "raw/lanes/sites-14-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites14_4 : Bank := rawBank% "raw/lanes/sites-14-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites14_5 : Bank := rawBank% "raw/lanes/sites-14-5.bin" 1 240 96 0 96
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites14 : Bank := .fork 58879 (.fork 57855 sites14_0 (.fork 58367 sites14_1 sites14_2)) (.fork 59391 sites14_3 (.fork 59903 sites14_4 sites14_5))

/-- Exactly the words 57344 to 59999 are here, and each passes. -/
theorem sites14_ok : holdsBy (fun _ ↦ siteOk) sites14 57344 60000 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
