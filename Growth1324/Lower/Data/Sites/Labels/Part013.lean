module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 53248 to 57343 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites13_0 : Bank := rawBank% "raw/lanes/sites-13-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_1 : Bank := rawBank% "raw/lanes/sites-13-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_2 : Bank := rawBank% "raw/lanes/sites-13-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_3 : Bank := rawBank% "raw/lanes/sites-13-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_4 : Bank := rawBank% "raw/lanes/sites-13-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_5 : Bank := rawBank% "raw/lanes/sites-13-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_6 : Bank := rawBank% "raw/lanes/sites-13-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites13_7 : Bank := rawBank% "raw/lanes/sites-13-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites13 : Bank := .fork 55295 (.fork 54271 (.fork 53759 sites13_0 sites13_1) (.fork 54783 sites13_2 sites13_3)) (.fork 56319 (.fork 55807 sites13_4 sites13_5) (.fork 56831 sites13_6 sites13_7))

/-- Exactly the words 53248 to 57343 are here, and each passes. -/
theorem sites13_ok : holdsBy (fun _ ↦ siteOk) sites13 53248 57344 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
