module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 28672 to 32767 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites7_0 : Bank := rawBank% "raw/lanes/sites-07-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_1 : Bank := rawBank% "raw/lanes/sites-07-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_2 : Bank := rawBank% "raw/lanes/sites-07-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_3 : Bank := rawBank% "raw/lanes/sites-07-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_4 : Bank := rawBank% "raw/lanes/sites-07-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_5 : Bank := rawBank% "raw/lanes/sites-07-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_6 : Bank := rawBank% "raw/lanes/sites-07-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites7_7 : Bank := rawBank% "raw/lanes/sites-07-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites7 : Bank := .fork 30719 (.fork 29695 (.fork 29183 sites7_0 sites7_1) (.fork 30207 sites7_2 sites7_3)) (.fork 31743 (.fork 31231 sites7_4 sites7_5) (.fork 32255 sites7_6 sites7_7))

/-- Exactly the words 28672 to 32767 are here, and each passes. -/
theorem sites7_ok : holdsBy (fun _ ↦ siteOk) sites7 28672 32768 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
