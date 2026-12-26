module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 24576 to 28671 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites6_0 : Bank := rawBank% "raw/lanes/sites-06-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_1 : Bank := rawBank% "raw/lanes/sites-06-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_2 : Bank := rawBank% "raw/lanes/sites-06-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_3 : Bank := rawBank% "raw/lanes/sites-06-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_4 : Bank := rawBank% "raw/lanes/sites-06-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_5 : Bank := rawBank% "raw/lanes/sites-06-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_6 : Bank := rawBank% "raw/lanes/sites-06-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites6_7 : Bank := rawBank% "raw/lanes/sites-06-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites6 : Bank := .fork 26623 (.fork 25599 (.fork 25087 sites6_0 sites6_1) (.fork 26111 sites6_2 sites6_3)) (.fork 27647 (.fork 27135 sites6_4 sites6_5) (.fork 28159 sites6_6 sites6_7))

/-- Exactly the words 24576 to 28671 are here, and each passes. -/
theorem sites6_ok : holdsBy (fun _ ↦ siteOk) sites6 24576 28672 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
