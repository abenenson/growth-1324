module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 12288 to 16383 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites3_0 : Bank := rawBank% "raw/lanes/sites-03-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_1 : Bank := rawBank% "raw/lanes/sites-03-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_2 : Bank := rawBank% "raw/lanes/sites-03-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_3 : Bank := rawBank% "raw/lanes/sites-03-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_4 : Bank := rawBank% "raw/lanes/sites-03-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_5 : Bank := rawBank% "raw/lanes/sites-03-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_6 : Bank := rawBank% "raw/lanes/sites-03-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites3_7 : Bank := rawBank% "raw/lanes/sites-03-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites3 : Bank := .fork 14335 (.fork 13311 (.fork 12799 sites3_0 sites3_1) (.fork 13823 sites3_2 sites3_3)) (.fork 15359 (.fork 14847 sites3_4 sites3_5) (.fork 15871 sites3_6 sites3_7))

/-- Exactly the words 12288 to 16383 are here, and each passes. -/
theorem sites3_ok : holdsBy (fun _ ↦ siteOk) sites3 12288 16384 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
