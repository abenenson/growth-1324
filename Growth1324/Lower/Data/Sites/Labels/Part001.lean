module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 4096 to 8191 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites1_0 : Bank := rawBank% "raw/lanes/sites-01-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_1 : Bank := rawBank% "raw/lanes/sites-01-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_2 : Bank := rawBank% "raw/lanes/sites-01-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_3 : Bank := rawBank% "raw/lanes/sites-01-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_4 : Bank := rawBank% "raw/lanes/sites-01-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_5 : Bank := rawBank% "raw/lanes/sites-01-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_6 : Bank := rawBank% "raw/lanes/sites-01-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites1_7 : Bank := rawBank% "raw/lanes/sites-01-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites1 : Bank := .fork 6143 (.fork 5119 (.fork 4607 sites1_0 sites1_1) (.fork 5631 sites1_2 sites1_3)) (.fork 7167 (.fork 6655 sites1_4 sites1_5) (.fork 7679 sites1_6 sites1_7))

/-- Exactly the words 4096 to 8191 are here, and each passes. -/
theorem sites1_ok : holdsBy (fun _ ↦ siteOk) sites1 4096 8192 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
