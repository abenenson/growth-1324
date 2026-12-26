module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 0 to 4095 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites0_0 : Bank := rawBank% "raw/lanes/sites-00-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_1 : Bank := rawBank% "raw/lanes/sites-00-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_2 : Bank := rawBank% "raw/lanes/sites-00-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_3 : Bank := rawBank% "raw/lanes/sites-00-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_4 : Bank := rawBank% "raw/lanes/sites-00-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_5 : Bank := rawBank% "raw/lanes/sites-00-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_6 : Bank := rawBank% "raw/lanes/sites-00-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites0_7 : Bank := rawBank% "raw/lanes/sites-00-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites0 : Bank := .fork 2047 (.fork 1023 (.fork 511 sites0_0 sites0_1) (.fork 1535 sites0_2 sites0_3)) (.fork 3071 (.fork 2559 sites0_4 sites0_5) (.fork 3583 sites0_6 sites0_7))

/-- Exactly the words 0 to 4095 are here, and each passes. -/
theorem sites0_ok : holdsBy (fun _ ↦ siteOk) sites0 0 4096 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
