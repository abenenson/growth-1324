module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 32768 to 36863 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites8_0 : Bank := rawBank% "raw/lanes/sites-08-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_1 : Bank := rawBank% "raw/lanes/sites-08-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_2 : Bank := rawBank% "raw/lanes/sites-08-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_3 : Bank := rawBank% "raw/lanes/sites-08-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_4 : Bank := rawBank% "raw/lanes/sites-08-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_5 : Bank := rawBank% "raw/lanes/sites-08-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_6 : Bank := rawBank% "raw/lanes/sites-08-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites8_7 : Bank := rawBank% "raw/lanes/sites-08-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites8 : Bank := .fork 34815 (.fork 33791 (.fork 33279 sites8_0 sites8_1) (.fork 34303 sites8_2 sites8_3)) (.fork 35839 (.fork 35327 sites8_4 sites8_5) (.fork 36351 sites8_6 sites8_7))

/-- Exactly the words 32768 to 36863 are here, and each passes. -/
theorem sites8_ok : holdsBy (fun _ ↦ siteOk) sites8 32768 36864 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
