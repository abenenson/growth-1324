module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 16384 to 20479 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites4_0 : Bank := rawBank% "raw/lanes/sites-04-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_1 : Bank := rawBank% "raw/lanes/sites-04-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_2 : Bank := rawBank% "raw/lanes/sites-04-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_3 : Bank := rawBank% "raw/lanes/sites-04-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_4 : Bank := rawBank% "raw/lanes/sites-04-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_5 : Bank := rawBank% "raw/lanes/sites-04-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_6 : Bank := rawBank% "raw/lanes/sites-04-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites4_7 : Bank := rawBank% "raw/lanes/sites-04-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites4 : Bank := .fork 18431 (.fork 17407 (.fork 16895 sites4_0 sites4_1) (.fork 17919 sites4_2 sites4_3)) (.fork 19455 (.fork 18943 sites4_4 sites4_5) (.fork 19967 sites4_6 sites4_7))

/-- Exactly the words 16384 to 20479 are here, and each passes. -/
theorem sites4_ok : holdsBy (fun _ ↦ siteOk) sites4 16384 20480 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
