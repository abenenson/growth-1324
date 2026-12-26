module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 36864 to 40959 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites9_0 : Bank := rawBank% "raw/lanes/sites-09-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_1 : Bank := rawBank% "raw/lanes/sites-09-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_2 : Bank := rawBank% "raw/lanes/sites-09-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_3 : Bank := rawBank% "raw/lanes/sites-09-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_4 : Bank := rawBank% "raw/lanes/sites-09-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_5 : Bank := rawBank% "raw/lanes/sites-09-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_6 : Bank := rawBank% "raw/lanes/sites-09-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites9_7 : Bank := rawBank% "raw/lanes/sites-09-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites9 : Bank := .fork 38911 (.fork 37887 (.fork 37375 sites9_0 sites9_1) (.fork 38399 sites9_2 sites9_3)) (.fork 39935 (.fork 39423 sites9_4 sites9_5) (.fork 40447 sites9_6 sites9_7))

/-- Exactly the words 36864 to 40959 are here, and each passes. -/
theorem sites9_ok : holdsBy (fun _ ↦ siteOk) sites9 36864 40960 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
