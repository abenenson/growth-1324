module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 8192 to 12287 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites2_0 : Bank := rawBank% "raw/lanes/sites-02-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_1 : Bank := rawBank% "raw/lanes/sites-02-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_2 : Bank := rawBank% "raw/lanes/sites-02-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_3 : Bank := rawBank% "raw/lanes/sites-02-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_4 : Bank := rawBank% "raw/lanes/sites-02-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_5 : Bank := rawBank% "raw/lanes/sites-02-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_6 : Bank := rawBank% "raw/lanes/sites-02-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites2_7 : Bank := rawBank% "raw/lanes/sites-02-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites2 : Bank := .fork 10239 (.fork 9215 (.fork 8703 sites2_0 sites2_1) (.fork 9727 sites2_2 sites2_3)) (.fork 11263 (.fork 10751 sites2_4 sites2_5) (.fork 11775 sites2_6 sites2_7))

/-- Exactly the words 8192 to 12287 are here, and each passes. -/
theorem sites2_ok : holdsBy (fun _ ↦ siteOk) sites2 8192 12288 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
