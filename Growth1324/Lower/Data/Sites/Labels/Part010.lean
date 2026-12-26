module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 40960 to 45055 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites10_0 : Bank := rawBank% "raw/lanes/sites-10-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_1 : Bank := rawBank% "raw/lanes/sites-10-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_2 : Bank := rawBank% "raw/lanes/sites-10-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_3 : Bank := rawBank% "raw/lanes/sites-10-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_4 : Bank := rawBank% "raw/lanes/sites-10-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_5 : Bank := rawBank% "raw/lanes/sites-10-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_6 : Bank := rawBank% "raw/lanes/sites-10-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites10_7 : Bank := rawBank% "raw/lanes/sites-10-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites10 : Bank := .fork 43007 (.fork 41983 (.fork 41471 sites10_0 sites10_1) (.fork 42495 sites10_2 sites10_3)) (.fork 44031 (.fork 43519 sites10_4 sites10_5) (.fork 44543 sites10_6 sites10_7))

/-- Exactly the words 40960 to 45055 are here, and each passes. -/
theorem sites10_ok : holdsBy (fun _ ↦ siteOk) sites10 40960 45056 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
