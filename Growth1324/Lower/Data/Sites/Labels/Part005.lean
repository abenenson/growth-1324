module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 20480 to 24575 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites5_0 : Bank := rawBank% "raw/lanes/sites-05-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_1 : Bank := rawBank% "raw/lanes/sites-05-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_2 : Bank := rawBank% "raw/lanes/sites-05-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_3 : Bank := rawBank% "raw/lanes/sites-05-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_4 : Bank := rawBank% "raw/lanes/sites-05-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_5 : Bank := rawBank% "raw/lanes/sites-05-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_6 : Bank := rawBank% "raw/lanes/sites-05-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites5_7 : Bank := rawBank% "raw/lanes/sites-05-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites5 : Bank := .fork 22527 (.fork 21503 (.fork 20991 sites5_0 sites5_1) (.fork 22015 sites5_2 sites5_3)) (.fork 23551 (.fork 23039 sites5_4 sites5_5) (.fork 24063 sites5_6 sites5_7))

/-- Exactly the words 20480 to 24575 are here, and each passes. -/
theorem sites5_ok : holdsBy (fun _ ↦ siteOk) sites5 20480 24576 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
