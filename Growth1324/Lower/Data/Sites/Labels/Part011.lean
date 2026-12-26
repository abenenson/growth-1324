module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 45056 to 49151 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites11_0 : Bank := rawBank% "raw/lanes/sites-11-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_1 : Bank := rawBank% "raw/lanes/sites-11-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_2 : Bank := rawBank% "raw/lanes/sites-11-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_3 : Bank := rawBank% "raw/lanes/sites-11-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_4 : Bank := rawBank% "raw/lanes/sites-11-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_5 : Bank := rawBank% "raw/lanes/sites-11-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_6 : Bank := rawBank% "raw/lanes/sites-11-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites11_7 : Bank := rawBank% "raw/lanes/sites-11-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites11 : Bank := .fork 47103 (.fork 46079 (.fork 45567 sites11_0 sites11_1) (.fork 46591 sites11_2 sites11_3)) (.fork 48127 (.fork 47615 sites11_4 sites11_5) (.fork 48639 sites11_6 sites11_7))

/-- Exactly the words 45056 to 49151 are here, and each passes. -/
theorem sites11_ok : holdsBy (fun _ ↦ siteOk) sites11 45056 49152 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
