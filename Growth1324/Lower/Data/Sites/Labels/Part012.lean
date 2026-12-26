module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The words of the labels at the places 49152 to 53247 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def sites12_0 : Bank := rawBank% "raw/lanes/sites-12-0.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_1 : Bank := rawBank% "raw/lanes/sites-12-1.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_2 : Bank := rawBank% "raw/lanes/sites-12-2.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_3 : Bank := rawBank% "raw/lanes/sites-12-3.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_4 : Bank := rawBank% "raw/lanes/sites-12-4.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_5 : Bank := rawBank% "raw/lanes/sites-12-5.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_6 : Bank := rawBank% "raw/lanes/sites-12-6.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def sites12_7 : Bank := rawBank% "raw/lanes/sites-12-7.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def sites12 : Bank := .fork 51199 (.fork 50175 (.fork 49663 sites12_0 sites12_1) (.fork 50687 sites12_2 sites12_3)) (.fork 52223 (.fork 51711 sites12_4 sites12_5) (.fork 52735 sites12_6 sites12_7))

/-- Exactly the words 49152 to 53247 are here, and each passes. -/
theorem sites12_ok : holdsBy (fun _ ↦ siteOk) sites12 49152 53248 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
