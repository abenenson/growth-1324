module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 24576 to 28671 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept6_0 : Bank := rawBank% "raw/lanes/kept-48.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_1 : Bank := rawBank% "raw/lanes/kept-49.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_2 : Bank := rawBank% "raw/lanes/kept-50.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_3 : Bank := rawBank% "raw/lanes/kept-51.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_4 : Bank := rawBank% "raw/lanes/kept-52.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_5 : Bank := rawBank% "raw/lanes/kept-53.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_6 : Bank := rawBank% "raw/lanes/kept-54.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept6_7 : Bank := rawBank% "raw/lanes/kept-55.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept6 : Bank := .fork 26623 (.fork 25599 (.fork 25087 kept6_0 kept6_1) (.fork 26111 kept6_2 kept6_3)) (.fork 27647 (.fork 27135 kept6_4 kept6_5) (.fork 28159 kept6_6 kept6_7))

/-- Exactly the words 24576 to 28671 are here, and each passes. -/
theorem kept6_ok : holdsBy keptOk kept6 24576 28672 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
