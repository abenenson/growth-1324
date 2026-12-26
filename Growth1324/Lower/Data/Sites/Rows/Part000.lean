module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 0 to 4095 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept0_0 : Bank := rawBank% "raw/lanes/kept-00.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_1 : Bank := rawBank% "raw/lanes/kept-01.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_2 : Bank := rawBank% "raw/lanes/kept-02.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_3 : Bank := rawBank% "raw/lanes/kept-03.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_4 : Bank := rawBank% "raw/lanes/kept-04.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_5 : Bank := rawBank% "raw/lanes/kept-05.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_6 : Bank := rawBank% "raw/lanes/kept-06.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept0_7 : Bank := rawBank% "raw/lanes/kept-07.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept0 : Bank := .fork 2047 (.fork 1023 (.fork 511 kept0_0 kept0_1) (.fork 1535 kept0_2 kept0_3)) (.fork 3071 (.fork 2559 kept0_4 kept0_5) (.fork 3583 kept0_6 kept0_7))

/-- Exactly the words 0 to 4095 are here, and each passes. -/
theorem kept0_ok : holdsBy keptOk kept0 0 4096 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
