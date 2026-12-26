module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 4096 to 8191 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept1_0 : Bank := rawBank% "raw/lanes/kept-08.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_1 : Bank := rawBank% "raw/lanes/kept-09.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_2 : Bank := rawBank% "raw/lanes/kept-10.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_3 : Bank := rawBank% "raw/lanes/kept-11.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_4 : Bank := rawBank% "raw/lanes/kept-12.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_5 : Bank := rawBank% "raw/lanes/kept-13.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_6 : Bank := rawBank% "raw/lanes/kept-14.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept1_7 : Bank := rawBank% "raw/lanes/kept-15.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept1 : Bank := .fork 6143 (.fork 5119 (.fork 4607 kept1_0 kept1_1) (.fork 5631 kept1_2 kept1_3)) (.fork 7167 (.fork 6655 kept1_4 kept1_5) (.fork 7679 kept1_6 kept1_7))

/-- Exactly the words 4096 to 8191 are here, and each passes. -/
theorem kept1_ok : holdsBy keptOk kept1 4096 8192 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
