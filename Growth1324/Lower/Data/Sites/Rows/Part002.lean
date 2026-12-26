module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 8192 to 12287 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept2_0 : Bank := rawBank% "raw/lanes/kept-16.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_1 : Bank := rawBank% "raw/lanes/kept-17.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_2 : Bank := rawBank% "raw/lanes/kept-18.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_3 : Bank := rawBank% "raw/lanes/kept-19.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_4 : Bank := rawBank% "raw/lanes/kept-20.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_5 : Bank := rawBank% "raw/lanes/kept-21.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_6 : Bank := rawBank% "raw/lanes/kept-22.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept2_7 : Bank := rawBank% "raw/lanes/kept-23.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept2 : Bank := .fork 10239 (.fork 9215 (.fork 8703 kept2_0 kept2_1) (.fork 9727 kept2_2 kept2_3)) (.fork 11263 (.fork 10751 kept2_4 kept2_5) (.fork 11775 kept2_6 kept2_7))

/-- Exactly the words 8192 to 12287 are here, and each passes. -/
theorem kept2_ok : holdsBy keptOk kept2 8192 12288 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
