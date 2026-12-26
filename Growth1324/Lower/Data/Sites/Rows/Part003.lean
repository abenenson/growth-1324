module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 12288 to 16383 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept3_0 : Bank := rawBank% "raw/lanes/kept-24.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_1 : Bank := rawBank% "raw/lanes/kept-25.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_2 : Bank := rawBank% "raw/lanes/kept-26.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_3 : Bank := rawBank% "raw/lanes/kept-27.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_4 : Bank := rawBank% "raw/lanes/kept-28.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_5 : Bank := rawBank% "raw/lanes/kept-29.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_6 : Bank := rawBank% "raw/lanes/kept-30.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept3_7 : Bank := rawBank% "raw/lanes/kept-31.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept3 : Bank := .fork 14335 (.fork 13311 (.fork 12799 kept3_0 kept3_1) (.fork 13823 kept3_2 kept3_3)) (.fork 15359 (.fork 14847 kept3_4 kept3_5) (.fork 15871 kept3_6 kept3_7))

/-- Exactly the words 12288 to 16383 are here, and each passes. -/
theorem kept3_ok : holdsBy keptOk kept3 12288 16384 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
