module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 16384 to 20479 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept4_0 : Bank := rawBank% "raw/lanes/kept-32.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_1 : Bank := rawBank% "raw/lanes/kept-33.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_2 : Bank := rawBank% "raw/lanes/kept-34.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_3 : Bank := rawBank% "raw/lanes/kept-35.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_4 : Bank := rawBank% "raw/lanes/kept-36.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_5 : Bank := rawBank% "raw/lanes/kept-37.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_6 : Bank := rawBank% "raw/lanes/kept-38.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept4_7 : Bank := rawBank% "raw/lanes/kept-39.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept4 : Bank := .fork 18431 (.fork 17407 (.fork 16895 kept4_0 kept4_1) (.fork 17919 kept4_2 kept4_3)) (.fork 19455 (.fork 18943 kept4_4 kept4_5) (.fork 19967 kept4_6 kept4_7))

/-- Exactly the words 16384 to 20479 are here, and each passes. -/
theorem kept4_ok : holdsBy keptOk kept4 16384 20480 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
