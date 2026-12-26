module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 20480 to 24575 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept5_0 : Bank := rawBank% "raw/lanes/kept-40.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_1 : Bank := rawBank% "raw/lanes/kept-41.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_2 : Bank := rawBank% "raw/lanes/kept-42.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_3 : Bank := rawBank% "raw/lanes/kept-43.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_4 : Bank := rawBank% "raw/lanes/kept-44.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_5 : Bank := rawBank% "raw/lanes/kept-45.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_6 : Bank := rawBank% "raw/lanes/kept-46.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept5_7 : Bank := rawBank% "raw/lanes/kept-47.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept5 : Bank := .fork 22527 (.fork 21503 (.fork 20991 kept5_0 kept5_1) (.fork 22015 kept5_2 kept5_3)) (.fork 23551 (.fork 23039 kept5_4 kept5_5) (.fork 24063 kept5_6 kept5_7))

/-- Exactly the words 20480 to 24575 are here, and each passes. -/
theorem kept5_ok : holdsBy keptOk kept5 20480 24576 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
