module

public import Growth1324.Lower.Finite.Sites.Packing.WordBanks
meta import Growth1324.Shared.TableCommands

/-! # The floors of the kept rows, words 28672 to 29485 -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)

noncomputable def kept7_0 : Bank := rawBank% "raw/lanes/kept-56.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def kept7_1 : Bank := rawBank% "raw/lanes/kept-57.bin" 1 240 302 0 302
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def kept7 : Bank := .fork 29183 kept7_0 kept7_1

/-- Exactly the words 28672 to 29485 are here, and each passes. -/
theorem kept7_ok : holdsBy keptOk kept7 28672 29486 = true := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
