module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 20480 to 24575

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills40 : Bank := rawBank% "raw/bills/bills-040.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills41 : Bank := rawBank% "raw/bills/bills-041.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills42 : Bank := rawBank% "raw/bills/bills-042.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills43 : Bank := rawBank% "raw/bills/bills-043.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills44 : Bank := rawBank% "raw/bills/bills-044.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills45 : Bank := rawBank% "raw/bills/bills-045.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills46 : Bank := rawBank% "raw/bills/bills-046.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills47 : Bank := rawBank% "raw/bills/bills-047.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank5 : Bank := rawBank% "raw/bills/rows-05.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank5 : Bank := rawBank% "raw/bills/pages-05.bin" 1 1474 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills40_ok : bills40.holds (fun z ↦ billWord z && fits z) 20480 20992 = true := by decide +kernel
theorem bills41_ok : bills41.holds (fun z ↦ billWord z && fits z) 20992 21504 = true := by decide +kernel
theorem bills42_ok : bills42.holds (fun z ↦ billWord z && fits z) 21504 22016 = true := by decide +kernel
theorem bills43_ok : bills43.holds (fun z ↦ billWord z && fits z) 22016 22528 = true := by decide +kernel
theorem bills44_ok : bills44.holds (fun z ↦ billWord z && fits z) 22528 23040 = true := by decide +kernel
theorem bills45_ok : bills45.holds (fun z ↦ billWord z && fits z) 23040 23552 = true := by decide +kernel
theorem bills46_ok : bills46.holds (fun z ↦ billWord z && fits z) 23552 24064 = true := by decide +kernel
theorem bills47_ok : bills47.holds (fun z ↦ billWord z && fits z) 24064 24576 = true := by decide +kernel
theorem rowBank5_ok : rowBank5.holds (fun _ ↦ true) 40 48 = true := by decide +kernel
theorem pageBank5_ok : pageBank5.holds (fun _ ↦ true) 160 192 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
