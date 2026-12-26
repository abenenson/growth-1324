module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 12288 to 16383

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills24 : Bank := rawBank% "raw/bills/bills-024.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills25 : Bank := rawBank% "raw/bills/bills-025.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills26 : Bank := rawBank% "raw/bills/bills-026.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills27 : Bank := rawBank% "raw/bills/bills-027.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills28 : Bank := rawBank% "raw/bills/bills-028.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills29 : Bank := rawBank% "raw/bills/bills-029.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills30 : Bank := rawBank% "raw/bills/bills-030.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills31 : Bank := rawBank% "raw/bills/bills-031.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank3 : Bank := rawBank% "raw/bills/rows-03.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank3 : Bank := rawBank% "raw/bills/pages-03.bin" 1 1400 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills24_ok : bills24.holds (fun z ↦ billWord z && fits z) 12288 12800 = true := by decide +kernel
theorem bills25_ok : bills25.holds (fun z ↦ billWord z && fits z) 12800 13312 = true := by decide +kernel
theorem bills26_ok : bills26.holds (fun z ↦ billWord z && fits z) 13312 13824 = true := by decide +kernel
theorem bills27_ok : bills27.holds (fun z ↦ billWord z && fits z) 13824 14336 = true := by decide +kernel
theorem bills28_ok : bills28.holds (fun z ↦ billWord z && fits z) 14336 14848 = true := by decide +kernel
theorem bills29_ok : bills29.holds (fun z ↦ billWord z && fits z) 14848 15360 = true := by decide +kernel
theorem bills30_ok : bills30.holds (fun z ↦ billWord z && fits z) 15360 15872 = true := by decide +kernel
theorem bills31_ok : bills31.holds (fun z ↦ billWord z && fits z) 15872 16384 = true := by decide +kernel
theorem rowBank3_ok : rowBank3.holds (fun _ ↦ true) 24 32 = true := by decide +kernel
theorem pageBank3_ok : pageBank3.holds (fun _ ↦ true) 96 128 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
