module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 4096 to 8191

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills8 : Bank := rawBank% "raw/bills/bills-008.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills9 : Bank := rawBank% "raw/bills/bills-009.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills10 : Bank := rawBank% "raw/bills/bills-010.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills11 : Bank := rawBank% "raw/bills/bills-011.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills12 : Bank := rawBank% "raw/bills/bills-012.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills13 : Bank := rawBank% "raw/bills/bills-013.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills14 : Bank := rawBank% "raw/bills/bills-014.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills15 : Bank := rawBank% "raw/bills/bills-015.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank1 : Bank := rawBank% "raw/bills/rows-01.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank1 : Bank := rawBank% "raw/bills/pages-01.bin" 1 1258 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills8_ok : bills8.holds (fun z ↦ billWord z && fits z) 4096 4608 = true := by decide +kernel
theorem bills9_ok : bills9.holds (fun z ↦ billWord z && fits z) 4608 5120 = true := by decide +kernel
theorem bills10_ok : bills10.holds (fun z ↦ billWord z && fits z) 5120 5632 = true := by decide +kernel
theorem bills11_ok : bills11.holds (fun z ↦ billWord z && fits z) 5632 6144 = true := by decide +kernel
theorem bills12_ok : bills12.holds (fun z ↦ billWord z && fits z) 6144 6656 = true := by decide +kernel
theorem bills13_ok : bills13.holds (fun z ↦ billWord z && fits z) 6656 7168 = true := by decide +kernel
theorem bills14_ok : bills14.holds (fun z ↦ billWord z && fits z) 7168 7680 = true := by decide +kernel
theorem bills15_ok : bills15.holds (fun z ↦ billWord z && fits z) 7680 8192 = true := by decide +kernel
theorem rowBank1_ok : rowBank1.holds (fun _ ↦ true) 8 16 = true := by decide +kernel
theorem pageBank1_ok : pageBank1.holds (fun _ ↦ true) 32 64 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
