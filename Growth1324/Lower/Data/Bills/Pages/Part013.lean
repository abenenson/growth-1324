module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 53248 to 57343

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills104 : Bank := rawBank% "raw/bills/bills-104.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills105 : Bank := rawBank% "raw/bills/bills-105.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills106 : Bank := rawBank% "raw/bills/bills-106.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills107 : Bank := rawBank% "raw/bills/bills-107.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills108 : Bank := rawBank% "raw/bills/bills-108.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills109 : Bank := rawBank% "raw/bills/bills-109.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills110 : Bank := rawBank% "raw/bills/bills-110.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills111 : Bank := rawBank% "raw/bills/bills-111.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank13 : Bank := rawBank% "raw/bills/rows-13.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank13 : Bank := rawBank% "raw/bills/pages-13.bin" 1 2760 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills104_ok : bills104.holds (fun z ↦ billWord z && fits z) 53248 53760 = true := by decide +kernel
theorem bills105_ok : bills105.holds (fun z ↦ billWord z && fits z) 53760 54272 = true := by decide +kernel
theorem bills106_ok : bills106.holds (fun z ↦ billWord z && fits z) 54272 54784 = true := by decide +kernel
theorem bills107_ok : bills107.holds (fun z ↦ billWord z && fits z) 54784 55296 = true := by decide +kernel
theorem bills108_ok : bills108.holds (fun z ↦ billWord z && fits z) 55296 55808 = true := by decide +kernel
theorem bills109_ok : bills109.holds (fun z ↦ billWord z && fits z) 55808 56320 = true := by decide +kernel
theorem bills110_ok : bills110.holds (fun z ↦ billWord z && fits z) 56320 56832 = true := by decide +kernel
theorem bills111_ok : bills111.holds (fun z ↦ billWord z && fits z) 56832 57344 = true := by decide +kernel
theorem rowBank13_ok : rowBank13.holds (fun _ ↦ true) 104 112 = true := by decide +kernel
theorem pageBank13_ok : pageBank13.holds (fun _ ↦ true) 416 448 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
