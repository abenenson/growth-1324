module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 8192 to 12287

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills16 : Bank := rawBank% "raw/bills/bills-016.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills17 : Bank := rawBank% "raw/bills/bills-017.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills18 : Bank := rawBank% "raw/bills/bills-018.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills19 : Bank := rawBank% "raw/bills/bills-019.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills20 : Bank := rawBank% "raw/bills/bills-020.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills21 : Bank := rawBank% "raw/bills/bills-021.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills22 : Bank := rawBank% "raw/bills/bills-022.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills23 : Bank := rawBank% "raw/bills/bills-023.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank2 : Bank := rawBank% "raw/bills/rows-02.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank2 : Bank := rawBank% "raw/bills/pages-02.bin" 1 1110 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills16_ok : bills16.holds (fun z ↦ billWord z && fits z) 8192 8704 = true := by decide +kernel
theorem bills17_ok : bills17.holds (fun z ↦ billWord z && fits z) 8704 9216 = true := by decide +kernel
theorem bills18_ok : bills18.holds (fun z ↦ billWord z && fits z) 9216 9728 = true := by decide +kernel
theorem bills19_ok : bills19.holds (fun z ↦ billWord z && fits z) 9728 10240 = true := by decide +kernel
theorem bills20_ok : bills20.holds (fun z ↦ billWord z && fits z) 10240 10752 = true := by decide +kernel
theorem bills21_ok : bills21.holds (fun z ↦ billWord z && fits z) 10752 11264 = true := by decide +kernel
theorem bills22_ok : bills22.holds (fun z ↦ billWord z && fits z) 11264 11776 = true := by decide +kernel
theorem bills23_ok : bills23.holds (fun z ↦ billWord z && fits z) 11776 12288 = true := by decide +kernel
theorem rowBank2_ok : rowBank2.holds (fun _ ↦ true) 16 24 = true := by decide +kernel
theorem pageBank2_ok : pageBank2.holds (fun _ ↦ true) 64 96 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
