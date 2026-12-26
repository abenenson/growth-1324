module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 0 to 4095

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills0 : Bank := rawBank% "raw/bills/bills-000.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills1 : Bank := rawBank% "raw/bills/bills-001.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills2 : Bank := rawBank% "raw/bills/bills-002.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills3 : Bank := rawBank% "raw/bills/bills-003.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills4 : Bank := rawBank% "raw/bills/bills-004.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills5 : Bank := rawBank% "raw/bills/bills-005.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills6 : Bank := rawBank% "raw/bills/bills-006.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills7 : Bank := rawBank% "raw/bills/bills-007.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank0 : Bank := rawBank% "raw/bills/rows-00.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank0 : Bank := rawBank% "raw/bills/pages-00.bin" 1 1130 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills0_ok : bills0.holds (fun z ↦ billWord z && fits z) 0 512 = true := by decide +kernel
theorem bills1_ok : bills1.holds (fun z ↦ billWord z && fits z) 512 1024 = true := by decide +kernel
theorem bills2_ok : bills2.holds (fun z ↦ billWord z && fits z) 1024 1536 = true := by decide +kernel
theorem bills3_ok : bills3.holds (fun z ↦ billWord z && fits z) 1536 2048 = true := by decide +kernel
theorem bills4_ok : bills4.holds (fun z ↦ billWord z && fits z) 2048 2560 = true := by decide +kernel
theorem bills5_ok : bills5.holds (fun z ↦ billWord z && fits z) 2560 3072 = true := by decide +kernel
theorem bills6_ok : bills6.holds (fun z ↦ billWord z && fits z) 3072 3584 = true := by decide +kernel
theorem bills7_ok : bills7.holds (fun z ↦ billWord z && fits z) 3584 4096 = true := by decide +kernel
theorem rowBank0_ok : rowBank0.holds (fun _ ↦ true) 0 8 = true := by decide +kernel
theorem pageBank0_ok : pageBank0.holds (fun _ ↦ true) 0 32 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
