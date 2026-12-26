module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 40960 to 45055

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills80 : Bank := rawBank% "raw/bills/bills-080.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills81 : Bank := rawBank% "raw/bills/bills-081.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills82 : Bank := rawBank% "raw/bills/bills-082.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills83 : Bank := rawBank% "raw/bills/bills-083.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills84 : Bank := rawBank% "raw/bills/bills-084.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills85 : Bank := rawBank% "raw/bills/bills-085.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills86 : Bank := rawBank% "raw/bills/bills-086.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills87 : Bank := rawBank% "raw/bills/bills-087.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank10 : Bank := rawBank% "raw/bills/rows-10.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank10 : Bank := rawBank% "raw/bills/pages-10.bin" 1 2128 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills80_ok : bills80.holds (fun z ↦ billWord z && fits z) 40960 41472 = true := by decide +kernel
theorem bills81_ok : bills81.holds (fun z ↦ billWord z && fits z) 41472 41984 = true := by decide +kernel
theorem bills82_ok : bills82.holds (fun z ↦ billWord z && fits z) 41984 42496 = true := by decide +kernel
theorem bills83_ok : bills83.holds (fun z ↦ billWord z && fits z) 42496 43008 = true := by decide +kernel
theorem bills84_ok : bills84.holds (fun z ↦ billWord z && fits z) 43008 43520 = true := by decide +kernel
theorem bills85_ok : bills85.holds (fun z ↦ billWord z && fits z) 43520 44032 = true := by decide +kernel
theorem bills86_ok : bills86.holds (fun z ↦ billWord z && fits z) 44032 44544 = true := by decide +kernel
theorem bills87_ok : bills87.holds (fun z ↦ billWord z && fits z) 44544 45056 = true := by decide +kernel
theorem rowBank10_ok : rowBank10.holds (fun _ ↦ true) 80 88 = true := by decide +kernel
theorem pageBank10_ok : pageBank10.holds (fun _ ↦ true) 320 352 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
