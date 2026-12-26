module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 45056 to 49151

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills88 : Bank := rawBank% "raw/bills/bills-088.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills89 : Bank := rawBank% "raw/bills/bills-089.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills90 : Bank := rawBank% "raw/bills/bills-090.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills91 : Bank := rawBank% "raw/bills/bills-091.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills92 : Bank := rawBank% "raw/bills/bills-092.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills93 : Bank := rawBank% "raw/bills/bills-093.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills94 : Bank := rawBank% "raw/bills/bills-094.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills95 : Bank := rawBank% "raw/bills/bills-095.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank11 : Bank := rawBank% "raw/bills/rows-11.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank11 : Bank := rawBank% "raw/bills/pages-11.bin" 1 2146 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills88_ok : bills88.holds (fun z ↦ billWord z && fits z) 45056 45568 = true := by decide +kernel
theorem bills89_ok : bills89.holds (fun z ↦ billWord z && fits z) 45568 46080 = true := by decide +kernel
theorem bills90_ok : bills90.holds (fun z ↦ billWord z && fits z) 46080 46592 = true := by decide +kernel
theorem bills91_ok : bills91.holds (fun z ↦ billWord z && fits z) 46592 47104 = true := by decide +kernel
theorem bills92_ok : bills92.holds (fun z ↦ billWord z && fits z) 47104 47616 = true := by decide +kernel
theorem bills93_ok : bills93.holds (fun z ↦ billWord z && fits z) 47616 48128 = true := by decide +kernel
theorem bills94_ok : bills94.holds (fun z ↦ billWord z && fits z) 48128 48640 = true := by decide +kernel
theorem bills95_ok : bills95.holds (fun z ↦ billWord z && fits z) 48640 49152 = true := by decide +kernel
theorem rowBank11_ok : rowBank11.holds (fun _ ↦ true) 88 96 = true := by decide +kernel
theorem pageBank11_ok : pageBank11.holds (fun _ ↦ true) 352 384 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
