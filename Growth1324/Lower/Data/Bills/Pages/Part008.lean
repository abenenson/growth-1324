module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 32768 to 36863

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills64 : Bank := rawBank% "raw/bills/bills-064.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills65 : Bank := rawBank% "raw/bills/bills-065.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills66 : Bank := rawBank% "raw/bills/bills-066.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills67 : Bank := rawBank% "raw/bills/bills-067.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills68 : Bank := rawBank% "raw/bills/bills-068.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills69 : Bank := rawBank% "raw/bills/bills-069.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills70 : Bank := rawBank% "raw/bills/bills-070.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills71 : Bank := rawBank% "raw/bills/bills-071.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank8 : Bank := rawBank% "raw/bills/rows-08.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank8 : Bank := rawBank% "raw/bills/pages-08.bin" 1 1730 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills64_ok : bills64.holds (fun z ↦ billWord z && fits z) 32768 33280 = true := by decide +kernel
theorem bills65_ok : bills65.holds (fun z ↦ billWord z && fits z) 33280 33792 = true := by decide +kernel
theorem bills66_ok : bills66.holds (fun z ↦ billWord z && fits z) 33792 34304 = true := by decide +kernel
theorem bills67_ok : bills67.holds (fun z ↦ billWord z && fits z) 34304 34816 = true := by decide +kernel
theorem bills68_ok : bills68.holds (fun z ↦ billWord z && fits z) 34816 35328 = true := by decide +kernel
theorem bills69_ok : bills69.holds (fun z ↦ billWord z && fits z) 35328 35840 = true := by decide +kernel
theorem bills70_ok : bills70.holds (fun z ↦ billWord z && fits z) 35840 36352 = true := by decide +kernel
theorem bills71_ok : bills71.holds (fun z ↦ billWord z && fits z) 36352 36864 = true := by decide +kernel
theorem rowBank8_ok : rowBank8.holds (fun _ ↦ true) 64 72 = true := by decide +kernel
theorem pageBank8_ok : pageBank8.holds (fun _ ↦ true) 256 288 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
