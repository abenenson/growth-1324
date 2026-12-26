module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 28672 to 32767

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills56 : Bank := rawBank% "raw/bills/bills-056.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills57 : Bank := rawBank% "raw/bills/bills-057.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills58 : Bank := rawBank% "raw/bills/bills-058.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills59 : Bank := rawBank% "raw/bills/bills-059.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills60 : Bank := rawBank% "raw/bills/bills-060.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills61 : Bank := rawBank% "raw/bills/bills-061.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills62 : Bank := rawBank% "raw/bills/bills-062.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills63 : Bank := rawBank% "raw/bills/bills-063.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank7 : Bank := rawBank% "raw/bills/rows-07.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank7 : Bank := rawBank% "raw/bills/pages-07.bin" 1 1782 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills56_ok : bills56.holds (fun z ↦ billWord z && fits z) 28672 29184 = true := by decide +kernel
theorem bills57_ok : bills57.holds (fun z ↦ billWord z && fits z) 29184 29696 = true := by decide +kernel
theorem bills58_ok : bills58.holds (fun z ↦ billWord z && fits z) 29696 30208 = true := by decide +kernel
theorem bills59_ok : bills59.holds (fun z ↦ billWord z && fits z) 30208 30720 = true := by decide +kernel
theorem bills60_ok : bills60.holds (fun z ↦ billWord z && fits z) 30720 31232 = true := by decide +kernel
theorem bills61_ok : bills61.holds (fun z ↦ billWord z && fits z) 31232 31744 = true := by decide +kernel
theorem bills62_ok : bills62.holds (fun z ↦ billWord z && fits z) 31744 32256 = true := by decide +kernel
theorem bills63_ok : bills63.holds (fun z ↦ billWord z && fits z) 32256 32768 = true := by decide +kernel
theorem rowBank7_ok : rowBank7.holds (fun _ ↦ true) 56 64 = true := by decide +kernel
theorem pageBank7_ok : pageBank7.holds (fun _ ↦ true) 224 256 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
