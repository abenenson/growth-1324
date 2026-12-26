module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 49152 to 53247

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills96 : Bank := rawBank% "raw/bills/bills-096.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills97 : Bank := rawBank% "raw/bills/bills-097.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills98 : Bank := rawBank% "raw/bills/bills-098.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills99 : Bank := rawBank% "raw/bills/bills-099.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills100 : Bank := rawBank% "raw/bills/bills-100.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills101 : Bank := rawBank% "raw/bills/bills-101.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills102 : Bank := rawBank% "raw/bills/bills-102.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills103 : Bank := rawBank% "raw/bills/bills-103.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank12 : Bank := rawBank% "raw/bills/rows-12.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank12 : Bank := rawBank% "raw/bills/pages-12.bin" 1 2442 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills96_ok : bills96.holds (fun z ↦ billWord z && fits z) 49152 49664 = true := by decide +kernel
theorem bills97_ok : bills97.holds (fun z ↦ billWord z && fits z) 49664 50176 = true := by decide +kernel
theorem bills98_ok : bills98.holds (fun z ↦ billWord z && fits z) 50176 50688 = true := by decide +kernel
theorem bills99_ok : bills99.holds (fun z ↦ billWord z && fits z) 50688 51200 = true := by decide +kernel
theorem bills100_ok : bills100.holds (fun z ↦ billWord z && fits z) 51200 51712 = true := by decide +kernel
theorem bills101_ok : bills101.holds (fun z ↦ billWord z && fits z) 51712 52224 = true := by decide +kernel
theorem bills102_ok : bills102.holds (fun z ↦ billWord z && fits z) 52224 52736 = true := by decide +kernel
theorem bills103_ok : bills103.holds (fun z ↦ billWord z && fits z) 52736 53248 = true := by decide +kernel
theorem rowBank12_ok : rowBank12.holds (fun _ ↦ true) 96 104 = true := by decide +kernel
theorem pageBank12_ok : pageBank12.holds (fun _ ↦ true) 384 416 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
