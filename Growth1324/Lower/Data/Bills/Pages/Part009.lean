module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 36864 to 40959

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills72 : Bank := rawBank% "raw/bills/bills-072.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills73 : Bank := rawBank% "raw/bills/bills-073.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills74 : Bank := rawBank% "raw/bills/bills-074.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills75 : Bank := rawBank% "raw/bills/bills-075.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills76 : Bank := rawBank% "raw/bills/bills-076.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills77 : Bank := rawBank% "raw/bills/bills-077.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills78 : Bank := rawBank% "raw/bills/bills-078.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills79 : Bank := rawBank% "raw/bills/bills-079.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank9 : Bank := rawBank% "raw/bills/rows-09.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank9 : Bank := rawBank% "raw/bills/pages-09.bin" 1 1992 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills72_ok : bills72.holds (fun z ↦ billWord z && fits z) 36864 37376 = true := by decide +kernel
theorem bills73_ok : bills73.holds (fun z ↦ billWord z && fits z) 37376 37888 = true := by decide +kernel
theorem bills74_ok : bills74.holds (fun z ↦ billWord z && fits z) 37888 38400 = true := by decide +kernel
theorem bills75_ok : bills75.holds (fun z ↦ billWord z && fits z) 38400 38912 = true := by decide +kernel
theorem bills76_ok : bills76.holds (fun z ↦ billWord z && fits z) 38912 39424 = true := by decide +kernel
theorem bills77_ok : bills77.holds (fun z ↦ billWord z && fits z) 39424 39936 = true := by decide +kernel
theorem bills78_ok : bills78.holds (fun z ↦ billWord z && fits z) 39936 40448 = true := by decide +kernel
theorem bills79_ok : bills79.holds (fun z ↦ billWord z && fits z) 40448 40960 = true := by decide +kernel
theorem rowBank9_ok : rowBank9.holds (fun _ ↦ true) 72 80 = true := by decide +kernel
theorem pageBank9_ok : pageBank9.holds (fun _ ↦ true) 288 320 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
