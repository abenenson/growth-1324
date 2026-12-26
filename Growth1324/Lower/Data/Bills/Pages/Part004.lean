module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 16384 to 20479

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills32 : Bank := rawBank% "raw/bills/bills-032.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills33 : Bank := rawBank% "raw/bills/bills-033.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills34 : Bank := rawBank% "raw/bills/bills-034.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills35 : Bank := rawBank% "raw/bills/bills-035.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills36 : Bank := rawBank% "raw/bills/bills-036.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills37 : Bank := rawBank% "raw/bills/bills-037.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills38 : Bank := rawBank% "raw/bills/bills-038.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills39 : Bank := rawBank% "raw/bills/bills-039.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank4 : Bank := rawBank% "raw/bills/rows-04.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank4 : Bank := rawBank% "raw/bills/pages-04.bin" 1 1622 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills32_ok : bills32.holds (fun z ↦ billWord z && fits z) 16384 16896 = true := by decide +kernel
theorem bills33_ok : bills33.holds (fun z ↦ billWord z && fits z) 16896 17408 = true := by decide +kernel
theorem bills34_ok : bills34.holds (fun z ↦ billWord z && fits z) 17408 17920 = true := by decide +kernel
theorem bills35_ok : bills35.holds (fun z ↦ billWord z && fits z) 17920 18432 = true := by decide +kernel
theorem bills36_ok : bills36.holds (fun z ↦ billWord z && fits z) 18432 18944 = true := by decide +kernel
theorem bills37_ok : bills37.holds (fun z ↦ billWord z && fits z) 18944 19456 = true := by decide +kernel
theorem bills38_ok : bills38.holds (fun z ↦ billWord z && fits z) 19456 19968 = true := by decide +kernel
theorem bills39_ok : bills39.holds (fun z ↦ billWord z && fits z) 19968 20480 = true := by decide +kernel
theorem rowBank4_ok : rowBank4.holds (fun _ ↦ true) 32 40 = true := by decide +kernel
theorem pageBank4_ok : pageBank4.holds (fun _ ↦ true) 128 160 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
