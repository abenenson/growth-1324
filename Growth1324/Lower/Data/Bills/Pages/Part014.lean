module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 57344 to 59648

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills112 : Bank := rawBank% "raw/bills/bills-112.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills113 : Bank := rawBank% "raw/bills/bills-113.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills114 : Bank := rawBank% "raw/bills/bills-114.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills115 : Bank := rawBank% "raw/bills/bills-115.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills116 : Bank := rawBank% "raw/bills/bills-116.bin" 1 240 257 0 257
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank14 : Bank := rawBank% "raw/bills/rows-14.bin" 1 2048 5 0 5
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank14 : Bank := rawBank% "raw/bills/pages-14.bin" 1 3512 19 0 19
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills112_ok : bills112.holds (fun z ↦ billWord z && fits z) 57344 57856 = true := by decide +kernel
theorem bills113_ok : bills113.holds (fun z ↦ billWord z && fits z) 57856 58368 = true := by decide +kernel
theorem bills114_ok : bills114.holds (fun z ↦ billWord z && fits z) 58368 58880 = true := by decide +kernel
theorem bills115_ok : bills115.holds (fun z ↦ billWord z && fits z) 58880 59392 = true := by decide +kernel
theorem bills116_ok : bills116.holds (fun z ↦ billWord z && fits z) 59392 59649 = true := by decide +kernel
theorem rowBank14_ok : rowBank14.holds (fun _ ↦ true) 112 117 = true := by decide +kernel
theorem pageBank14_ok : pageBank14.holds (fun _ ↦ true) 448 467 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
