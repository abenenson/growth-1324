module

public import Growth1324.Lower.Finite.Bills.SiteReads
meta import Growth1324.Shared.TableCommands

/-! # Bills, copies and cuts 24576 to 28671

The words are read from checked bytes. Each test proves that exactly its words are there. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
open SiteWords

noncomputable def bills48 : Bank := rawBank% "raw/bills/bills-048.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills49 : Bank := rawBank% "raw/bills/bills-049.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills50 : Bank := rawBank% "raw/bills/bills-050.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills51 : Bank := rawBank% "raw/bills/bills-051.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills52 : Bank := rawBank% "raw/bills/bills-052.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills53 : Bank := rawBank% "raw/bills/bills-053.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills54 : Bank := rawBank% "raw/bills/bills-054.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def bills55 : Bank := rawBank% "raw/bills/bills-055.bin" 1 240 512 0 512
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def rowBank6 : Bank := rawBank% "raw/bills/rows-06.bin" 1 2048 8 0 8
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf
noncomputable def pageBank6 : Bank := rawBank% "raw/bills/pages-06.bin" 1 1690 32 0 32
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

theorem bills48_ok : bills48.holds (fun z ↦ billWord z && fits z) 24576 25088 = true := by decide +kernel
theorem bills49_ok : bills49.holds (fun z ↦ billWord z && fits z) 25088 25600 = true := by decide +kernel
theorem bills50_ok : bills50.holds (fun z ↦ billWord z && fits z) 25600 26112 = true := by decide +kernel
theorem bills51_ok : bills51.holds (fun z ↦ billWord z && fits z) 26112 26624 = true := by decide +kernel
theorem bills52_ok : bills52.holds (fun z ↦ billWord z && fits z) 26624 27136 = true := by decide +kernel
theorem bills53_ok : bills53.holds (fun z ↦ billWord z && fits z) 27136 27648 = true := by decide +kernel
theorem bills54_ok : bills54.holds (fun z ↦ billWord z && fits z) 27648 28160 = true := by decide +kernel
theorem bills55_ok : bills55.holds (fun z ↦ billWord z && fits z) 28160 28672 = true := by decide +kernel
theorem rowBank6_ok : rowBank6.holds (fun _ ↦ true) 48 56 = true := by decide +kernel
theorem pageBank6_ok : pageBank6.holds (fun _ ↦ true) 192 224 = true := by decide +kernel

end Domino.Motif.Bind.BillTest.Store
