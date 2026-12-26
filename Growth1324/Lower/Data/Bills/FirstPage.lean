module

public import Growth1324.Lower.Finite.Bills.StoredRows
public import Growth1324.Lower.Data.Copies.FirstPage
meta import Growth1324.Shared.TableCommands

/-! # One real page: 64 labels at eighty sites

Read from checked bytes. The page is closed: every paid beginning of a label of the page is on the page. It has the
bill words for a label with 14 cuts,
three labels with 17 letters, and labels whose bills are below 2^52 at every site. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.BillTest.Real
open Rule SiteWords

noncomputable def rowWord : ℕ := rawNat% "raw/bill-page/rows.bin" 256
noncomputable def indexWord : ℕ := rawNat% "raw/bill-page/index.bin" 32
noncomputable def cutWord : ℕ := rawNat% "raw/bill-page/cuts.bin" 916
noncomputable def seedWord : ℕ := rawNat% "raw/bill-page/seed.bin" 240
noncomputable def chainWord : ℕ := rawNat% "raw/bill-page/chain.bin" 80
noncomputable def bills : Bank := rawBank% "raw/bill-page/bills.bin" 1 240 64 0 64
  Domino.Motif.Bind.SiteWords.Bank.fork Domino.Motif.Bind.SiteWords.Bank.leaf

noncomputable def cell : ℕ → Ticks.Cell := Ticks.cellAt rowWord

/-- The pick table of the page. -/
noncomputable def index : PickTable ℕ := Ticks.tableOf cell 0 64 6

noncomputable def rows (j : ℕ) : Option BillRow :=
  bif Nat.blt j 64 then some (rowAt (cell j) indexWord cutWord j) else none

/-- The number `a` of a site. -/
noncomputable def chainAt (a : ℕ) : ℤ := Int.ofNat (chainWord >>> (64*a) % 2^64)

end Domino.Motif.Bind.BillTest.Real
