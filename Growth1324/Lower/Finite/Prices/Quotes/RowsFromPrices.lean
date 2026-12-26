module

public import Growth1324.Lower.Finite.Prices.Quotes.SourceLines
public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest
public import Growth1324.Lower.Finite.Prices.Quotes.Pages.SourceMarks
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.AllAddresses
public import Growth1324.Lower.Finite.Prices.Quotes.Pages.AllPairs

/-! # From the prices to paid rows

`rows_of_payment` puts everything but the prices and the chart cells into `Paid.rows_paid`: the marks, the complete codes, the target, the
corner and the address tests. `quotes_step` joins ranges of paid prices. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct (Code)
open Checker.Direct.Chart
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Bind.Ticks.Real (ps)

/-- Adjacent ranges of prices join, for any ledger and any list. -/
theorem block_step (d : Checker.Direct.Chart.Ledger) {l : List (Code × Checker.Mark)} {f : Quote} {a m n : ℕ} (h : d.block l f a m = true)
    (k : d.block l f (a+m) n = true) : d.block l f a (m+n) = true := by
  simp only [Ledger.block,List.take_add,List.drop_drop,List.all_append,Bool.and_eq_true] at *
  exact ⟨h,k⟩

/-- All 2,400 codes are complete profiles. -/
theorem sources_whole : wholeOk ps = true := by decide +kernel

/-- The quotes equal the source prices on the slice of `ps` obtained by dropping `a` rows and taking up to `k`. -/
@[irreducible] def QuotesPaid (a k : ℕ) : Prop := ledger.block ps PageCells.Paid.price a k = true

/-- A kernel test of a block gives its prices. -/
theorem quotes_of {b a k : ℕ} (ok : blockOk b a k = true) : QuotesPaid a k := by
  unfold QuotesPaid
  exact block_paid lined ok

theorem quotes_step {a m n : ℕ} (l : QuotesPaid a m) (r : QuotesPaid (a+m) n) : QuotesPaid a (m+n) := by
  unfold QuotesPaid at *
  exact block_step ledger l r

/-- The stored parameters of the prices belong to the discount 1000000/11000001. -/
theorem target_ok : rationalTarget 11000001 1000000 MenuPage.config = true := by decide +kernel

/-- **All 2,400 rows are paid**, from the prices of their quotes and the cells of the chart. -/
theorem rows_of_payment (payment : QuotesPaid 0 2400) (region : shared.Region MenuPage.config 1 3321 0 2498) :
    RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400 := by
  unfold QuotesPaid at payment
  have cells : shared.verify MenuPage.config = true := Grid.verify_of corner_ok rows_all cols_all region
  have h := PageCells.Paid.rows_paid (ps := ps) QuoteMarks.same (n := 11000001) (d := 1000000) (b := ledger) (t := shared) (x := rowHint)
    (y := colHint) target_ok sources_whole cells rfl (g := 0) (k := 600) (by decide) payment
  simpa only [Nat.cast_ofNat] using h

end Domino.Motif.TreeChart
