module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 512 to 707

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_512_16 : blockOk 9 512 16 = true := by decide +kernel
theorem rows_528_14 : blockOk 9 528 14 = true := by decide +kernel
theorem rows_542_15 : blockOk 9 542 15 = true := by decide +kernel
theorem rows_557_15 : blockOk 10 557 15 = true := by decide +kernel
theorem rows_572_14 : blockOk 10 572 14 = true := by decide +kernel
theorem rows_586_14 : blockOk 10 586 14 = true := by decide +kernel
theorem rows_600_14 : blockOk 10 600 14 = true := by decide +kernel
theorem rows_614_13 : blockOk 11 614 13 = true := by decide +kernel
theorem rows_627_13 : blockOk 11 627 13 = true := by decide +kernel
theorem rows_640_12 : blockOk 11 640 12 = true := by decide +kernel
theorem rows_652_12 : blockOk 11 652 12 = true := by decide +kernel
theorem rows_664_11 : blockOk 11 664 11 = true := by decide +kernel
theorem rows_675_11 : blockOk 12 675 11 = true := by decide +kernel
theorem rows_686_11 : blockOk 12 686 11 = true := by decide +kernel
theorem rows_697_11 : blockOk 12 697 11 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
