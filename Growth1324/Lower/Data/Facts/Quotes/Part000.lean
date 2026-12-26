module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 0 to 511

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_0_32 : blockOk 1 0 32 = true := by decide +kernel
theorem rows_32_32 : blockOk 1 32 32 = true := by decide +kernel
theorem rows_64_32 : blockOk 2 64 32 = true := by decide +kernel
theorem rows_96_32 : blockOk 2 96 32 = true := by decide +kernel
theorem rows_128_32 : blockOk 3 128 32 = true := by decide +kernel
theorem rows_160_32 : blockOk 3 160 32 = true := by decide +kernel
theorem rows_192_32 : blockOk 4 192 32 = true := by decide +kernel
theorem rows_224_32 : blockOk 5 224 32 = true := by decide +kernel
theorem rows_256_32 : blockOk 5 256 32 = true := by decide +kernel
theorem rows_288_31 : blockOk 6 288 31 = true := by decide +kernel
theorem rows_319_28 : blockOk 6 319 28 = true := by decide +kernel
theorem rows_347_27 : blockOk 6 347 27 = true := by decide +kernel
theorem rows_374_24 : blockOk 7 374 24 = true := by decide +kernel
theorem rows_398_23 : blockOk 7 398 23 = true := by decide +kernel
theorem rows_421_21 : blockOk 7 421 21 = true := by decide +kernel
theorem rows_442_19 : blockOk 8 442 19 = true := by decide +kernel
theorem rows_461_18 : blockOk 8 461 18 = true := by decide +kernel
theorem rows_479_17 : blockOk 8 479 17 = true := by decide +kernel
theorem rows_496_16 : blockOk 9 496 16 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
