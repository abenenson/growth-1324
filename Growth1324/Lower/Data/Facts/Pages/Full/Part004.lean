module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 4. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip04
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_1_1790 : sweep Data.Quotes.all Data.Shards.Partners 1 1790 20 = true := by decide +kernel
theorem part_1_1810 : sweep Data.Quotes.all Data.Shards.Partners 1 1810 20 = true := by decide +kernel
theorem part_1_1830 : sweep Data.Quotes.all Data.Shards.Partners 1 1830 20 = true := by decide +kernel
theorem part_1_1850 : sweep Data.Quotes.all Data.Shards.Partners 1 1850 20 = true := by decide +kernel
theorem part_1_1870 : sweep Data.Quotes.all Data.Shards.Partners 1 1870 20 = true := by decide +kernel
theorem part_1_1890 : sweep Data.Quotes.all Data.Shards.Partners 1 1890 20 = true := by decide +kernel
theorem part_1_1910 : sweep Data.Quotes.all Data.Shards.Partners 1 1910 20 = true := by decide +kernel
theorem part_1_1930 : sweep Data.Quotes.all Data.Shards.Partners 1 1930 20 = true := by decide +kernel
theorem part_1_1950 : sweep Data.Quotes.all Data.Shards.Partners 1 1950 20 = true := by decide +kernel
theorem part_1_1970 : sweep Data.Quotes.all Data.Shards.Partners 1 1970 20 = true := by decide +kernel
theorem part_1_1990 : sweep Data.Quotes.all Data.Shards.Partners 1 1990 20 = true := by decide +kernel
theorem part_1_2010 : sweep Data.Quotes.all Data.Shards.Partners 1 2010 20 = true := by decide +kernel
theorem part_1_2030 : sweep Data.Quotes.all Data.Shards.Partners 1 2030 20 = true := by decide +kernel
theorem part_1_2050 : sweep Data.Quotes.all Data.Shards.Partners 1 2050 20 = true := by decide +kernel
theorem part_1_2070 : sweep Data.Quotes.all Data.Shards.Partners 1 2070 20 = true := by decide +kernel
theorem part_1_2090 : sweep Data.Quotes.all Data.Shards.Partners 1 2090 20 = true := by decide +kernel
theorem part_1_2110 : sweep Data.Quotes.all Data.Shards.Partners 1 2110 20 = true := by decide +kernel
theorem part_1_2130 : sweep Data.Quotes.all Data.Shards.Partners 1 2130 20 = true := by decide +kernel
theorem part_1_2150 : sweep Data.Quotes.all Data.Shards.Partners 1 2150 20 = true := by decide +kernel
theorem part_1_2170 : sweep Data.Quotes.all Data.Shards.Partners 1 2170 20 = true := by decide +kernel
theorem part_1_2190 : sweep Data.Quotes.all Data.Shards.Partners 1 2190 20 = true := by decide +kernel
theorem part_1_2210 : sweep Data.Quotes.all Data.Shards.Partners 1 2210 20 = true := by decide +kernel
theorem part_1_2230 : sweep Data.Quotes.all Data.Shards.Partners 1 2230 20 = true := by decide +kernel
theorem part_1_2250 : sweep Data.Quotes.all Data.Shards.Partners 1 2250 20 = true := by decide +kernel
theorem part_1_2270 : sweep Data.Quotes.all Data.Shards.Partners 1 2270 20 = true := by decide +kernel
theorem part_1_2290 : sweep Data.Quotes.all Data.Shards.Partners 1 2290 20 = true := by decide +kernel
theorem part_1_2310 : sweep Data.Quotes.all Data.Shards.Partners 1 2310 20 = true := by decide +kernel
theorem part_1_2330 : sweep Data.Quotes.all Data.Shards.Partners 1 2330 20 = true := by decide +kernel
theorem part_1_2350 : sweep Data.Quotes.all Data.Shards.Partners 1 2350 20 = true := by decide +kernel
theorem part_1_2370 : sweep Data.Quotes.all Data.Shards.Partners 1 2370 20 = true := by decide +kernel
theorem part_1_2390 : sweep Data.Quotes.all Data.Shards.Partners 1 2390 10 = true := by decide +kernel
/-- Partner page 1 in the rows 1790 to 2399. -/
theorem at_1_1790 {i : ℕ} (a : 1790 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 1 = true :=
  if h : i < 1810 then sweep_get part_1_1790 (by omega) (by omega)
  else if h : i < 1830 then sweep_get part_1_1810 (by omega) (by omega)
  else if h : i < 1850 then sweep_get part_1_1830 (by omega) (by omega)
  else if h : i < 1870 then sweep_get part_1_1850 (by omega) (by omega)
  else if h : i < 1890 then sweep_get part_1_1870 (by omega) (by omega)
  else if h : i < 1910 then sweep_get part_1_1890 (by omega) (by omega)
  else if h : i < 1930 then sweep_get part_1_1910 (by omega) (by omega)
  else if h : i < 1950 then sweep_get part_1_1930 (by omega) (by omega)
  else if h : i < 1970 then sweep_get part_1_1950 (by omega) (by omega)
  else if h : i < 1990 then sweep_get part_1_1970 (by omega) (by omega)
  else if h : i < 2010 then sweep_get part_1_1990 (by omega) (by omega)
  else if h : i < 2030 then sweep_get part_1_2010 (by omega) (by omega)
  else if h : i < 2050 then sweep_get part_1_2030 (by omega) (by omega)
  else if h : i < 2070 then sweep_get part_1_2050 (by omega) (by omega)
  else if h : i < 2090 then sweep_get part_1_2070 (by omega) (by omega)
  else if h : i < 2110 then sweep_get part_1_2090 (by omega) (by omega)
  else if h : i < 2130 then sweep_get part_1_2110 (by omega) (by omega)
  else if h : i < 2150 then sweep_get part_1_2130 (by omega) (by omega)
  else if h : i < 2170 then sweep_get part_1_2150 (by omega) (by omega)
  else if h : i < 2190 then sweep_get part_1_2170 (by omega) (by omega)
  else if h : i < 2210 then sweep_get part_1_2190 (by omega) (by omega)
  else if h : i < 2230 then sweep_get part_1_2210 (by omega) (by omega)
  else if h : i < 2250 then sweep_get part_1_2230 (by omega) (by omega)
  else if h : i < 2270 then sweep_get part_1_2250 (by omega) (by omega)
  else if h : i < 2290 then sweep_get part_1_2270 (by omega) (by omega)
  else if h : i < 2310 then sweep_get part_1_2290 (by omega) (by omega)
  else if h : i < 2330 then sweep_get part_1_2310 (by omega) (by omega)
  else if h : i < 2350 then sweep_get part_1_2330 (by omega) (by omega)
  else if h : i < 2370 then sweep_get part_1_2350 (by omega) (by omega)
  else if h : i < 2390 then sweep_get part_1_2370 (by omega) (by omega)
  else sweep_get part_1_2390 (by omega) (by omega)

theorem part_2_191 : sweep Data.Quotes.all Data.Shards.Partners 2 191 20 = true := by decide +kernel
theorem part_2_211 : sweep Data.Quotes.all Data.Shards.Partners 2 211 20 = true := by decide +kernel
theorem part_2_231 : sweep Data.Quotes.all Data.Shards.Partners 2 231 20 = true := by decide +kernel
theorem part_2_251 : sweep Data.Quotes.all Data.Shards.Partners 2 251 20 = true := by decide +kernel
theorem part_2_271 : sweep Data.Quotes.all Data.Shards.Partners 2 271 20 = true := by decide +kernel
theorem part_2_291 : sweep Data.Quotes.all Data.Shards.Partners 2 291 20 = true := by decide +kernel
theorem part_2_311 : sweep Data.Quotes.all Data.Shards.Partners 2 311 20 = true := by decide +kernel
theorem part_2_331 : sweep Data.Quotes.all Data.Shards.Partners 2 331 20 = true := by decide +kernel
theorem part_2_351 : sweep Data.Quotes.all Data.Shards.Partners 2 351 20 = true := by decide +kernel
theorem part_2_371 : sweep Data.Quotes.all Data.Shards.Partners 2 371 20 = true := by decide +kernel
theorem part_2_391 : sweep Data.Quotes.all Data.Shards.Partners 2 391 20 = true := by decide +kernel
theorem part_2_411 : sweep Data.Quotes.all Data.Shards.Partners 2 411 20 = true := by decide +kernel
theorem part_2_431 : sweep Data.Quotes.all Data.Shards.Partners 2 431 20 = true := by decide +kernel
theorem part_2_451 : sweep Data.Quotes.all Data.Shards.Partners 2 451 20 = true := by decide +kernel
theorem part_2_471 : sweep Data.Quotes.all Data.Shards.Partners 2 471 20 = true := by decide +kernel
theorem part_2_491 : sweep Data.Quotes.all Data.Shards.Partners 2 491 20 = true := by decide +kernel
theorem part_2_511 : sweep Data.Quotes.all Data.Shards.Partners 2 511 20 = true := by decide +kernel
theorem part_2_531 : sweep Data.Quotes.all Data.Shards.Partners 2 531 20 = true := by decide +kernel
theorem part_2_551 : sweep Data.Quotes.all Data.Shards.Partners 2 551 20 = true := by decide +kernel
theorem part_2_571 : sweep Data.Quotes.all Data.Shards.Partners 2 571 10 = true := by decide +kernel
/-- Partner page 2 in the rows 191 to 580. -/
theorem at_2_191 {i : ℕ} (a : 191 ≤ i) (b : i < 581) :
    rowTest Data.Quotes.all Data.Shards.Partners i 2 = true :=
  if h : i < 211 then sweep_get part_2_191 (by omega) (by omega)
  else if h : i < 231 then sweep_get part_2_211 (by omega) (by omega)
  else if h : i < 251 then sweep_get part_2_231 (by omega) (by omega)
  else if h : i < 271 then sweep_get part_2_251 (by omega) (by omega)
  else if h : i < 291 then sweep_get part_2_271 (by omega) (by omega)
  else if h : i < 311 then sweep_get part_2_291 (by omega) (by omega)
  else if h : i < 331 then sweep_get part_2_311 (by omega) (by omega)
  else if h : i < 351 then sweep_get part_2_331 (by omega) (by omega)
  else if h : i < 371 then sweep_get part_2_351 (by omega) (by omega)
  else if h : i < 391 then sweep_get part_2_371 (by omega) (by omega)
  else if h : i < 411 then sweep_get part_2_391 (by omega) (by omega)
  else if h : i < 431 then sweep_get part_2_411 (by omega) (by omega)
  else if h : i < 451 then sweep_get part_2_431 (by omega) (by omega)
  else if h : i < 471 then sweep_get part_2_451 (by omega) (by omega)
  else if h : i < 491 then sweep_get part_2_471 (by omega) (by omega)
  else if h : i < 511 then sweep_get part_2_491 (by omega) (by omega)
  else if h : i < 531 then sweep_get part_2_511 (by omega) (by omega)
  else if h : i < 551 then sweep_get part_2_531 (by omega) (by omega)
  else if h : i < 571 then sweep_get part_2_551 (by omega) (by omega)
  else sweep_get part_2_571 (by omega) (by omega)

end Domino.Motif.PageCells.Strip04
