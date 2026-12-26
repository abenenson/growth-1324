module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 6. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip06
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_2_1581 : sweep Data.Quotes.all Data.Shards.Partners 2 1581 20 = true := by decide +kernel
theorem part_2_1601 : sweep Data.Quotes.all Data.Shards.Partners 2 1601 20 = true := by decide +kernel
theorem part_2_1621 : sweep Data.Quotes.all Data.Shards.Partners 2 1621 20 = true := by decide +kernel
theorem part_2_1641 : sweep Data.Quotes.all Data.Shards.Partners 2 1641 20 = true := by decide +kernel
theorem part_2_1661 : sweep Data.Quotes.all Data.Shards.Partners 2 1661 20 = true := by decide +kernel
theorem part_2_1681 : sweep Data.Quotes.all Data.Shards.Partners 2 1681 20 = true := by decide +kernel
theorem part_2_1701 : sweep Data.Quotes.all Data.Shards.Partners 2 1701 20 = true := by decide +kernel
theorem part_2_1721 : sweep Data.Quotes.all Data.Shards.Partners 2 1721 20 = true := by decide +kernel
theorem part_2_1741 : sweep Data.Quotes.all Data.Shards.Partners 2 1741 20 = true := by decide +kernel
theorem part_2_1761 : sweep Data.Quotes.all Data.Shards.Partners 2 1761 20 = true := by decide +kernel
theorem part_2_1781 : sweep Data.Quotes.all Data.Shards.Partners 2 1781 20 = true := by decide +kernel
theorem part_2_1801 : sweep Data.Quotes.all Data.Shards.Partners 2 1801 20 = true := by decide +kernel
theorem part_2_1821 : sweep Data.Quotes.all Data.Shards.Partners 2 1821 20 = true := by decide +kernel
theorem part_2_1841 : sweep Data.Quotes.all Data.Shards.Partners 2 1841 20 = true := by decide +kernel
theorem part_2_1861 : sweep Data.Quotes.all Data.Shards.Partners 2 1861 20 = true := by decide +kernel
theorem part_2_1881 : sweep Data.Quotes.all Data.Shards.Partners 2 1881 20 = true := by decide +kernel
theorem part_2_1901 : sweep Data.Quotes.all Data.Shards.Partners 2 1901 20 = true := by decide +kernel
theorem part_2_1921 : sweep Data.Quotes.all Data.Shards.Partners 2 1921 20 = true := by decide +kernel
theorem part_2_1941 : sweep Data.Quotes.all Data.Shards.Partners 2 1941 20 = true := by decide +kernel
theorem part_2_1961 : sweep Data.Quotes.all Data.Shards.Partners 2 1961 20 = true := by decide +kernel
theorem part_2_1981 : sweep Data.Quotes.all Data.Shards.Partners 2 1981 20 = true := by decide +kernel
theorem part_2_2001 : sweep Data.Quotes.all Data.Shards.Partners 2 2001 20 = true := by decide +kernel
theorem part_2_2021 : sweep Data.Quotes.all Data.Shards.Partners 2 2021 20 = true := by decide +kernel
theorem part_2_2041 : sweep Data.Quotes.all Data.Shards.Partners 2 2041 20 = true := by decide +kernel
theorem part_2_2061 : sweep Data.Quotes.all Data.Shards.Partners 2 2061 20 = true := by decide +kernel
theorem part_2_2081 : sweep Data.Quotes.all Data.Shards.Partners 2 2081 20 = true := by decide +kernel
theorem part_2_2101 : sweep Data.Quotes.all Data.Shards.Partners 2 2101 20 = true := by decide +kernel
theorem part_2_2121 : sweep Data.Quotes.all Data.Shards.Partners 2 2121 20 = true := by decide +kernel
theorem part_2_2141 : sweep Data.Quotes.all Data.Shards.Partners 2 2141 20 = true := by decide +kernel
theorem part_2_2161 : sweep Data.Quotes.all Data.Shards.Partners 2 2161 20 = true := by decide +kernel
theorem part_2_2181 : sweep Data.Quotes.all Data.Shards.Partners 2 2181 20 = true := by decide +kernel
theorem part_2_2201 : sweep Data.Quotes.all Data.Shards.Partners 2 2201 20 = true := by decide +kernel
theorem part_2_2221 : sweep Data.Quotes.all Data.Shards.Partners 2 2221 20 = true := by decide +kernel
theorem part_2_2241 : sweep Data.Quotes.all Data.Shards.Partners 2 2241 20 = true := by decide +kernel
theorem part_2_2261 : sweep Data.Quotes.all Data.Shards.Partners 2 2261 20 = true := by decide +kernel
theorem part_2_2281 : sweep Data.Quotes.all Data.Shards.Partners 2 2281 20 = true := by decide +kernel
theorem part_2_2301 : sweep Data.Quotes.all Data.Shards.Partners 2 2301 20 = true := by decide +kernel
theorem part_2_2321 : sweep Data.Quotes.all Data.Shards.Partners 2 2321 20 = true := by decide +kernel
theorem part_2_2341 : sweep Data.Quotes.all Data.Shards.Partners 2 2341 20 = true := by decide +kernel
theorem part_2_2361 : sweep Data.Quotes.all Data.Shards.Partners 2 2361 20 = true := by decide +kernel
theorem part_2_2381 : sweep Data.Quotes.all Data.Shards.Partners 2 2381 19 = true := by decide +kernel
/-- Partner page 2 in the rows 1581 to 2399. -/
theorem at_2_1581 {i : ℕ} (a : 1581 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 2 = true :=
  if h : i < 1601 then sweep_get part_2_1581 (by omega) (by omega)
  else if h : i < 1621 then sweep_get part_2_1601 (by omega) (by omega)
  else if h : i < 1641 then sweep_get part_2_1621 (by omega) (by omega)
  else if h : i < 1661 then sweep_get part_2_1641 (by omega) (by omega)
  else if h : i < 1681 then sweep_get part_2_1661 (by omega) (by omega)
  else if h : i < 1701 then sweep_get part_2_1681 (by omega) (by omega)
  else if h : i < 1721 then sweep_get part_2_1701 (by omega) (by omega)
  else if h : i < 1741 then sweep_get part_2_1721 (by omega) (by omega)
  else if h : i < 1761 then sweep_get part_2_1741 (by omega) (by omega)
  else if h : i < 1781 then sweep_get part_2_1761 (by omega) (by omega)
  else if h : i < 1801 then sweep_get part_2_1781 (by omega) (by omega)
  else if h : i < 1821 then sweep_get part_2_1801 (by omega) (by omega)
  else if h : i < 1841 then sweep_get part_2_1821 (by omega) (by omega)
  else if h : i < 1861 then sweep_get part_2_1841 (by omega) (by omega)
  else if h : i < 1881 then sweep_get part_2_1861 (by omega) (by omega)
  else if h : i < 1901 then sweep_get part_2_1881 (by omega) (by omega)
  else if h : i < 1921 then sweep_get part_2_1901 (by omega) (by omega)
  else if h : i < 1941 then sweep_get part_2_1921 (by omega) (by omega)
  else if h : i < 1961 then sweep_get part_2_1941 (by omega) (by omega)
  else if h : i < 1981 then sweep_get part_2_1961 (by omega) (by omega)
  else if h : i < 2001 then sweep_get part_2_1981 (by omega) (by omega)
  else if h : i < 2021 then sweep_get part_2_2001 (by omega) (by omega)
  else if h : i < 2041 then sweep_get part_2_2021 (by omega) (by omega)
  else if h : i < 2061 then sweep_get part_2_2041 (by omega) (by omega)
  else if h : i < 2081 then sweep_get part_2_2061 (by omega) (by omega)
  else if h : i < 2101 then sweep_get part_2_2081 (by omega) (by omega)
  else if h : i < 2121 then sweep_get part_2_2101 (by omega) (by omega)
  else if h : i < 2141 then sweep_get part_2_2121 (by omega) (by omega)
  else if h : i < 2161 then sweep_get part_2_2141 (by omega) (by omega)
  else if h : i < 2181 then sweep_get part_2_2161 (by omega) (by omega)
  else if h : i < 2201 then sweep_get part_2_2181 (by omega) (by omega)
  else if h : i < 2221 then sweep_get part_2_2201 (by omega) (by omega)
  else if h : i < 2241 then sweep_get part_2_2221 (by omega) (by omega)
  else if h : i < 2261 then sweep_get part_2_2241 (by omega) (by omega)
  else if h : i < 2281 then sweep_get part_2_2261 (by omega) (by omega)
  else if h : i < 2301 then sweep_get part_2_2281 (by omega) (by omega)
  else if h : i < 2321 then sweep_get part_2_2301 (by omega) (by omega)
  else if h : i < 2341 then sweep_get part_2_2321 (by omega) (by omega)
  else if h : i < 2361 then sweep_get part_2_2341 (by omega) (by omega)
  else if h : i < 2381 then sweep_get part_2_2361 (by omega) (by omega)
  else sweep_get part_2_2381 (by omega) (by omega)

theorem part_3_255 : sweep Data.Quotes.all Data.Shards.Partners 3 255 20 = true := by decide +kernel
theorem part_3_275 : sweep Data.Quotes.all Data.Shards.Partners 3 275 20 = true := by decide +kernel
theorem part_3_295 : sweep Data.Quotes.all Data.Shards.Partners 3 295 20 = true := by decide +kernel
theorem part_3_315 : sweep Data.Quotes.all Data.Shards.Partners 3 315 20 = true := by decide +kernel
theorem part_3_335 : sweep Data.Quotes.all Data.Shards.Partners 3 335 20 = true := by decide +kernel
theorem part_3_355 : sweep Data.Quotes.all Data.Shards.Partners 3 355 20 = true := by decide +kernel
theorem part_3_375 : sweep Data.Quotes.all Data.Shards.Partners 3 375 20 = true := by decide +kernel
theorem part_3_395 : sweep Data.Quotes.all Data.Shards.Partners 3 395 20 = true := by decide +kernel
theorem part_3_415 : sweep Data.Quotes.all Data.Shards.Partners 3 415 20 = true := by decide +kernel
theorem part_3_435 : sweep Data.Quotes.all Data.Shards.Partners 3 435 1 = true := by decide +kernel
/-- Partner page 3 in the rows 255 to 435. -/
theorem at_3_255 {i : ℕ} (a : 255 ≤ i) (b : i < 436) :
    rowTest Data.Quotes.all Data.Shards.Partners i 3 = true :=
  if h : i < 275 then sweep_get part_3_255 (by omega) (by omega)
  else if h : i < 295 then sweep_get part_3_275 (by omega) (by omega)
  else if h : i < 315 then sweep_get part_3_295 (by omega) (by omega)
  else if h : i < 335 then sweep_get part_3_315 (by omega) (by omega)
  else if h : i < 355 then sweep_get part_3_335 (by omega) (by omega)
  else if h : i < 375 then sweep_get part_3_355 (by omega) (by omega)
  else if h : i < 395 then sweep_get part_3_375 (by omega) (by omega)
  else if h : i < 415 then sweep_get part_3_395 (by omega) (by omega)
  else if h : i < 435 then sweep_get part_3_415 (by omega) (by omega)
  else sweep_get part_3_435 (by omega) (by omega)

end Domino.Motif.PageCells.Strip06
