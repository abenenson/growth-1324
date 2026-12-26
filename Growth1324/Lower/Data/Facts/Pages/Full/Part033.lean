module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 33. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip33
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_18_1941 : sweep Data.Quotes.all Data.Shards.Partners 18 1941 20 = true := by decide +kernel
theorem part_18_1961 : sweep Data.Quotes.all Data.Shards.Partners 18 1961 20 = true := by decide +kernel
theorem part_18_1981 : sweep Data.Quotes.all Data.Shards.Partners 18 1981 20 = true := by decide +kernel
theorem part_18_2001 : sweep Data.Quotes.all Data.Shards.Partners 18 2001 20 = true := by decide +kernel
theorem part_18_2021 : sweep Data.Quotes.all Data.Shards.Partners 18 2021 20 = true := by decide +kernel
theorem part_18_2041 : sweep Data.Quotes.all Data.Shards.Partners 18 2041 20 = true := by decide +kernel
theorem part_18_2061 : sweep Data.Quotes.all Data.Shards.Partners 18 2061 20 = true := by decide +kernel
theorem part_18_2081 : sweep Data.Quotes.all Data.Shards.Partners 18 2081 20 = true := by decide +kernel
theorem part_18_2101 : sweep Data.Quotes.all Data.Shards.Partners 18 2101 20 = true := by decide +kernel
theorem part_18_2121 : sweep Data.Quotes.all Data.Shards.Partners 18 2121 20 = true := by decide +kernel
theorem part_18_2141 : sweep Data.Quotes.all Data.Shards.Partners 18 2141 20 = true := by decide +kernel
theorem part_18_2161 : sweep Data.Quotes.all Data.Shards.Partners 18 2161 20 = true := by decide +kernel
theorem part_18_2181 : sweep Data.Quotes.all Data.Shards.Partners 18 2181 20 = true := by decide +kernel
theorem part_18_2201 : sweep Data.Quotes.all Data.Shards.Partners 18 2201 20 = true := by decide +kernel
theorem part_18_2221 : sweep Data.Quotes.all Data.Shards.Partners 18 2221 20 = true := by decide +kernel
theorem part_18_2241 : sweep Data.Quotes.all Data.Shards.Partners 18 2241 20 = true := by decide +kernel
theorem part_18_2261 : sweep Data.Quotes.all Data.Shards.Partners 18 2261 20 = true := by decide +kernel
theorem part_18_2281 : sweep Data.Quotes.all Data.Shards.Partners 18 2281 20 = true := by decide +kernel
theorem part_18_2301 : sweep Data.Quotes.all Data.Shards.Partners 18 2301 20 = true := by decide +kernel
theorem part_18_2321 : sweep Data.Quotes.all Data.Shards.Partners 18 2321 20 = true := by decide +kernel
theorem part_18_2341 : sweep Data.Quotes.all Data.Shards.Partners 18 2341 20 = true := by decide +kernel
theorem part_18_2361 : sweep Data.Quotes.all Data.Shards.Partners 18 2361 20 = true := by decide +kernel
theorem part_18_2381 : sweep Data.Quotes.all Data.Shards.Partners 18 2381 19 = true := by decide +kernel
/-- Partner page 18 in the rows 1941 to 2399. -/
theorem at_18_1941 {i : ℕ} (a : 1941 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 18 = true :=
  if h : i < 1961 then sweep_get part_18_1941 (by omega) (by omega)
  else if h : i < 1981 then sweep_get part_18_1961 (by omega) (by omega)
  else if h : i < 2001 then sweep_get part_18_1981 (by omega) (by omega)
  else if h : i < 2021 then sweep_get part_18_2001 (by omega) (by omega)
  else if h : i < 2041 then sweep_get part_18_2021 (by omega) (by omega)
  else if h : i < 2061 then sweep_get part_18_2041 (by omega) (by omega)
  else if h : i < 2081 then sweep_get part_18_2061 (by omega) (by omega)
  else if h : i < 2101 then sweep_get part_18_2081 (by omega) (by omega)
  else if h : i < 2121 then sweep_get part_18_2101 (by omega) (by omega)
  else if h : i < 2141 then sweep_get part_18_2121 (by omega) (by omega)
  else if h : i < 2161 then sweep_get part_18_2141 (by omega) (by omega)
  else if h : i < 2181 then sweep_get part_18_2161 (by omega) (by omega)
  else if h : i < 2201 then sweep_get part_18_2181 (by omega) (by omega)
  else if h : i < 2221 then sweep_get part_18_2201 (by omega) (by omega)
  else if h : i < 2241 then sweep_get part_18_2221 (by omega) (by omega)
  else if h : i < 2261 then sweep_get part_18_2241 (by omega) (by omega)
  else if h : i < 2281 then sweep_get part_18_2261 (by omega) (by omega)
  else if h : i < 2301 then sweep_get part_18_2281 (by omega) (by omega)
  else if h : i < 2321 then sweep_get part_18_2301 (by omega) (by omega)
  else if h : i < 2341 then sweep_get part_18_2321 (by omega) (by omega)
  else if h : i < 2361 then sweep_get part_18_2341 (by omega) (by omega)
  else if h : i < 2381 then sweep_get part_18_2361 (by omega) (by omega)
  else sweep_get part_18_2381 (by omega) (by omega)

theorem part_19_1279 : sweep Data.Quotes.all Data.Shards.Partners 19 1279 20 = true := by decide +kernel
theorem part_19_1299 : sweep Data.Quotes.all Data.Shards.Partners 19 1299 20 = true := by decide +kernel
theorem part_19_1319 : sweep Data.Quotes.all Data.Shards.Partners 19 1319 20 = true := by decide +kernel
theorem part_19_1339 : sweep Data.Quotes.all Data.Shards.Partners 19 1339 20 = true := by decide +kernel
theorem part_19_1359 : sweep Data.Quotes.all Data.Shards.Partners 19 1359 20 = true := by decide +kernel
theorem part_19_1379 : sweep Data.Quotes.all Data.Shards.Partners 19 1379 20 = true := by decide +kernel
theorem part_19_1399 : sweep Data.Quotes.all Data.Shards.Partners 19 1399 20 = true := by decide +kernel
theorem part_19_1419 : sweep Data.Quotes.all Data.Shards.Partners 19 1419 20 = true := by decide +kernel
theorem part_19_1439 : sweep Data.Quotes.all Data.Shards.Partners 19 1439 20 = true := by decide +kernel
theorem part_19_1459 : sweep Data.Quotes.all Data.Shards.Partners 19 1459 20 = true := by decide +kernel
theorem part_19_1479 : sweep Data.Quotes.all Data.Shards.Partners 19 1479 20 = true := by decide +kernel
theorem part_19_1499 : sweep Data.Quotes.all Data.Shards.Partners 19 1499 20 = true := by decide +kernel
theorem part_19_1519 : sweep Data.Quotes.all Data.Shards.Partners 19 1519 20 = true := by decide +kernel
theorem part_19_1539 : sweep Data.Quotes.all Data.Shards.Partners 19 1539 20 = true := by decide +kernel
theorem part_19_1559 : sweep Data.Quotes.all Data.Shards.Partners 19 1559 20 = true := by decide +kernel
theorem part_19_1579 : sweep Data.Quotes.all Data.Shards.Partners 19 1579 20 = true := by decide +kernel
theorem part_19_1599 : sweep Data.Quotes.all Data.Shards.Partners 19 1599 20 = true := by decide +kernel
theorem part_19_1619 : sweep Data.Quotes.all Data.Shards.Partners 19 1619 20 = true := by decide +kernel
theorem part_19_1639 : sweep Data.Quotes.all Data.Shards.Partners 19 1639 20 = true := by decide +kernel
theorem part_19_1659 : sweep Data.Quotes.all Data.Shards.Partners 19 1659 20 = true := by decide +kernel
theorem part_19_1679 : sweep Data.Quotes.all Data.Shards.Partners 19 1679 20 = true := by decide +kernel
theorem part_19_1699 : sweep Data.Quotes.all Data.Shards.Partners 19 1699 20 = true := by decide +kernel
theorem part_19_1719 : sweep Data.Quotes.all Data.Shards.Partners 19 1719 20 = true := by decide +kernel
theorem part_19_1739 : sweep Data.Quotes.all Data.Shards.Partners 19 1739 20 = true := by decide +kernel
theorem part_19_1759 : sweep Data.Quotes.all Data.Shards.Partners 19 1759 20 = true := by decide +kernel
theorem part_19_1779 : sweep Data.Quotes.all Data.Shards.Partners 19 1779 20 = true := by decide +kernel
theorem part_19_1799 : sweep Data.Quotes.all Data.Shards.Partners 19 1799 20 = true := by decide +kernel
theorem part_19_1819 : sweep Data.Quotes.all Data.Shards.Partners 19 1819 1 = true := by decide +kernel
/-- Partner page 19 in the rows 1279 to 1819. -/
theorem at_19_1279 {i : ℕ} (a : 1279 ≤ i) (b : i < 1820) :
    rowTest Data.Quotes.all Data.Shards.Partners i 19 = true :=
  if h : i < 1299 then sweep_get part_19_1279 (by omega) (by omega)
  else if h : i < 1319 then sweep_get part_19_1299 (by omega) (by omega)
  else if h : i < 1339 then sweep_get part_19_1319 (by omega) (by omega)
  else if h : i < 1359 then sweep_get part_19_1339 (by omega) (by omega)
  else if h : i < 1379 then sweep_get part_19_1359 (by omega) (by omega)
  else if h : i < 1399 then sweep_get part_19_1379 (by omega) (by omega)
  else if h : i < 1419 then sweep_get part_19_1399 (by omega) (by omega)
  else if h : i < 1439 then sweep_get part_19_1419 (by omega) (by omega)
  else if h : i < 1459 then sweep_get part_19_1439 (by omega) (by omega)
  else if h : i < 1479 then sweep_get part_19_1459 (by omega) (by omega)
  else if h : i < 1499 then sweep_get part_19_1479 (by omega) (by omega)
  else if h : i < 1519 then sweep_get part_19_1499 (by omega) (by omega)
  else if h : i < 1539 then sweep_get part_19_1519 (by omega) (by omega)
  else if h : i < 1559 then sweep_get part_19_1539 (by omega) (by omega)
  else if h : i < 1579 then sweep_get part_19_1559 (by omega) (by omega)
  else if h : i < 1599 then sweep_get part_19_1579 (by omega) (by omega)
  else if h : i < 1619 then sweep_get part_19_1599 (by omega) (by omega)
  else if h : i < 1639 then sweep_get part_19_1619 (by omega) (by omega)
  else if h : i < 1659 then sweep_get part_19_1639 (by omega) (by omega)
  else if h : i < 1679 then sweep_get part_19_1659 (by omega) (by omega)
  else if h : i < 1699 then sweep_get part_19_1679 (by omega) (by omega)
  else if h : i < 1719 then sweep_get part_19_1699 (by omega) (by omega)
  else if h : i < 1739 then sweep_get part_19_1719 (by omega) (by omega)
  else if h : i < 1759 then sweep_get part_19_1739 (by omega) (by omega)
  else if h : i < 1779 then sweep_get part_19_1759 (by omega) (by omega)
  else if h : i < 1799 then sweep_get part_19_1779 (by omega) (by omega)
  else if h : i < 1819 then sweep_get part_19_1799 (by omega) (by omega)
  else sweep_get part_19_1819 (by omega) (by omega)

end Domino.Motif.PageCells.Strip33
