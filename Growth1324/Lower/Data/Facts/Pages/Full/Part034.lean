module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 34. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip34
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_19_1820 : sweep Data.Quotes.all Data.Shards.Partners 19 1820 20 = true := by decide +kernel
theorem part_19_1840 : sweep Data.Quotes.all Data.Shards.Partners 19 1840 20 = true := by decide +kernel
theorem part_19_1860 : sweep Data.Quotes.all Data.Shards.Partners 19 1860 20 = true := by decide +kernel
theorem part_19_1880 : sweep Data.Quotes.all Data.Shards.Partners 19 1880 20 = true := by decide +kernel
theorem part_19_1900 : sweep Data.Quotes.all Data.Shards.Partners 19 1900 20 = true := by decide +kernel
theorem part_19_1920 : sweep Data.Quotes.all Data.Shards.Partners 19 1920 20 = true := by decide +kernel
theorem part_19_1940 : sweep Data.Quotes.all Data.Shards.Partners 19 1940 20 = true := by decide +kernel
theorem part_19_1960 : sweep Data.Quotes.all Data.Shards.Partners 19 1960 20 = true := by decide +kernel
theorem part_19_1980 : sweep Data.Quotes.all Data.Shards.Partners 19 1980 20 = true := by decide +kernel
theorem part_19_2000 : sweep Data.Quotes.all Data.Shards.Partners 19 2000 20 = true := by decide +kernel
theorem part_19_2020 : sweep Data.Quotes.all Data.Shards.Partners 19 2020 20 = true := by decide +kernel
theorem part_19_2040 : sweep Data.Quotes.all Data.Shards.Partners 19 2040 20 = true := by decide +kernel
theorem part_19_2060 : sweep Data.Quotes.all Data.Shards.Partners 19 2060 20 = true := by decide +kernel
theorem part_19_2080 : sweep Data.Quotes.all Data.Shards.Partners 19 2080 20 = true := by decide +kernel
theorem part_19_2100 : sweep Data.Quotes.all Data.Shards.Partners 19 2100 20 = true := by decide +kernel
theorem part_19_2120 : sweep Data.Quotes.all Data.Shards.Partners 19 2120 20 = true := by decide +kernel
theorem part_19_2140 : sweep Data.Quotes.all Data.Shards.Partners 19 2140 20 = true := by decide +kernel
theorem part_19_2160 : sweep Data.Quotes.all Data.Shards.Partners 19 2160 20 = true := by decide +kernel
theorem part_19_2180 : sweep Data.Quotes.all Data.Shards.Partners 19 2180 20 = true := by decide +kernel
theorem part_19_2200 : sweep Data.Quotes.all Data.Shards.Partners 19 2200 20 = true := by decide +kernel
theorem part_19_2220 : sweep Data.Quotes.all Data.Shards.Partners 19 2220 20 = true := by decide +kernel
theorem part_19_2240 : sweep Data.Quotes.all Data.Shards.Partners 19 2240 20 = true := by decide +kernel
theorem part_19_2260 : sweep Data.Quotes.all Data.Shards.Partners 19 2260 20 = true := by decide +kernel
theorem part_19_2280 : sweep Data.Quotes.all Data.Shards.Partners 19 2280 20 = true := by decide +kernel
theorem part_19_2300 : sweep Data.Quotes.all Data.Shards.Partners 19 2300 20 = true := by decide +kernel
theorem part_19_2320 : sweep Data.Quotes.all Data.Shards.Partners 19 2320 20 = true := by decide +kernel
theorem part_19_2340 : sweep Data.Quotes.all Data.Shards.Partners 19 2340 20 = true := by decide +kernel
theorem part_19_2360 : sweep Data.Quotes.all Data.Shards.Partners 19 2360 20 = true := by decide +kernel
theorem part_19_2380 : sweep Data.Quotes.all Data.Shards.Partners 19 2380 20 = true := by decide +kernel
/-- Partner page 19 in the rows 1820 to 2399. -/
theorem at_19_1820 {i : ℕ} (a : 1820 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 19 = true :=
  if h : i < 1840 then sweep_get part_19_1820 (by omega) (by omega)
  else if h : i < 1860 then sweep_get part_19_1840 (by omega) (by omega)
  else if h : i < 1880 then sweep_get part_19_1860 (by omega) (by omega)
  else if h : i < 1900 then sweep_get part_19_1880 (by omega) (by omega)
  else if h : i < 1920 then sweep_get part_19_1900 (by omega) (by omega)
  else if h : i < 1940 then sweep_get part_19_1920 (by omega) (by omega)
  else if h : i < 1960 then sweep_get part_19_1940 (by omega) (by omega)
  else if h : i < 1980 then sweep_get part_19_1960 (by omega) (by omega)
  else if h : i < 2000 then sweep_get part_19_1980 (by omega) (by omega)
  else if h : i < 2020 then sweep_get part_19_2000 (by omega) (by omega)
  else if h : i < 2040 then sweep_get part_19_2020 (by omega) (by omega)
  else if h : i < 2060 then sweep_get part_19_2040 (by omega) (by omega)
  else if h : i < 2080 then sweep_get part_19_2060 (by omega) (by omega)
  else if h : i < 2100 then sweep_get part_19_2080 (by omega) (by omega)
  else if h : i < 2120 then sweep_get part_19_2100 (by omega) (by omega)
  else if h : i < 2140 then sweep_get part_19_2120 (by omega) (by omega)
  else if h : i < 2160 then sweep_get part_19_2140 (by omega) (by omega)
  else if h : i < 2180 then sweep_get part_19_2160 (by omega) (by omega)
  else if h : i < 2200 then sweep_get part_19_2180 (by omega) (by omega)
  else if h : i < 2220 then sweep_get part_19_2200 (by omega) (by omega)
  else if h : i < 2240 then sweep_get part_19_2220 (by omega) (by omega)
  else if h : i < 2260 then sweep_get part_19_2240 (by omega) (by omega)
  else if h : i < 2280 then sweep_get part_19_2260 (by omega) (by omega)
  else if h : i < 2300 then sweep_get part_19_2280 (by omega) (by omega)
  else if h : i < 2320 then sweep_get part_19_2300 (by omega) (by omega)
  else if h : i < 2340 then sweep_get part_19_2320 (by omega) (by omega)
  else if h : i < 2360 then sweep_get part_19_2340 (by omega) (by omega)
  else if h : i < 2380 then sweep_get part_19_2360 (by omega) (by omega)
  else sweep_get part_19_2380 (by omega) (by omega)

theorem part_20_1343 : sweep Data.Quotes.all Data.Shards.Partners 20 1343 20 = true := by decide +kernel
theorem part_20_1363 : sweep Data.Quotes.all Data.Shards.Partners 20 1363 20 = true := by decide +kernel
theorem part_20_1383 : sweep Data.Quotes.all Data.Shards.Partners 20 1383 20 = true := by decide +kernel
theorem part_20_1403 : sweep Data.Quotes.all Data.Shards.Partners 20 1403 20 = true := by decide +kernel
theorem part_20_1423 : sweep Data.Quotes.all Data.Shards.Partners 20 1423 20 = true := by decide +kernel
theorem part_20_1443 : sweep Data.Quotes.all Data.Shards.Partners 20 1443 20 = true := by decide +kernel
theorem part_20_1463 : sweep Data.Quotes.all Data.Shards.Partners 20 1463 20 = true := by decide +kernel
theorem part_20_1483 : sweep Data.Quotes.all Data.Shards.Partners 20 1483 20 = true := by decide +kernel
theorem part_20_1503 : sweep Data.Quotes.all Data.Shards.Partners 20 1503 20 = true := by decide +kernel
theorem part_20_1523 : sweep Data.Quotes.all Data.Shards.Partners 20 1523 20 = true := by decide +kernel
theorem part_20_1543 : sweep Data.Quotes.all Data.Shards.Partners 20 1543 20 = true := by decide +kernel
theorem part_20_1563 : sweep Data.Quotes.all Data.Shards.Partners 20 1563 20 = true := by decide +kernel
theorem part_20_1583 : sweep Data.Quotes.all Data.Shards.Partners 20 1583 20 = true := by decide +kernel
theorem part_20_1603 : sweep Data.Quotes.all Data.Shards.Partners 20 1603 20 = true := by decide +kernel
theorem part_20_1623 : sweep Data.Quotes.all Data.Shards.Partners 20 1623 20 = true := by decide +kernel
theorem part_20_1643 : sweep Data.Quotes.all Data.Shards.Partners 20 1643 20 = true := by decide +kernel
theorem part_20_1663 : sweep Data.Quotes.all Data.Shards.Partners 20 1663 20 = true := by decide +kernel
theorem part_20_1683 : sweep Data.Quotes.all Data.Shards.Partners 20 1683 20 = true := by decide +kernel
theorem part_20_1703 : sweep Data.Quotes.all Data.Shards.Partners 20 1703 20 = true := by decide +kernel
theorem part_20_1723 : sweep Data.Quotes.all Data.Shards.Partners 20 1723 20 = true := by decide +kernel
theorem part_20_1743 : sweep Data.Quotes.all Data.Shards.Partners 20 1743 20 = true := by decide +kernel
/-- Partner page 20 in the rows 1343 to 1762. -/
theorem at_20_1343 {i : ℕ} (a : 1343 ≤ i) (b : i < 1763) :
    rowTest Data.Quotes.all Data.Shards.Partners i 20 = true :=
  if h : i < 1363 then sweep_get part_20_1343 (by omega) (by omega)
  else if h : i < 1383 then sweep_get part_20_1363 (by omega) (by omega)
  else if h : i < 1403 then sweep_get part_20_1383 (by omega) (by omega)
  else if h : i < 1423 then sweep_get part_20_1403 (by omega) (by omega)
  else if h : i < 1443 then sweep_get part_20_1423 (by omega) (by omega)
  else if h : i < 1463 then sweep_get part_20_1443 (by omega) (by omega)
  else if h : i < 1483 then sweep_get part_20_1463 (by omega) (by omega)
  else if h : i < 1503 then sweep_get part_20_1483 (by omega) (by omega)
  else if h : i < 1523 then sweep_get part_20_1503 (by omega) (by omega)
  else if h : i < 1543 then sweep_get part_20_1523 (by omega) (by omega)
  else if h : i < 1563 then sweep_get part_20_1543 (by omega) (by omega)
  else if h : i < 1583 then sweep_get part_20_1563 (by omega) (by omega)
  else if h : i < 1603 then sweep_get part_20_1583 (by omega) (by omega)
  else if h : i < 1623 then sweep_get part_20_1603 (by omega) (by omega)
  else if h : i < 1643 then sweep_get part_20_1623 (by omega) (by omega)
  else if h : i < 1663 then sweep_get part_20_1643 (by omega) (by omega)
  else if h : i < 1683 then sweep_get part_20_1663 (by omega) (by omega)
  else if h : i < 1703 then sweep_get part_20_1683 (by omega) (by omega)
  else if h : i < 1723 then sweep_get part_20_1703 (by omega) (by omega)
  else if h : i < 1743 then sweep_get part_20_1723 (by omega) (by omega)
  else sweep_get part_20_1743 (by omega) (by omega)

end Domino.Motif.PageCells.Strip34
