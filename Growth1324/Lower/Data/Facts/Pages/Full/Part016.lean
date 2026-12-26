module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 16. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip16
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_7_1496 : sweep Data.Quotes.all Data.Shards.Partners 7 1496 20 = true := by decide +kernel
theorem part_7_1516 : sweep Data.Quotes.all Data.Shards.Partners 7 1516 20 = true := by decide +kernel
theorem part_7_1536 : sweep Data.Quotes.all Data.Shards.Partners 7 1536 20 = true := by decide +kernel
theorem part_7_1556 : sweep Data.Quotes.all Data.Shards.Partners 7 1556 20 = true := by decide +kernel
theorem part_7_1576 : sweep Data.Quotes.all Data.Shards.Partners 7 1576 20 = true := by decide +kernel
theorem part_7_1596 : sweep Data.Quotes.all Data.Shards.Partners 7 1596 20 = true := by decide +kernel
theorem part_7_1616 : sweep Data.Quotes.all Data.Shards.Partners 7 1616 20 = true := by decide +kernel
theorem part_7_1636 : sweep Data.Quotes.all Data.Shards.Partners 7 1636 20 = true := by decide +kernel
theorem part_7_1656 : sweep Data.Quotes.all Data.Shards.Partners 7 1656 20 = true := by decide +kernel
theorem part_7_1676 : sweep Data.Quotes.all Data.Shards.Partners 7 1676 20 = true := by decide +kernel
theorem part_7_1696 : sweep Data.Quotes.all Data.Shards.Partners 7 1696 20 = true := by decide +kernel
theorem part_7_1716 : sweep Data.Quotes.all Data.Shards.Partners 7 1716 20 = true := by decide +kernel
theorem part_7_1736 : sweep Data.Quotes.all Data.Shards.Partners 7 1736 20 = true := by decide +kernel
theorem part_7_1756 : sweep Data.Quotes.all Data.Shards.Partners 7 1756 20 = true := by decide +kernel
theorem part_7_1776 : sweep Data.Quotes.all Data.Shards.Partners 7 1776 20 = true := by decide +kernel
theorem part_7_1796 : sweep Data.Quotes.all Data.Shards.Partners 7 1796 20 = true := by decide +kernel
theorem part_7_1816 : sweep Data.Quotes.all Data.Shards.Partners 7 1816 20 = true := by decide +kernel
theorem part_7_1836 : sweep Data.Quotes.all Data.Shards.Partners 7 1836 20 = true := by decide +kernel
theorem part_7_1856 : sweep Data.Quotes.all Data.Shards.Partners 7 1856 20 = true := by decide +kernel
theorem part_7_1876 : sweep Data.Quotes.all Data.Shards.Partners 7 1876 20 = true := by decide +kernel
theorem part_7_1896 : sweep Data.Quotes.all Data.Shards.Partners 7 1896 20 = true := by decide +kernel
theorem part_7_1916 : sweep Data.Quotes.all Data.Shards.Partners 7 1916 20 = true := by decide +kernel
theorem part_7_1936 : sweep Data.Quotes.all Data.Shards.Partners 7 1936 20 = true := by decide +kernel
theorem part_7_1956 : sweep Data.Quotes.all Data.Shards.Partners 7 1956 20 = true := by decide +kernel
theorem part_7_1976 : sweep Data.Quotes.all Data.Shards.Partners 7 1976 20 = true := by decide +kernel
theorem part_7_1996 : sweep Data.Quotes.all Data.Shards.Partners 7 1996 20 = true := by decide +kernel
theorem part_7_2016 : sweep Data.Quotes.all Data.Shards.Partners 7 2016 20 = true := by decide +kernel
theorem part_7_2036 : sweep Data.Quotes.all Data.Shards.Partners 7 2036 20 = true := by decide +kernel
theorem part_7_2056 : sweep Data.Quotes.all Data.Shards.Partners 7 2056 20 = true := by decide +kernel
theorem part_7_2076 : sweep Data.Quotes.all Data.Shards.Partners 7 2076 20 = true := by decide +kernel
theorem part_7_2096 : sweep Data.Quotes.all Data.Shards.Partners 7 2096 20 = true := by decide +kernel
theorem part_7_2116 : sweep Data.Quotes.all Data.Shards.Partners 7 2116 20 = true := by decide +kernel
theorem part_7_2136 : sweep Data.Quotes.all Data.Shards.Partners 7 2136 20 = true := by decide +kernel
theorem part_7_2156 : sweep Data.Quotes.all Data.Shards.Partners 7 2156 20 = true := by decide +kernel
theorem part_7_2176 : sweep Data.Quotes.all Data.Shards.Partners 7 2176 20 = true := by decide +kernel
theorem part_7_2196 : sweep Data.Quotes.all Data.Shards.Partners 7 2196 20 = true := by decide +kernel
theorem part_7_2216 : sweep Data.Quotes.all Data.Shards.Partners 7 2216 20 = true := by decide +kernel
theorem part_7_2236 : sweep Data.Quotes.all Data.Shards.Partners 7 2236 20 = true := by decide +kernel
theorem part_7_2256 : sweep Data.Quotes.all Data.Shards.Partners 7 2256 20 = true := by decide +kernel
theorem part_7_2276 : sweep Data.Quotes.all Data.Shards.Partners 7 2276 20 = true := by decide +kernel
theorem part_7_2296 : sweep Data.Quotes.all Data.Shards.Partners 7 2296 20 = true := by decide +kernel
theorem part_7_2316 : sweep Data.Quotes.all Data.Shards.Partners 7 2316 20 = true := by decide +kernel
theorem part_7_2336 : sweep Data.Quotes.all Data.Shards.Partners 7 2336 20 = true := by decide +kernel
theorem part_7_2356 : sweep Data.Quotes.all Data.Shards.Partners 7 2356 20 = true := by decide +kernel
theorem part_7_2376 : sweep Data.Quotes.all Data.Shards.Partners 7 2376 20 = true := by decide +kernel
theorem part_7_2396 : sweep Data.Quotes.all Data.Shards.Partners 7 2396 4 = true := by decide +kernel
/-- Partner page 7 in the rows 1496 to 2399. -/
theorem at_7_1496 {i : ℕ} (a : 1496 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 7 = true :=
  if h : i < 1516 then sweep_get part_7_1496 (by omega) (by omega)
  else if h : i < 1536 then sweep_get part_7_1516 (by omega) (by omega)
  else if h : i < 1556 then sweep_get part_7_1536 (by omega) (by omega)
  else if h : i < 1576 then sweep_get part_7_1556 (by omega) (by omega)
  else if h : i < 1596 then sweep_get part_7_1576 (by omega) (by omega)
  else if h : i < 1616 then sweep_get part_7_1596 (by omega) (by omega)
  else if h : i < 1636 then sweep_get part_7_1616 (by omega) (by omega)
  else if h : i < 1656 then sweep_get part_7_1636 (by omega) (by omega)
  else if h : i < 1676 then sweep_get part_7_1656 (by omega) (by omega)
  else if h : i < 1696 then sweep_get part_7_1676 (by omega) (by omega)
  else if h : i < 1716 then sweep_get part_7_1696 (by omega) (by omega)
  else if h : i < 1736 then sweep_get part_7_1716 (by omega) (by omega)
  else if h : i < 1756 then sweep_get part_7_1736 (by omega) (by omega)
  else if h : i < 1776 then sweep_get part_7_1756 (by omega) (by omega)
  else if h : i < 1796 then sweep_get part_7_1776 (by omega) (by omega)
  else if h : i < 1816 then sweep_get part_7_1796 (by omega) (by omega)
  else if h : i < 1836 then sweep_get part_7_1816 (by omega) (by omega)
  else if h : i < 1856 then sweep_get part_7_1836 (by omega) (by omega)
  else if h : i < 1876 then sweep_get part_7_1856 (by omega) (by omega)
  else if h : i < 1896 then sweep_get part_7_1876 (by omega) (by omega)
  else if h : i < 1916 then sweep_get part_7_1896 (by omega) (by omega)
  else if h : i < 1936 then sweep_get part_7_1916 (by omega) (by omega)
  else if h : i < 1956 then sweep_get part_7_1936 (by omega) (by omega)
  else if h : i < 1976 then sweep_get part_7_1956 (by omega) (by omega)
  else if h : i < 1996 then sweep_get part_7_1976 (by omega) (by omega)
  else if h : i < 2016 then sweep_get part_7_1996 (by omega) (by omega)
  else if h : i < 2036 then sweep_get part_7_2016 (by omega) (by omega)
  else if h : i < 2056 then sweep_get part_7_2036 (by omega) (by omega)
  else if h : i < 2076 then sweep_get part_7_2056 (by omega) (by omega)
  else if h : i < 2096 then sweep_get part_7_2076 (by omega) (by omega)
  else if h : i < 2116 then sweep_get part_7_2096 (by omega) (by omega)
  else if h : i < 2136 then sweep_get part_7_2116 (by omega) (by omega)
  else if h : i < 2156 then sweep_get part_7_2136 (by omega) (by omega)
  else if h : i < 2176 then sweep_get part_7_2156 (by omega) (by omega)
  else if h : i < 2196 then sweep_get part_7_2176 (by omega) (by omega)
  else if h : i < 2216 then sweep_get part_7_2196 (by omega) (by omega)
  else if h : i < 2236 then sweep_get part_7_2216 (by omega) (by omega)
  else if h : i < 2256 then sweep_get part_7_2236 (by omega) (by omega)
  else if h : i < 2276 then sweep_get part_7_2256 (by omega) (by omega)
  else if h : i < 2296 then sweep_get part_7_2276 (by omega) (by omega)
  else if h : i < 2316 then sweep_get part_7_2296 (by omega) (by omega)
  else if h : i < 2336 then sweep_get part_7_2316 (by omega) (by omega)
  else if h : i < 2356 then sweep_get part_7_2336 (by omega) (by omega)
  else if h : i < 2376 then sweep_get part_7_2356 (by omega) (by omega)
  else if h : i < 2396 then sweep_get part_7_2376 (by omega) (by omega)
  else sweep_get part_7_2396 (by omega) (by omega)

theorem part_8_575 : sweep Data.Quotes.all Data.Shards.Partners 8 575 20 = true := by decide +kernel
theorem part_8_595 : sweep Data.Quotes.all Data.Shards.Partners 8 595 20 = true := by decide +kernel
theorem part_8_615 : sweep Data.Quotes.all Data.Shards.Partners 8 615 20 = true := by decide +kernel
theorem part_8_635 : sweep Data.Quotes.all Data.Shards.Partners 8 635 20 = true := by decide +kernel
theorem part_8_655 : sweep Data.Quotes.all Data.Shards.Partners 8 655 16 = true := by decide +kernel
/-- Partner page 8 in the rows 575 to 670. -/
theorem at_8_575 {i : ℕ} (a : 575 ≤ i) (b : i < 671) :
    rowTest Data.Quotes.all Data.Shards.Partners i 8 = true :=
  if h : i < 595 then sweep_get part_8_575 (by omega) (by omega)
  else if h : i < 615 then sweep_get part_8_595 (by omega) (by omega)
  else if h : i < 635 then sweep_get part_8_615 (by omega) (by omega)
  else if h : i < 655 then sweep_get part_8_635 (by omega) (by omega)
  else sweep_get part_8_655 (by omega) (by omega)

end Domino.Motif.PageCells.Strip16
