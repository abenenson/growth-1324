module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 26. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip26
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_13_1506 : sweep Data.Quotes.all Data.Shards.Partners 13 1506 20 = true := by decide +kernel
theorem part_13_1526 : sweep Data.Quotes.all Data.Shards.Partners 13 1526 20 = true := by decide +kernel
theorem part_13_1546 : sweep Data.Quotes.all Data.Shards.Partners 13 1546 20 = true := by decide +kernel
theorem part_13_1566 : sweep Data.Quotes.all Data.Shards.Partners 13 1566 20 = true := by decide +kernel
theorem part_13_1586 : sweep Data.Quotes.all Data.Shards.Partners 13 1586 20 = true := by decide +kernel
theorem part_13_1606 : sweep Data.Quotes.all Data.Shards.Partners 13 1606 20 = true := by decide +kernel
theorem part_13_1626 : sweep Data.Quotes.all Data.Shards.Partners 13 1626 20 = true := by decide +kernel
theorem part_13_1646 : sweep Data.Quotes.all Data.Shards.Partners 13 1646 20 = true := by decide +kernel
theorem part_13_1666 : sweep Data.Quotes.all Data.Shards.Partners 13 1666 20 = true := by decide +kernel
theorem part_13_1686 : sweep Data.Quotes.all Data.Shards.Partners 13 1686 20 = true := by decide +kernel
theorem part_13_1706 : sweep Data.Quotes.all Data.Shards.Partners 13 1706 20 = true := by decide +kernel
theorem part_13_1726 : sweep Data.Quotes.all Data.Shards.Partners 13 1726 20 = true := by decide +kernel
theorem part_13_1746 : sweep Data.Quotes.all Data.Shards.Partners 13 1746 20 = true := by decide +kernel
theorem part_13_1766 : sweep Data.Quotes.all Data.Shards.Partners 13 1766 20 = true := by decide +kernel
theorem part_13_1786 : sweep Data.Quotes.all Data.Shards.Partners 13 1786 20 = true := by decide +kernel
theorem part_13_1806 : sweep Data.Quotes.all Data.Shards.Partners 13 1806 20 = true := by decide +kernel
theorem part_13_1826 : sweep Data.Quotes.all Data.Shards.Partners 13 1826 20 = true := by decide +kernel
theorem part_13_1846 : sweep Data.Quotes.all Data.Shards.Partners 13 1846 20 = true := by decide +kernel
theorem part_13_1866 : sweep Data.Quotes.all Data.Shards.Partners 13 1866 20 = true := by decide +kernel
theorem part_13_1886 : sweep Data.Quotes.all Data.Shards.Partners 13 1886 20 = true := by decide +kernel
theorem part_13_1906 : sweep Data.Quotes.all Data.Shards.Partners 13 1906 20 = true := by decide +kernel
theorem part_13_1926 : sweep Data.Quotes.all Data.Shards.Partners 13 1926 20 = true := by decide +kernel
theorem part_13_1946 : sweep Data.Quotes.all Data.Shards.Partners 13 1946 20 = true := by decide +kernel
theorem part_13_1966 : sweep Data.Quotes.all Data.Shards.Partners 13 1966 20 = true := by decide +kernel
theorem part_13_1986 : sweep Data.Quotes.all Data.Shards.Partners 13 1986 20 = true := by decide +kernel
theorem part_13_2006 : sweep Data.Quotes.all Data.Shards.Partners 13 2006 20 = true := by decide +kernel
theorem part_13_2026 : sweep Data.Quotes.all Data.Shards.Partners 13 2026 20 = true := by decide +kernel
theorem part_13_2046 : sweep Data.Quotes.all Data.Shards.Partners 13 2046 20 = true := by decide +kernel
theorem part_13_2066 : sweep Data.Quotes.all Data.Shards.Partners 13 2066 20 = true := by decide +kernel
theorem part_13_2086 : sweep Data.Quotes.all Data.Shards.Partners 13 2086 20 = true := by decide +kernel
theorem part_13_2106 : sweep Data.Quotes.all Data.Shards.Partners 13 2106 20 = true := by decide +kernel
theorem part_13_2126 : sweep Data.Quotes.all Data.Shards.Partners 13 2126 20 = true := by decide +kernel
theorem part_13_2146 : sweep Data.Quotes.all Data.Shards.Partners 13 2146 20 = true := by decide +kernel
theorem part_13_2166 : sweep Data.Quotes.all Data.Shards.Partners 13 2166 20 = true := by decide +kernel
theorem part_13_2186 : sweep Data.Quotes.all Data.Shards.Partners 13 2186 20 = true := by decide +kernel
theorem part_13_2206 : sweep Data.Quotes.all Data.Shards.Partners 13 2206 20 = true := by decide +kernel
theorem part_13_2226 : sweep Data.Quotes.all Data.Shards.Partners 13 2226 20 = true := by decide +kernel
theorem part_13_2246 : sweep Data.Quotes.all Data.Shards.Partners 13 2246 20 = true := by decide +kernel
theorem part_13_2266 : sweep Data.Quotes.all Data.Shards.Partners 13 2266 20 = true := by decide +kernel
theorem part_13_2286 : sweep Data.Quotes.all Data.Shards.Partners 13 2286 20 = true := by decide +kernel
theorem part_13_2306 : sweep Data.Quotes.all Data.Shards.Partners 13 2306 20 = true := by decide +kernel
theorem part_13_2326 : sweep Data.Quotes.all Data.Shards.Partners 13 2326 20 = true := by decide +kernel
theorem part_13_2346 : sweep Data.Quotes.all Data.Shards.Partners 13 2346 20 = true := by decide +kernel
theorem part_13_2366 : sweep Data.Quotes.all Data.Shards.Partners 13 2366 20 = true := by decide +kernel
theorem part_13_2386 : sweep Data.Quotes.all Data.Shards.Partners 13 2386 14 = true := by decide +kernel
/-- Partner page 13 in the rows 1506 to 2399. -/
theorem at_13_1506 {i : ℕ} (a : 1506 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 13 = true :=
  if h : i < 1526 then sweep_get part_13_1506 (by omega) (by omega)
  else if h : i < 1546 then sweep_get part_13_1526 (by omega) (by omega)
  else if h : i < 1566 then sweep_get part_13_1546 (by omega) (by omega)
  else if h : i < 1586 then sweep_get part_13_1566 (by omega) (by omega)
  else if h : i < 1606 then sweep_get part_13_1586 (by omega) (by omega)
  else if h : i < 1626 then sweep_get part_13_1606 (by omega) (by omega)
  else if h : i < 1646 then sweep_get part_13_1626 (by omega) (by omega)
  else if h : i < 1666 then sweep_get part_13_1646 (by omega) (by omega)
  else if h : i < 1686 then sweep_get part_13_1666 (by omega) (by omega)
  else if h : i < 1706 then sweep_get part_13_1686 (by omega) (by omega)
  else if h : i < 1726 then sweep_get part_13_1706 (by omega) (by omega)
  else if h : i < 1746 then sweep_get part_13_1726 (by omega) (by omega)
  else if h : i < 1766 then sweep_get part_13_1746 (by omega) (by omega)
  else if h : i < 1786 then sweep_get part_13_1766 (by omega) (by omega)
  else if h : i < 1806 then sweep_get part_13_1786 (by omega) (by omega)
  else if h : i < 1826 then sweep_get part_13_1806 (by omega) (by omega)
  else if h : i < 1846 then sweep_get part_13_1826 (by omega) (by omega)
  else if h : i < 1866 then sweep_get part_13_1846 (by omega) (by omega)
  else if h : i < 1886 then sweep_get part_13_1866 (by omega) (by omega)
  else if h : i < 1906 then sweep_get part_13_1886 (by omega) (by omega)
  else if h : i < 1926 then sweep_get part_13_1906 (by omega) (by omega)
  else if h : i < 1946 then sweep_get part_13_1926 (by omega) (by omega)
  else if h : i < 1966 then sweep_get part_13_1946 (by omega) (by omega)
  else if h : i < 1986 then sweep_get part_13_1966 (by omega) (by omega)
  else if h : i < 2006 then sweep_get part_13_1986 (by omega) (by omega)
  else if h : i < 2026 then sweep_get part_13_2006 (by omega) (by omega)
  else if h : i < 2046 then sweep_get part_13_2026 (by omega) (by omega)
  else if h : i < 2066 then sweep_get part_13_2046 (by omega) (by omega)
  else if h : i < 2086 then sweep_get part_13_2066 (by omega) (by omega)
  else if h : i < 2106 then sweep_get part_13_2086 (by omega) (by omega)
  else if h : i < 2126 then sweep_get part_13_2106 (by omega) (by omega)
  else if h : i < 2146 then sweep_get part_13_2126 (by omega) (by omega)
  else if h : i < 2166 then sweep_get part_13_2146 (by omega) (by omega)
  else if h : i < 2186 then sweep_get part_13_2166 (by omega) (by omega)
  else if h : i < 2206 then sweep_get part_13_2186 (by omega) (by omega)
  else if h : i < 2226 then sweep_get part_13_2206 (by omega) (by omega)
  else if h : i < 2246 then sweep_get part_13_2226 (by omega) (by omega)
  else if h : i < 2266 then sweep_get part_13_2246 (by omega) (by omega)
  else if h : i < 2286 then sweep_get part_13_2266 (by omega) (by omega)
  else if h : i < 2306 then sweep_get part_13_2286 (by omega) (by omega)
  else if h : i < 2326 then sweep_get part_13_2306 (by omega) (by omega)
  else if h : i < 2346 then sweep_get part_13_2326 (by omega) (by omega)
  else if h : i < 2366 then sweep_get part_13_2346 (by omega) (by omega)
  else if h : i < 2386 then sweep_get part_13_2366 (by omega) (by omega)
  else sweep_get part_13_2386 (by omega) (by omega)

theorem part_14_959 : sweep Data.Quotes.all Data.Shards.Partners 14 959 20 = true := by decide +kernel
theorem part_14_979 : sweep Data.Quotes.all Data.Shards.Partners 14 979 20 = true := by decide +kernel
theorem part_14_999 : sweep Data.Quotes.all Data.Shards.Partners 14 999 20 = true := by decide +kernel
theorem part_14_1019 : sweep Data.Quotes.all Data.Shards.Partners 14 1019 20 = true := by decide +kernel
theorem part_14_1039 : sweep Data.Quotes.all Data.Shards.Partners 14 1039 20 = true := by decide +kernel
theorem part_14_1059 : sweep Data.Quotes.all Data.Shards.Partners 14 1059 6 = true := by decide +kernel
/-- Partner page 14 in the rows 959 to 1064. -/
theorem at_14_959 {i : ℕ} (a : 959 ≤ i) (b : i < 1065) :
    rowTest Data.Quotes.all Data.Shards.Partners i 14 = true :=
  if h : i < 979 then sweep_get part_14_959 (by omega) (by omega)
  else if h : i < 999 then sweep_get part_14_979 (by omega) (by omega)
  else if h : i < 1019 then sweep_get part_14_999 (by omega) (by omega)
  else if h : i < 1039 then sweep_get part_14_1019 (by omega) (by omega)
  else if h : i < 1059 then sweep_get part_14_1039 (by omega) (by omega)
  else sweep_get part_14_1059 (by omega) (by omega)

end Domino.Motif.PageCells.Strip26
