module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 37. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip37
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_22_1841 : sweep Data.Quotes.all Data.Shards.Partners 22 1841 20 = true := by decide +kernel
theorem part_22_1861 : sweep Data.Quotes.all Data.Shards.Partners 22 1861 20 = true := by decide +kernel
theorem part_22_1881 : sweep Data.Quotes.all Data.Shards.Partners 22 1881 20 = true := by decide +kernel
theorem part_22_1901 : sweep Data.Quotes.all Data.Shards.Partners 22 1901 20 = true := by decide +kernel
theorem part_22_1921 : sweep Data.Quotes.all Data.Shards.Partners 22 1921 20 = true := by decide +kernel
theorem part_22_1941 : sweep Data.Quotes.all Data.Shards.Partners 22 1941 20 = true := by decide +kernel
theorem part_22_1961 : sweep Data.Quotes.all Data.Shards.Partners 22 1961 20 = true := by decide +kernel
theorem part_22_1981 : sweep Data.Quotes.all Data.Shards.Partners 22 1981 20 = true := by decide +kernel
theorem part_22_2001 : sweep Data.Quotes.all Data.Shards.Partners 22 2001 20 = true := by decide +kernel
theorem part_22_2021 : sweep Data.Quotes.all Data.Shards.Partners 22 2021 20 = true := by decide +kernel
theorem part_22_2041 : sweep Data.Quotes.all Data.Shards.Partners 22 2041 20 = true := by decide +kernel
theorem part_22_2061 : sweep Data.Quotes.all Data.Shards.Partners 22 2061 20 = true := by decide +kernel
theorem part_22_2081 : sweep Data.Quotes.all Data.Shards.Partners 22 2081 20 = true := by decide +kernel
theorem part_22_2101 : sweep Data.Quotes.all Data.Shards.Partners 22 2101 20 = true := by decide +kernel
theorem part_22_2121 : sweep Data.Quotes.all Data.Shards.Partners 22 2121 20 = true := by decide +kernel
theorem part_22_2141 : sweep Data.Quotes.all Data.Shards.Partners 22 2141 20 = true := by decide +kernel
theorem part_22_2161 : sweep Data.Quotes.all Data.Shards.Partners 22 2161 20 = true := by decide +kernel
theorem part_22_2181 : sweep Data.Quotes.all Data.Shards.Partners 22 2181 20 = true := by decide +kernel
theorem part_22_2201 : sweep Data.Quotes.all Data.Shards.Partners 22 2201 20 = true := by decide +kernel
theorem part_22_2221 : sweep Data.Quotes.all Data.Shards.Partners 22 2221 20 = true := by decide +kernel
theorem part_22_2241 : sweep Data.Quotes.all Data.Shards.Partners 22 2241 20 = true := by decide +kernel
theorem part_22_2261 : sweep Data.Quotes.all Data.Shards.Partners 22 2261 20 = true := by decide +kernel
theorem part_22_2281 : sweep Data.Quotes.all Data.Shards.Partners 22 2281 20 = true := by decide +kernel
theorem part_22_2301 : sweep Data.Quotes.all Data.Shards.Partners 22 2301 20 = true := by decide +kernel
theorem part_22_2321 : sweep Data.Quotes.all Data.Shards.Partners 22 2321 20 = true := by decide +kernel
theorem part_22_2341 : sweep Data.Quotes.all Data.Shards.Partners 22 2341 20 = true := by decide +kernel
theorem part_22_2361 : sweep Data.Quotes.all Data.Shards.Partners 22 2361 20 = true := by decide +kernel
theorem part_22_2381 : sweep Data.Quotes.all Data.Shards.Partners 22 2381 19 = true := by decide +kernel
/-- Partner page 22 in the rows 1841 to 2399. -/
theorem at_22_1841 {i : ℕ} (a : 1841 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 22 = true :=
  if h : i < 1861 then sweep_get part_22_1841 (by omega) (by omega)
  else if h : i < 1881 then sweep_get part_22_1861 (by omega) (by omega)
  else if h : i < 1901 then sweep_get part_22_1881 (by omega) (by omega)
  else if h : i < 1921 then sweep_get part_22_1901 (by omega) (by omega)
  else if h : i < 1941 then sweep_get part_22_1921 (by omega) (by omega)
  else if h : i < 1961 then sweep_get part_22_1941 (by omega) (by omega)
  else if h : i < 1981 then sweep_get part_22_1961 (by omega) (by omega)
  else if h : i < 2001 then sweep_get part_22_1981 (by omega) (by omega)
  else if h : i < 2021 then sweep_get part_22_2001 (by omega) (by omega)
  else if h : i < 2041 then sweep_get part_22_2021 (by omega) (by omega)
  else if h : i < 2061 then sweep_get part_22_2041 (by omega) (by omega)
  else if h : i < 2081 then sweep_get part_22_2061 (by omega) (by omega)
  else if h : i < 2101 then sweep_get part_22_2081 (by omega) (by omega)
  else if h : i < 2121 then sweep_get part_22_2101 (by omega) (by omega)
  else if h : i < 2141 then sweep_get part_22_2121 (by omega) (by omega)
  else if h : i < 2161 then sweep_get part_22_2141 (by omega) (by omega)
  else if h : i < 2181 then sweep_get part_22_2161 (by omega) (by omega)
  else if h : i < 2201 then sweep_get part_22_2181 (by omega) (by omega)
  else if h : i < 2221 then sweep_get part_22_2201 (by omega) (by omega)
  else if h : i < 2241 then sweep_get part_22_2221 (by omega) (by omega)
  else if h : i < 2261 then sweep_get part_22_2241 (by omega) (by omega)
  else if h : i < 2281 then sweep_get part_22_2261 (by omega) (by omega)
  else if h : i < 2301 then sweep_get part_22_2281 (by omega) (by omega)
  else if h : i < 2321 then sweep_get part_22_2301 (by omega) (by omega)
  else if h : i < 2341 then sweep_get part_22_2321 (by omega) (by omega)
  else if h : i < 2361 then sweep_get part_22_2341 (by omega) (by omega)
  else if h : i < 2381 then sweep_get part_22_2361 (by omega) (by omega)
  else sweep_get part_22_2381 (by omega) (by omega)

theorem part_23_1535 : sweep Data.Quotes.all Data.Shards.Partners 23 1535 20 = true := by decide +kernel
theorem part_23_1555 : sweep Data.Quotes.all Data.Shards.Partners 23 1555 20 = true := by decide +kernel
theorem part_23_1575 : sweep Data.Quotes.all Data.Shards.Partners 23 1575 20 = true := by decide +kernel
theorem part_23_1595 : sweep Data.Quotes.all Data.Shards.Partners 23 1595 20 = true := by decide +kernel
theorem part_23_1615 : sweep Data.Quotes.all Data.Shards.Partners 23 1615 20 = true := by decide +kernel
theorem part_23_1635 : sweep Data.Quotes.all Data.Shards.Partners 23 1635 20 = true := by decide +kernel
theorem part_23_1655 : sweep Data.Quotes.all Data.Shards.Partners 23 1655 20 = true := by decide +kernel
theorem part_23_1675 : sweep Data.Quotes.all Data.Shards.Partners 23 1675 20 = true := by decide +kernel
theorem part_23_1695 : sweep Data.Quotes.all Data.Shards.Partners 23 1695 20 = true := by decide +kernel
theorem part_23_1715 : sweep Data.Quotes.all Data.Shards.Partners 23 1715 20 = true := by decide +kernel
theorem part_23_1735 : sweep Data.Quotes.all Data.Shards.Partners 23 1735 20 = true := by decide +kernel
theorem part_23_1755 : sweep Data.Quotes.all Data.Shards.Partners 23 1755 20 = true := by decide +kernel
theorem part_23_1775 : sweep Data.Quotes.all Data.Shards.Partners 23 1775 20 = true := by decide +kernel
theorem part_23_1795 : sweep Data.Quotes.all Data.Shards.Partners 23 1795 20 = true := by decide +kernel
theorem part_23_1815 : sweep Data.Quotes.all Data.Shards.Partners 23 1815 20 = true := by decide +kernel
theorem part_23_1835 : sweep Data.Quotes.all Data.Shards.Partners 23 1835 20 = true := by decide +kernel
theorem part_23_1855 : sweep Data.Quotes.all Data.Shards.Partners 23 1855 20 = true := by decide +kernel
theorem part_23_1875 : sweep Data.Quotes.all Data.Shards.Partners 23 1875 20 = true := by decide +kernel
theorem part_23_1895 : sweep Data.Quotes.all Data.Shards.Partners 23 1895 20 = true := by decide +kernel
theorem part_23_1915 : sweep Data.Quotes.all Data.Shards.Partners 23 1915 20 = true := by decide +kernel
theorem part_23_1935 : sweep Data.Quotes.all Data.Shards.Partners 23 1935 20 = true := by decide +kernel
theorem part_23_1955 : sweep Data.Quotes.all Data.Shards.Partners 23 1955 20 = true := by decide +kernel
theorem part_23_1975 : sweep Data.Quotes.all Data.Shards.Partners 23 1975 1 = true := by decide +kernel
/-- Partner page 23 in the rows 1535 to 1975. -/
theorem at_23_1535 {i : ℕ} (a : 1535 ≤ i) (b : i < 1976) :
    rowTest Data.Quotes.all Data.Shards.Partners i 23 = true :=
  if h : i < 1555 then sweep_get part_23_1535 (by omega) (by omega)
  else if h : i < 1575 then sweep_get part_23_1555 (by omega) (by omega)
  else if h : i < 1595 then sweep_get part_23_1575 (by omega) (by omega)
  else if h : i < 1615 then sweep_get part_23_1595 (by omega) (by omega)
  else if h : i < 1635 then sweep_get part_23_1615 (by omega) (by omega)
  else if h : i < 1655 then sweep_get part_23_1635 (by omega) (by omega)
  else if h : i < 1675 then sweep_get part_23_1655 (by omega) (by omega)
  else if h : i < 1695 then sweep_get part_23_1675 (by omega) (by omega)
  else if h : i < 1715 then sweep_get part_23_1695 (by omega) (by omega)
  else if h : i < 1735 then sweep_get part_23_1715 (by omega) (by omega)
  else if h : i < 1755 then sweep_get part_23_1735 (by omega) (by omega)
  else if h : i < 1775 then sweep_get part_23_1755 (by omega) (by omega)
  else if h : i < 1795 then sweep_get part_23_1775 (by omega) (by omega)
  else if h : i < 1815 then sweep_get part_23_1795 (by omega) (by omega)
  else if h : i < 1835 then sweep_get part_23_1815 (by omega) (by omega)
  else if h : i < 1855 then sweep_get part_23_1835 (by omega) (by omega)
  else if h : i < 1875 then sweep_get part_23_1855 (by omega) (by omega)
  else if h : i < 1895 then sweep_get part_23_1875 (by omega) (by omega)
  else if h : i < 1915 then sweep_get part_23_1895 (by omega) (by omega)
  else if h : i < 1935 then sweep_get part_23_1915 (by omega) (by omega)
  else if h : i < 1955 then sweep_get part_23_1935 (by omega) (by omega)
  else if h : i < 1975 then sweep_get part_23_1955 (by omega) (by omega)
  else sweep_get part_23_1975 (by omega) (by omega)

end Domino.Motif.PageCells.Strip37
