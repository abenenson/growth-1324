module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 38. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip38
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_23_1976 : sweep Data.Quotes.all Data.Shards.Partners 23 1976 20 = true := by decide +kernel
theorem part_23_1996 : sweep Data.Quotes.all Data.Shards.Partners 23 1996 20 = true := by decide +kernel
theorem part_23_2016 : sweep Data.Quotes.all Data.Shards.Partners 23 2016 20 = true := by decide +kernel
theorem part_23_2036 : sweep Data.Quotes.all Data.Shards.Partners 23 2036 20 = true := by decide +kernel
theorem part_23_2056 : sweep Data.Quotes.all Data.Shards.Partners 23 2056 20 = true := by decide +kernel
theorem part_23_2076 : sweep Data.Quotes.all Data.Shards.Partners 23 2076 20 = true := by decide +kernel
theorem part_23_2096 : sweep Data.Quotes.all Data.Shards.Partners 23 2096 20 = true := by decide +kernel
theorem part_23_2116 : sweep Data.Quotes.all Data.Shards.Partners 23 2116 20 = true := by decide +kernel
theorem part_23_2136 : sweep Data.Quotes.all Data.Shards.Partners 23 2136 20 = true := by decide +kernel
theorem part_23_2156 : sweep Data.Quotes.all Data.Shards.Partners 23 2156 20 = true := by decide +kernel
theorem part_23_2176 : sweep Data.Quotes.all Data.Shards.Partners 23 2176 20 = true := by decide +kernel
theorem part_23_2196 : sweep Data.Quotes.all Data.Shards.Partners 23 2196 20 = true := by decide +kernel
theorem part_23_2216 : sweep Data.Quotes.all Data.Shards.Partners 23 2216 20 = true := by decide +kernel
theorem part_23_2236 : sweep Data.Quotes.all Data.Shards.Partners 23 2236 20 = true := by decide +kernel
theorem part_23_2256 : sweep Data.Quotes.all Data.Shards.Partners 23 2256 20 = true := by decide +kernel
theorem part_23_2276 : sweep Data.Quotes.all Data.Shards.Partners 23 2276 20 = true := by decide +kernel
theorem part_23_2296 : sweep Data.Quotes.all Data.Shards.Partners 23 2296 20 = true := by decide +kernel
theorem part_23_2316 : sweep Data.Quotes.all Data.Shards.Partners 23 2316 20 = true := by decide +kernel
theorem part_23_2336 : sweep Data.Quotes.all Data.Shards.Partners 23 2336 20 = true := by decide +kernel
theorem part_23_2356 : sweep Data.Quotes.all Data.Shards.Partners 23 2356 20 = true := by decide +kernel
theorem part_23_2376 : sweep Data.Quotes.all Data.Shards.Partners 23 2376 20 = true := by decide +kernel
theorem part_23_2396 : sweep Data.Quotes.all Data.Shards.Partners 23 2396 4 = true := by decide +kernel
/-- Partner page 23 in the rows 1976 to 2399. -/
theorem at_23_1976 {i : ℕ} (a : 1976 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 23 = true :=
  if h : i < 1996 then sweep_get part_23_1976 (by omega) (by omega)
  else if h : i < 2016 then sweep_get part_23_1996 (by omega) (by omega)
  else if h : i < 2036 then sweep_get part_23_2016 (by omega) (by omega)
  else if h : i < 2056 then sweep_get part_23_2036 (by omega) (by omega)
  else if h : i < 2076 then sweep_get part_23_2056 (by omega) (by omega)
  else if h : i < 2096 then sweep_get part_23_2076 (by omega) (by omega)
  else if h : i < 2116 then sweep_get part_23_2096 (by omega) (by omega)
  else if h : i < 2136 then sweep_get part_23_2116 (by omega) (by omega)
  else if h : i < 2156 then sweep_get part_23_2136 (by omega) (by omega)
  else if h : i < 2176 then sweep_get part_23_2156 (by omega) (by omega)
  else if h : i < 2196 then sweep_get part_23_2176 (by omega) (by omega)
  else if h : i < 2216 then sweep_get part_23_2196 (by omega) (by omega)
  else if h : i < 2236 then sweep_get part_23_2216 (by omega) (by omega)
  else if h : i < 2256 then sweep_get part_23_2236 (by omega) (by omega)
  else if h : i < 2276 then sweep_get part_23_2256 (by omega) (by omega)
  else if h : i < 2296 then sweep_get part_23_2276 (by omega) (by omega)
  else if h : i < 2316 then sweep_get part_23_2296 (by omega) (by omega)
  else if h : i < 2336 then sweep_get part_23_2316 (by omega) (by omega)
  else if h : i < 2356 then sweep_get part_23_2336 (by omega) (by omega)
  else if h : i < 2376 then sweep_get part_23_2356 (by omega) (by omega)
  else if h : i < 2396 then sweep_get part_23_2376 (by omega) (by omega)
  else sweep_get part_23_2396 (by omega) (by omega)

theorem part_24_1599 : sweep Data.Quotes.all Data.Shards.Partners 24 1599 20 = true := by decide +kernel
theorem part_24_1619 : sweep Data.Quotes.all Data.Shards.Partners 24 1619 20 = true := by decide +kernel
theorem part_24_1639 : sweep Data.Quotes.all Data.Shards.Partners 24 1639 20 = true := by decide +kernel
theorem part_24_1659 : sweep Data.Quotes.all Data.Shards.Partners 24 1659 20 = true := by decide +kernel
theorem part_24_1679 : sweep Data.Quotes.all Data.Shards.Partners 24 1679 20 = true := by decide +kernel
theorem part_24_1699 : sweep Data.Quotes.all Data.Shards.Partners 24 1699 20 = true := by decide +kernel
theorem part_24_1719 : sweep Data.Quotes.all Data.Shards.Partners 24 1719 20 = true := by decide +kernel
theorem part_24_1739 : sweep Data.Quotes.all Data.Shards.Partners 24 1739 20 = true := by decide +kernel
theorem part_24_1759 : sweep Data.Quotes.all Data.Shards.Partners 24 1759 20 = true := by decide +kernel
theorem part_24_1779 : sweep Data.Quotes.all Data.Shards.Partners 24 1779 20 = true := by decide +kernel
theorem part_24_1799 : sweep Data.Quotes.all Data.Shards.Partners 24 1799 20 = true := by decide +kernel
theorem part_24_1819 : sweep Data.Quotes.all Data.Shards.Partners 24 1819 20 = true := by decide +kernel
theorem part_24_1839 : sweep Data.Quotes.all Data.Shards.Partners 24 1839 20 = true := by decide +kernel
theorem part_24_1859 : sweep Data.Quotes.all Data.Shards.Partners 24 1859 20 = true := by decide +kernel
theorem part_24_1879 : sweep Data.Quotes.all Data.Shards.Partners 24 1879 20 = true := by decide +kernel
theorem part_24_1899 : sweep Data.Quotes.all Data.Shards.Partners 24 1899 20 = true := by decide +kernel
theorem part_24_1919 : sweep Data.Quotes.all Data.Shards.Partners 24 1919 20 = true := by decide +kernel
theorem part_24_1939 : sweep Data.Quotes.all Data.Shards.Partners 24 1939 20 = true := by decide +kernel
theorem part_24_1959 : sweep Data.Quotes.all Data.Shards.Partners 24 1959 20 = true := by decide +kernel
theorem part_24_1979 : sweep Data.Quotes.all Data.Shards.Partners 24 1979 20 = true := by decide +kernel
theorem part_24_1999 : sweep Data.Quotes.all Data.Shards.Partners 24 1999 20 = true := by decide +kernel
theorem part_24_2019 : sweep Data.Quotes.all Data.Shards.Partners 24 2019 20 = true := by decide +kernel
theorem part_24_2039 : sweep Data.Quotes.all Data.Shards.Partners 24 2039 20 = true := by decide +kernel
theorem part_24_2059 : sweep Data.Quotes.all Data.Shards.Partners 24 2059 20 = true := by decide +kernel
theorem part_24_2079 : sweep Data.Quotes.all Data.Shards.Partners 24 2079 20 = true := by decide +kernel
theorem part_24_2099 : sweep Data.Quotes.all Data.Shards.Partners 24 2099 20 = true := by decide +kernel
theorem part_24_2119 : sweep Data.Quotes.all Data.Shards.Partners 24 2119 20 = true := by decide +kernel
theorem part_24_2139 : sweep Data.Quotes.all Data.Shards.Partners 24 2139 20 = true := by decide +kernel
theorem part_24_2159 : sweep Data.Quotes.all Data.Shards.Partners 24 2159 16 = true := by decide +kernel
/-- Partner page 24 in the rows 1599 to 2174. -/
theorem at_24_1599 {i : ℕ} (a : 1599 ≤ i) (b : i < 2175) :
    rowTest Data.Quotes.all Data.Shards.Partners i 24 = true :=
  if h : i < 1619 then sweep_get part_24_1599 (by omega) (by omega)
  else if h : i < 1639 then sweep_get part_24_1619 (by omega) (by omega)
  else if h : i < 1659 then sweep_get part_24_1639 (by omega) (by omega)
  else if h : i < 1679 then sweep_get part_24_1659 (by omega) (by omega)
  else if h : i < 1699 then sweep_get part_24_1679 (by omega) (by omega)
  else if h : i < 1719 then sweep_get part_24_1699 (by omega) (by omega)
  else if h : i < 1739 then sweep_get part_24_1719 (by omega) (by omega)
  else if h : i < 1759 then sweep_get part_24_1739 (by omega) (by omega)
  else if h : i < 1779 then sweep_get part_24_1759 (by omega) (by omega)
  else if h : i < 1799 then sweep_get part_24_1779 (by omega) (by omega)
  else if h : i < 1819 then sweep_get part_24_1799 (by omega) (by omega)
  else if h : i < 1839 then sweep_get part_24_1819 (by omega) (by omega)
  else if h : i < 1859 then sweep_get part_24_1839 (by omega) (by omega)
  else if h : i < 1879 then sweep_get part_24_1859 (by omega) (by omega)
  else if h : i < 1899 then sweep_get part_24_1879 (by omega) (by omega)
  else if h : i < 1919 then sweep_get part_24_1899 (by omega) (by omega)
  else if h : i < 1939 then sweep_get part_24_1919 (by omega) (by omega)
  else if h : i < 1959 then sweep_get part_24_1939 (by omega) (by omega)
  else if h : i < 1979 then sweep_get part_24_1959 (by omega) (by omega)
  else if h : i < 1999 then sweep_get part_24_1979 (by omega) (by omega)
  else if h : i < 2019 then sweep_get part_24_1999 (by omega) (by omega)
  else if h : i < 2039 then sweep_get part_24_2019 (by omega) (by omega)
  else if h : i < 2059 then sweep_get part_24_2039 (by omega) (by omega)
  else if h : i < 2079 then sweep_get part_24_2059 (by omega) (by omega)
  else if h : i < 2099 then sweep_get part_24_2079 (by omega) (by omega)
  else if h : i < 2119 then sweep_get part_24_2099 (by omega) (by omega)
  else if h : i < 2139 then sweep_get part_24_2119 (by omega) (by omega)
  else if h : i < 2159 then sweep_get part_24_2139 (by omega) (by omega)
  else sweep_get part_24_2159 (by omega) (by omega)

end Domino.Motif.PageCells.Strip38
