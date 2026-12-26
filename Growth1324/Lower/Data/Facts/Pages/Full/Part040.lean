module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 40. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip40
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_26_1765 : sweep Data.Quotes.all Data.Shards.Partners 26 1765 20 = true := by decide +kernel
theorem part_26_1785 : sweep Data.Quotes.all Data.Shards.Partners 26 1785 20 = true := by decide +kernel
theorem part_26_1805 : sweep Data.Quotes.all Data.Shards.Partners 26 1805 20 = true := by decide +kernel
theorem part_26_1825 : sweep Data.Quotes.all Data.Shards.Partners 26 1825 20 = true := by decide +kernel
theorem part_26_1845 : sweep Data.Quotes.all Data.Shards.Partners 26 1845 20 = true := by decide +kernel
theorem part_26_1865 : sweep Data.Quotes.all Data.Shards.Partners 26 1865 20 = true := by decide +kernel
theorem part_26_1885 : sweep Data.Quotes.all Data.Shards.Partners 26 1885 20 = true := by decide +kernel
theorem part_26_1905 : sweep Data.Quotes.all Data.Shards.Partners 26 1905 20 = true := by decide +kernel
theorem part_26_1925 : sweep Data.Quotes.all Data.Shards.Partners 26 1925 20 = true := by decide +kernel
theorem part_26_1945 : sweep Data.Quotes.all Data.Shards.Partners 26 1945 20 = true := by decide +kernel
theorem part_26_1965 : sweep Data.Quotes.all Data.Shards.Partners 26 1965 20 = true := by decide +kernel
theorem part_26_1985 : sweep Data.Quotes.all Data.Shards.Partners 26 1985 20 = true := by decide +kernel
theorem part_26_2005 : sweep Data.Quotes.all Data.Shards.Partners 26 2005 20 = true := by decide +kernel
theorem part_26_2025 : sweep Data.Quotes.all Data.Shards.Partners 26 2025 20 = true := by decide +kernel
theorem part_26_2045 : sweep Data.Quotes.all Data.Shards.Partners 26 2045 20 = true := by decide +kernel
theorem part_26_2065 : sweep Data.Quotes.all Data.Shards.Partners 26 2065 20 = true := by decide +kernel
theorem part_26_2085 : sweep Data.Quotes.all Data.Shards.Partners 26 2085 20 = true := by decide +kernel
theorem part_26_2105 : sweep Data.Quotes.all Data.Shards.Partners 26 2105 20 = true := by decide +kernel
theorem part_26_2125 : sweep Data.Quotes.all Data.Shards.Partners 26 2125 20 = true := by decide +kernel
theorem part_26_2145 : sweep Data.Quotes.all Data.Shards.Partners 26 2145 20 = true := by decide +kernel
theorem part_26_2165 : sweep Data.Quotes.all Data.Shards.Partners 26 2165 20 = true := by decide +kernel
theorem part_26_2185 : sweep Data.Quotes.all Data.Shards.Partners 26 2185 20 = true := by decide +kernel
theorem part_26_2205 : sweep Data.Quotes.all Data.Shards.Partners 26 2205 20 = true := by decide +kernel
theorem part_26_2225 : sweep Data.Quotes.all Data.Shards.Partners 26 2225 20 = true := by decide +kernel
theorem part_26_2245 : sweep Data.Quotes.all Data.Shards.Partners 26 2245 20 = true := by decide +kernel
theorem part_26_2265 : sweep Data.Quotes.all Data.Shards.Partners 26 2265 20 = true := by decide +kernel
theorem part_26_2285 : sweep Data.Quotes.all Data.Shards.Partners 26 2285 20 = true := by decide +kernel
theorem part_26_2305 : sweep Data.Quotes.all Data.Shards.Partners 26 2305 20 = true := by decide +kernel
theorem part_26_2325 : sweep Data.Quotes.all Data.Shards.Partners 26 2325 20 = true := by decide +kernel
theorem part_26_2345 : sweep Data.Quotes.all Data.Shards.Partners 26 2345 20 = true := by decide +kernel
theorem part_26_2365 : sweep Data.Quotes.all Data.Shards.Partners 26 2365 20 = true := by decide +kernel
theorem part_26_2385 : sweep Data.Quotes.all Data.Shards.Partners 26 2385 15 = true := by decide +kernel
/-- Partner page 26 in the rows 1765 to 2399. -/
theorem at_26_1765 {i : ℕ} (a : 1765 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 26 = true :=
  if h : i < 1785 then sweep_get part_26_1765 (by omega) (by omega)
  else if h : i < 1805 then sweep_get part_26_1785 (by omega) (by omega)
  else if h : i < 1825 then sweep_get part_26_1805 (by omega) (by omega)
  else if h : i < 1845 then sweep_get part_26_1825 (by omega) (by omega)
  else if h : i < 1865 then sweep_get part_26_1845 (by omega) (by omega)
  else if h : i < 1885 then sweep_get part_26_1865 (by omega) (by omega)
  else if h : i < 1905 then sweep_get part_26_1885 (by omega) (by omega)
  else if h : i < 1925 then sweep_get part_26_1905 (by omega) (by omega)
  else if h : i < 1945 then sweep_get part_26_1925 (by omega) (by omega)
  else if h : i < 1965 then sweep_get part_26_1945 (by omega) (by omega)
  else if h : i < 1985 then sweep_get part_26_1965 (by omega) (by omega)
  else if h : i < 2005 then sweep_get part_26_1985 (by omega) (by omega)
  else if h : i < 2025 then sweep_get part_26_2005 (by omega) (by omega)
  else if h : i < 2045 then sweep_get part_26_2025 (by omega) (by omega)
  else if h : i < 2065 then sweep_get part_26_2045 (by omega) (by omega)
  else if h : i < 2085 then sweep_get part_26_2065 (by omega) (by omega)
  else if h : i < 2105 then sweep_get part_26_2085 (by omega) (by omega)
  else if h : i < 2125 then sweep_get part_26_2105 (by omega) (by omega)
  else if h : i < 2145 then sweep_get part_26_2125 (by omega) (by omega)
  else if h : i < 2165 then sweep_get part_26_2145 (by omega) (by omega)
  else if h : i < 2185 then sweep_get part_26_2165 (by omega) (by omega)
  else if h : i < 2205 then sweep_get part_26_2185 (by omega) (by omega)
  else if h : i < 2225 then sweep_get part_26_2205 (by omega) (by omega)
  else if h : i < 2245 then sweep_get part_26_2225 (by omega) (by omega)
  else if h : i < 2265 then sweep_get part_26_2245 (by omega) (by omega)
  else if h : i < 2285 then sweep_get part_26_2265 (by omega) (by omega)
  else if h : i < 2305 then sweep_get part_26_2285 (by omega) (by omega)
  else if h : i < 2325 then sweep_get part_26_2305 (by omega) (by omega)
  else if h : i < 2345 then sweep_get part_26_2325 (by omega) (by omega)
  else if h : i < 2365 then sweep_get part_26_2345 (by omega) (by omega)
  else if h : i < 2385 then sweep_get part_26_2365 (by omega) (by omega)
  else sweep_get part_26_2385 (by omega) (by omega)

theorem part_27_1791 : sweep Data.Quotes.all Data.Shards.Partners 27 1791 20 = true := by decide +kernel
theorem part_27_1811 : sweep Data.Quotes.all Data.Shards.Partners 27 1811 20 = true := by decide +kernel
theorem part_27_1831 : sweep Data.Quotes.all Data.Shards.Partners 27 1831 20 = true := by decide +kernel
theorem part_27_1851 : sweep Data.Quotes.all Data.Shards.Partners 27 1851 20 = true := by decide +kernel
theorem part_27_1871 : sweep Data.Quotes.all Data.Shards.Partners 27 1871 20 = true := by decide +kernel
theorem part_27_1891 : sweep Data.Quotes.all Data.Shards.Partners 27 1891 20 = true := by decide +kernel
theorem part_27_1911 : sweep Data.Quotes.all Data.Shards.Partners 27 1911 20 = true := by decide +kernel
theorem part_27_1931 : sweep Data.Quotes.all Data.Shards.Partners 27 1931 20 = true := by decide +kernel
theorem part_27_1951 : sweep Data.Quotes.all Data.Shards.Partners 27 1951 20 = true := by decide +kernel
theorem part_27_1971 : sweep Data.Quotes.all Data.Shards.Partners 27 1971 20 = true := by decide +kernel
theorem part_27_1991 : sweep Data.Quotes.all Data.Shards.Partners 27 1991 20 = true := by decide +kernel
theorem part_27_2011 : sweep Data.Quotes.all Data.Shards.Partners 27 2011 20 = true := by decide +kernel
theorem part_27_2031 : sweep Data.Quotes.all Data.Shards.Partners 27 2031 20 = true := by decide +kernel
theorem part_27_2051 : sweep Data.Quotes.all Data.Shards.Partners 27 2051 20 = true := by decide +kernel
theorem part_27_2071 : sweep Data.Quotes.all Data.Shards.Partners 27 2071 20 = true := by decide +kernel
theorem part_27_2091 : sweep Data.Quotes.all Data.Shards.Partners 27 2091 20 = true := by decide +kernel
theorem part_27_2111 : sweep Data.Quotes.all Data.Shards.Partners 27 2111 20 = true := by decide +kernel
theorem part_27_2131 : sweep Data.Quotes.all Data.Shards.Partners 27 2131 20 = true := by decide +kernel
theorem part_27_2151 : sweep Data.Quotes.all Data.Shards.Partners 27 2151 5 = true := by decide +kernel
/-- Partner page 27 in the rows 1791 to 2155. -/
theorem at_27_1791 {i : ℕ} (a : 1791 ≤ i) (b : i < 2156) :
    rowTest Data.Quotes.all Data.Shards.Partners i 27 = true :=
  if h : i < 1811 then sweep_get part_27_1791 (by omega) (by omega)
  else if h : i < 1831 then sweep_get part_27_1811 (by omega) (by omega)
  else if h : i < 1851 then sweep_get part_27_1831 (by omega) (by omega)
  else if h : i < 1871 then sweep_get part_27_1851 (by omega) (by omega)
  else if h : i < 1891 then sweep_get part_27_1871 (by omega) (by omega)
  else if h : i < 1911 then sweep_get part_27_1891 (by omega) (by omega)
  else if h : i < 1931 then sweep_get part_27_1911 (by omega) (by omega)
  else if h : i < 1951 then sweep_get part_27_1931 (by omega) (by omega)
  else if h : i < 1971 then sweep_get part_27_1951 (by omega) (by omega)
  else if h : i < 1991 then sweep_get part_27_1971 (by omega) (by omega)
  else if h : i < 2011 then sweep_get part_27_1991 (by omega) (by omega)
  else if h : i < 2031 then sweep_get part_27_2011 (by omega) (by omega)
  else if h : i < 2051 then sweep_get part_27_2031 (by omega) (by omega)
  else if h : i < 2071 then sweep_get part_27_2051 (by omega) (by omega)
  else if h : i < 2091 then sweep_get part_27_2071 (by omega) (by omega)
  else if h : i < 2111 then sweep_get part_27_2091 (by omega) (by omega)
  else if h : i < 2131 then sweep_get part_27_2111 (by omega) (by omega)
  else if h : i < 2151 then sweep_get part_27_2131 (by omega) (by omega)
  else sweep_get part_27_2151 (by omega) (by omega)

end Domino.Motif.PageCells.Strip40
