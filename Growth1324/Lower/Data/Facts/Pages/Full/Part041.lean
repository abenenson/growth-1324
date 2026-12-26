module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 41. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip41
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_27_2156 : sweep Data.Quotes.all Data.Shards.Partners 27 2156 20 = true := by decide +kernel
theorem part_27_2176 : sweep Data.Quotes.all Data.Shards.Partners 27 2176 20 = true := by decide +kernel
theorem part_27_2196 : sweep Data.Quotes.all Data.Shards.Partners 27 2196 20 = true := by decide +kernel
theorem part_27_2216 : sweep Data.Quotes.all Data.Shards.Partners 27 2216 20 = true := by decide +kernel
theorem part_27_2236 : sweep Data.Quotes.all Data.Shards.Partners 27 2236 20 = true := by decide +kernel
theorem part_27_2256 : sweep Data.Quotes.all Data.Shards.Partners 27 2256 20 = true := by decide +kernel
theorem part_27_2276 : sweep Data.Quotes.all Data.Shards.Partners 27 2276 20 = true := by decide +kernel
theorem part_27_2296 : sweep Data.Quotes.all Data.Shards.Partners 27 2296 20 = true := by decide +kernel
theorem part_27_2316 : sweep Data.Quotes.all Data.Shards.Partners 27 2316 20 = true := by decide +kernel
theorem part_27_2336 : sweep Data.Quotes.all Data.Shards.Partners 27 2336 20 = true := by decide +kernel
theorem part_27_2356 : sweep Data.Quotes.all Data.Shards.Partners 27 2356 20 = true := by decide +kernel
theorem part_27_2376 : sweep Data.Quotes.all Data.Shards.Partners 27 2376 20 = true := by decide +kernel
theorem part_27_2396 : sweep Data.Quotes.all Data.Shards.Partners 27 2396 4 = true := by decide +kernel
/-- Partner page 27 in the rows 2156 to 2399. -/
theorem at_27_2156 {i : ℕ} (a : 2156 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 27 = true :=
  if h : i < 2176 then sweep_get part_27_2156 (by omega) (by omega)
  else if h : i < 2196 then sweep_get part_27_2176 (by omega) (by omega)
  else if h : i < 2216 then sweep_get part_27_2196 (by omega) (by omega)
  else if h : i < 2236 then sweep_get part_27_2216 (by omega) (by omega)
  else if h : i < 2256 then sweep_get part_27_2236 (by omega) (by omega)
  else if h : i < 2276 then sweep_get part_27_2256 (by omega) (by omega)
  else if h : i < 2296 then sweep_get part_27_2276 (by omega) (by omega)
  else if h : i < 2316 then sweep_get part_27_2296 (by omega) (by omega)
  else if h : i < 2336 then sweep_get part_27_2316 (by omega) (by omega)
  else if h : i < 2356 then sweep_get part_27_2336 (by omega) (by omega)
  else if h : i < 2376 then sweep_get part_27_2356 (by omega) (by omega)
  else if h : i < 2396 then sweep_get part_27_2376 (by omega) (by omega)
  else sweep_get part_27_2396 (by omega) (by omega)

theorem part_28_1855 : sweep Data.Quotes.all Data.Shards.Partners 28 1855 20 = true := by decide +kernel
theorem part_28_1875 : sweep Data.Quotes.all Data.Shards.Partners 28 1875 20 = true := by decide +kernel
theorem part_28_1895 : sweep Data.Quotes.all Data.Shards.Partners 28 1895 20 = true := by decide +kernel
theorem part_28_1915 : sweep Data.Quotes.all Data.Shards.Partners 28 1915 20 = true := by decide +kernel
theorem part_28_1935 : sweep Data.Quotes.all Data.Shards.Partners 28 1935 20 = true := by decide +kernel
theorem part_28_1955 : sweep Data.Quotes.all Data.Shards.Partners 28 1955 20 = true := by decide +kernel
theorem part_28_1975 : sweep Data.Quotes.all Data.Shards.Partners 28 1975 20 = true := by decide +kernel
theorem part_28_1995 : sweep Data.Quotes.all Data.Shards.Partners 28 1995 20 = true := by decide +kernel
theorem part_28_2015 : sweep Data.Quotes.all Data.Shards.Partners 28 2015 20 = true := by decide +kernel
theorem part_28_2035 : sweep Data.Quotes.all Data.Shards.Partners 28 2035 20 = true := by decide +kernel
theorem part_28_2055 : sweep Data.Quotes.all Data.Shards.Partners 28 2055 20 = true := by decide +kernel
theorem part_28_2075 : sweep Data.Quotes.all Data.Shards.Partners 28 2075 20 = true := by decide +kernel
theorem part_28_2095 : sweep Data.Quotes.all Data.Shards.Partners 28 2095 20 = true := by decide +kernel
theorem part_28_2115 : sweep Data.Quotes.all Data.Shards.Partners 28 2115 20 = true := by decide +kernel
theorem part_28_2135 : sweep Data.Quotes.all Data.Shards.Partners 28 2135 20 = true := by decide +kernel
theorem part_28_2155 : sweep Data.Quotes.all Data.Shards.Partners 28 2155 20 = true := by decide +kernel
theorem part_28_2175 : sweep Data.Quotes.all Data.Shards.Partners 28 2175 20 = true := by decide +kernel
theorem part_28_2195 : sweep Data.Quotes.all Data.Shards.Partners 28 2195 20 = true := by decide +kernel
theorem part_28_2215 : sweep Data.Quotes.all Data.Shards.Partners 28 2215 20 = true := by decide +kernel
theorem part_28_2235 : sweep Data.Quotes.all Data.Shards.Partners 28 2235 20 = true := by decide +kernel
theorem part_28_2255 : sweep Data.Quotes.all Data.Shards.Partners 28 2255 20 = true := by decide +kernel
theorem part_28_2275 : sweep Data.Quotes.all Data.Shards.Partners 28 2275 20 = true := by decide +kernel
theorem part_28_2295 : sweep Data.Quotes.all Data.Shards.Partners 28 2295 20 = true := by decide +kernel
theorem part_28_2315 : sweep Data.Quotes.all Data.Shards.Partners 28 2315 20 = true := by decide +kernel
theorem part_28_2335 : sweep Data.Quotes.all Data.Shards.Partners 28 2335 20 = true := by decide +kernel
theorem part_28_2355 : sweep Data.Quotes.all Data.Shards.Partners 28 2355 20 = true := by decide +kernel
theorem part_28_2375 : sweep Data.Quotes.all Data.Shards.Partners 28 2375 20 = true := by decide +kernel
theorem part_28_2395 : sweep Data.Quotes.all Data.Shards.Partners 28 2395 5 = true := by decide +kernel
/-- Partner page 28 in the rows 1855 to 2399. -/
theorem at_28_1855 {i : ℕ} (a : 1855 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 28 = true :=
  if h : i < 1875 then sweep_get part_28_1855 (by omega) (by omega)
  else if h : i < 1895 then sweep_get part_28_1875 (by omega) (by omega)
  else if h : i < 1915 then sweep_get part_28_1895 (by omega) (by omega)
  else if h : i < 1935 then sweep_get part_28_1915 (by omega) (by omega)
  else if h : i < 1955 then sweep_get part_28_1935 (by omega) (by omega)
  else if h : i < 1975 then sweep_get part_28_1955 (by omega) (by omega)
  else if h : i < 1995 then sweep_get part_28_1975 (by omega) (by omega)
  else if h : i < 2015 then sweep_get part_28_1995 (by omega) (by omega)
  else if h : i < 2035 then sweep_get part_28_2015 (by omega) (by omega)
  else if h : i < 2055 then sweep_get part_28_2035 (by omega) (by omega)
  else if h : i < 2075 then sweep_get part_28_2055 (by omega) (by omega)
  else if h : i < 2095 then sweep_get part_28_2075 (by omega) (by omega)
  else if h : i < 2115 then sweep_get part_28_2095 (by omega) (by omega)
  else if h : i < 2135 then sweep_get part_28_2115 (by omega) (by omega)
  else if h : i < 2155 then sweep_get part_28_2135 (by omega) (by omega)
  else if h : i < 2175 then sweep_get part_28_2155 (by omega) (by omega)
  else if h : i < 2195 then sweep_get part_28_2175 (by omega) (by omega)
  else if h : i < 2215 then sweep_get part_28_2195 (by omega) (by omega)
  else if h : i < 2235 then sweep_get part_28_2215 (by omega) (by omega)
  else if h : i < 2255 then sweep_get part_28_2235 (by omega) (by omega)
  else if h : i < 2275 then sweep_get part_28_2255 (by omega) (by omega)
  else if h : i < 2295 then sweep_get part_28_2275 (by omega) (by omega)
  else if h : i < 2315 then sweep_get part_28_2295 (by omega) (by omega)
  else if h : i < 2335 then sweep_get part_28_2315 (by omega) (by omega)
  else if h : i < 2355 then sweep_get part_28_2335 (by omega) (by omega)
  else if h : i < 2375 then sweep_get part_28_2355 (by omega) (by omega)
  else if h : i < 2395 then sweep_get part_28_2375 (by omega) (by omega)
  else sweep_get part_28_2395 (by omega) (by omega)

theorem part_29_1919 : sweep Data.Quotes.all Data.Shards.Partners 29 1919 20 = true := by decide +kernel
theorem part_29_1939 : sweep Data.Quotes.all Data.Shards.Partners 29 1939 20 = true := by decide +kernel
theorem part_29_1959 : sweep Data.Quotes.all Data.Shards.Partners 29 1959 20 = true := by decide +kernel
theorem part_29_1979 : sweep Data.Quotes.all Data.Shards.Partners 29 1979 20 = true := by decide +kernel
theorem part_29_1999 : sweep Data.Quotes.all Data.Shards.Partners 29 1999 20 = true := by decide +kernel
theorem part_29_2019 : sweep Data.Quotes.all Data.Shards.Partners 29 2019 20 = true := by decide +kernel
theorem part_29_2039 : sweep Data.Quotes.all Data.Shards.Partners 29 2039 20 = true := by decide +kernel
theorem part_29_2059 : sweep Data.Quotes.all Data.Shards.Partners 29 2059 20 = true := by decide +kernel
theorem part_29_2079 : sweep Data.Quotes.all Data.Shards.Partners 29 2079 20 = true := by decide +kernel
theorem part_29_2099 : sweep Data.Quotes.all Data.Shards.Partners 29 2099 20 = true := by decide +kernel
theorem part_29_2119 : sweep Data.Quotes.all Data.Shards.Partners 29 2119 11 = true := by decide +kernel
/-- Partner page 29 in the rows 1919 to 2129. -/
theorem at_29_1919 {i : ℕ} (a : 1919 ≤ i) (b : i < 2130) :
    rowTest Data.Quotes.all Data.Shards.Partners i 29 = true :=
  if h : i < 1939 then sweep_get part_29_1919 (by omega) (by omega)
  else if h : i < 1959 then sweep_get part_29_1939 (by omega) (by omega)
  else if h : i < 1979 then sweep_get part_29_1959 (by omega) (by omega)
  else if h : i < 1999 then sweep_get part_29_1979 (by omega) (by omega)
  else if h : i < 2019 then sweep_get part_29_1999 (by omega) (by omega)
  else if h : i < 2039 then sweep_get part_29_2019 (by omega) (by omega)
  else if h : i < 2059 then sweep_get part_29_2039 (by omega) (by omega)
  else if h : i < 2079 then sweep_get part_29_2059 (by omega) (by omega)
  else if h : i < 2099 then sweep_get part_29_2079 (by omega) (by omega)
  else if h : i < 2119 then sweep_get part_29_2099 (by omega) (by omega)
  else sweep_get part_29_2119 (by omega) (by omega)

end Domino.Motif.PageCells.Strip41
