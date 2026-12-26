module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 42. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip42
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_29_2130 : sweep Data.Quotes.all Data.Shards.Partners 29 2130 20 = true := by decide +kernel
theorem part_29_2150 : sweep Data.Quotes.all Data.Shards.Partners 29 2150 20 = true := by decide +kernel
theorem part_29_2170 : sweep Data.Quotes.all Data.Shards.Partners 29 2170 20 = true := by decide +kernel
theorem part_29_2190 : sweep Data.Quotes.all Data.Shards.Partners 29 2190 20 = true := by decide +kernel
theorem part_29_2210 : sweep Data.Quotes.all Data.Shards.Partners 29 2210 20 = true := by decide +kernel
theorem part_29_2230 : sweep Data.Quotes.all Data.Shards.Partners 29 2230 20 = true := by decide +kernel
theorem part_29_2250 : sweep Data.Quotes.all Data.Shards.Partners 29 2250 20 = true := by decide +kernel
theorem part_29_2270 : sweep Data.Quotes.all Data.Shards.Partners 29 2270 20 = true := by decide +kernel
theorem part_29_2290 : sweep Data.Quotes.all Data.Shards.Partners 29 2290 20 = true := by decide +kernel
theorem part_29_2310 : sweep Data.Quotes.all Data.Shards.Partners 29 2310 20 = true := by decide +kernel
theorem part_29_2330 : sweep Data.Quotes.all Data.Shards.Partners 29 2330 20 = true := by decide +kernel
theorem part_29_2350 : sweep Data.Quotes.all Data.Shards.Partners 29 2350 20 = true := by decide +kernel
theorem part_29_2370 : sweep Data.Quotes.all Data.Shards.Partners 29 2370 20 = true := by decide +kernel
theorem part_29_2390 : sweep Data.Quotes.all Data.Shards.Partners 29 2390 10 = true := by decide +kernel
/-- Partner page 29 in the rows 2130 to 2399. -/
theorem at_29_2130 {i : ℕ} (a : 2130 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 29 = true :=
  if h : i < 2150 then sweep_get part_29_2130 (by omega) (by omega)
  else if h : i < 2170 then sweep_get part_29_2150 (by omega) (by omega)
  else if h : i < 2190 then sweep_get part_29_2170 (by omega) (by omega)
  else if h : i < 2210 then sweep_get part_29_2190 (by omega) (by omega)
  else if h : i < 2230 then sweep_get part_29_2210 (by omega) (by omega)
  else if h : i < 2250 then sweep_get part_29_2230 (by omega) (by omega)
  else if h : i < 2270 then sweep_get part_29_2250 (by omega) (by omega)
  else if h : i < 2290 then sweep_get part_29_2270 (by omega) (by omega)
  else if h : i < 2310 then sweep_get part_29_2290 (by omega) (by omega)
  else if h : i < 2330 then sweep_get part_29_2310 (by omega) (by omega)
  else if h : i < 2350 then sweep_get part_29_2330 (by omega) (by omega)
  else if h : i < 2370 then sweep_get part_29_2350 (by omega) (by omega)
  else if h : i < 2390 then sweep_get part_29_2370 (by omega) (by omega)
  else sweep_get part_29_2390 (by omega) (by omega)

theorem part_30_1983 : sweep Data.Quotes.all Data.Shards.Partners 30 1983 20 = true := by decide +kernel
theorem part_30_2003 : sweep Data.Quotes.all Data.Shards.Partners 30 2003 20 = true := by decide +kernel
theorem part_30_2023 : sweep Data.Quotes.all Data.Shards.Partners 30 2023 20 = true := by decide +kernel
theorem part_30_2043 : sweep Data.Quotes.all Data.Shards.Partners 30 2043 20 = true := by decide +kernel
theorem part_30_2063 : sweep Data.Quotes.all Data.Shards.Partners 30 2063 20 = true := by decide +kernel
theorem part_30_2083 : sweep Data.Quotes.all Data.Shards.Partners 30 2083 20 = true := by decide +kernel
theorem part_30_2103 : sweep Data.Quotes.all Data.Shards.Partners 30 2103 20 = true := by decide +kernel
theorem part_30_2123 : sweep Data.Quotes.all Data.Shards.Partners 30 2123 20 = true := by decide +kernel
theorem part_30_2143 : sweep Data.Quotes.all Data.Shards.Partners 30 2143 20 = true := by decide +kernel
theorem part_30_2163 : sweep Data.Quotes.all Data.Shards.Partners 30 2163 20 = true := by decide +kernel
theorem part_30_2183 : sweep Data.Quotes.all Data.Shards.Partners 30 2183 20 = true := by decide +kernel
theorem part_30_2203 : sweep Data.Quotes.all Data.Shards.Partners 30 2203 20 = true := by decide +kernel
theorem part_30_2223 : sweep Data.Quotes.all Data.Shards.Partners 30 2223 20 = true := by decide +kernel
theorem part_30_2243 : sweep Data.Quotes.all Data.Shards.Partners 30 2243 20 = true := by decide +kernel
theorem part_30_2263 : sweep Data.Quotes.all Data.Shards.Partners 30 2263 20 = true := by decide +kernel
theorem part_30_2283 : sweep Data.Quotes.all Data.Shards.Partners 30 2283 20 = true := by decide +kernel
theorem part_30_2303 : sweep Data.Quotes.all Data.Shards.Partners 30 2303 20 = true := by decide +kernel
theorem part_30_2323 : sweep Data.Quotes.all Data.Shards.Partners 30 2323 20 = true := by decide +kernel
theorem part_30_2343 : sweep Data.Quotes.all Data.Shards.Partners 30 2343 20 = true := by decide +kernel
theorem part_30_2363 : sweep Data.Quotes.all Data.Shards.Partners 30 2363 20 = true := by decide +kernel
theorem part_30_2383 : sweep Data.Quotes.all Data.Shards.Partners 30 2383 17 = true := by decide +kernel
/-- Partner page 30 in the rows 1983 to 2399. -/
theorem at_30_1983 {i : ℕ} (a : 1983 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 30 = true :=
  if h : i < 2003 then sweep_get part_30_1983 (by omega) (by omega)
  else if h : i < 2023 then sweep_get part_30_2003 (by omega) (by omega)
  else if h : i < 2043 then sweep_get part_30_2023 (by omega) (by omega)
  else if h : i < 2063 then sweep_get part_30_2043 (by omega) (by omega)
  else if h : i < 2083 then sweep_get part_30_2063 (by omega) (by omega)
  else if h : i < 2103 then sweep_get part_30_2083 (by omega) (by omega)
  else if h : i < 2123 then sweep_get part_30_2103 (by omega) (by omega)
  else if h : i < 2143 then sweep_get part_30_2123 (by omega) (by omega)
  else if h : i < 2163 then sweep_get part_30_2143 (by omega) (by omega)
  else if h : i < 2183 then sweep_get part_30_2163 (by omega) (by omega)
  else if h : i < 2203 then sweep_get part_30_2183 (by omega) (by omega)
  else if h : i < 2223 then sweep_get part_30_2203 (by omega) (by omega)
  else if h : i < 2243 then sweep_get part_30_2223 (by omega) (by omega)
  else if h : i < 2263 then sweep_get part_30_2243 (by omega) (by omega)
  else if h : i < 2283 then sweep_get part_30_2263 (by omega) (by omega)
  else if h : i < 2303 then sweep_get part_30_2283 (by omega) (by omega)
  else if h : i < 2323 then sweep_get part_30_2303 (by omega) (by omega)
  else if h : i < 2343 then sweep_get part_30_2323 (by omega) (by omega)
  else if h : i < 2363 then sweep_get part_30_2343 (by omega) (by omega)
  else if h : i < 2383 then sweep_get part_30_2363 (by omega) (by omega)
  else sweep_get part_30_2383 (by omega) (by omega)

theorem part_31_2047 : sweep Data.Quotes.all Data.Shards.Partners 31 2047 20 = true := by decide +kernel
theorem part_31_2067 : sweep Data.Quotes.all Data.Shards.Partners 31 2067 20 = true := by decide +kernel
theorem part_31_2087 : sweep Data.Quotes.all Data.Shards.Partners 31 2087 20 = true := by decide +kernel
theorem part_31_2107 : sweep Data.Quotes.all Data.Shards.Partners 31 2107 20 = true := by decide +kernel
theorem part_31_2127 : sweep Data.Quotes.all Data.Shards.Partners 31 2127 20 = true := by decide +kernel
theorem part_31_2147 : sweep Data.Quotes.all Data.Shards.Partners 31 2147 20 = true := by decide +kernel
theorem part_31_2167 : sweep Data.Quotes.all Data.Shards.Partners 31 2167 20 = true := by decide +kernel
theorem part_31_2187 : sweep Data.Quotes.all Data.Shards.Partners 31 2187 20 = true := by decide +kernel
theorem part_31_2207 : sweep Data.Quotes.all Data.Shards.Partners 31 2207 20 = true := by decide +kernel
theorem part_31_2227 : sweep Data.Quotes.all Data.Shards.Partners 31 2227 20 = true := by decide +kernel
theorem part_31_2247 : sweep Data.Quotes.all Data.Shards.Partners 31 2247 20 = true := by decide +kernel
theorem part_31_2267 : sweep Data.Quotes.all Data.Shards.Partners 31 2267 20 = true := by decide +kernel
theorem part_31_2287 : sweep Data.Quotes.all Data.Shards.Partners 31 2287 20 = true := by decide +kernel
theorem part_31_2307 : sweep Data.Quotes.all Data.Shards.Partners 31 2307 20 = true := by decide +kernel
theorem part_31_2327 : sweep Data.Quotes.all Data.Shards.Partners 31 2327 20 = true := by decide +kernel
theorem part_31_2347 : sweep Data.Quotes.all Data.Shards.Partners 31 2347 13 = true := by decide +kernel
/-- Partner page 31 in the rows 2047 to 2359. -/
theorem at_31_2047 {i : ℕ} (a : 2047 ≤ i) (b : i < 2360) :
    rowTest Data.Quotes.all Data.Shards.Partners i 31 = true :=
  if h : i < 2067 then sweep_get part_31_2047 (by omega) (by omega)
  else if h : i < 2087 then sweep_get part_31_2067 (by omega) (by omega)
  else if h : i < 2107 then sweep_get part_31_2087 (by omega) (by omega)
  else if h : i < 2127 then sweep_get part_31_2107 (by omega) (by omega)
  else if h : i < 2147 then sweep_get part_31_2127 (by omega) (by omega)
  else if h : i < 2167 then sweep_get part_31_2147 (by omega) (by omega)
  else if h : i < 2187 then sweep_get part_31_2167 (by omega) (by omega)
  else if h : i < 2207 then sweep_get part_31_2187 (by omega) (by omega)
  else if h : i < 2227 then sweep_get part_31_2207 (by omega) (by omega)
  else if h : i < 2247 then sweep_get part_31_2227 (by omega) (by omega)
  else if h : i < 2267 then sweep_get part_31_2247 (by omega) (by omega)
  else if h : i < 2287 then sweep_get part_31_2267 (by omega) (by omega)
  else if h : i < 2307 then sweep_get part_31_2287 (by omega) (by omega)
  else if h : i < 2327 then sweep_get part_31_2307 (by omega) (by omega)
  else if h : i < 2347 then sweep_get part_31_2327 (by omega) (by omega)
  else sweep_get part_31_2347 (by omega) (by omega)

end Domino.Motif.PageCells.Strip42
