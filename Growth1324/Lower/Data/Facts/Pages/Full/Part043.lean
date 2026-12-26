module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 43. The price test passes for all 64 lanes of 845 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip43
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_31_2360 : sweep Data.Quotes.all Data.Shards.Partners 31 2360 20 = true := by decide +kernel
theorem part_31_2380 : sweep Data.Quotes.all Data.Shards.Partners 31 2380 20 = true := by decide +kernel
/-- Partner page 31 in the rows 2360 to 2399. -/
theorem at_31_2360 {i : ℕ} (a : 2360 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 31 = true :=
  if h : i < 2380 then sweep_get part_31_2360 (by omega) (by omega)
  else sweep_get part_31_2380 (by omega) (by omega)

theorem part_32_2111 : sweep Data.Quotes.all Data.Shards.Partners 32 2111 20 = true := by decide +kernel
theorem part_32_2131 : sweep Data.Quotes.all Data.Shards.Partners 32 2131 20 = true := by decide +kernel
theorem part_32_2151 : sweep Data.Quotes.all Data.Shards.Partners 32 2151 20 = true := by decide +kernel
theorem part_32_2171 : sweep Data.Quotes.all Data.Shards.Partners 32 2171 20 = true := by decide +kernel
theorem part_32_2191 : sweep Data.Quotes.all Data.Shards.Partners 32 2191 20 = true := by decide +kernel
theorem part_32_2211 : sweep Data.Quotes.all Data.Shards.Partners 32 2211 20 = true := by decide +kernel
theorem part_32_2231 : sweep Data.Quotes.all Data.Shards.Partners 32 2231 20 = true := by decide +kernel
theorem part_32_2251 : sweep Data.Quotes.all Data.Shards.Partners 32 2251 20 = true := by decide +kernel
theorem part_32_2271 : sweep Data.Quotes.all Data.Shards.Partners 32 2271 20 = true := by decide +kernel
theorem part_32_2291 : sweep Data.Quotes.all Data.Shards.Partners 32 2291 20 = true := by decide +kernel
theorem part_32_2311 : sweep Data.Quotes.all Data.Shards.Partners 32 2311 20 = true := by decide +kernel
theorem part_32_2331 : sweep Data.Quotes.all Data.Shards.Partners 32 2331 20 = true := by decide +kernel
theorem part_32_2351 : sweep Data.Quotes.all Data.Shards.Partners 32 2351 20 = true := by decide +kernel
theorem part_32_2371 : sweep Data.Quotes.all Data.Shards.Partners 32 2371 20 = true := by decide +kernel
theorem part_32_2391 : sweep Data.Quotes.all Data.Shards.Partners 32 2391 9 = true := by decide +kernel
/-- Partner page 32 in the rows 2111 to 2399. -/
theorem at_32_2111 {i : ℕ} (a : 2111 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 32 = true :=
  if h : i < 2131 then sweep_get part_32_2111 (by omega) (by omega)
  else if h : i < 2151 then sweep_get part_32_2131 (by omega) (by omega)
  else if h : i < 2171 then sweep_get part_32_2151 (by omega) (by omega)
  else if h : i < 2191 then sweep_get part_32_2171 (by omega) (by omega)
  else if h : i < 2211 then sweep_get part_32_2191 (by omega) (by omega)
  else if h : i < 2231 then sweep_get part_32_2211 (by omega) (by omega)
  else if h : i < 2251 then sweep_get part_32_2231 (by omega) (by omega)
  else if h : i < 2271 then sweep_get part_32_2251 (by omega) (by omega)
  else if h : i < 2291 then sweep_get part_32_2271 (by omega) (by omega)
  else if h : i < 2311 then sweep_get part_32_2291 (by omega) (by omega)
  else if h : i < 2331 then sweep_get part_32_2311 (by omega) (by omega)
  else if h : i < 2351 then sweep_get part_32_2331 (by omega) (by omega)
  else if h : i < 2371 then sweep_get part_32_2351 (by omega) (by omega)
  else if h : i < 2391 then sweep_get part_32_2371 (by omega) (by omega)
  else sweep_get part_32_2391 (by omega) (by omega)

theorem part_33_2175 : sweep Data.Quotes.all Data.Shards.Partners 33 2175 20 = true := by decide +kernel
theorem part_33_2195 : sweep Data.Quotes.all Data.Shards.Partners 33 2195 20 = true := by decide +kernel
theorem part_33_2215 : sweep Data.Quotes.all Data.Shards.Partners 33 2215 20 = true := by decide +kernel
theorem part_33_2235 : sweep Data.Quotes.all Data.Shards.Partners 33 2235 20 = true := by decide +kernel
theorem part_33_2255 : sweep Data.Quotes.all Data.Shards.Partners 33 2255 20 = true := by decide +kernel
theorem part_33_2275 : sweep Data.Quotes.all Data.Shards.Partners 33 2275 20 = true := by decide +kernel
theorem part_33_2295 : sweep Data.Quotes.all Data.Shards.Partners 33 2295 20 = true := by decide +kernel
theorem part_33_2315 : sweep Data.Quotes.all Data.Shards.Partners 33 2315 20 = true := by decide +kernel
theorem part_33_2335 : sweep Data.Quotes.all Data.Shards.Partners 33 2335 20 = true := by decide +kernel
theorem part_33_2355 : sweep Data.Quotes.all Data.Shards.Partners 33 2355 20 = true := by decide +kernel
theorem part_33_2375 : sweep Data.Quotes.all Data.Shards.Partners 33 2375 20 = true := by decide +kernel
theorem part_33_2395 : sweep Data.Quotes.all Data.Shards.Partners 33 2395 5 = true := by decide +kernel
/-- Partner page 33 in the rows 2175 to 2399. -/
theorem at_33_2175 {i : ℕ} (a : 2175 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 33 = true :=
  if h : i < 2195 then sweep_get part_33_2175 (by omega) (by omega)
  else if h : i < 2215 then sweep_get part_33_2195 (by omega) (by omega)
  else if h : i < 2235 then sweep_get part_33_2215 (by omega) (by omega)
  else if h : i < 2255 then sweep_get part_33_2235 (by omega) (by omega)
  else if h : i < 2275 then sweep_get part_33_2255 (by omega) (by omega)
  else if h : i < 2295 then sweep_get part_33_2275 (by omega) (by omega)
  else if h : i < 2315 then sweep_get part_33_2295 (by omega) (by omega)
  else if h : i < 2335 then sweep_get part_33_2315 (by omega) (by omega)
  else if h : i < 2355 then sweep_get part_33_2335 (by omega) (by omega)
  else if h : i < 2375 then sweep_get part_33_2355 (by omega) (by omega)
  else if h : i < 2395 then sweep_get part_33_2375 (by omega) (by omega)
  else sweep_get part_33_2395 (by omega) (by omega)

theorem part_34_2239 : sweep Data.Quotes.all Data.Shards.Partners 34 2239 20 = true := by decide +kernel
theorem part_34_2259 : sweep Data.Quotes.all Data.Shards.Partners 34 2259 20 = true := by decide +kernel
theorem part_34_2279 : sweep Data.Quotes.all Data.Shards.Partners 34 2279 20 = true := by decide +kernel
theorem part_34_2299 : sweep Data.Quotes.all Data.Shards.Partners 34 2299 20 = true := by decide +kernel
theorem part_34_2319 : sweep Data.Quotes.all Data.Shards.Partners 34 2319 20 = true := by decide +kernel
theorem part_34_2339 : sweep Data.Quotes.all Data.Shards.Partners 34 2339 20 = true := by decide +kernel
theorem part_34_2359 : sweep Data.Quotes.all Data.Shards.Partners 34 2359 20 = true := by decide +kernel
theorem part_34_2379 : sweep Data.Quotes.all Data.Shards.Partners 34 2379 20 = true := by decide +kernel
theorem part_34_2399 : sweep Data.Quotes.all Data.Shards.Partners 34 2399 1 = true := by decide +kernel
/-- Partner page 34 in the rows 2239 to 2399. -/
theorem at_34_2239 {i : ℕ} (a : 2239 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 34 = true :=
  if h : i < 2259 then sweep_get part_34_2239 (by omega) (by omega)
  else if h : i < 2279 then sweep_get part_34_2259 (by omega) (by omega)
  else if h : i < 2299 then sweep_get part_34_2279 (by omega) (by omega)
  else if h : i < 2319 then sweep_get part_34_2299 (by omega) (by omega)
  else if h : i < 2339 then sweep_get part_34_2319 (by omega) (by omega)
  else if h : i < 2359 then sweep_get part_34_2339 (by omega) (by omega)
  else if h : i < 2379 then sweep_get part_34_2359 (by omega) (by omega)
  else if h : i < 2399 then sweep_get part_34_2379 (by omega) (by omega)
  else sweep_get part_34_2399 (by omega) (by omega)

theorem part_35_2303 : sweep Data.Quotes.all Data.Shards.Partners 35 2303 20 = true := by decide +kernel
theorem part_35_2323 : sweep Data.Quotes.all Data.Shards.Partners 35 2323 20 = true := by decide +kernel
theorem part_35_2343 : sweep Data.Quotes.all Data.Shards.Partners 35 2343 20 = true := by decide +kernel
theorem part_35_2363 : sweep Data.Quotes.all Data.Shards.Partners 35 2363 20 = true := by decide +kernel
theorem part_35_2383 : sweep Data.Quotes.all Data.Shards.Partners 35 2383 17 = true := by decide +kernel
/-- Partner page 35 in the rows 2303 to 2399. -/
theorem at_35_2303 {i : ℕ} (a : 2303 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 35 = true :=
  if h : i < 2323 then sweep_get part_35_2303 (by omega) (by omega)
  else if h : i < 2343 then sweep_get part_35_2323 (by omega) (by omega)
  else if h : i < 2363 then sweep_get part_35_2343 (by omega) (by omega)
  else if h : i < 2383 then sweep_get part_35_2363 (by omega) (by omega)
  else sweep_get part_35_2383 (by omega) (by omega)

theorem part_36_2367 : sweep Data.Quotes.all Data.Shards.Partners 36 2367 20 = true := by decide +kernel
theorem part_36_2387 : sweep Data.Quotes.all Data.Shards.Partners 36 2387 13 = true := by decide +kernel
/-- Partner page 36 in the rows 2367 to 2399. -/
theorem at_36_2367 {i : ℕ} (a : 2367 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 36 = true :=
  if h : i < 2387 then sweep_get part_36_2367 (by omega) (by omega)
  else sweep_get part_36_2387 (by omega) (by omega)

end Domino.Motif.PageCells.Strip43
