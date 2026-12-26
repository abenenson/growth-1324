module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 39. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip39
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_24_2175 : sweep Data.Quotes.all Data.Shards.Partners 24 2175 20 = true := by decide +kernel
theorem part_24_2195 : sweep Data.Quotes.all Data.Shards.Partners 24 2195 20 = true := by decide +kernel
theorem part_24_2215 : sweep Data.Quotes.all Data.Shards.Partners 24 2215 20 = true := by decide +kernel
theorem part_24_2235 : sweep Data.Quotes.all Data.Shards.Partners 24 2235 20 = true := by decide +kernel
theorem part_24_2255 : sweep Data.Quotes.all Data.Shards.Partners 24 2255 20 = true := by decide +kernel
theorem part_24_2275 : sweep Data.Quotes.all Data.Shards.Partners 24 2275 20 = true := by decide +kernel
theorem part_24_2295 : sweep Data.Quotes.all Data.Shards.Partners 24 2295 20 = true := by decide +kernel
theorem part_24_2315 : sweep Data.Quotes.all Data.Shards.Partners 24 2315 20 = true := by decide +kernel
theorem part_24_2335 : sweep Data.Quotes.all Data.Shards.Partners 24 2335 20 = true := by decide +kernel
theorem part_24_2355 : sweep Data.Quotes.all Data.Shards.Partners 24 2355 20 = true := by decide +kernel
theorem part_24_2375 : sweep Data.Quotes.all Data.Shards.Partners 24 2375 20 = true := by decide +kernel
theorem part_24_2395 : sweep Data.Quotes.all Data.Shards.Partners 24 2395 5 = true := by decide +kernel
/-- Partner page 24 in the rows 2175 to 2399. -/
theorem at_24_2175 {i : ℕ} (a : 2175 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 24 = true :=
  if h : i < 2195 then sweep_get part_24_2175 (by omega) (by omega)
  else if h : i < 2215 then sweep_get part_24_2195 (by omega) (by omega)
  else if h : i < 2235 then sweep_get part_24_2215 (by omega) (by omega)
  else if h : i < 2255 then sweep_get part_24_2235 (by omega) (by omega)
  else if h : i < 2275 then sweep_get part_24_2255 (by omega) (by omega)
  else if h : i < 2295 then sweep_get part_24_2275 (by omega) (by omega)
  else if h : i < 2315 then sweep_get part_24_2295 (by omega) (by omega)
  else if h : i < 2335 then sweep_get part_24_2315 (by omega) (by omega)
  else if h : i < 2355 then sweep_get part_24_2335 (by omega) (by omega)
  else if h : i < 2375 then sweep_get part_24_2355 (by omega) (by omega)
  else if h : i < 2395 then sweep_get part_24_2375 (by omega) (by omega)
  else sweep_get part_24_2395 (by omega) (by omega)

theorem part_25_1663 : sweep Data.Quotes.all Data.Shards.Partners 25 1663 20 = true := by decide +kernel
theorem part_25_1683 : sweep Data.Quotes.all Data.Shards.Partners 25 1683 20 = true := by decide +kernel
theorem part_25_1703 : sweep Data.Quotes.all Data.Shards.Partners 25 1703 20 = true := by decide +kernel
theorem part_25_1723 : sweep Data.Quotes.all Data.Shards.Partners 25 1723 20 = true := by decide +kernel
theorem part_25_1743 : sweep Data.Quotes.all Data.Shards.Partners 25 1743 20 = true := by decide +kernel
theorem part_25_1763 : sweep Data.Quotes.all Data.Shards.Partners 25 1763 20 = true := by decide +kernel
theorem part_25_1783 : sweep Data.Quotes.all Data.Shards.Partners 25 1783 20 = true := by decide +kernel
theorem part_25_1803 : sweep Data.Quotes.all Data.Shards.Partners 25 1803 20 = true := by decide +kernel
theorem part_25_1823 : sweep Data.Quotes.all Data.Shards.Partners 25 1823 20 = true := by decide +kernel
theorem part_25_1843 : sweep Data.Quotes.all Data.Shards.Partners 25 1843 20 = true := by decide +kernel
theorem part_25_1863 : sweep Data.Quotes.all Data.Shards.Partners 25 1863 20 = true := by decide +kernel
theorem part_25_1883 : sweep Data.Quotes.all Data.Shards.Partners 25 1883 20 = true := by decide +kernel
theorem part_25_1903 : sweep Data.Quotes.all Data.Shards.Partners 25 1903 20 = true := by decide +kernel
theorem part_25_1923 : sweep Data.Quotes.all Data.Shards.Partners 25 1923 20 = true := by decide +kernel
theorem part_25_1943 : sweep Data.Quotes.all Data.Shards.Partners 25 1943 20 = true := by decide +kernel
theorem part_25_1963 : sweep Data.Quotes.all Data.Shards.Partners 25 1963 20 = true := by decide +kernel
theorem part_25_1983 : sweep Data.Quotes.all Data.Shards.Partners 25 1983 20 = true := by decide +kernel
theorem part_25_2003 : sweep Data.Quotes.all Data.Shards.Partners 25 2003 20 = true := by decide +kernel
theorem part_25_2023 : sweep Data.Quotes.all Data.Shards.Partners 25 2023 20 = true := by decide +kernel
theorem part_25_2043 : sweep Data.Quotes.all Data.Shards.Partners 25 2043 20 = true := by decide +kernel
theorem part_25_2063 : sweep Data.Quotes.all Data.Shards.Partners 25 2063 20 = true := by decide +kernel
theorem part_25_2083 : sweep Data.Quotes.all Data.Shards.Partners 25 2083 20 = true := by decide +kernel
theorem part_25_2103 : sweep Data.Quotes.all Data.Shards.Partners 25 2103 20 = true := by decide +kernel
theorem part_25_2123 : sweep Data.Quotes.all Data.Shards.Partners 25 2123 20 = true := by decide +kernel
theorem part_25_2143 : sweep Data.Quotes.all Data.Shards.Partners 25 2143 20 = true := by decide +kernel
theorem part_25_2163 : sweep Data.Quotes.all Data.Shards.Partners 25 2163 20 = true := by decide +kernel
theorem part_25_2183 : sweep Data.Quotes.all Data.Shards.Partners 25 2183 20 = true := by decide +kernel
theorem part_25_2203 : sweep Data.Quotes.all Data.Shards.Partners 25 2203 20 = true := by decide +kernel
theorem part_25_2223 : sweep Data.Quotes.all Data.Shards.Partners 25 2223 20 = true := by decide +kernel
theorem part_25_2243 : sweep Data.Quotes.all Data.Shards.Partners 25 2243 20 = true := by decide +kernel
theorem part_25_2263 : sweep Data.Quotes.all Data.Shards.Partners 25 2263 20 = true := by decide +kernel
theorem part_25_2283 : sweep Data.Quotes.all Data.Shards.Partners 25 2283 20 = true := by decide +kernel
theorem part_25_2303 : sweep Data.Quotes.all Data.Shards.Partners 25 2303 20 = true := by decide +kernel
theorem part_25_2323 : sweep Data.Quotes.all Data.Shards.Partners 25 2323 20 = true := by decide +kernel
theorem part_25_2343 : sweep Data.Quotes.all Data.Shards.Partners 25 2343 20 = true := by decide +kernel
theorem part_25_2363 : sweep Data.Quotes.all Data.Shards.Partners 25 2363 20 = true := by decide +kernel
theorem part_25_2383 : sweep Data.Quotes.all Data.Shards.Partners 25 2383 17 = true := by decide +kernel
/-- Partner page 25 in the rows 1663 to 2399. -/
theorem at_25_1663 {i : ℕ} (a : 1663 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 25 = true :=
  if h : i < 1683 then sweep_get part_25_1663 (by omega) (by omega)
  else if h : i < 1703 then sweep_get part_25_1683 (by omega) (by omega)
  else if h : i < 1723 then sweep_get part_25_1703 (by omega) (by omega)
  else if h : i < 1743 then sweep_get part_25_1723 (by omega) (by omega)
  else if h : i < 1763 then sweep_get part_25_1743 (by omega) (by omega)
  else if h : i < 1783 then sweep_get part_25_1763 (by omega) (by omega)
  else if h : i < 1803 then sweep_get part_25_1783 (by omega) (by omega)
  else if h : i < 1823 then sweep_get part_25_1803 (by omega) (by omega)
  else if h : i < 1843 then sweep_get part_25_1823 (by omega) (by omega)
  else if h : i < 1863 then sweep_get part_25_1843 (by omega) (by omega)
  else if h : i < 1883 then sweep_get part_25_1863 (by omega) (by omega)
  else if h : i < 1903 then sweep_get part_25_1883 (by omega) (by omega)
  else if h : i < 1923 then sweep_get part_25_1903 (by omega) (by omega)
  else if h : i < 1943 then sweep_get part_25_1923 (by omega) (by omega)
  else if h : i < 1963 then sweep_get part_25_1943 (by omega) (by omega)
  else if h : i < 1983 then sweep_get part_25_1963 (by omega) (by omega)
  else if h : i < 2003 then sweep_get part_25_1983 (by omega) (by omega)
  else if h : i < 2023 then sweep_get part_25_2003 (by omega) (by omega)
  else if h : i < 2043 then sweep_get part_25_2023 (by omega) (by omega)
  else if h : i < 2063 then sweep_get part_25_2043 (by omega) (by omega)
  else if h : i < 2083 then sweep_get part_25_2063 (by omega) (by omega)
  else if h : i < 2103 then sweep_get part_25_2083 (by omega) (by omega)
  else if h : i < 2123 then sweep_get part_25_2103 (by omega) (by omega)
  else if h : i < 2143 then sweep_get part_25_2123 (by omega) (by omega)
  else if h : i < 2163 then sweep_get part_25_2143 (by omega) (by omega)
  else if h : i < 2183 then sweep_get part_25_2163 (by omega) (by omega)
  else if h : i < 2203 then sweep_get part_25_2183 (by omega) (by omega)
  else if h : i < 2223 then sweep_get part_25_2203 (by omega) (by omega)
  else if h : i < 2243 then sweep_get part_25_2223 (by omega) (by omega)
  else if h : i < 2263 then sweep_get part_25_2243 (by omega) (by omega)
  else if h : i < 2283 then sweep_get part_25_2263 (by omega) (by omega)
  else if h : i < 2303 then sweep_get part_25_2283 (by omega) (by omega)
  else if h : i < 2323 then sweep_get part_25_2303 (by omega) (by omega)
  else if h : i < 2343 then sweep_get part_25_2323 (by omega) (by omega)
  else if h : i < 2363 then sweep_get part_25_2343 (by omega) (by omega)
  else if h : i < 2383 then sweep_get part_25_2363 (by omega) (by omega)
  else sweep_get part_25_2383 (by omega) (by omega)

theorem part_26_1727 : sweep Data.Quotes.all Data.Shards.Partners 26 1727 20 = true := by decide +kernel
theorem part_26_1747 : sweep Data.Quotes.all Data.Shards.Partners 26 1747 18 = true := by decide +kernel
/-- Partner page 26 in the rows 1727 to 1764. -/
theorem at_26_1727 {i : ℕ} (a : 1727 ≤ i) (b : i < 1765) :
    rowTest Data.Quotes.all Data.Shards.Partners i 26 = true :=
  if h : i < 1747 then sweep_get part_26_1727 (by omega) (by omega)
  else sweep_get part_26_1747 (by omega) (by omega)

end Domino.Motif.PageCells.Strip39
