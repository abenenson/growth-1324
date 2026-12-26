module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 29. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip29
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_15_1688 : sweep Data.Quotes.all Data.Shards.Partners 15 1688 20 = true := by decide +kernel
theorem part_15_1708 : sweep Data.Quotes.all Data.Shards.Partners 15 1708 20 = true := by decide +kernel
theorem part_15_1728 : sweep Data.Quotes.all Data.Shards.Partners 15 1728 20 = true := by decide +kernel
theorem part_15_1748 : sweep Data.Quotes.all Data.Shards.Partners 15 1748 20 = true := by decide +kernel
theorem part_15_1768 : sweep Data.Quotes.all Data.Shards.Partners 15 1768 20 = true := by decide +kernel
theorem part_15_1788 : sweep Data.Quotes.all Data.Shards.Partners 15 1788 20 = true := by decide +kernel
theorem part_15_1808 : sweep Data.Quotes.all Data.Shards.Partners 15 1808 20 = true := by decide +kernel
theorem part_15_1828 : sweep Data.Quotes.all Data.Shards.Partners 15 1828 20 = true := by decide +kernel
theorem part_15_1848 : sweep Data.Quotes.all Data.Shards.Partners 15 1848 20 = true := by decide +kernel
theorem part_15_1868 : sweep Data.Quotes.all Data.Shards.Partners 15 1868 20 = true := by decide +kernel
theorem part_15_1888 : sweep Data.Quotes.all Data.Shards.Partners 15 1888 20 = true := by decide +kernel
theorem part_15_1908 : sweep Data.Quotes.all Data.Shards.Partners 15 1908 20 = true := by decide +kernel
theorem part_15_1928 : sweep Data.Quotes.all Data.Shards.Partners 15 1928 20 = true := by decide +kernel
theorem part_15_1948 : sweep Data.Quotes.all Data.Shards.Partners 15 1948 20 = true := by decide +kernel
theorem part_15_1968 : sweep Data.Quotes.all Data.Shards.Partners 15 1968 20 = true := by decide +kernel
theorem part_15_1988 : sweep Data.Quotes.all Data.Shards.Partners 15 1988 20 = true := by decide +kernel
theorem part_15_2008 : sweep Data.Quotes.all Data.Shards.Partners 15 2008 20 = true := by decide +kernel
theorem part_15_2028 : sweep Data.Quotes.all Data.Shards.Partners 15 2028 20 = true := by decide +kernel
theorem part_15_2048 : sweep Data.Quotes.all Data.Shards.Partners 15 2048 20 = true := by decide +kernel
theorem part_15_2068 : sweep Data.Quotes.all Data.Shards.Partners 15 2068 20 = true := by decide +kernel
theorem part_15_2088 : sweep Data.Quotes.all Data.Shards.Partners 15 2088 20 = true := by decide +kernel
theorem part_15_2108 : sweep Data.Quotes.all Data.Shards.Partners 15 2108 20 = true := by decide +kernel
theorem part_15_2128 : sweep Data.Quotes.all Data.Shards.Partners 15 2128 20 = true := by decide +kernel
theorem part_15_2148 : sweep Data.Quotes.all Data.Shards.Partners 15 2148 20 = true := by decide +kernel
theorem part_15_2168 : sweep Data.Quotes.all Data.Shards.Partners 15 2168 20 = true := by decide +kernel
theorem part_15_2188 : sweep Data.Quotes.all Data.Shards.Partners 15 2188 20 = true := by decide +kernel
theorem part_15_2208 : sweep Data.Quotes.all Data.Shards.Partners 15 2208 20 = true := by decide +kernel
theorem part_15_2228 : sweep Data.Quotes.all Data.Shards.Partners 15 2228 20 = true := by decide +kernel
theorem part_15_2248 : sweep Data.Quotes.all Data.Shards.Partners 15 2248 20 = true := by decide +kernel
theorem part_15_2268 : sweep Data.Quotes.all Data.Shards.Partners 15 2268 20 = true := by decide +kernel
theorem part_15_2288 : sweep Data.Quotes.all Data.Shards.Partners 15 2288 20 = true := by decide +kernel
theorem part_15_2308 : sweep Data.Quotes.all Data.Shards.Partners 15 2308 20 = true := by decide +kernel
theorem part_15_2328 : sweep Data.Quotes.all Data.Shards.Partners 15 2328 20 = true := by decide +kernel
theorem part_15_2348 : sweep Data.Quotes.all Data.Shards.Partners 15 2348 20 = true := by decide +kernel
theorem part_15_2368 : sweep Data.Quotes.all Data.Shards.Partners 15 2368 20 = true := by decide +kernel
theorem part_15_2388 : sweep Data.Quotes.all Data.Shards.Partners 15 2388 12 = true := by decide +kernel
/-- Partner page 15 in the rows 1688 to 2399. -/
theorem at_15_1688 {i : ℕ} (a : 1688 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 15 = true :=
  if h : i < 1708 then sweep_get part_15_1688 (by omega) (by omega)
  else if h : i < 1728 then sweep_get part_15_1708 (by omega) (by omega)
  else if h : i < 1748 then sweep_get part_15_1728 (by omega) (by omega)
  else if h : i < 1768 then sweep_get part_15_1748 (by omega) (by omega)
  else if h : i < 1788 then sweep_get part_15_1768 (by omega) (by omega)
  else if h : i < 1808 then sweep_get part_15_1788 (by omega) (by omega)
  else if h : i < 1828 then sweep_get part_15_1808 (by omega) (by omega)
  else if h : i < 1848 then sweep_get part_15_1828 (by omega) (by omega)
  else if h : i < 1868 then sweep_get part_15_1848 (by omega) (by omega)
  else if h : i < 1888 then sweep_get part_15_1868 (by omega) (by omega)
  else if h : i < 1908 then sweep_get part_15_1888 (by omega) (by omega)
  else if h : i < 1928 then sweep_get part_15_1908 (by omega) (by omega)
  else if h : i < 1948 then sweep_get part_15_1928 (by omega) (by omega)
  else if h : i < 1968 then sweep_get part_15_1948 (by omega) (by omega)
  else if h : i < 1988 then sweep_get part_15_1968 (by omega) (by omega)
  else if h : i < 2008 then sweep_get part_15_1988 (by omega) (by omega)
  else if h : i < 2028 then sweep_get part_15_2008 (by omega) (by omega)
  else if h : i < 2048 then sweep_get part_15_2028 (by omega) (by omega)
  else if h : i < 2068 then sweep_get part_15_2048 (by omega) (by omega)
  else if h : i < 2088 then sweep_get part_15_2068 (by omega) (by omega)
  else if h : i < 2108 then sweep_get part_15_2088 (by omega) (by omega)
  else if h : i < 2128 then sweep_get part_15_2108 (by omega) (by omega)
  else if h : i < 2148 then sweep_get part_15_2128 (by omega) (by omega)
  else if h : i < 2168 then sweep_get part_15_2148 (by omega) (by omega)
  else if h : i < 2188 then sweep_get part_15_2168 (by omega) (by omega)
  else if h : i < 2208 then sweep_get part_15_2188 (by omega) (by omega)
  else if h : i < 2228 then sweep_get part_15_2208 (by omega) (by omega)
  else if h : i < 2248 then sweep_get part_15_2228 (by omega) (by omega)
  else if h : i < 2268 then sweep_get part_15_2248 (by omega) (by omega)
  else if h : i < 2288 then sweep_get part_15_2268 (by omega) (by omega)
  else if h : i < 2308 then sweep_get part_15_2288 (by omega) (by omega)
  else if h : i < 2328 then sweep_get part_15_2308 (by omega) (by omega)
  else if h : i < 2348 then sweep_get part_15_2328 (by omega) (by omega)
  else if h : i < 2368 then sweep_get part_15_2348 (by omega) (by omega)
  else if h : i < 2388 then sweep_get part_15_2368 (by omega) (by omega)
  else sweep_get part_15_2388 (by omega) (by omega)

theorem part_16_1087 : sweep Data.Quotes.all Data.Shards.Partners 16 1087 20 = true := by decide +kernel
theorem part_16_1107 : sweep Data.Quotes.all Data.Shards.Partners 16 1107 20 = true := by decide +kernel
theorem part_16_1127 : sweep Data.Quotes.all Data.Shards.Partners 16 1127 20 = true := by decide +kernel
theorem part_16_1147 : sweep Data.Quotes.all Data.Shards.Partners 16 1147 20 = true := by decide +kernel
theorem part_16_1167 : sweep Data.Quotes.all Data.Shards.Partners 16 1167 20 = true := by decide +kernel
theorem part_16_1187 : sweep Data.Quotes.all Data.Shards.Partners 16 1187 20 = true := by decide +kernel
theorem part_16_1207 : sweep Data.Quotes.all Data.Shards.Partners 16 1207 20 = true := by decide +kernel
theorem part_16_1227 : sweep Data.Quotes.all Data.Shards.Partners 16 1227 20 = true := by decide +kernel
theorem part_16_1247 : sweep Data.Quotes.all Data.Shards.Partners 16 1247 20 = true := by decide +kernel
theorem part_16_1267 : sweep Data.Quotes.all Data.Shards.Partners 16 1267 20 = true := by decide +kernel
theorem part_16_1287 : sweep Data.Quotes.all Data.Shards.Partners 16 1287 20 = true := by decide +kernel
theorem part_16_1307 : sweep Data.Quotes.all Data.Shards.Partners 16 1307 20 = true := by decide +kernel
theorem part_16_1327 : sweep Data.Quotes.all Data.Shards.Partners 16 1327 20 = true := by decide +kernel
theorem part_16_1347 : sweep Data.Quotes.all Data.Shards.Partners 16 1347 20 = true := by decide +kernel
theorem part_16_1367 : sweep Data.Quotes.all Data.Shards.Partners 16 1367 8 = true := by decide +kernel
/-- Partner page 16 in the rows 1087 to 1374. -/
theorem at_16_1087 {i : ℕ} (a : 1087 ≤ i) (b : i < 1375) :
    rowTest Data.Quotes.all Data.Shards.Partners i 16 = true :=
  if h : i < 1107 then sweep_get part_16_1087 (by omega) (by omega)
  else if h : i < 1127 then sweep_get part_16_1107 (by omega) (by omega)
  else if h : i < 1147 then sweep_get part_16_1127 (by omega) (by omega)
  else if h : i < 1167 then sweep_get part_16_1147 (by omega) (by omega)
  else if h : i < 1187 then sweep_get part_16_1167 (by omega) (by omega)
  else if h : i < 1207 then sweep_get part_16_1187 (by omega) (by omega)
  else if h : i < 1227 then sweep_get part_16_1207 (by omega) (by omega)
  else if h : i < 1247 then sweep_get part_16_1227 (by omega) (by omega)
  else if h : i < 1267 then sweep_get part_16_1247 (by omega) (by omega)
  else if h : i < 1287 then sweep_get part_16_1267 (by omega) (by omega)
  else if h : i < 1307 then sweep_get part_16_1287 (by omega) (by omega)
  else if h : i < 1327 then sweep_get part_16_1307 (by omega) (by omega)
  else if h : i < 1347 then sweep_get part_16_1327 (by omega) (by omega)
  else if h : i < 1367 then sweep_get part_16_1347 (by omega) (by omega)
  else sweep_get part_16_1367 (by omega) (by omega)

end Domino.Motif.PageCells.Strip29
