module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 28. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip28
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_14_2065 : sweep Data.Quotes.all Data.Shards.Partners 14 2065 20 = true := by decide +kernel
theorem part_14_2085 : sweep Data.Quotes.all Data.Shards.Partners 14 2085 20 = true := by decide +kernel
theorem part_14_2105 : sweep Data.Quotes.all Data.Shards.Partners 14 2105 20 = true := by decide +kernel
theorem part_14_2125 : sweep Data.Quotes.all Data.Shards.Partners 14 2125 20 = true := by decide +kernel
theorem part_14_2145 : sweep Data.Quotes.all Data.Shards.Partners 14 2145 20 = true := by decide +kernel
theorem part_14_2165 : sweep Data.Quotes.all Data.Shards.Partners 14 2165 20 = true := by decide +kernel
theorem part_14_2185 : sweep Data.Quotes.all Data.Shards.Partners 14 2185 20 = true := by decide +kernel
theorem part_14_2205 : sweep Data.Quotes.all Data.Shards.Partners 14 2205 20 = true := by decide +kernel
theorem part_14_2225 : sweep Data.Quotes.all Data.Shards.Partners 14 2225 20 = true := by decide +kernel
theorem part_14_2245 : sweep Data.Quotes.all Data.Shards.Partners 14 2245 20 = true := by decide +kernel
theorem part_14_2265 : sweep Data.Quotes.all Data.Shards.Partners 14 2265 20 = true := by decide +kernel
theorem part_14_2285 : sweep Data.Quotes.all Data.Shards.Partners 14 2285 20 = true := by decide +kernel
theorem part_14_2305 : sweep Data.Quotes.all Data.Shards.Partners 14 2305 20 = true := by decide +kernel
theorem part_14_2325 : sweep Data.Quotes.all Data.Shards.Partners 14 2325 20 = true := by decide +kernel
theorem part_14_2345 : sweep Data.Quotes.all Data.Shards.Partners 14 2345 20 = true := by decide +kernel
theorem part_14_2365 : sweep Data.Quotes.all Data.Shards.Partners 14 2365 20 = true := by decide +kernel
theorem part_14_2385 : sweep Data.Quotes.all Data.Shards.Partners 14 2385 15 = true := by decide +kernel
/-- Partner page 14 in the rows 2065 to 2399. -/
theorem at_14_2065 {i : ℕ} (a : 2065 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 14 = true :=
  if h : i < 2085 then sweep_get part_14_2065 (by omega) (by omega)
  else if h : i < 2105 then sweep_get part_14_2085 (by omega) (by omega)
  else if h : i < 2125 then sweep_get part_14_2105 (by omega) (by omega)
  else if h : i < 2145 then sweep_get part_14_2125 (by omega) (by omega)
  else if h : i < 2165 then sweep_get part_14_2145 (by omega) (by omega)
  else if h : i < 2185 then sweep_get part_14_2165 (by omega) (by omega)
  else if h : i < 2205 then sweep_get part_14_2185 (by omega) (by omega)
  else if h : i < 2225 then sweep_get part_14_2205 (by omega) (by omega)
  else if h : i < 2245 then sweep_get part_14_2225 (by omega) (by omega)
  else if h : i < 2265 then sweep_get part_14_2245 (by omega) (by omega)
  else if h : i < 2285 then sweep_get part_14_2265 (by omega) (by omega)
  else if h : i < 2305 then sweep_get part_14_2285 (by omega) (by omega)
  else if h : i < 2325 then sweep_get part_14_2305 (by omega) (by omega)
  else if h : i < 2345 then sweep_get part_14_2325 (by omega) (by omega)
  else if h : i < 2365 then sweep_get part_14_2345 (by omega) (by omega)
  else if h : i < 2385 then sweep_get part_14_2365 (by omega) (by omega)
  else sweep_get part_14_2385 (by omega) (by omega)

theorem part_15_1023 : sweep Data.Quotes.all Data.Shards.Partners 15 1023 20 = true := by decide +kernel
theorem part_15_1043 : sweep Data.Quotes.all Data.Shards.Partners 15 1043 20 = true := by decide +kernel
theorem part_15_1063 : sweep Data.Quotes.all Data.Shards.Partners 15 1063 20 = true := by decide +kernel
theorem part_15_1083 : sweep Data.Quotes.all Data.Shards.Partners 15 1083 20 = true := by decide +kernel
theorem part_15_1103 : sweep Data.Quotes.all Data.Shards.Partners 15 1103 20 = true := by decide +kernel
theorem part_15_1123 : sweep Data.Quotes.all Data.Shards.Partners 15 1123 20 = true := by decide +kernel
theorem part_15_1143 : sweep Data.Quotes.all Data.Shards.Partners 15 1143 20 = true := by decide +kernel
theorem part_15_1163 : sweep Data.Quotes.all Data.Shards.Partners 15 1163 20 = true := by decide +kernel
theorem part_15_1183 : sweep Data.Quotes.all Data.Shards.Partners 15 1183 20 = true := by decide +kernel
theorem part_15_1203 : sweep Data.Quotes.all Data.Shards.Partners 15 1203 20 = true := by decide +kernel
theorem part_15_1223 : sweep Data.Quotes.all Data.Shards.Partners 15 1223 20 = true := by decide +kernel
theorem part_15_1243 : sweep Data.Quotes.all Data.Shards.Partners 15 1243 20 = true := by decide +kernel
theorem part_15_1263 : sweep Data.Quotes.all Data.Shards.Partners 15 1263 20 = true := by decide +kernel
theorem part_15_1283 : sweep Data.Quotes.all Data.Shards.Partners 15 1283 20 = true := by decide +kernel
theorem part_15_1303 : sweep Data.Quotes.all Data.Shards.Partners 15 1303 20 = true := by decide +kernel
theorem part_15_1323 : sweep Data.Quotes.all Data.Shards.Partners 15 1323 20 = true := by decide +kernel
theorem part_15_1343 : sweep Data.Quotes.all Data.Shards.Partners 15 1343 20 = true := by decide +kernel
theorem part_15_1363 : sweep Data.Quotes.all Data.Shards.Partners 15 1363 20 = true := by decide +kernel
theorem part_15_1383 : sweep Data.Quotes.all Data.Shards.Partners 15 1383 20 = true := by decide +kernel
theorem part_15_1403 : sweep Data.Quotes.all Data.Shards.Partners 15 1403 20 = true := by decide +kernel
theorem part_15_1423 : sweep Data.Quotes.all Data.Shards.Partners 15 1423 20 = true := by decide +kernel
theorem part_15_1443 : sweep Data.Quotes.all Data.Shards.Partners 15 1443 20 = true := by decide +kernel
theorem part_15_1463 : sweep Data.Quotes.all Data.Shards.Partners 15 1463 20 = true := by decide +kernel
theorem part_15_1483 : sweep Data.Quotes.all Data.Shards.Partners 15 1483 20 = true := by decide +kernel
theorem part_15_1503 : sweep Data.Quotes.all Data.Shards.Partners 15 1503 20 = true := by decide +kernel
theorem part_15_1523 : sweep Data.Quotes.all Data.Shards.Partners 15 1523 20 = true := by decide +kernel
theorem part_15_1543 : sweep Data.Quotes.all Data.Shards.Partners 15 1543 20 = true := by decide +kernel
theorem part_15_1563 : sweep Data.Quotes.all Data.Shards.Partners 15 1563 20 = true := by decide +kernel
theorem part_15_1583 : sweep Data.Quotes.all Data.Shards.Partners 15 1583 20 = true := by decide +kernel
theorem part_15_1603 : sweep Data.Quotes.all Data.Shards.Partners 15 1603 20 = true := by decide +kernel
theorem part_15_1623 : sweep Data.Quotes.all Data.Shards.Partners 15 1623 20 = true := by decide +kernel
theorem part_15_1643 : sweep Data.Quotes.all Data.Shards.Partners 15 1643 20 = true := by decide +kernel
theorem part_15_1663 : sweep Data.Quotes.all Data.Shards.Partners 15 1663 20 = true := by decide +kernel
theorem part_15_1683 : sweep Data.Quotes.all Data.Shards.Partners 15 1683 5 = true := by decide +kernel
/-- Partner page 15 in the rows 1023 to 1687. -/
theorem at_15_1023 {i : ℕ} (a : 1023 ≤ i) (b : i < 1688) :
    rowTest Data.Quotes.all Data.Shards.Partners i 15 = true :=
  if h : i < 1043 then sweep_get part_15_1023 (by omega) (by omega)
  else if h : i < 1063 then sweep_get part_15_1043 (by omega) (by omega)
  else if h : i < 1083 then sweep_get part_15_1063 (by omega) (by omega)
  else if h : i < 1103 then sweep_get part_15_1083 (by omega) (by omega)
  else if h : i < 1123 then sweep_get part_15_1103 (by omega) (by omega)
  else if h : i < 1143 then sweep_get part_15_1123 (by omega) (by omega)
  else if h : i < 1163 then sweep_get part_15_1143 (by omega) (by omega)
  else if h : i < 1183 then sweep_get part_15_1163 (by omega) (by omega)
  else if h : i < 1203 then sweep_get part_15_1183 (by omega) (by omega)
  else if h : i < 1223 then sweep_get part_15_1203 (by omega) (by omega)
  else if h : i < 1243 then sweep_get part_15_1223 (by omega) (by omega)
  else if h : i < 1263 then sweep_get part_15_1243 (by omega) (by omega)
  else if h : i < 1283 then sweep_get part_15_1263 (by omega) (by omega)
  else if h : i < 1303 then sweep_get part_15_1283 (by omega) (by omega)
  else if h : i < 1323 then sweep_get part_15_1303 (by omega) (by omega)
  else if h : i < 1343 then sweep_get part_15_1323 (by omega) (by omega)
  else if h : i < 1363 then sweep_get part_15_1343 (by omega) (by omega)
  else if h : i < 1383 then sweep_get part_15_1363 (by omega) (by omega)
  else if h : i < 1403 then sweep_get part_15_1383 (by omega) (by omega)
  else if h : i < 1423 then sweep_get part_15_1403 (by omega) (by omega)
  else if h : i < 1443 then sweep_get part_15_1423 (by omega) (by omega)
  else if h : i < 1463 then sweep_get part_15_1443 (by omega) (by omega)
  else if h : i < 1483 then sweep_get part_15_1463 (by omega) (by omega)
  else if h : i < 1503 then sweep_get part_15_1483 (by omega) (by omega)
  else if h : i < 1523 then sweep_get part_15_1503 (by omega) (by omega)
  else if h : i < 1543 then sweep_get part_15_1523 (by omega) (by omega)
  else if h : i < 1563 then sweep_get part_15_1543 (by omega) (by omega)
  else if h : i < 1583 then sweep_get part_15_1563 (by omega) (by omega)
  else if h : i < 1603 then sweep_get part_15_1583 (by omega) (by omega)
  else if h : i < 1623 then sweep_get part_15_1603 (by omega) (by omega)
  else if h : i < 1643 then sweep_get part_15_1623 (by omega) (by omega)
  else if h : i < 1663 then sweep_get part_15_1643 (by omega) (by omega)
  else if h : i < 1683 then sweep_get part_15_1663 (by omega) (by omega)
  else sweep_get part_15_1683 (by omega) (by omega)

end Domino.Motif.PageCells.Strip28
