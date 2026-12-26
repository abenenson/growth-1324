module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 22. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip22
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_10_2213 : sweep Data.Quotes.all Data.Shards.Partners 10 2213 20 = true := by decide +kernel
theorem part_10_2233 : sweep Data.Quotes.all Data.Shards.Partners 10 2233 20 = true := by decide +kernel
theorem part_10_2253 : sweep Data.Quotes.all Data.Shards.Partners 10 2253 20 = true := by decide +kernel
theorem part_10_2273 : sweep Data.Quotes.all Data.Shards.Partners 10 2273 20 = true := by decide +kernel
theorem part_10_2293 : sweep Data.Quotes.all Data.Shards.Partners 10 2293 20 = true := by decide +kernel
theorem part_10_2313 : sweep Data.Quotes.all Data.Shards.Partners 10 2313 20 = true := by decide +kernel
theorem part_10_2333 : sweep Data.Quotes.all Data.Shards.Partners 10 2333 20 = true := by decide +kernel
theorem part_10_2353 : sweep Data.Quotes.all Data.Shards.Partners 10 2353 20 = true := by decide +kernel
theorem part_10_2373 : sweep Data.Quotes.all Data.Shards.Partners 10 2373 20 = true := by decide +kernel
theorem part_10_2393 : sweep Data.Quotes.all Data.Shards.Partners 10 2393 7 = true := by decide +kernel
/-- Partner page 10 in the rows 2213 to 2399. -/
theorem at_10_2213 {i : ℕ} (a : 2213 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 10 = true :=
  if h : i < 2233 then sweep_get part_10_2213 (by omega) (by omega)
  else if h : i < 2253 then sweep_get part_10_2233 (by omega) (by omega)
  else if h : i < 2273 then sweep_get part_10_2253 (by omega) (by omega)
  else if h : i < 2293 then sweep_get part_10_2273 (by omega) (by omega)
  else if h : i < 2313 then sweep_get part_10_2293 (by omega) (by omega)
  else if h : i < 2333 then sweep_get part_10_2313 (by omega) (by omega)
  else if h : i < 2353 then sweep_get part_10_2333 (by omega) (by omega)
  else if h : i < 2373 then sweep_get part_10_2353 (by omega) (by omega)
  else if h : i < 2393 then sweep_get part_10_2373 (by omega) (by omega)
  else sweep_get part_10_2393 (by omega) (by omega)

theorem part_11_767 : sweep Data.Quotes.all Data.Shards.Partners 11 767 20 = true := by decide +kernel
theorem part_11_787 : sweep Data.Quotes.all Data.Shards.Partners 11 787 20 = true := by decide +kernel
theorem part_11_807 : sweep Data.Quotes.all Data.Shards.Partners 11 807 20 = true := by decide +kernel
theorem part_11_827 : sweep Data.Quotes.all Data.Shards.Partners 11 827 20 = true := by decide +kernel
theorem part_11_847 : sweep Data.Quotes.all Data.Shards.Partners 11 847 20 = true := by decide +kernel
theorem part_11_867 : sweep Data.Quotes.all Data.Shards.Partners 11 867 20 = true := by decide +kernel
theorem part_11_887 : sweep Data.Quotes.all Data.Shards.Partners 11 887 20 = true := by decide +kernel
theorem part_11_907 : sweep Data.Quotes.all Data.Shards.Partners 11 907 20 = true := by decide +kernel
theorem part_11_927 : sweep Data.Quotes.all Data.Shards.Partners 11 927 20 = true := by decide +kernel
theorem part_11_947 : sweep Data.Quotes.all Data.Shards.Partners 11 947 20 = true := by decide +kernel
theorem part_11_967 : sweep Data.Quotes.all Data.Shards.Partners 11 967 20 = true := by decide +kernel
theorem part_11_987 : sweep Data.Quotes.all Data.Shards.Partners 11 987 20 = true := by decide +kernel
theorem part_11_1007 : sweep Data.Quotes.all Data.Shards.Partners 11 1007 20 = true := by decide +kernel
theorem part_11_1027 : sweep Data.Quotes.all Data.Shards.Partners 11 1027 20 = true := by decide +kernel
theorem part_11_1047 : sweep Data.Quotes.all Data.Shards.Partners 11 1047 20 = true := by decide +kernel
theorem part_11_1067 : sweep Data.Quotes.all Data.Shards.Partners 11 1067 20 = true := by decide +kernel
theorem part_11_1087 : sweep Data.Quotes.all Data.Shards.Partners 11 1087 20 = true := by decide +kernel
theorem part_11_1107 : sweep Data.Quotes.all Data.Shards.Partners 11 1107 20 = true := by decide +kernel
theorem part_11_1127 : sweep Data.Quotes.all Data.Shards.Partners 11 1127 20 = true := by decide +kernel
theorem part_11_1147 : sweep Data.Quotes.all Data.Shards.Partners 11 1147 20 = true := by decide +kernel
theorem part_11_1167 : sweep Data.Quotes.all Data.Shards.Partners 11 1167 20 = true := by decide +kernel
theorem part_11_1187 : sweep Data.Quotes.all Data.Shards.Partners 11 1187 20 = true := by decide +kernel
theorem part_11_1207 : sweep Data.Quotes.all Data.Shards.Partners 11 1207 20 = true := by decide +kernel
theorem part_11_1227 : sweep Data.Quotes.all Data.Shards.Partners 11 1227 20 = true := by decide +kernel
theorem part_11_1247 : sweep Data.Quotes.all Data.Shards.Partners 11 1247 20 = true := by decide +kernel
theorem part_11_1267 : sweep Data.Quotes.all Data.Shards.Partners 11 1267 20 = true := by decide +kernel
theorem part_11_1287 : sweep Data.Quotes.all Data.Shards.Partners 11 1287 20 = true := by decide +kernel
theorem part_11_1307 : sweep Data.Quotes.all Data.Shards.Partners 11 1307 20 = true := by decide +kernel
theorem part_11_1327 : sweep Data.Quotes.all Data.Shards.Partners 11 1327 20 = true := by decide +kernel
theorem part_11_1347 : sweep Data.Quotes.all Data.Shards.Partners 11 1347 20 = true := by decide +kernel
theorem part_11_1367 : sweep Data.Quotes.all Data.Shards.Partners 11 1367 20 = true := by decide +kernel
theorem part_11_1387 : sweep Data.Quotes.all Data.Shards.Partners 11 1387 20 = true := by decide +kernel
theorem part_11_1407 : sweep Data.Quotes.all Data.Shards.Partners 11 1407 20 = true := by decide +kernel
theorem part_11_1427 : sweep Data.Quotes.all Data.Shards.Partners 11 1427 20 = true := by decide +kernel
theorem part_11_1447 : sweep Data.Quotes.all Data.Shards.Partners 11 1447 20 = true := by decide +kernel
theorem part_11_1467 : sweep Data.Quotes.all Data.Shards.Partners 11 1467 20 = true := by decide +kernel
theorem part_11_1487 : sweep Data.Quotes.all Data.Shards.Partners 11 1487 20 = true := by decide +kernel
theorem part_11_1507 : sweep Data.Quotes.all Data.Shards.Partners 11 1507 20 = true := by decide +kernel
theorem part_11_1527 : sweep Data.Quotes.all Data.Shards.Partners 11 1527 20 = true := by decide +kernel
theorem part_11_1547 : sweep Data.Quotes.all Data.Shards.Partners 11 1547 20 = true := by decide +kernel
theorem part_11_1567 : sweep Data.Quotes.all Data.Shards.Partners 11 1567 13 = true := by decide +kernel
/-- Partner page 11 in the rows 767 to 1579. -/
theorem at_11_767 {i : ℕ} (a : 767 ≤ i) (b : i < 1580) :
    rowTest Data.Quotes.all Data.Shards.Partners i 11 = true :=
  if h : i < 787 then sweep_get part_11_767 (by omega) (by omega)
  else if h : i < 807 then sweep_get part_11_787 (by omega) (by omega)
  else if h : i < 827 then sweep_get part_11_807 (by omega) (by omega)
  else if h : i < 847 then sweep_get part_11_827 (by omega) (by omega)
  else if h : i < 867 then sweep_get part_11_847 (by omega) (by omega)
  else if h : i < 887 then sweep_get part_11_867 (by omega) (by omega)
  else if h : i < 907 then sweep_get part_11_887 (by omega) (by omega)
  else if h : i < 927 then sweep_get part_11_907 (by omega) (by omega)
  else if h : i < 947 then sweep_get part_11_927 (by omega) (by omega)
  else if h : i < 967 then sweep_get part_11_947 (by omega) (by omega)
  else if h : i < 987 then sweep_get part_11_967 (by omega) (by omega)
  else if h : i < 1007 then sweep_get part_11_987 (by omega) (by omega)
  else if h : i < 1027 then sweep_get part_11_1007 (by omega) (by omega)
  else if h : i < 1047 then sweep_get part_11_1027 (by omega) (by omega)
  else if h : i < 1067 then sweep_get part_11_1047 (by omega) (by omega)
  else if h : i < 1087 then sweep_get part_11_1067 (by omega) (by omega)
  else if h : i < 1107 then sweep_get part_11_1087 (by omega) (by omega)
  else if h : i < 1127 then sweep_get part_11_1107 (by omega) (by omega)
  else if h : i < 1147 then sweep_get part_11_1127 (by omega) (by omega)
  else if h : i < 1167 then sweep_get part_11_1147 (by omega) (by omega)
  else if h : i < 1187 then sweep_get part_11_1167 (by omega) (by omega)
  else if h : i < 1207 then sweep_get part_11_1187 (by omega) (by omega)
  else if h : i < 1227 then sweep_get part_11_1207 (by omega) (by omega)
  else if h : i < 1247 then sweep_get part_11_1227 (by omega) (by omega)
  else if h : i < 1267 then sweep_get part_11_1247 (by omega) (by omega)
  else if h : i < 1287 then sweep_get part_11_1267 (by omega) (by omega)
  else if h : i < 1307 then sweep_get part_11_1287 (by omega) (by omega)
  else if h : i < 1327 then sweep_get part_11_1307 (by omega) (by omega)
  else if h : i < 1347 then sweep_get part_11_1327 (by omega) (by omega)
  else if h : i < 1367 then sweep_get part_11_1347 (by omega) (by omega)
  else if h : i < 1387 then sweep_get part_11_1367 (by omega) (by omega)
  else if h : i < 1407 then sweep_get part_11_1387 (by omega) (by omega)
  else if h : i < 1427 then sweep_get part_11_1407 (by omega) (by omega)
  else if h : i < 1447 then sweep_get part_11_1427 (by omega) (by omega)
  else if h : i < 1467 then sweep_get part_11_1447 (by omega) (by omega)
  else if h : i < 1487 then sweep_get part_11_1467 (by omega) (by omega)
  else if h : i < 1507 then sweep_get part_11_1487 (by omega) (by omega)
  else if h : i < 1527 then sweep_get part_11_1507 (by omega) (by omega)
  else if h : i < 1547 then sweep_get part_11_1527 (by omega) (by omega)
  else if h : i < 1567 then sweep_get part_11_1547 (by omega) (by omega)
  else sweep_get part_11_1567 (by omega) (by omega)

end Domino.Motif.PageCells.Strip22
