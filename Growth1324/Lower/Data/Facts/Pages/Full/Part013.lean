module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 13. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip13
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_5_2338 : sweep Data.Quotes.all Data.Shards.Partners 5 2338 20 = true := by decide +kernel
theorem part_5_2358 : sweep Data.Quotes.all Data.Shards.Partners 5 2358 20 = true := by decide +kernel
theorem part_5_2378 : sweep Data.Quotes.all Data.Shards.Partners 5 2378 20 = true := by decide +kernel
theorem part_5_2398 : sweep Data.Quotes.all Data.Shards.Partners 5 2398 2 = true := by decide +kernel
/-- Partner page 5 in the rows 2338 to 2399. -/
theorem at_5_2338 {i : ℕ} (a : 2338 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 5 = true :=
  if h : i < 2358 then sweep_get part_5_2338 (by omega) (by omega)
  else if h : i < 2378 then sweep_get part_5_2358 (by omega) (by omega)
  else if h : i < 2398 then sweep_get part_5_2378 (by omega) (by omega)
  else sweep_get part_5_2398 (by omega) (by omega)

theorem part_6_447 : sweep Data.Quotes.all Data.Shards.Partners 6 447 20 = true := by decide +kernel
theorem part_6_467 : sweep Data.Quotes.all Data.Shards.Partners 6 467 20 = true := by decide +kernel
theorem part_6_487 : sweep Data.Quotes.all Data.Shards.Partners 6 487 20 = true := by decide +kernel
theorem part_6_507 : sweep Data.Quotes.all Data.Shards.Partners 6 507 20 = true := by decide +kernel
theorem part_6_527 : sweep Data.Quotes.all Data.Shards.Partners 6 527 20 = true := by decide +kernel
theorem part_6_547 : sweep Data.Quotes.all Data.Shards.Partners 6 547 20 = true := by decide +kernel
theorem part_6_567 : sweep Data.Quotes.all Data.Shards.Partners 6 567 20 = true := by decide +kernel
theorem part_6_587 : sweep Data.Quotes.all Data.Shards.Partners 6 587 20 = true := by decide +kernel
theorem part_6_607 : sweep Data.Quotes.all Data.Shards.Partners 6 607 20 = true := by decide +kernel
theorem part_6_627 : sweep Data.Quotes.all Data.Shards.Partners 6 627 20 = true := by decide +kernel
theorem part_6_647 : sweep Data.Quotes.all Data.Shards.Partners 6 647 20 = true := by decide +kernel
theorem part_6_667 : sweep Data.Quotes.all Data.Shards.Partners 6 667 20 = true := by decide +kernel
theorem part_6_687 : sweep Data.Quotes.all Data.Shards.Partners 6 687 20 = true := by decide +kernel
theorem part_6_707 : sweep Data.Quotes.all Data.Shards.Partners 6 707 20 = true := by decide +kernel
theorem part_6_727 : sweep Data.Quotes.all Data.Shards.Partners 6 727 20 = true := by decide +kernel
theorem part_6_747 : sweep Data.Quotes.all Data.Shards.Partners 6 747 20 = true := by decide +kernel
theorem part_6_767 : sweep Data.Quotes.all Data.Shards.Partners 6 767 20 = true := by decide +kernel
theorem part_6_787 : sweep Data.Quotes.all Data.Shards.Partners 6 787 20 = true := by decide +kernel
theorem part_6_807 : sweep Data.Quotes.all Data.Shards.Partners 6 807 20 = true := by decide +kernel
theorem part_6_827 : sweep Data.Quotes.all Data.Shards.Partners 6 827 20 = true := by decide +kernel
theorem part_6_847 : sweep Data.Quotes.all Data.Shards.Partners 6 847 20 = true := by decide +kernel
theorem part_6_867 : sweep Data.Quotes.all Data.Shards.Partners 6 867 20 = true := by decide +kernel
theorem part_6_887 : sweep Data.Quotes.all Data.Shards.Partners 6 887 20 = true := by decide +kernel
theorem part_6_907 : sweep Data.Quotes.all Data.Shards.Partners 6 907 20 = true := by decide +kernel
theorem part_6_927 : sweep Data.Quotes.all Data.Shards.Partners 6 927 20 = true := by decide +kernel
theorem part_6_947 : sweep Data.Quotes.all Data.Shards.Partners 6 947 20 = true := by decide +kernel
theorem part_6_967 : sweep Data.Quotes.all Data.Shards.Partners 6 967 20 = true := by decide +kernel
theorem part_6_987 : sweep Data.Quotes.all Data.Shards.Partners 6 987 20 = true := by decide +kernel
theorem part_6_1007 : sweep Data.Quotes.all Data.Shards.Partners 6 1007 20 = true := by decide +kernel
theorem part_6_1027 : sweep Data.Quotes.all Data.Shards.Partners 6 1027 20 = true := by decide +kernel
theorem part_6_1047 : sweep Data.Quotes.all Data.Shards.Partners 6 1047 20 = true := by decide +kernel
theorem part_6_1067 : sweep Data.Quotes.all Data.Shards.Partners 6 1067 20 = true := by decide +kernel
theorem part_6_1087 : sweep Data.Quotes.all Data.Shards.Partners 6 1087 20 = true := by decide +kernel
theorem part_6_1107 : sweep Data.Quotes.all Data.Shards.Partners 6 1107 20 = true := by decide +kernel
theorem part_6_1127 : sweep Data.Quotes.all Data.Shards.Partners 6 1127 20 = true := by decide +kernel
theorem part_6_1147 : sweep Data.Quotes.all Data.Shards.Partners 6 1147 20 = true := by decide +kernel
theorem part_6_1167 : sweep Data.Quotes.all Data.Shards.Partners 6 1167 20 = true := by decide +kernel
theorem part_6_1187 : sweep Data.Quotes.all Data.Shards.Partners 6 1187 20 = true := by decide +kernel
theorem part_6_1207 : sweep Data.Quotes.all Data.Shards.Partners 6 1207 20 = true := by decide +kernel
theorem part_6_1227 : sweep Data.Quotes.all Data.Shards.Partners 6 1227 20 = true := by decide +kernel
theorem part_6_1247 : sweep Data.Quotes.all Data.Shards.Partners 6 1247 20 = true := by decide +kernel
theorem part_6_1267 : sweep Data.Quotes.all Data.Shards.Partners 6 1267 20 = true := by decide +kernel
theorem part_6_1287 : sweep Data.Quotes.all Data.Shards.Partners 6 1287 20 = true := by decide +kernel
theorem part_6_1307 : sweep Data.Quotes.all Data.Shards.Partners 6 1307 20 = true := by decide +kernel
theorem part_6_1327 : sweep Data.Quotes.all Data.Shards.Partners 6 1327 20 = true := by decide +kernel
theorem part_6_1347 : sweep Data.Quotes.all Data.Shards.Partners 6 1347 20 = true := by decide +kernel
theorem part_6_1367 : sweep Data.Quotes.all Data.Shards.Partners 6 1367 18 = true := by decide +kernel
/-- Partner page 6 in the rows 447 to 1384. -/
theorem at_6_447 {i : ℕ} (a : 447 ≤ i) (b : i < 1385) :
    rowTest Data.Quotes.all Data.Shards.Partners i 6 = true :=
  if h : i < 467 then sweep_get part_6_447 (by omega) (by omega)
  else if h : i < 487 then sweep_get part_6_467 (by omega) (by omega)
  else if h : i < 507 then sweep_get part_6_487 (by omega) (by omega)
  else if h : i < 527 then sweep_get part_6_507 (by omega) (by omega)
  else if h : i < 547 then sweep_get part_6_527 (by omega) (by omega)
  else if h : i < 567 then sweep_get part_6_547 (by omega) (by omega)
  else if h : i < 587 then sweep_get part_6_567 (by omega) (by omega)
  else if h : i < 607 then sweep_get part_6_587 (by omega) (by omega)
  else if h : i < 627 then sweep_get part_6_607 (by omega) (by omega)
  else if h : i < 647 then sweep_get part_6_627 (by omega) (by omega)
  else if h : i < 667 then sweep_get part_6_647 (by omega) (by omega)
  else if h : i < 687 then sweep_get part_6_667 (by omega) (by omega)
  else if h : i < 707 then sweep_get part_6_687 (by omega) (by omega)
  else if h : i < 727 then sweep_get part_6_707 (by omega) (by omega)
  else if h : i < 747 then sweep_get part_6_727 (by omega) (by omega)
  else if h : i < 767 then sweep_get part_6_747 (by omega) (by omega)
  else if h : i < 787 then sweep_get part_6_767 (by omega) (by omega)
  else if h : i < 807 then sweep_get part_6_787 (by omega) (by omega)
  else if h : i < 827 then sweep_get part_6_807 (by omega) (by omega)
  else if h : i < 847 then sweep_get part_6_827 (by omega) (by omega)
  else if h : i < 867 then sweep_get part_6_847 (by omega) (by omega)
  else if h : i < 887 then sweep_get part_6_867 (by omega) (by omega)
  else if h : i < 907 then sweep_get part_6_887 (by omega) (by omega)
  else if h : i < 927 then sweep_get part_6_907 (by omega) (by omega)
  else if h : i < 947 then sweep_get part_6_927 (by omega) (by omega)
  else if h : i < 967 then sweep_get part_6_947 (by omega) (by omega)
  else if h : i < 987 then sweep_get part_6_967 (by omega) (by omega)
  else if h : i < 1007 then sweep_get part_6_987 (by omega) (by omega)
  else if h : i < 1027 then sweep_get part_6_1007 (by omega) (by omega)
  else if h : i < 1047 then sweep_get part_6_1027 (by omega) (by omega)
  else if h : i < 1067 then sweep_get part_6_1047 (by omega) (by omega)
  else if h : i < 1087 then sweep_get part_6_1067 (by omega) (by omega)
  else if h : i < 1107 then sweep_get part_6_1087 (by omega) (by omega)
  else if h : i < 1127 then sweep_get part_6_1107 (by omega) (by omega)
  else if h : i < 1147 then sweep_get part_6_1127 (by omega) (by omega)
  else if h : i < 1167 then sweep_get part_6_1147 (by omega) (by omega)
  else if h : i < 1187 then sweep_get part_6_1167 (by omega) (by omega)
  else if h : i < 1207 then sweep_get part_6_1187 (by omega) (by omega)
  else if h : i < 1227 then sweep_get part_6_1207 (by omega) (by omega)
  else if h : i < 1247 then sweep_get part_6_1227 (by omega) (by omega)
  else if h : i < 1267 then sweep_get part_6_1247 (by omega) (by omega)
  else if h : i < 1287 then sweep_get part_6_1267 (by omega) (by omega)
  else if h : i < 1307 then sweep_get part_6_1287 (by omega) (by omega)
  else if h : i < 1327 then sweep_get part_6_1307 (by omega) (by omega)
  else if h : i < 1347 then sweep_get part_6_1327 (by omega) (by omega)
  else if h : i < 1367 then sweep_get part_6_1347 (by omega) (by omega)
  else sweep_get part_6_1367 (by omega) (by omega)

end Domino.Motif.PageCells.Strip13
