module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 15. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip15
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_6_2385 : sweep Data.Quotes.all Data.Shards.Partners 6 2385 15 = true := by decide +kernel
/-- Partner page 6 in the rows 2385 to 2399. -/
theorem at_6_2385 {i : ℕ} (a : 2385 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 6 = true :=
  sweep_get part_6_2385 (by omega) (by omega)

theorem part_7_511 : sweep Data.Quotes.all Data.Shards.Partners 7 511 20 = true := by decide +kernel
theorem part_7_531 : sweep Data.Quotes.all Data.Shards.Partners 7 531 20 = true := by decide +kernel
theorem part_7_551 : sweep Data.Quotes.all Data.Shards.Partners 7 551 20 = true := by decide +kernel
theorem part_7_571 : sweep Data.Quotes.all Data.Shards.Partners 7 571 20 = true := by decide +kernel
theorem part_7_591 : sweep Data.Quotes.all Data.Shards.Partners 7 591 20 = true := by decide +kernel
theorem part_7_611 : sweep Data.Quotes.all Data.Shards.Partners 7 611 20 = true := by decide +kernel
theorem part_7_631 : sweep Data.Quotes.all Data.Shards.Partners 7 631 20 = true := by decide +kernel
theorem part_7_651 : sweep Data.Quotes.all Data.Shards.Partners 7 651 20 = true := by decide +kernel
theorem part_7_671 : sweep Data.Quotes.all Data.Shards.Partners 7 671 20 = true := by decide +kernel
theorem part_7_691 : sweep Data.Quotes.all Data.Shards.Partners 7 691 20 = true := by decide +kernel
theorem part_7_711 : sweep Data.Quotes.all Data.Shards.Partners 7 711 20 = true := by decide +kernel
theorem part_7_731 : sweep Data.Quotes.all Data.Shards.Partners 7 731 20 = true := by decide +kernel
theorem part_7_751 : sweep Data.Quotes.all Data.Shards.Partners 7 751 20 = true := by decide +kernel
theorem part_7_771 : sweep Data.Quotes.all Data.Shards.Partners 7 771 20 = true := by decide +kernel
theorem part_7_791 : sweep Data.Quotes.all Data.Shards.Partners 7 791 20 = true := by decide +kernel
theorem part_7_811 : sweep Data.Quotes.all Data.Shards.Partners 7 811 20 = true := by decide +kernel
theorem part_7_831 : sweep Data.Quotes.all Data.Shards.Partners 7 831 20 = true := by decide +kernel
theorem part_7_851 : sweep Data.Quotes.all Data.Shards.Partners 7 851 20 = true := by decide +kernel
theorem part_7_871 : sweep Data.Quotes.all Data.Shards.Partners 7 871 20 = true := by decide +kernel
theorem part_7_891 : sweep Data.Quotes.all Data.Shards.Partners 7 891 20 = true := by decide +kernel
theorem part_7_911 : sweep Data.Quotes.all Data.Shards.Partners 7 911 20 = true := by decide +kernel
theorem part_7_931 : sweep Data.Quotes.all Data.Shards.Partners 7 931 20 = true := by decide +kernel
theorem part_7_951 : sweep Data.Quotes.all Data.Shards.Partners 7 951 20 = true := by decide +kernel
theorem part_7_971 : sweep Data.Quotes.all Data.Shards.Partners 7 971 20 = true := by decide +kernel
theorem part_7_991 : sweep Data.Quotes.all Data.Shards.Partners 7 991 20 = true := by decide +kernel
theorem part_7_1011 : sweep Data.Quotes.all Data.Shards.Partners 7 1011 20 = true := by decide +kernel
theorem part_7_1031 : sweep Data.Quotes.all Data.Shards.Partners 7 1031 20 = true := by decide +kernel
theorem part_7_1051 : sweep Data.Quotes.all Data.Shards.Partners 7 1051 20 = true := by decide +kernel
theorem part_7_1071 : sweep Data.Quotes.all Data.Shards.Partners 7 1071 20 = true := by decide +kernel
theorem part_7_1091 : sweep Data.Quotes.all Data.Shards.Partners 7 1091 20 = true := by decide +kernel
theorem part_7_1111 : sweep Data.Quotes.all Data.Shards.Partners 7 1111 20 = true := by decide +kernel
theorem part_7_1131 : sweep Data.Quotes.all Data.Shards.Partners 7 1131 20 = true := by decide +kernel
theorem part_7_1151 : sweep Data.Quotes.all Data.Shards.Partners 7 1151 20 = true := by decide +kernel
theorem part_7_1171 : sweep Data.Quotes.all Data.Shards.Partners 7 1171 20 = true := by decide +kernel
theorem part_7_1191 : sweep Data.Quotes.all Data.Shards.Partners 7 1191 20 = true := by decide +kernel
theorem part_7_1211 : sweep Data.Quotes.all Data.Shards.Partners 7 1211 20 = true := by decide +kernel
theorem part_7_1231 : sweep Data.Quotes.all Data.Shards.Partners 7 1231 20 = true := by decide +kernel
theorem part_7_1251 : sweep Data.Quotes.all Data.Shards.Partners 7 1251 20 = true := by decide +kernel
theorem part_7_1271 : sweep Data.Quotes.all Data.Shards.Partners 7 1271 20 = true := by decide +kernel
theorem part_7_1291 : sweep Data.Quotes.all Data.Shards.Partners 7 1291 20 = true := by decide +kernel
theorem part_7_1311 : sweep Data.Quotes.all Data.Shards.Partners 7 1311 20 = true := by decide +kernel
theorem part_7_1331 : sweep Data.Quotes.all Data.Shards.Partners 7 1331 20 = true := by decide +kernel
theorem part_7_1351 : sweep Data.Quotes.all Data.Shards.Partners 7 1351 20 = true := by decide +kernel
theorem part_7_1371 : sweep Data.Quotes.all Data.Shards.Partners 7 1371 20 = true := by decide +kernel
theorem part_7_1391 : sweep Data.Quotes.all Data.Shards.Partners 7 1391 20 = true := by decide +kernel
theorem part_7_1411 : sweep Data.Quotes.all Data.Shards.Partners 7 1411 20 = true := by decide +kernel
theorem part_7_1431 : sweep Data.Quotes.all Data.Shards.Partners 7 1431 20 = true := by decide +kernel
theorem part_7_1451 : sweep Data.Quotes.all Data.Shards.Partners 7 1451 20 = true := by decide +kernel
theorem part_7_1471 : sweep Data.Quotes.all Data.Shards.Partners 7 1471 20 = true := by decide +kernel
theorem part_7_1491 : sweep Data.Quotes.all Data.Shards.Partners 7 1491 5 = true := by decide +kernel
/-- Partner page 7 in the rows 511 to 1495. -/
theorem at_7_511 {i : ℕ} (a : 511 ≤ i) (b : i < 1496) :
    rowTest Data.Quotes.all Data.Shards.Partners i 7 = true :=
  if h : i < 531 then sweep_get part_7_511 (by omega) (by omega)
  else if h : i < 551 then sweep_get part_7_531 (by omega) (by omega)
  else if h : i < 571 then sweep_get part_7_551 (by omega) (by omega)
  else if h : i < 591 then sweep_get part_7_571 (by omega) (by omega)
  else if h : i < 611 then sweep_get part_7_591 (by omega) (by omega)
  else if h : i < 631 then sweep_get part_7_611 (by omega) (by omega)
  else if h : i < 651 then sweep_get part_7_631 (by omega) (by omega)
  else if h : i < 671 then sweep_get part_7_651 (by omega) (by omega)
  else if h : i < 691 then sweep_get part_7_671 (by omega) (by omega)
  else if h : i < 711 then sweep_get part_7_691 (by omega) (by omega)
  else if h : i < 731 then sweep_get part_7_711 (by omega) (by omega)
  else if h : i < 751 then sweep_get part_7_731 (by omega) (by omega)
  else if h : i < 771 then sweep_get part_7_751 (by omega) (by omega)
  else if h : i < 791 then sweep_get part_7_771 (by omega) (by omega)
  else if h : i < 811 then sweep_get part_7_791 (by omega) (by omega)
  else if h : i < 831 then sweep_get part_7_811 (by omega) (by omega)
  else if h : i < 851 then sweep_get part_7_831 (by omega) (by omega)
  else if h : i < 871 then sweep_get part_7_851 (by omega) (by omega)
  else if h : i < 891 then sweep_get part_7_871 (by omega) (by omega)
  else if h : i < 911 then sweep_get part_7_891 (by omega) (by omega)
  else if h : i < 931 then sweep_get part_7_911 (by omega) (by omega)
  else if h : i < 951 then sweep_get part_7_931 (by omega) (by omega)
  else if h : i < 971 then sweep_get part_7_951 (by omega) (by omega)
  else if h : i < 991 then sweep_get part_7_971 (by omega) (by omega)
  else if h : i < 1011 then sweep_get part_7_991 (by omega) (by omega)
  else if h : i < 1031 then sweep_get part_7_1011 (by omega) (by omega)
  else if h : i < 1051 then sweep_get part_7_1031 (by omega) (by omega)
  else if h : i < 1071 then sweep_get part_7_1051 (by omega) (by omega)
  else if h : i < 1091 then sweep_get part_7_1071 (by omega) (by omega)
  else if h : i < 1111 then sweep_get part_7_1091 (by omega) (by omega)
  else if h : i < 1131 then sweep_get part_7_1111 (by omega) (by omega)
  else if h : i < 1151 then sweep_get part_7_1131 (by omega) (by omega)
  else if h : i < 1171 then sweep_get part_7_1151 (by omega) (by omega)
  else if h : i < 1191 then sweep_get part_7_1171 (by omega) (by omega)
  else if h : i < 1211 then sweep_get part_7_1191 (by omega) (by omega)
  else if h : i < 1231 then sweep_get part_7_1211 (by omega) (by omega)
  else if h : i < 1251 then sweep_get part_7_1231 (by omega) (by omega)
  else if h : i < 1271 then sweep_get part_7_1251 (by omega) (by omega)
  else if h : i < 1291 then sweep_get part_7_1271 (by omega) (by omega)
  else if h : i < 1311 then sweep_get part_7_1291 (by omega) (by omega)
  else if h : i < 1331 then sweep_get part_7_1311 (by omega) (by omega)
  else if h : i < 1351 then sweep_get part_7_1331 (by omega) (by omega)
  else if h : i < 1371 then sweep_get part_7_1351 (by omega) (by omega)
  else if h : i < 1391 then sweep_get part_7_1371 (by omega) (by omega)
  else if h : i < 1411 then sweep_get part_7_1391 (by omega) (by omega)
  else if h : i < 1431 then sweep_get part_7_1411 (by omega) (by omega)
  else if h : i < 1451 then sweep_get part_7_1431 (by omega) (by omega)
  else if h : i < 1471 then sweep_get part_7_1451 (by omega) (by omega)
  else if h : i < 1491 then sweep_get part_7_1471 (by omega) (by omega)
  else sweep_get part_7_1491 (by omega) (by omega)

end Domino.Motif.PageCells.Strip15
