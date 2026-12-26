module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 11. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip11
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_4_2355 : sweep Data.Quotes.all Data.Shards.Partners 4 2355 20 = true := by decide +kernel
theorem part_4_2375 : sweep Data.Quotes.all Data.Shards.Partners 4 2375 20 = true := by decide +kernel
theorem part_4_2395 : sweep Data.Quotes.all Data.Shards.Partners 4 2395 5 = true := by decide +kernel
/-- Partner page 4 in the rows 2355 to 2399. -/
theorem at_4_2355 {i : ℕ} (a : 2355 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 4 = true :=
  if h : i < 2375 then sweep_get part_4_2355 (by omega) (by omega)
  else if h : i < 2395 then sweep_get part_4_2375 (by omega) (by omega)
  else sweep_get part_4_2395 (by omega) (by omega)

theorem part_5_383 : sweep Data.Quotes.all Data.Shards.Partners 5 383 20 = true := by decide +kernel
theorem part_5_403 : sweep Data.Quotes.all Data.Shards.Partners 5 403 20 = true := by decide +kernel
theorem part_5_423 : sweep Data.Quotes.all Data.Shards.Partners 5 423 20 = true := by decide +kernel
theorem part_5_443 : sweep Data.Quotes.all Data.Shards.Partners 5 443 20 = true := by decide +kernel
theorem part_5_463 : sweep Data.Quotes.all Data.Shards.Partners 5 463 20 = true := by decide +kernel
theorem part_5_483 : sweep Data.Quotes.all Data.Shards.Partners 5 483 20 = true := by decide +kernel
theorem part_5_503 : sweep Data.Quotes.all Data.Shards.Partners 5 503 20 = true := by decide +kernel
theorem part_5_523 : sweep Data.Quotes.all Data.Shards.Partners 5 523 20 = true := by decide +kernel
theorem part_5_543 : sweep Data.Quotes.all Data.Shards.Partners 5 543 20 = true := by decide +kernel
theorem part_5_563 : sweep Data.Quotes.all Data.Shards.Partners 5 563 20 = true := by decide +kernel
theorem part_5_583 : sweep Data.Quotes.all Data.Shards.Partners 5 583 20 = true := by decide +kernel
theorem part_5_603 : sweep Data.Quotes.all Data.Shards.Partners 5 603 20 = true := by decide +kernel
theorem part_5_623 : sweep Data.Quotes.all Data.Shards.Partners 5 623 20 = true := by decide +kernel
theorem part_5_643 : sweep Data.Quotes.all Data.Shards.Partners 5 643 20 = true := by decide +kernel
theorem part_5_663 : sweep Data.Quotes.all Data.Shards.Partners 5 663 20 = true := by decide +kernel
theorem part_5_683 : sweep Data.Quotes.all Data.Shards.Partners 5 683 20 = true := by decide +kernel
theorem part_5_703 : sweep Data.Quotes.all Data.Shards.Partners 5 703 20 = true := by decide +kernel
theorem part_5_723 : sweep Data.Quotes.all Data.Shards.Partners 5 723 20 = true := by decide +kernel
theorem part_5_743 : sweep Data.Quotes.all Data.Shards.Partners 5 743 20 = true := by decide +kernel
theorem part_5_763 : sweep Data.Quotes.all Data.Shards.Partners 5 763 20 = true := by decide +kernel
theorem part_5_783 : sweep Data.Quotes.all Data.Shards.Partners 5 783 20 = true := by decide +kernel
theorem part_5_803 : sweep Data.Quotes.all Data.Shards.Partners 5 803 20 = true := by decide +kernel
theorem part_5_823 : sweep Data.Quotes.all Data.Shards.Partners 5 823 20 = true := by decide +kernel
theorem part_5_843 : sweep Data.Quotes.all Data.Shards.Partners 5 843 20 = true := by decide +kernel
theorem part_5_863 : sweep Data.Quotes.all Data.Shards.Partners 5 863 20 = true := by decide +kernel
theorem part_5_883 : sweep Data.Quotes.all Data.Shards.Partners 5 883 20 = true := by decide +kernel
theorem part_5_903 : sweep Data.Quotes.all Data.Shards.Partners 5 903 20 = true := by decide +kernel
theorem part_5_923 : sweep Data.Quotes.all Data.Shards.Partners 5 923 20 = true := by decide +kernel
theorem part_5_943 : sweep Data.Quotes.all Data.Shards.Partners 5 943 20 = true := by decide +kernel
theorem part_5_963 : sweep Data.Quotes.all Data.Shards.Partners 5 963 20 = true := by decide +kernel
theorem part_5_983 : sweep Data.Quotes.all Data.Shards.Partners 5 983 20 = true := by decide +kernel
theorem part_5_1003 : sweep Data.Quotes.all Data.Shards.Partners 5 1003 20 = true := by decide +kernel
theorem part_5_1023 : sweep Data.Quotes.all Data.Shards.Partners 5 1023 20 = true := by decide +kernel
theorem part_5_1043 : sweep Data.Quotes.all Data.Shards.Partners 5 1043 20 = true := by decide +kernel
theorem part_5_1063 : sweep Data.Quotes.all Data.Shards.Partners 5 1063 20 = true := by decide +kernel
theorem part_5_1083 : sweep Data.Quotes.all Data.Shards.Partners 5 1083 20 = true := by decide +kernel
theorem part_5_1103 : sweep Data.Quotes.all Data.Shards.Partners 5 1103 20 = true := by decide +kernel
theorem part_5_1123 : sweep Data.Quotes.all Data.Shards.Partners 5 1123 20 = true := by decide +kernel
theorem part_5_1143 : sweep Data.Quotes.all Data.Shards.Partners 5 1143 20 = true := by decide +kernel
theorem part_5_1163 : sweep Data.Quotes.all Data.Shards.Partners 5 1163 20 = true := by decide +kernel
theorem part_5_1183 : sweep Data.Quotes.all Data.Shards.Partners 5 1183 20 = true := by decide +kernel
theorem part_5_1203 : sweep Data.Quotes.all Data.Shards.Partners 5 1203 20 = true := by decide +kernel
theorem part_5_1223 : sweep Data.Quotes.all Data.Shards.Partners 5 1223 20 = true := by decide +kernel
theorem part_5_1243 : sweep Data.Quotes.all Data.Shards.Partners 5 1243 20 = true := by decide +kernel
theorem part_5_1263 : sweep Data.Quotes.all Data.Shards.Partners 5 1263 20 = true := by decide +kernel
theorem part_5_1283 : sweep Data.Quotes.all Data.Shards.Partners 5 1283 20 = true := by decide +kernel
theorem part_5_1303 : sweep Data.Quotes.all Data.Shards.Partners 5 1303 20 = true := by decide +kernel
theorem part_5_1323 : sweep Data.Quotes.all Data.Shards.Partners 5 1323 15 = true := by decide +kernel
/-- Partner page 5 in the rows 383 to 1337. -/
theorem at_5_383 {i : ℕ} (a : 383 ≤ i) (b : i < 1338) :
    rowTest Data.Quotes.all Data.Shards.Partners i 5 = true :=
  if h : i < 403 then sweep_get part_5_383 (by omega) (by omega)
  else if h : i < 423 then sweep_get part_5_403 (by omega) (by omega)
  else if h : i < 443 then sweep_get part_5_423 (by omega) (by omega)
  else if h : i < 463 then sweep_get part_5_443 (by omega) (by omega)
  else if h : i < 483 then sweep_get part_5_463 (by omega) (by omega)
  else if h : i < 503 then sweep_get part_5_483 (by omega) (by omega)
  else if h : i < 523 then sweep_get part_5_503 (by omega) (by omega)
  else if h : i < 543 then sweep_get part_5_523 (by omega) (by omega)
  else if h : i < 563 then sweep_get part_5_543 (by omega) (by omega)
  else if h : i < 583 then sweep_get part_5_563 (by omega) (by omega)
  else if h : i < 603 then sweep_get part_5_583 (by omega) (by omega)
  else if h : i < 623 then sweep_get part_5_603 (by omega) (by omega)
  else if h : i < 643 then sweep_get part_5_623 (by omega) (by omega)
  else if h : i < 663 then sweep_get part_5_643 (by omega) (by omega)
  else if h : i < 683 then sweep_get part_5_663 (by omega) (by omega)
  else if h : i < 703 then sweep_get part_5_683 (by omega) (by omega)
  else if h : i < 723 then sweep_get part_5_703 (by omega) (by omega)
  else if h : i < 743 then sweep_get part_5_723 (by omega) (by omega)
  else if h : i < 763 then sweep_get part_5_743 (by omega) (by omega)
  else if h : i < 783 then sweep_get part_5_763 (by omega) (by omega)
  else if h : i < 803 then sweep_get part_5_783 (by omega) (by omega)
  else if h : i < 823 then sweep_get part_5_803 (by omega) (by omega)
  else if h : i < 843 then sweep_get part_5_823 (by omega) (by omega)
  else if h : i < 863 then sweep_get part_5_843 (by omega) (by omega)
  else if h : i < 883 then sweep_get part_5_863 (by omega) (by omega)
  else if h : i < 903 then sweep_get part_5_883 (by omega) (by omega)
  else if h : i < 923 then sweep_get part_5_903 (by omega) (by omega)
  else if h : i < 943 then sweep_get part_5_923 (by omega) (by omega)
  else if h : i < 963 then sweep_get part_5_943 (by omega) (by omega)
  else if h : i < 983 then sweep_get part_5_963 (by omega) (by omega)
  else if h : i < 1003 then sweep_get part_5_983 (by omega) (by omega)
  else if h : i < 1023 then sweep_get part_5_1003 (by omega) (by omega)
  else if h : i < 1043 then sweep_get part_5_1023 (by omega) (by omega)
  else if h : i < 1063 then sweep_get part_5_1043 (by omega) (by omega)
  else if h : i < 1083 then sweep_get part_5_1063 (by omega) (by omega)
  else if h : i < 1103 then sweep_get part_5_1083 (by omega) (by omega)
  else if h : i < 1123 then sweep_get part_5_1103 (by omega) (by omega)
  else if h : i < 1143 then sweep_get part_5_1123 (by omega) (by omega)
  else if h : i < 1163 then sweep_get part_5_1143 (by omega) (by omega)
  else if h : i < 1183 then sweep_get part_5_1163 (by omega) (by omega)
  else if h : i < 1203 then sweep_get part_5_1183 (by omega) (by omega)
  else if h : i < 1223 then sweep_get part_5_1203 (by omega) (by omega)
  else if h : i < 1243 then sweep_get part_5_1223 (by omega) (by omega)
  else if h : i < 1263 then sweep_get part_5_1243 (by omega) (by omega)
  else if h : i < 1283 then sweep_get part_5_1263 (by omega) (by omega)
  else if h : i < 1303 then sweep_get part_5_1283 (by omega) (by omega)
  else if h : i < 1323 then sweep_get part_5_1303 (by omega) (by omega)
  else sweep_get part_5_1323 (by omega) (by omega)

end Domino.Motif.PageCells.Strip11
