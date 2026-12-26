module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 20. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip20
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_9_1910 : sweep Data.Quotes.all Data.Shards.Partners 9 1910 20 = true := by decide +kernel
theorem part_9_1930 : sweep Data.Quotes.all Data.Shards.Partners 9 1930 20 = true := by decide +kernel
theorem part_9_1950 : sweep Data.Quotes.all Data.Shards.Partners 9 1950 20 = true := by decide +kernel
theorem part_9_1970 : sweep Data.Quotes.all Data.Shards.Partners 9 1970 20 = true := by decide +kernel
theorem part_9_1990 : sweep Data.Quotes.all Data.Shards.Partners 9 1990 20 = true := by decide +kernel
theorem part_9_2010 : sweep Data.Quotes.all Data.Shards.Partners 9 2010 20 = true := by decide +kernel
theorem part_9_2030 : sweep Data.Quotes.all Data.Shards.Partners 9 2030 20 = true := by decide +kernel
theorem part_9_2050 : sweep Data.Quotes.all Data.Shards.Partners 9 2050 20 = true := by decide +kernel
theorem part_9_2070 : sweep Data.Quotes.all Data.Shards.Partners 9 2070 20 = true := by decide +kernel
theorem part_9_2090 : sweep Data.Quotes.all Data.Shards.Partners 9 2090 20 = true := by decide +kernel
theorem part_9_2110 : sweep Data.Quotes.all Data.Shards.Partners 9 2110 20 = true := by decide +kernel
theorem part_9_2130 : sweep Data.Quotes.all Data.Shards.Partners 9 2130 20 = true := by decide +kernel
theorem part_9_2150 : sweep Data.Quotes.all Data.Shards.Partners 9 2150 20 = true := by decide +kernel
theorem part_9_2170 : sweep Data.Quotes.all Data.Shards.Partners 9 2170 20 = true := by decide +kernel
theorem part_9_2190 : sweep Data.Quotes.all Data.Shards.Partners 9 2190 20 = true := by decide +kernel
theorem part_9_2210 : sweep Data.Quotes.all Data.Shards.Partners 9 2210 20 = true := by decide +kernel
theorem part_9_2230 : sweep Data.Quotes.all Data.Shards.Partners 9 2230 20 = true := by decide +kernel
theorem part_9_2250 : sweep Data.Quotes.all Data.Shards.Partners 9 2250 20 = true := by decide +kernel
theorem part_9_2270 : sweep Data.Quotes.all Data.Shards.Partners 9 2270 20 = true := by decide +kernel
theorem part_9_2290 : sweep Data.Quotes.all Data.Shards.Partners 9 2290 20 = true := by decide +kernel
theorem part_9_2310 : sweep Data.Quotes.all Data.Shards.Partners 9 2310 20 = true := by decide +kernel
theorem part_9_2330 : sweep Data.Quotes.all Data.Shards.Partners 9 2330 20 = true := by decide +kernel
theorem part_9_2350 : sweep Data.Quotes.all Data.Shards.Partners 9 2350 20 = true := by decide +kernel
theorem part_9_2370 : sweep Data.Quotes.all Data.Shards.Partners 9 2370 20 = true := by decide +kernel
theorem part_9_2390 : sweep Data.Quotes.all Data.Shards.Partners 9 2390 10 = true := by decide +kernel
/-- Partner page 9 in the rows 1910 to 2399. -/
theorem at_9_1910 {i : ℕ} (a : 1910 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 9 = true :=
  if h : i < 1930 then sweep_get part_9_1910 (by omega) (by omega)
  else if h : i < 1950 then sweep_get part_9_1930 (by omega) (by omega)
  else if h : i < 1970 then sweep_get part_9_1950 (by omega) (by omega)
  else if h : i < 1990 then sweep_get part_9_1970 (by omega) (by omega)
  else if h : i < 2010 then sweep_get part_9_1990 (by omega) (by omega)
  else if h : i < 2030 then sweep_get part_9_2010 (by omega) (by omega)
  else if h : i < 2050 then sweep_get part_9_2030 (by omega) (by omega)
  else if h : i < 2070 then sweep_get part_9_2050 (by omega) (by omega)
  else if h : i < 2090 then sweep_get part_9_2070 (by omega) (by omega)
  else if h : i < 2110 then sweep_get part_9_2090 (by omega) (by omega)
  else if h : i < 2130 then sweep_get part_9_2110 (by omega) (by omega)
  else if h : i < 2150 then sweep_get part_9_2130 (by omega) (by omega)
  else if h : i < 2170 then sweep_get part_9_2150 (by omega) (by omega)
  else if h : i < 2190 then sweep_get part_9_2170 (by omega) (by omega)
  else if h : i < 2210 then sweep_get part_9_2190 (by omega) (by omega)
  else if h : i < 2230 then sweep_get part_9_2210 (by omega) (by omega)
  else if h : i < 2250 then sweep_get part_9_2230 (by omega) (by omega)
  else if h : i < 2270 then sweep_get part_9_2250 (by omega) (by omega)
  else if h : i < 2290 then sweep_get part_9_2270 (by omega) (by omega)
  else if h : i < 2310 then sweep_get part_9_2290 (by omega) (by omega)
  else if h : i < 2330 then sweep_get part_9_2310 (by omega) (by omega)
  else if h : i < 2350 then sweep_get part_9_2330 (by omega) (by omega)
  else if h : i < 2370 then sweep_get part_9_2350 (by omega) (by omega)
  else if h : i < 2390 then sweep_get part_9_2370 (by omega) (by omega)
  else sweep_get part_9_2390 (by omega) (by omega)

theorem part_10_703 : sweep Data.Quotes.all Data.Shards.Partners 10 703 20 = true := by decide +kernel
theorem part_10_723 : sweep Data.Quotes.all Data.Shards.Partners 10 723 20 = true := by decide +kernel
theorem part_10_743 : sweep Data.Quotes.all Data.Shards.Partners 10 743 20 = true := by decide +kernel
theorem part_10_763 : sweep Data.Quotes.all Data.Shards.Partners 10 763 20 = true := by decide +kernel
theorem part_10_783 : sweep Data.Quotes.all Data.Shards.Partners 10 783 20 = true := by decide +kernel
theorem part_10_803 : sweep Data.Quotes.all Data.Shards.Partners 10 803 20 = true := by decide +kernel
theorem part_10_823 : sweep Data.Quotes.all Data.Shards.Partners 10 823 20 = true := by decide +kernel
theorem part_10_843 : sweep Data.Quotes.all Data.Shards.Partners 10 843 20 = true := by decide +kernel
theorem part_10_863 : sweep Data.Quotes.all Data.Shards.Partners 10 863 20 = true := by decide +kernel
theorem part_10_883 : sweep Data.Quotes.all Data.Shards.Partners 10 883 20 = true := by decide +kernel
theorem part_10_903 : sweep Data.Quotes.all Data.Shards.Partners 10 903 20 = true := by decide +kernel
theorem part_10_923 : sweep Data.Quotes.all Data.Shards.Partners 10 923 20 = true := by decide +kernel
theorem part_10_943 : sweep Data.Quotes.all Data.Shards.Partners 10 943 20 = true := by decide +kernel
theorem part_10_963 : sweep Data.Quotes.all Data.Shards.Partners 10 963 20 = true := by decide +kernel
theorem part_10_983 : sweep Data.Quotes.all Data.Shards.Partners 10 983 20 = true := by decide +kernel
theorem part_10_1003 : sweep Data.Quotes.all Data.Shards.Partners 10 1003 20 = true := by decide +kernel
theorem part_10_1023 : sweep Data.Quotes.all Data.Shards.Partners 10 1023 20 = true := by decide +kernel
theorem part_10_1043 : sweep Data.Quotes.all Data.Shards.Partners 10 1043 20 = true := by decide +kernel
theorem part_10_1063 : sweep Data.Quotes.all Data.Shards.Partners 10 1063 20 = true := by decide +kernel
theorem part_10_1083 : sweep Data.Quotes.all Data.Shards.Partners 10 1083 20 = true := by decide +kernel
theorem part_10_1103 : sweep Data.Quotes.all Data.Shards.Partners 10 1103 20 = true := by decide +kernel
theorem part_10_1123 : sweep Data.Quotes.all Data.Shards.Partners 10 1123 20 = true := by decide +kernel
theorem part_10_1143 : sweep Data.Quotes.all Data.Shards.Partners 10 1143 20 = true := by decide +kernel
theorem part_10_1163 : sweep Data.Quotes.all Data.Shards.Partners 10 1163 20 = true := by decide +kernel
theorem part_10_1183 : sweep Data.Quotes.all Data.Shards.Partners 10 1183 20 = true := by decide +kernel
theorem part_10_1203 : sweep Data.Quotes.all Data.Shards.Partners 10 1203 10 = true := by decide +kernel
/-- Partner page 10 in the rows 703 to 1212. -/
theorem at_10_703 {i : ℕ} (a : 703 ≤ i) (b : i < 1213) :
    rowTest Data.Quotes.all Data.Shards.Partners i 10 = true :=
  if h : i < 723 then sweep_get part_10_703 (by omega) (by omega)
  else if h : i < 743 then sweep_get part_10_723 (by omega) (by omega)
  else if h : i < 763 then sweep_get part_10_743 (by omega) (by omega)
  else if h : i < 783 then sweep_get part_10_763 (by omega) (by omega)
  else if h : i < 803 then sweep_get part_10_783 (by omega) (by omega)
  else if h : i < 823 then sweep_get part_10_803 (by omega) (by omega)
  else if h : i < 843 then sweep_get part_10_823 (by omega) (by omega)
  else if h : i < 863 then sweep_get part_10_843 (by omega) (by omega)
  else if h : i < 883 then sweep_get part_10_863 (by omega) (by omega)
  else if h : i < 903 then sweep_get part_10_883 (by omega) (by omega)
  else if h : i < 923 then sweep_get part_10_903 (by omega) (by omega)
  else if h : i < 943 then sweep_get part_10_923 (by omega) (by omega)
  else if h : i < 963 then sweep_get part_10_943 (by omega) (by omega)
  else if h : i < 983 then sweep_get part_10_963 (by omega) (by omega)
  else if h : i < 1003 then sweep_get part_10_983 (by omega) (by omega)
  else if h : i < 1023 then sweep_get part_10_1003 (by omega) (by omega)
  else if h : i < 1043 then sweep_get part_10_1023 (by omega) (by omega)
  else if h : i < 1063 then sweep_get part_10_1043 (by omega) (by omega)
  else if h : i < 1083 then sweep_get part_10_1063 (by omega) (by omega)
  else if h : i < 1103 then sweep_get part_10_1083 (by omega) (by omega)
  else if h : i < 1123 then sweep_get part_10_1103 (by omega) (by omega)
  else if h : i < 1143 then sweep_get part_10_1123 (by omega) (by omega)
  else if h : i < 1163 then sweep_get part_10_1143 (by omega) (by omega)
  else if h : i < 1183 then sweep_get part_10_1163 (by omega) (by omega)
  else if h : i < 1203 then sweep_get part_10_1183 (by omega) (by omega)
  else sweep_get part_10_1203 (by omega) (by omega)

end Domino.Motif.PageCells.Strip20
