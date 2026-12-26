module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 23. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip23
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_11_1580 : sweep Data.Quotes.all Data.Shards.Partners 11 1580 20 = true := by decide +kernel
theorem part_11_1600 : sweep Data.Quotes.all Data.Shards.Partners 11 1600 20 = true := by decide +kernel
theorem part_11_1620 : sweep Data.Quotes.all Data.Shards.Partners 11 1620 20 = true := by decide +kernel
theorem part_11_1640 : sweep Data.Quotes.all Data.Shards.Partners 11 1640 20 = true := by decide +kernel
theorem part_11_1660 : sweep Data.Quotes.all Data.Shards.Partners 11 1660 20 = true := by decide +kernel
theorem part_11_1680 : sweep Data.Quotes.all Data.Shards.Partners 11 1680 20 = true := by decide +kernel
theorem part_11_1700 : sweep Data.Quotes.all Data.Shards.Partners 11 1700 20 = true := by decide +kernel
theorem part_11_1720 : sweep Data.Quotes.all Data.Shards.Partners 11 1720 20 = true := by decide +kernel
theorem part_11_1740 : sweep Data.Quotes.all Data.Shards.Partners 11 1740 20 = true := by decide +kernel
theorem part_11_1760 : sweep Data.Quotes.all Data.Shards.Partners 11 1760 20 = true := by decide +kernel
theorem part_11_1780 : sweep Data.Quotes.all Data.Shards.Partners 11 1780 20 = true := by decide +kernel
theorem part_11_1800 : sweep Data.Quotes.all Data.Shards.Partners 11 1800 20 = true := by decide +kernel
theorem part_11_1820 : sweep Data.Quotes.all Data.Shards.Partners 11 1820 20 = true := by decide +kernel
theorem part_11_1840 : sweep Data.Quotes.all Data.Shards.Partners 11 1840 20 = true := by decide +kernel
theorem part_11_1860 : sweep Data.Quotes.all Data.Shards.Partners 11 1860 20 = true := by decide +kernel
theorem part_11_1880 : sweep Data.Quotes.all Data.Shards.Partners 11 1880 20 = true := by decide +kernel
theorem part_11_1900 : sweep Data.Quotes.all Data.Shards.Partners 11 1900 20 = true := by decide +kernel
theorem part_11_1920 : sweep Data.Quotes.all Data.Shards.Partners 11 1920 20 = true := by decide +kernel
theorem part_11_1940 : sweep Data.Quotes.all Data.Shards.Partners 11 1940 20 = true := by decide +kernel
theorem part_11_1960 : sweep Data.Quotes.all Data.Shards.Partners 11 1960 20 = true := by decide +kernel
theorem part_11_1980 : sweep Data.Quotes.all Data.Shards.Partners 11 1980 20 = true := by decide +kernel
theorem part_11_2000 : sweep Data.Quotes.all Data.Shards.Partners 11 2000 20 = true := by decide +kernel
theorem part_11_2020 : sweep Data.Quotes.all Data.Shards.Partners 11 2020 20 = true := by decide +kernel
theorem part_11_2040 : sweep Data.Quotes.all Data.Shards.Partners 11 2040 20 = true := by decide +kernel
theorem part_11_2060 : sweep Data.Quotes.all Data.Shards.Partners 11 2060 20 = true := by decide +kernel
theorem part_11_2080 : sweep Data.Quotes.all Data.Shards.Partners 11 2080 20 = true := by decide +kernel
theorem part_11_2100 : sweep Data.Quotes.all Data.Shards.Partners 11 2100 20 = true := by decide +kernel
theorem part_11_2120 : sweep Data.Quotes.all Data.Shards.Partners 11 2120 20 = true := by decide +kernel
theorem part_11_2140 : sweep Data.Quotes.all Data.Shards.Partners 11 2140 20 = true := by decide +kernel
theorem part_11_2160 : sweep Data.Quotes.all Data.Shards.Partners 11 2160 20 = true := by decide +kernel
theorem part_11_2180 : sweep Data.Quotes.all Data.Shards.Partners 11 2180 20 = true := by decide +kernel
theorem part_11_2200 : sweep Data.Quotes.all Data.Shards.Partners 11 2200 20 = true := by decide +kernel
theorem part_11_2220 : sweep Data.Quotes.all Data.Shards.Partners 11 2220 20 = true := by decide +kernel
theorem part_11_2240 : sweep Data.Quotes.all Data.Shards.Partners 11 2240 20 = true := by decide +kernel
theorem part_11_2260 : sweep Data.Quotes.all Data.Shards.Partners 11 2260 20 = true := by decide +kernel
theorem part_11_2280 : sweep Data.Quotes.all Data.Shards.Partners 11 2280 20 = true := by decide +kernel
theorem part_11_2300 : sweep Data.Quotes.all Data.Shards.Partners 11 2300 20 = true := by decide +kernel
theorem part_11_2320 : sweep Data.Quotes.all Data.Shards.Partners 11 2320 20 = true := by decide +kernel
theorem part_11_2340 : sweep Data.Quotes.all Data.Shards.Partners 11 2340 20 = true := by decide +kernel
theorem part_11_2360 : sweep Data.Quotes.all Data.Shards.Partners 11 2360 20 = true := by decide +kernel
theorem part_11_2380 : sweep Data.Quotes.all Data.Shards.Partners 11 2380 20 = true := by decide +kernel
/-- Partner page 11 in the rows 1580 to 2399. -/
theorem at_11_1580 {i : ℕ} (a : 1580 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 11 = true :=
  if h : i < 1600 then sweep_get part_11_1580 (by omega) (by omega)
  else if h : i < 1620 then sweep_get part_11_1600 (by omega) (by omega)
  else if h : i < 1640 then sweep_get part_11_1620 (by omega) (by omega)
  else if h : i < 1660 then sweep_get part_11_1640 (by omega) (by omega)
  else if h : i < 1680 then sweep_get part_11_1660 (by omega) (by omega)
  else if h : i < 1700 then sweep_get part_11_1680 (by omega) (by omega)
  else if h : i < 1720 then sweep_get part_11_1700 (by omega) (by omega)
  else if h : i < 1740 then sweep_get part_11_1720 (by omega) (by omega)
  else if h : i < 1760 then sweep_get part_11_1740 (by omega) (by omega)
  else if h : i < 1780 then sweep_get part_11_1760 (by omega) (by omega)
  else if h : i < 1800 then sweep_get part_11_1780 (by omega) (by omega)
  else if h : i < 1820 then sweep_get part_11_1800 (by omega) (by omega)
  else if h : i < 1840 then sweep_get part_11_1820 (by omega) (by omega)
  else if h : i < 1860 then sweep_get part_11_1840 (by omega) (by omega)
  else if h : i < 1880 then sweep_get part_11_1860 (by omega) (by omega)
  else if h : i < 1900 then sweep_get part_11_1880 (by omega) (by omega)
  else if h : i < 1920 then sweep_get part_11_1900 (by omega) (by omega)
  else if h : i < 1940 then sweep_get part_11_1920 (by omega) (by omega)
  else if h : i < 1960 then sweep_get part_11_1940 (by omega) (by omega)
  else if h : i < 1980 then sweep_get part_11_1960 (by omega) (by omega)
  else if h : i < 2000 then sweep_get part_11_1980 (by omega) (by omega)
  else if h : i < 2020 then sweep_get part_11_2000 (by omega) (by omega)
  else if h : i < 2040 then sweep_get part_11_2020 (by omega) (by omega)
  else if h : i < 2060 then sweep_get part_11_2040 (by omega) (by omega)
  else if h : i < 2080 then sweep_get part_11_2060 (by omega) (by omega)
  else if h : i < 2100 then sweep_get part_11_2080 (by omega) (by omega)
  else if h : i < 2120 then sweep_get part_11_2100 (by omega) (by omega)
  else if h : i < 2140 then sweep_get part_11_2120 (by omega) (by omega)
  else if h : i < 2160 then sweep_get part_11_2140 (by omega) (by omega)
  else if h : i < 2180 then sweep_get part_11_2160 (by omega) (by omega)
  else if h : i < 2200 then sweep_get part_11_2180 (by omega) (by omega)
  else if h : i < 2220 then sweep_get part_11_2200 (by omega) (by omega)
  else if h : i < 2240 then sweep_get part_11_2220 (by omega) (by omega)
  else if h : i < 2260 then sweep_get part_11_2240 (by omega) (by omega)
  else if h : i < 2280 then sweep_get part_11_2260 (by omega) (by omega)
  else if h : i < 2300 then sweep_get part_11_2280 (by omega) (by omega)
  else if h : i < 2320 then sweep_get part_11_2300 (by omega) (by omega)
  else if h : i < 2340 then sweep_get part_11_2320 (by omega) (by omega)
  else if h : i < 2360 then sweep_get part_11_2340 (by omega) (by omega)
  else if h : i < 2380 then sweep_get part_11_2360 (by omega) (by omega)
  else sweep_get part_11_2380 (by omega) (by omega)

theorem part_12_831 : sweep Data.Quotes.all Data.Shards.Partners 12 831 20 = true := by decide +kernel
theorem part_12_851 : sweep Data.Quotes.all Data.Shards.Partners 12 851 20 = true := by decide +kernel
theorem part_12_871 : sweep Data.Quotes.all Data.Shards.Partners 12 871 20 = true := by decide +kernel
theorem part_12_891 : sweep Data.Quotes.all Data.Shards.Partners 12 891 20 = true := by decide +kernel
theorem part_12_911 : sweep Data.Quotes.all Data.Shards.Partners 12 911 20 = true := by decide +kernel
theorem part_12_931 : sweep Data.Quotes.all Data.Shards.Partners 12 931 20 = true := by decide +kernel
theorem part_12_951 : sweep Data.Quotes.all Data.Shards.Partners 12 951 20 = true := by decide +kernel
theorem part_12_971 : sweep Data.Quotes.all Data.Shards.Partners 12 971 20 = true := by decide +kernel
theorem part_12_991 : sweep Data.Quotes.all Data.Shards.Partners 12 991 20 = true := by decide +kernel
/-- Partner page 12 in the rows 831 to 1010. -/
theorem at_12_831 {i : ℕ} (a : 831 ≤ i) (b : i < 1011) :
    rowTest Data.Quotes.all Data.Shards.Partners i 12 = true :=
  if h : i < 851 then sweep_get part_12_831 (by omega) (by omega)
  else if h : i < 871 then sweep_get part_12_851 (by omega) (by omega)
  else if h : i < 891 then sweep_get part_12_871 (by omega) (by omega)
  else if h : i < 911 then sweep_get part_12_891 (by omega) (by omega)
  else if h : i < 931 then sweep_get part_12_911 (by omega) (by omega)
  else if h : i < 951 then sweep_get part_12_931 (by omega) (by omega)
  else if h : i < 971 then sweep_get part_12_951 (by omega) (by omega)
  else if h : i < 991 then sweep_get part_12_971 (by omega) (by omega)
  else sweep_get part_12_991 (by omega) (by omega)

end Domino.Motif.PageCells.Strip23
