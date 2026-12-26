module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 36. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip36
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_21_1770 : sweep Data.Quotes.all Data.Shards.Partners 21 1770 20 = true := by decide +kernel
theorem part_21_1790 : sweep Data.Quotes.all Data.Shards.Partners 21 1790 20 = true := by decide +kernel
theorem part_21_1810 : sweep Data.Quotes.all Data.Shards.Partners 21 1810 20 = true := by decide +kernel
theorem part_21_1830 : sweep Data.Quotes.all Data.Shards.Partners 21 1830 20 = true := by decide +kernel
theorem part_21_1850 : sweep Data.Quotes.all Data.Shards.Partners 21 1850 20 = true := by decide +kernel
theorem part_21_1870 : sweep Data.Quotes.all Data.Shards.Partners 21 1870 20 = true := by decide +kernel
theorem part_21_1890 : sweep Data.Quotes.all Data.Shards.Partners 21 1890 20 = true := by decide +kernel
theorem part_21_1910 : sweep Data.Quotes.all Data.Shards.Partners 21 1910 20 = true := by decide +kernel
theorem part_21_1930 : sweep Data.Quotes.all Data.Shards.Partners 21 1930 20 = true := by decide +kernel
theorem part_21_1950 : sweep Data.Quotes.all Data.Shards.Partners 21 1950 20 = true := by decide +kernel
theorem part_21_1970 : sweep Data.Quotes.all Data.Shards.Partners 21 1970 20 = true := by decide +kernel
theorem part_21_1990 : sweep Data.Quotes.all Data.Shards.Partners 21 1990 20 = true := by decide +kernel
theorem part_21_2010 : sweep Data.Quotes.all Data.Shards.Partners 21 2010 20 = true := by decide +kernel
theorem part_21_2030 : sweep Data.Quotes.all Data.Shards.Partners 21 2030 20 = true := by decide +kernel
theorem part_21_2050 : sweep Data.Quotes.all Data.Shards.Partners 21 2050 20 = true := by decide +kernel
theorem part_21_2070 : sweep Data.Quotes.all Data.Shards.Partners 21 2070 20 = true := by decide +kernel
theorem part_21_2090 : sweep Data.Quotes.all Data.Shards.Partners 21 2090 20 = true := by decide +kernel
theorem part_21_2110 : sweep Data.Quotes.all Data.Shards.Partners 21 2110 20 = true := by decide +kernel
theorem part_21_2130 : sweep Data.Quotes.all Data.Shards.Partners 21 2130 20 = true := by decide +kernel
theorem part_21_2150 : sweep Data.Quotes.all Data.Shards.Partners 21 2150 20 = true := by decide +kernel
theorem part_21_2170 : sweep Data.Quotes.all Data.Shards.Partners 21 2170 20 = true := by decide +kernel
theorem part_21_2190 : sweep Data.Quotes.all Data.Shards.Partners 21 2190 20 = true := by decide +kernel
theorem part_21_2210 : sweep Data.Quotes.all Data.Shards.Partners 21 2210 20 = true := by decide +kernel
theorem part_21_2230 : sweep Data.Quotes.all Data.Shards.Partners 21 2230 20 = true := by decide +kernel
theorem part_21_2250 : sweep Data.Quotes.all Data.Shards.Partners 21 2250 20 = true := by decide +kernel
theorem part_21_2270 : sweep Data.Quotes.all Data.Shards.Partners 21 2270 20 = true := by decide +kernel
theorem part_21_2290 : sweep Data.Quotes.all Data.Shards.Partners 21 2290 20 = true := by decide +kernel
theorem part_21_2310 : sweep Data.Quotes.all Data.Shards.Partners 21 2310 20 = true := by decide +kernel
theorem part_21_2330 : sweep Data.Quotes.all Data.Shards.Partners 21 2330 20 = true := by decide +kernel
theorem part_21_2350 : sweep Data.Quotes.all Data.Shards.Partners 21 2350 20 = true := by decide +kernel
theorem part_21_2370 : sweep Data.Quotes.all Data.Shards.Partners 21 2370 20 = true := by decide +kernel
theorem part_21_2390 : sweep Data.Quotes.all Data.Shards.Partners 21 2390 10 = true := by decide +kernel
/-- Partner page 21 in the rows 1770 to 2399. -/
theorem at_21_1770 {i : ℕ} (a : 1770 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 21 = true :=
  if h : i < 1790 then sweep_get part_21_1770 (by omega) (by omega)
  else if h : i < 1810 then sweep_get part_21_1790 (by omega) (by omega)
  else if h : i < 1830 then sweep_get part_21_1810 (by omega) (by omega)
  else if h : i < 1850 then sweep_get part_21_1830 (by omega) (by omega)
  else if h : i < 1870 then sweep_get part_21_1850 (by omega) (by omega)
  else if h : i < 1890 then sweep_get part_21_1870 (by omega) (by omega)
  else if h : i < 1910 then sweep_get part_21_1890 (by omega) (by omega)
  else if h : i < 1930 then sweep_get part_21_1910 (by omega) (by omega)
  else if h : i < 1950 then sweep_get part_21_1930 (by omega) (by omega)
  else if h : i < 1970 then sweep_get part_21_1950 (by omega) (by omega)
  else if h : i < 1990 then sweep_get part_21_1970 (by omega) (by omega)
  else if h : i < 2010 then sweep_get part_21_1990 (by omega) (by omega)
  else if h : i < 2030 then sweep_get part_21_2010 (by omega) (by omega)
  else if h : i < 2050 then sweep_get part_21_2030 (by omega) (by omega)
  else if h : i < 2070 then sweep_get part_21_2050 (by omega) (by omega)
  else if h : i < 2090 then sweep_get part_21_2070 (by omega) (by omega)
  else if h : i < 2110 then sweep_get part_21_2090 (by omega) (by omega)
  else if h : i < 2130 then sweep_get part_21_2110 (by omega) (by omega)
  else if h : i < 2150 then sweep_get part_21_2130 (by omega) (by omega)
  else if h : i < 2170 then sweep_get part_21_2150 (by omega) (by omega)
  else if h : i < 2190 then sweep_get part_21_2170 (by omega) (by omega)
  else if h : i < 2210 then sweep_get part_21_2190 (by omega) (by omega)
  else if h : i < 2230 then sweep_get part_21_2210 (by omega) (by omega)
  else if h : i < 2250 then sweep_get part_21_2230 (by omega) (by omega)
  else if h : i < 2270 then sweep_get part_21_2250 (by omega) (by omega)
  else if h : i < 2290 then sweep_get part_21_2270 (by omega) (by omega)
  else if h : i < 2310 then sweep_get part_21_2290 (by omega) (by omega)
  else if h : i < 2330 then sweep_get part_21_2310 (by omega) (by omega)
  else if h : i < 2350 then sweep_get part_21_2330 (by omega) (by omega)
  else if h : i < 2370 then sweep_get part_21_2350 (by omega) (by omega)
  else if h : i < 2390 then sweep_get part_21_2370 (by omega) (by omega)
  else sweep_get part_21_2390 (by omega) (by omega)

theorem part_22_1471 : sweep Data.Quotes.all Data.Shards.Partners 22 1471 20 = true := by decide +kernel
theorem part_22_1491 : sweep Data.Quotes.all Data.Shards.Partners 22 1491 20 = true := by decide +kernel
theorem part_22_1511 : sweep Data.Quotes.all Data.Shards.Partners 22 1511 20 = true := by decide +kernel
theorem part_22_1531 : sweep Data.Quotes.all Data.Shards.Partners 22 1531 20 = true := by decide +kernel
theorem part_22_1551 : sweep Data.Quotes.all Data.Shards.Partners 22 1551 20 = true := by decide +kernel
theorem part_22_1571 : sweep Data.Quotes.all Data.Shards.Partners 22 1571 20 = true := by decide +kernel
theorem part_22_1591 : sweep Data.Quotes.all Data.Shards.Partners 22 1591 20 = true := by decide +kernel
theorem part_22_1611 : sweep Data.Quotes.all Data.Shards.Partners 22 1611 20 = true := by decide +kernel
theorem part_22_1631 : sweep Data.Quotes.all Data.Shards.Partners 22 1631 20 = true := by decide +kernel
theorem part_22_1651 : sweep Data.Quotes.all Data.Shards.Partners 22 1651 20 = true := by decide +kernel
theorem part_22_1671 : sweep Data.Quotes.all Data.Shards.Partners 22 1671 20 = true := by decide +kernel
theorem part_22_1691 : sweep Data.Quotes.all Data.Shards.Partners 22 1691 20 = true := by decide +kernel
theorem part_22_1711 : sweep Data.Quotes.all Data.Shards.Partners 22 1711 20 = true := by decide +kernel
theorem part_22_1731 : sweep Data.Quotes.all Data.Shards.Partners 22 1731 20 = true := by decide +kernel
theorem part_22_1751 : sweep Data.Quotes.all Data.Shards.Partners 22 1751 20 = true := by decide +kernel
theorem part_22_1771 : sweep Data.Quotes.all Data.Shards.Partners 22 1771 20 = true := by decide +kernel
theorem part_22_1791 : sweep Data.Quotes.all Data.Shards.Partners 22 1791 20 = true := by decide +kernel
theorem part_22_1811 : sweep Data.Quotes.all Data.Shards.Partners 22 1811 20 = true := by decide +kernel
theorem part_22_1831 : sweep Data.Quotes.all Data.Shards.Partners 22 1831 10 = true := by decide +kernel
/-- Partner page 22 in the rows 1471 to 1840. -/
theorem at_22_1471 {i : ℕ} (a : 1471 ≤ i) (b : i < 1841) :
    rowTest Data.Quotes.all Data.Shards.Partners i 22 = true :=
  if h : i < 1491 then sweep_get part_22_1471 (by omega) (by omega)
  else if h : i < 1511 then sweep_get part_22_1491 (by omega) (by omega)
  else if h : i < 1531 then sweep_get part_22_1511 (by omega) (by omega)
  else if h : i < 1551 then sweep_get part_22_1531 (by omega) (by omega)
  else if h : i < 1571 then sweep_get part_22_1551 (by omega) (by omega)
  else if h : i < 1591 then sweep_get part_22_1571 (by omega) (by omega)
  else if h : i < 1611 then sweep_get part_22_1591 (by omega) (by omega)
  else if h : i < 1631 then sweep_get part_22_1611 (by omega) (by omega)
  else if h : i < 1651 then sweep_get part_22_1631 (by omega) (by omega)
  else if h : i < 1671 then sweep_get part_22_1651 (by omega) (by omega)
  else if h : i < 1691 then sweep_get part_22_1671 (by omega) (by omega)
  else if h : i < 1711 then sweep_get part_22_1691 (by omega) (by omega)
  else if h : i < 1731 then sweep_get part_22_1711 (by omega) (by omega)
  else if h : i < 1751 then sweep_get part_22_1731 (by omega) (by omega)
  else if h : i < 1771 then sweep_get part_22_1751 (by omega) (by omega)
  else if h : i < 1791 then sweep_get part_22_1771 (by omega) (by omega)
  else if h : i < 1811 then sweep_get part_22_1791 (by omega) (by omega)
  else if h : i < 1831 then sweep_get part_22_1811 (by omega) (by omega)
  else sweep_get part_22_1831 (by omega) (by omega)

end Domino.Motif.PageCells.Strip36
