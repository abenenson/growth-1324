module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 31. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip31
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_16_2375 : sweep Data.Quotes.all Data.Shards.Partners 16 2375 20 = true := by decide +kernel
theorem part_16_2395 : sweep Data.Quotes.all Data.Shards.Partners 16 2395 5 = true := by decide +kernel
/-- Partner page 16 in the rows 2375 to 2399. -/
theorem at_16_2375 {i : ℕ} (a : 2375 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 16 = true :=
  if h : i < 2395 then sweep_get part_16_2375 (by omega) (by omega)
  else sweep_get part_16_2395 (by omega) (by omega)

theorem part_17_1151 : sweep Data.Quotes.all Data.Shards.Partners 17 1151 20 = true := by decide +kernel
theorem part_17_1171 : sweep Data.Quotes.all Data.Shards.Partners 17 1171 20 = true := by decide +kernel
theorem part_17_1191 : sweep Data.Quotes.all Data.Shards.Partners 17 1191 20 = true := by decide +kernel
theorem part_17_1211 : sweep Data.Quotes.all Data.Shards.Partners 17 1211 20 = true := by decide +kernel
theorem part_17_1231 : sweep Data.Quotes.all Data.Shards.Partners 17 1231 20 = true := by decide +kernel
theorem part_17_1251 : sweep Data.Quotes.all Data.Shards.Partners 17 1251 20 = true := by decide +kernel
theorem part_17_1271 : sweep Data.Quotes.all Data.Shards.Partners 17 1271 20 = true := by decide +kernel
theorem part_17_1291 : sweep Data.Quotes.all Data.Shards.Partners 17 1291 20 = true := by decide +kernel
theorem part_17_1311 : sweep Data.Quotes.all Data.Shards.Partners 17 1311 20 = true := by decide +kernel
theorem part_17_1331 : sweep Data.Quotes.all Data.Shards.Partners 17 1331 20 = true := by decide +kernel
theorem part_17_1351 : sweep Data.Quotes.all Data.Shards.Partners 17 1351 20 = true := by decide +kernel
theorem part_17_1371 : sweep Data.Quotes.all Data.Shards.Partners 17 1371 20 = true := by decide +kernel
theorem part_17_1391 : sweep Data.Quotes.all Data.Shards.Partners 17 1391 20 = true := by decide +kernel
theorem part_17_1411 : sweep Data.Quotes.all Data.Shards.Partners 17 1411 20 = true := by decide +kernel
theorem part_17_1431 : sweep Data.Quotes.all Data.Shards.Partners 17 1431 20 = true := by decide +kernel
theorem part_17_1451 : sweep Data.Quotes.all Data.Shards.Partners 17 1451 20 = true := by decide +kernel
theorem part_17_1471 : sweep Data.Quotes.all Data.Shards.Partners 17 1471 20 = true := by decide +kernel
theorem part_17_1491 : sweep Data.Quotes.all Data.Shards.Partners 17 1491 20 = true := by decide +kernel
theorem part_17_1511 : sweep Data.Quotes.all Data.Shards.Partners 17 1511 20 = true := by decide +kernel
theorem part_17_1531 : sweep Data.Quotes.all Data.Shards.Partners 17 1531 20 = true := by decide +kernel
theorem part_17_1551 : sweep Data.Quotes.all Data.Shards.Partners 17 1551 20 = true := by decide +kernel
theorem part_17_1571 : sweep Data.Quotes.all Data.Shards.Partners 17 1571 20 = true := by decide +kernel
theorem part_17_1591 : sweep Data.Quotes.all Data.Shards.Partners 17 1591 20 = true := by decide +kernel
theorem part_17_1611 : sweep Data.Quotes.all Data.Shards.Partners 17 1611 20 = true := by decide +kernel
theorem part_17_1631 : sweep Data.Quotes.all Data.Shards.Partners 17 1631 20 = true := by decide +kernel
theorem part_17_1651 : sweep Data.Quotes.all Data.Shards.Partners 17 1651 20 = true := by decide +kernel
theorem part_17_1671 : sweep Data.Quotes.all Data.Shards.Partners 17 1671 20 = true := by decide +kernel
theorem part_17_1691 : sweep Data.Quotes.all Data.Shards.Partners 17 1691 20 = true := by decide +kernel
theorem part_17_1711 : sweep Data.Quotes.all Data.Shards.Partners 17 1711 20 = true := by decide +kernel
theorem part_17_1731 : sweep Data.Quotes.all Data.Shards.Partners 17 1731 20 = true := by decide +kernel
theorem part_17_1751 : sweep Data.Quotes.all Data.Shards.Partners 17 1751 20 = true := by decide +kernel
theorem part_17_1771 : sweep Data.Quotes.all Data.Shards.Partners 17 1771 20 = true := by decide +kernel
theorem part_17_1791 : sweep Data.Quotes.all Data.Shards.Partners 17 1791 20 = true := by decide +kernel
theorem part_17_1811 : sweep Data.Quotes.all Data.Shards.Partners 17 1811 20 = true := by decide +kernel
theorem part_17_1831 : sweep Data.Quotes.all Data.Shards.Partners 17 1831 20 = true := by decide +kernel
theorem part_17_1851 : sweep Data.Quotes.all Data.Shards.Partners 17 1851 20 = true := by decide +kernel
theorem part_17_1871 : sweep Data.Quotes.all Data.Shards.Partners 17 1871 20 = true := by decide +kernel
theorem part_17_1891 : sweep Data.Quotes.all Data.Shards.Partners 17 1891 20 = true := by decide +kernel
theorem part_17_1911 : sweep Data.Quotes.all Data.Shards.Partners 17 1911 20 = true := by decide +kernel
theorem part_17_1931 : sweep Data.Quotes.all Data.Shards.Partners 17 1931 20 = true := by decide +kernel
theorem part_17_1951 : sweep Data.Quotes.all Data.Shards.Partners 17 1951 20 = true := by decide +kernel
theorem part_17_1971 : sweep Data.Quotes.all Data.Shards.Partners 17 1971 20 = true := by decide +kernel
theorem part_17_1991 : sweep Data.Quotes.all Data.Shards.Partners 17 1991 20 = true := by decide +kernel
theorem part_17_2011 : sweep Data.Quotes.all Data.Shards.Partners 17 2011 20 = true := by decide +kernel
theorem part_17_2031 : sweep Data.Quotes.all Data.Shards.Partners 17 2031 20 = true := by decide +kernel
theorem part_17_2051 : sweep Data.Quotes.all Data.Shards.Partners 17 2051 20 = true := by decide +kernel
theorem part_17_2071 : sweep Data.Quotes.all Data.Shards.Partners 17 2071 20 = true := by decide +kernel
theorem part_17_2091 : sweep Data.Quotes.all Data.Shards.Partners 17 2091 20 = true := by decide +kernel
theorem part_17_2111 : sweep Data.Quotes.all Data.Shards.Partners 17 2111 15 = true := by decide +kernel
/-- Partner page 17 in the rows 1151 to 2125. -/
theorem at_17_1151 {i : ℕ} (a : 1151 ≤ i) (b : i < 2126) :
    rowTest Data.Quotes.all Data.Shards.Partners i 17 = true :=
  if h : i < 1171 then sweep_get part_17_1151 (by omega) (by omega)
  else if h : i < 1191 then sweep_get part_17_1171 (by omega) (by omega)
  else if h : i < 1211 then sweep_get part_17_1191 (by omega) (by omega)
  else if h : i < 1231 then sweep_get part_17_1211 (by omega) (by omega)
  else if h : i < 1251 then sweep_get part_17_1231 (by omega) (by omega)
  else if h : i < 1271 then sweep_get part_17_1251 (by omega) (by omega)
  else if h : i < 1291 then sweep_get part_17_1271 (by omega) (by omega)
  else if h : i < 1311 then sweep_get part_17_1291 (by omega) (by omega)
  else if h : i < 1331 then sweep_get part_17_1311 (by omega) (by omega)
  else if h : i < 1351 then sweep_get part_17_1331 (by omega) (by omega)
  else if h : i < 1371 then sweep_get part_17_1351 (by omega) (by omega)
  else if h : i < 1391 then sweep_get part_17_1371 (by omega) (by omega)
  else if h : i < 1411 then sweep_get part_17_1391 (by omega) (by omega)
  else if h : i < 1431 then sweep_get part_17_1411 (by omega) (by omega)
  else if h : i < 1451 then sweep_get part_17_1431 (by omega) (by omega)
  else if h : i < 1471 then sweep_get part_17_1451 (by omega) (by omega)
  else if h : i < 1491 then sweep_get part_17_1471 (by omega) (by omega)
  else if h : i < 1511 then sweep_get part_17_1491 (by omega) (by omega)
  else if h : i < 1531 then sweep_get part_17_1511 (by omega) (by omega)
  else if h : i < 1551 then sweep_get part_17_1531 (by omega) (by omega)
  else if h : i < 1571 then sweep_get part_17_1551 (by omega) (by omega)
  else if h : i < 1591 then sweep_get part_17_1571 (by omega) (by omega)
  else if h : i < 1611 then sweep_get part_17_1591 (by omega) (by omega)
  else if h : i < 1631 then sweep_get part_17_1611 (by omega) (by omega)
  else if h : i < 1651 then sweep_get part_17_1631 (by omega) (by omega)
  else if h : i < 1671 then sweep_get part_17_1651 (by omega) (by omega)
  else if h : i < 1691 then sweep_get part_17_1671 (by omega) (by omega)
  else if h : i < 1711 then sweep_get part_17_1691 (by omega) (by omega)
  else if h : i < 1731 then sweep_get part_17_1711 (by omega) (by omega)
  else if h : i < 1751 then sweep_get part_17_1731 (by omega) (by omega)
  else if h : i < 1771 then sweep_get part_17_1751 (by omega) (by omega)
  else if h : i < 1791 then sweep_get part_17_1771 (by omega) (by omega)
  else if h : i < 1811 then sweep_get part_17_1791 (by omega) (by omega)
  else if h : i < 1831 then sweep_get part_17_1811 (by omega) (by omega)
  else if h : i < 1851 then sweep_get part_17_1831 (by omega) (by omega)
  else if h : i < 1871 then sweep_get part_17_1851 (by omega) (by omega)
  else if h : i < 1891 then sweep_get part_17_1871 (by omega) (by omega)
  else if h : i < 1911 then sweep_get part_17_1891 (by omega) (by omega)
  else if h : i < 1931 then sweep_get part_17_1911 (by omega) (by omega)
  else if h : i < 1951 then sweep_get part_17_1931 (by omega) (by omega)
  else if h : i < 1971 then sweep_get part_17_1951 (by omega) (by omega)
  else if h : i < 1991 then sweep_get part_17_1971 (by omega) (by omega)
  else if h : i < 2011 then sweep_get part_17_1991 (by omega) (by omega)
  else if h : i < 2031 then sweep_get part_17_2011 (by omega) (by omega)
  else if h : i < 2051 then sweep_get part_17_2031 (by omega) (by omega)
  else if h : i < 2071 then sweep_get part_17_2051 (by omega) (by omega)
  else if h : i < 2091 then sweep_get part_17_2071 (by omega) (by omega)
  else if h : i < 2111 then sweep_get part_17_2091 (by omega) (by omega)
  else sweep_get part_17_2111 (by omega) (by omega)

end Domino.Motif.PageCells.Strip31
