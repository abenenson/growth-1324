module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 35. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip35
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_20_1763 : sweep Data.Quotes.all Data.Shards.Partners 20 1763 20 = true := by decide +kernel
theorem part_20_1783 : sweep Data.Quotes.all Data.Shards.Partners 20 1783 20 = true := by decide +kernel
theorem part_20_1803 : sweep Data.Quotes.all Data.Shards.Partners 20 1803 20 = true := by decide +kernel
theorem part_20_1823 : sweep Data.Quotes.all Data.Shards.Partners 20 1823 20 = true := by decide +kernel
theorem part_20_1843 : sweep Data.Quotes.all Data.Shards.Partners 20 1843 20 = true := by decide +kernel
theorem part_20_1863 : sweep Data.Quotes.all Data.Shards.Partners 20 1863 20 = true := by decide +kernel
theorem part_20_1883 : sweep Data.Quotes.all Data.Shards.Partners 20 1883 20 = true := by decide +kernel
theorem part_20_1903 : sweep Data.Quotes.all Data.Shards.Partners 20 1903 20 = true := by decide +kernel
theorem part_20_1923 : sweep Data.Quotes.all Data.Shards.Partners 20 1923 20 = true := by decide +kernel
theorem part_20_1943 : sweep Data.Quotes.all Data.Shards.Partners 20 1943 20 = true := by decide +kernel
theorem part_20_1963 : sweep Data.Quotes.all Data.Shards.Partners 20 1963 20 = true := by decide +kernel
theorem part_20_1983 : sweep Data.Quotes.all Data.Shards.Partners 20 1983 20 = true := by decide +kernel
theorem part_20_2003 : sweep Data.Quotes.all Data.Shards.Partners 20 2003 20 = true := by decide +kernel
theorem part_20_2023 : sweep Data.Quotes.all Data.Shards.Partners 20 2023 20 = true := by decide +kernel
theorem part_20_2043 : sweep Data.Quotes.all Data.Shards.Partners 20 2043 20 = true := by decide +kernel
theorem part_20_2063 : sweep Data.Quotes.all Data.Shards.Partners 20 2063 20 = true := by decide +kernel
theorem part_20_2083 : sweep Data.Quotes.all Data.Shards.Partners 20 2083 20 = true := by decide +kernel
theorem part_20_2103 : sweep Data.Quotes.all Data.Shards.Partners 20 2103 20 = true := by decide +kernel
theorem part_20_2123 : sweep Data.Quotes.all Data.Shards.Partners 20 2123 20 = true := by decide +kernel
theorem part_20_2143 : sweep Data.Quotes.all Data.Shards.Partners 20 2143 20 = true := by decide +kernel
theorem part_20_2163 : sweep Data.Quotes.all Data.Shards.Partners 20 2163 20 = true := by decide +kernel
theorem part_20_2183 : sweep Data.Quotes.all Data.Shards.Partners 20 2183 20 = true := by decide +kernel
theorem part_20_2203 : sweep Data.Quotes.all Data.Shards.Partners 20 2203 20 = true := by decide +kernel
theorem part_20_2223 : sweep Data.Quotes.all Data.Shards.Partners 20 2223 20 = true := by decide +kernel
theorem part_20_2243 : sweep Data.Quotes.all Data.Shards.Partners 20 2243 20 = true := by decide +kernel
theorem part_20_2263 : sweep Data.Quotes.all Data.Shards.Partners 20 2263 20 = true := by decide +kernel
theorem part_20_2283 : sweep Data.Quotes.all Data.Shards.Partners 20 2283 20 = true := by decide +kernel
theorem part_20_2303 : sweep Data.Quotes.all Data.Shards.Partners 20 2303 20 = true := by decide +kernel
theorem part_20_2323 : sweep Data.Quotes.all Data.Shards.Partners 20 2323 20 = true := by decide +kernel
theorem part_20_2343 : sweep Data.Quotes.all Data.Shards.Partners 20 2343 20 = true := by decide +kernel
theorem part_20_2363 : sweep Data.Quotes.all Data.Shards.Partners 20 2363 20 = true := by decide +kernel
theorem part_20_2383 : sweep Data.Quotes.all Data.Shards.Partners 20 2383 17 = true := by decide +kernel
/-- Partner page 20 in the rows 1763 to 2399. -/
theorem at_20_1763 {i : ℕ} (a : 1763 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 20 = true :=
  if h : i < 1783 then sweep_get part_20_1763 (by omega) (by omega)
  else if h : i < 1803 then sweep_get part_20_1783 (by omega) (by omega)
  else if h : i < 1823 then sweep_get part_20_1803 (by omega) (by omega)
  else if h : i < 1843 then sweep_get part_20_1823 (by omega) (by omega)
  else if h : i < 1863 then sweep_get part_20_1843 (by omega) (by omega)
  else if h : i < 1883 then sweep_get part_20_1863 (by omega) (by omega)
  else if h : i < 1903 then sweep_get part_20_1883 (by omega) (by omega)
  else if h : i < 1923 then sweep_get part_20_1903 (by omega) (by omega)
  else if h : i < 1943 then sweep_get part_20_1923 (by omega) (by omega)
  else if h : i < 1963 then sweep_get part_20_1943 (by omega) (by omega)
  else if h : i < 1983 then sweep_get part_20_1963 (by omega) (by omega)
  else if h : i < 2003 then sweep_get part_20_1983 (by omega) (by omega)
  else if h : i < 2023 then sweep_get part_20_2003 (by omega) (by omega)
  else if h : i < 2043 then sweep_get part_20_2023 (by omega) (by omega)
  else if h : i < 2063 then sweep_get part_20_2043 (by omega) (by omega)
  else if h : i < 2083 then sweep_get part_20_2063 (by omega) (by omega)
  else if h : i < 2103 then sweep_get part_20_2083 (by omega) (by omega)
  else if h : i < 2123 then sweep_get part_20_2103 (by omega) (by omega)
  else if h : i < 2143 then sweep_get part_20_2123 (by omega) (by omega)
  else if h : i < 2163 then sweep_get part_20_2143 (by omega) (by omega)
  else if h : i < 2183 then sweep_get part_20_2163 (by omega) (by omega)
  else if h : i < 2203 then sweep_get part_20_2183 (by omega) (by omega)
  else if h : i < 2223 then sweep_get part_20_2203 (by omega) (by omega)
  else if h : i < 2243 then sweep_get part_20_2223 (by omega) (by omega)
  else if h : i < 2263 then sweep_get part_20_2243 (by omega) (by omega)
  else if h : i < 2283 then sweep_get part_20_2263 (by omega) (by omega)
  else if h : i < 2303 then sweep_get part_20_2283 (by omega) (by omega)
  else if h : i < 2323 then sweep_get part_20_2303 (by omega) (by omega)
  else if h : i < 2343 then sweep_get part_20_2323 (by omega) (by omega)
  else if h : i < 2363 then sweep_get part_20_2343 (by omega) (by omega)
  else if h : i < 2383 then sweep_get part_20_2363 (by omega) (by omega)
  else sweep_get part_20_2383 (by omega) (by omega)

theorem part_21_1407 : sweep Data.Quotes.all Data.Shards.Partners 21 1407 20 = true := by decide +kernel
theorem part_21_1427 : sweep Data.Quotes.all Data.Shards.Partners 21 1427 20 = true := by decide +kernel
theorem part_21_1447 : sweep Data.Quotes.all Data.Shards.Partners 21 1447 20 = true := by decide +kernel
theorem part_21_1467 : sweep Data.Quotes.all Data.Shards.Partners 21 1467 20 = true := by decide +kernel
theorem part_21_1487 : sweep Data.Quotes.all Data.Shards.Partners 21 1487 20 = true := by decide +kernel
theorem part_21_1507 : sweep Data.Quotes.all Data.Shards.Partners 21 1507 20 = true := by decide +kernel
theorem part_21_1527 : sweep Data.Quotes.all Data.Shards.Partners 21 1527 20 = true := by decide +kernel
theorem part_21_1547 : sweep Data.Quotes.all Data.Shards.Partners 21 1547 20 = true := by decide +kernel
theorem part_21_1567 : sweep Data.Quotes.all Data.Shards.Partners 21 1567 20 = true := by decide +kernel
theorem part_21_1587 : sweep Data.Quotes.all Data.Shards.Partners 21 1587 20 = true := by decide +kernel
theorem part_21_1607 : sweep Data.Quotes.all Data.Shards.Partners 21 1607 20 = true := by decide +kernel
theorem part_21_1627 : sweep Data.Quotes.all Data.Shards.Partners 21 1627 20 = true := by decide +kernel
theorem part_21_1647 : sweep Data.Quotes.all Data.Shards.Partners 21 1647 20 = true := by decide +kernel
theorem part_21_1667 : sweep Data.Quotes.all Data.Shards.Partners 21 1667 20 = true := by decide +kernel
theorem part_21_1687 : sweep Data.Quotes.all Data.Shards.Partners 21 1687 20 = true := by decide +kernel
theorem part_21_1707 : sweep Data.Quotes.all Data.Shards.Partners 21 1707 20 = true := by decide +kernel
theorem part_21_1727 : sweep Data.Quotes.all Data.Shards.Partners 21 1727 20 = true := by decide +kernel
theorem part_21_1747 : sweep Data.Quotes.all Data.Shards.Partners 21 1747 20 = true := by decide +kernel
theorem part_21_1767 : sweep Data.Quotes.all Data.Shards.Partners 21 1767 3 = true := by decide +kernel
/-- Partner page 21 in the rows 1407 to 1769. -/
theorem at_21_1407 {i : ℕ} (a : 1407 ≤ i) (b : i < 1770) :
    rowTest Data.Quotes.all Data.Shards.Partners i 21 = true :=
  if h : i < 1427 then sweep_get part_21_1407 (by omega) (by omega)
  else if h : i < 1447 then sweep_get part_21_1427 (by omega) (by omega)
  else if h : i < 1467 then sweep_get part_21_1447 (by omega) (by omega)
  else if h : i < 1487 then sweep_get part_21_1467 (by omega) (by omega)
  else if h : i < 1507 then sweep_get part_21_1487 (by omega) (by omega)
  else if h : i < 1527 then sweep_get part_21_1507 (by omega) (by omega)
  else if h : i < 1547 then sweep_get part_21_1527 (by omega) (by omega)
  else if h : i < 1567 then sweep_get part_21_1547 (by omega) (by omega)
  else if h : i < 1587 then sweep_get part_21_1567 (by omega) (by omega)
  else if h : i < 1607 then sweep_get part_21_1587 (by omega) (by omega)
  else if h : i < 1627 then sweep_get part_21_1607 (by omega) (by omega)
  else if h : i < 1647 then sweep_get part_21_1627 (by omega) (by omega)
  else if h : i < 1667 then sweep_get part_21_1647 (by omega) (by omega)
  else if h : i < 1687 then sweep_get part_21_1667 (by omega) (by omega)
  else if h : i < 1707 then sweep_get part_21_1687 (by omega) (by omega)
  else if h : i < 1727 then sweep_get part_21_1707 (by omega) (by omega)
  else if h : i < 1747 then sweep_get part_21_1727 (by omega) (by omega)
  else if h : i < 1767 then sweep_get part_21_1747 (by omega) (by omega)
  else sweep_get part_21_1767 (by omega) (by omega)

end Domino.Motif.PageCells.Strip35
