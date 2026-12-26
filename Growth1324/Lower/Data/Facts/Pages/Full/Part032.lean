module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 32. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip32
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_17_2126 : sweep Data.Quotes.all Data.Shards.Partners 17 2126 20 = true := by decide +kernel
theorem part_17_2146 : sweep Data.Quotes.all Data.Shards.Partners 17 2146 20 = true := by decide +kernel
theorem part_17_2166 : sweep Data.Quotes.all Data.Shards.Partners 17 2166 20 = true := by decide +kernel
theorem part_17_2186 : sweep Data.Quotes.all Data.Shards.Partners 17 2186 20 = true := by decide +kernel
theorem part_17_2206 : sweep Data.Quotes.all Data.Shards.Partners 17 2206 20 = true := by decide +kernel
theorem part_17_2226 : sweep Data.Quotes.all Data.Shards.Partners 17 2226 20 = true := by decide +kernel
theorem part_17_2246 : sweep Data.Quotes.all Data.Shards.Partners 17 2246 20 = true := by decide +kernel
theorem part_17_2266 : sweep Data.Quotes.all Data.Shards.Partners 17 2266 20 = true := by decide +kernel
theorem part_17_2286 : sweep Data.Quotes.all Data.Shards.Partners 17 2286 20 = true := by decide +kernel
theorem part_17_2306 : sweep Data.Quotes.all Data.Shards.Partners 17 2306 20 = true := by decide +kernel
theorem part_17_2326 : sweep Data.Quotes.all Data.Shards.Partners 17 2326 20 = true := by decide +kernel
theorem part_17_2346 : sweep Data.Quotes.all Data.Shards.Partners 17 2346 20 = true := by decide +kernel
theorem part_17_2366 : sweep Data.Quotes.all Data.Shards.Partners 17 2366 20 = true := by decide +kernel
theorem part_17_2386 : sweep Data.Quotes.all Data.Shards.Partners 17 2386 14 = true := by decide +kernel
/-- Partner page 17 in the rows 2126 to 2399. -/
theorem at_17_2126 {i : ℕ} (a : 2126 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 17 = true :=
  if h : i < 2146 then sweep_get part_17_2126 (by omega) (by omega)
  else if h : i < 2166 then sweep_get part_17_2146 (by omega) (by omega)
  else if h : i < 2186 then sweep_get part_17_2166 (by omega) (by omega)
  else if h : i < 2206 then sweep_get part_17_2186 (by omega) (by omega)
  else if h : i < 2226 then sweep_get part_17_2206 (by omega) (by omega)
  else if h : i < 2246 then sweep_get part_17_2226 (by omega) (by omega)
  else if h : i < 2266 then sweep_get part_17_2246 (by omega) (by omega)
  else if h : i < 2286 then sweep_get part_17_2266 (by omega) (by omega)
  else if h : i < 2306 then sweep_get part_17_2286 (by omega) (by omega)
  else if h : i < 2326 then sweep_get part_17_2306 (by omega) (by omega)
  else if h : i < 2346 then sweep_get part_17_2326 (by omega) (by omega)
  else if h : i < 2366 then sweep_get part_17_2346 (by omega) (by omega)
  else if h : i < 2386 then sweep_get part_17_2366 (by omega) (by omega)
  else sweep_get part_17_2386 (by omega) (by omega)

theorem part_18_1215 : sweep Data.Quotes.all Data.Shards.Partners 18 1215 20 = true := by decide +kernel
theorem part_18_1235 : sweep Data.Quotes.all Data.Shards.Partners 18 1235 20 = true := by decide +kernel
theorem part_18_1255 : sweep Data.Quotes.all Data.Shards.Partners 18 1255 20 = true := by decide +kernel
theorem part_18_1275 : sweep Data.Quotes.all Data.Shards.Partners 18 1275 20 = true := by decide +kernel
theorem part_18_1295 : sweep Data.Quotes.all Data.Shards.Partners 18 1295 20 = true := by decide +kernel
theorem part_18_1315 : sweep Data.Quotes.all Data.Shards.Partners 18 1315 20 = true := by decide +kernel
theorem part_18_1335 : sweep Data.Quotes.all Data.Shards.Partners 18 1335 20 = true := by decide +kernel
theorem part_18_1355 : sweep Data.Quotes.all Data.Shards.Partners 18 1355 20 = true := by decide +kernel
theorem part_18_1375 : sweep Data.Quotes.all Data.Shards.Partners 18 1375 20 = true := by decide +kernel
theorem part_18_1395 : sweep Data.Quotes.all Data.Shards.Partners 18 1395 20 = true := by decide +kernel
theorem part_18_1415 : sweep Data.Quotes.all Data.Shards.Partners 18 1415 20 = true := by decide +kernel
theorem part_18_1435 : sweep Data.Quotes.all Data.Shards.Partners 18 1435 20 = true := by decide +kernel
theorem part_18_1455 : sweep Data.Quotes.all Data.Shards.Partners 18 1455 20 = true := by decide +kernel
theorem part_18_1475 : sweep Data.Quotes.all Data.Shards.Partners 18 1475 20 = true := by decide +kernel
theorem part_18_1495 : sweep Data.Quotes.all Data.Shards.Partners 18 1495 20 = true := by decide +kernel
theorem part_18_1515 : sweep Data.Quotes.all Data.Shards.Partners 18 1515 20 = true := by decide +kernel
theorem part_18_1535 : sweep Data.Quotes.all Data.Shards.Partners 18 1535 20 = true := by decide +kernel
theorem part_18_1555 : sweep Data.Quotes.all Data.Shards.Partners 18 1555 20 = true := by decide +kernel
theorem part_18_1575 : sweep Data.Quotes.all Data.Shards.Partners 18 1575 20 = true := by decide +kernel
theorem part_18_1595 : sweep Data.Quotes.all Data.Shards.Partners 18 1595 20 = true := by decide +kernel
theorem part_18_1615 : sweep Data.Quotes.all Data.Shards.Partners 18 1615 20 = true := by decide +kernel
theorem part_18_1635 : sweep Data.Quotes.all Data.Shards.Partners 18 1635 20 = true := by decide +kernel
theorem part_18_1655 : sweep Data.Quotes.all Data.Shards.Partners 18 1655 20 = true := by decide +kernel
theorem part_18_1675 : sweep Data.Quotes.all Data.Shards.Partners 18 1675 20 = true := by decide +kernel
theorem part_18_1695 : sweep Data.Quotes.all Data.Shards.Partners 18 1695 20 = true := by decide +kernel
theorem part_18_1715 : sweep Data.Quotes.all Data.Shards.Partners 18 1715 20 = true := by decide +kernel
theorem part_18_1735 : sweep Data.Quotes.all Data.Shards.Partners 18 1735 20 = true := by decide +kernel
theorem part_18_1755 : sweep Data.Quotes.all Data.Shards.Partners 18 1755 20 = true := by decide +kernel
theorem part_18_1775 : sweep Data.Quotes.all Data.Shards.Partners 18 1775 20 = true := by decide +kernel
theorem part_18_1795 : sweep Data.Quotes.all Data.Shards.Partners 18 1795 20 = true := by decide +kernel
theorem part_18_1815 : sweep Data.Quotes.all Data.Shards.Partners 18 1815 20 = true := by decide +kernel
theorem part_18_1835 : sweep Data.Quotes.all Data.Shards.Partners 18 1835 20 = true := by decide +kernel
theorem part_18_1855 : sweep Data.Quotes.all Data.Shards.Partners 18 1855 20 = true := by decide +kernel
theorem part_18_1875 : sweep Data.Quotes.all Data.Shards.Partners 18 1875 20 = true := by decide +kernel
theorem part_18_1895 : sweep Data.Quotes.all Data.Shards.Partners 18 1895 20 = true := by decide +kernel
theorem part_18_1915 : sweep Data.Quotes.all Data.Shards.Partners 18 1915 20 = true := by decide +kernel
theorem part_18_1935 : sweep Data.Quotes.all Data.Shards.Partners 18 1935 6 = true := by decide +kernel
/-- Partner page 18 in the rows 1215 to 1940. -/
theorem at_18_1215 {i : ℕ} (a : 1215 ≤ i) (b : i < 1941) :
    rowTest Data.Quotes.all Data.Shards.Partners i 18 = true :=
  if h : i < 1235 then sweep_get part_18_1215 (by omega) (by omega)
  else if h : i < 1255 then sweep_get part_18_1235 (by omega) (by omega)
  else if h : i < 1275 then sweep_get part_18_1255 (by omega) (by omega)
  else if h : i < 1295 then sweep_get part_18_1275 (by omega) (by omega)
  else if h : i < 1315 then sweep_get part_18_1295 (by omega) (by omega)
  else if h : i < 1335 then sweep_get part_18_1315 (by omega) (by omega)
  else if h : i < 1355 then sweep_get part_18_1335 (by omega) (by omega)
  else if h : i < 1375 then sweep_get part_18_1355 (by omega) (by omega)
  else if h : i < 1395 then sweep_get part_18_1375 (by omega) (by omega)
  else if h : i < 1415 then sweep_get part_18_1395 (by omega) (by omega)
  else if h : i < 1435 then sweep_get part_18_1415 (by omega) (by omega)
  else if h : i < 1455 then sweep_get part_18_1435 (by omega) (by omega)
  else if h : i < 1475 then sweep_get part_18_1455 (by omega) (by omega)
  else if h : i < 1495 then sweep_get part_18_1475 (by omega) (by omega)
  else if h : i < 1515 then sweep_get part_18_1495 (by omega) (by omega)
  else if h : i < 1535 then sweep_get part_18_1515 (by omega) (by omega)
  else if h : i < 1555 then sweep_get part_18_1535 (by omega) (by omega)
  else if h : i < 1575 then sweep_get part_18_1555 (by omega) (by omega)
  else if h : i < 1595 then sweep_get part_18_1575 (by omega) (by omega)
  else if h : i < 1615 then sweep_get part_18_1595 (by omega) (by omega)
  else if h : i < 1635 then sweep_get part_18_1615 (by omega) (by omega)
  else if h : i < 1655 then sweep_get part_18_1635 (by omega) (by omega)
  else if h : i < 1675 then sweep_get part_18_1655 (by omega) (by omega)
  else if h : i < 1695 then sweep_get part_18_1675 (by omega) (by omega)
  else if h : i < 1715 then sweep_get part_18_1695 (by omega) (by omega)
  else if h : i < 1735 then sweep_get part_18_1715 (by omega) (by omega)
  else if h : i < 1755 then sweep_get part_18_1735 (by omega) (by omega)
  else if h : i < 1775 then sweep_get part_18_1755 (by omega) (by omega)
  else if h : i < 1795 then sweep_get part_18_1775 (by omega) (by omega)
  else if h : i < 1815 then sweep_get part_18_1795 (by omega) (by omega)
  else if h : i < 1835 then sweep_get part_18_1815 (by omega) (by omega)
  else if h : i < 1855 then sweep_get part_18_1835 (by omega) (by omega)
  else if h : i < 1875 then sweep_get part_18_1855 (by omega) (by omega)
  else if h : i < 1895 then sweep_get part_18_1875 (by omega) (by omega)
  else if h : i < 1915 then sweep_get part_18_1895 (by omega) (by omega)
  else if h : i < 1935 then sweep_get part_18_1915 (by omega) (by omega)
  else sweep_get part_18_1935 (by omega) (by omega)

end Domino.Motif.PageCells.Strip32
