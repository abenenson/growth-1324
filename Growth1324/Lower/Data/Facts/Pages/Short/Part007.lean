module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 1680 to 1919: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End7
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_1680 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1680 12 = true := by decide +kernel
theorem part_1692 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1692 12 = true := by decide +kernel
theorem part_1704 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1704 12 = true := by decide +kernel
theorem part_1716 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1716 12 = true := by decide +kernel
theorem part_1728 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1728 12 = true := by decide +kernel
theorem part_1740 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1740 12 = true := by decide +kernel
theorem part_1752 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1752 12 = true := by decide +kernel
theorem part_1764 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1764 12 = true := by decide +kernel
theorem part_1776 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1776 12 = true := by decide +kernel
theorem part_1788 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1788 12 = true := by decide +kernel
theorem part_1800 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1800 12 = true := by decide +kernel
theorem part_1812 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1812 12 = true := by decide +kernel
theorem part_1824 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1824 12 = true := by decide +kernel
theorem part_1836 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1836 12 = true := by decide +kernel
theorem part_1848 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1848 12 = true := by decide +kernel
theorem part_1860 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1860 12 = true := by decide +kernel
theorem part_1872 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1872 12 = true := by decide +kernel
theorem part_1884 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1884 12 = true := by decide +kernel
theorem part_1896 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1896 12 = true := by decide +kernel
theorem part_1908 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1908 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 1680 ≤ i) (b : i < 1920) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 1692 then ends_get part_1680 (by omega) (by omega)
  else if h : i < 1704 then ends_get part_1692 (by omega) (by omega)
  else if h : i < 1716 then ends_get part_1704 (by omega) (by omega)
  else if h : i < 1728 then ends_get part_1716 (by omega) (by omega)
  else if h : i < 1740 then ends_get part_1728 (by omega) (by omega)
  else if h : i < 1752 then ends_get part_1740 (by omega) (by omega)
  else if h : i < 1764 then ends_get part_1752 (by omega) (by omega)
  else if h : i < 1776 then ends_get part_1764 (by omega) (by omega)
  else if h : i < 1788 then ends_get part_1776 (by omega) (by omega)
  else if h : i < 1800 then ends_get part_1788 (by omega) (by omega)
  else if h : i < 1812 then ends_get part_1800 (by omega) (by omega)
  else if h : i < 1824 then ends_get part_1812 (by omega) (by omega)
  else if h : i < 1836 then ends_get part_1824 (by omega) (by omega)
  else if h : i < 1848 then ends_get part_1836 (by omega) (by omega)
  else if h : i < 1860 then ends_get part_1848 (by omega) (by omega)
  else if h : i < 1872 then ends_get part_1860 (by omega) (by omega)
  else if h : i < 1884 then ends_get part_1872 (by omega) (by omega)
  else if h : i < 1896 then ends_get part_1884 (by omega) (by omega)
  else if h : i < 1908 then ends_get part_1896 (by omega) (by omega)
  else ends_get part_1908 (by omega) (by omega)

end Domino.Motif.PageCells.End7
