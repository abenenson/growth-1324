module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 1440 to 1679: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End6
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_1440 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1440 12 = true := by decide +kernel
theorem part_1452 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1452 12 = true := by decide +kernel
theorem part_1464 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1464 12 = true := by decide +kernel
theorem part_1476 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1476 12 = true := by decide +kernel
theorem part_1488 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1488 12 = true := by decide +kernel
theorem part_1500 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1500 12 = true := by decide +kernel
theorem part_1512 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1512 12 = true := by decide +kernel
theorem part_1524 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1524 12 = true := by decide +kernel
theorem part_1536 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1536 12 = true := by decide +kernel
theorem part_1548 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1548 12 = true := by decide +kernel
theorem part_1560 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1560 12 = true := by decide +kernel
theorem part_1572 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1572 12 = true := by decide +kernel
theorem part_1584 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1584 12 = true := by decide +kernel
theorem part_1596 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1596 12 = true := by decide +kernel
theorem part_1608 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1608 12 = true := by decide +kernel
theorem part_1620 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1620 12 = true := by decide +kernel
theorem part_1632 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1632 12 = true := by decide +kernel
theorem part_1644 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1644 12 = true := by decide +kernel
theorem part_1656 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1656 12 = true := by decide +kernel
theorem part_1668 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1668 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 1440 ≤ i) (b : i < 1680) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 1452 then ends_get part_1440 (by omega) (by omega)
  else if h : i < 1464 then ends_get part_1452 (by omega) (by omega)
  else if h : i < 1476 then ends_get part_1464 (by omega) (by omega)
  else if h : i < 1488 then ends_get part_1476 (by omega) (by omega)
  else if h : i < 1500 then ends_get part_1488 (by omega) (by omega)
  else if h : i < 1512 then ends_get part_1500 (by omega) (by omega)
  else if h : i < 1524 then ends_get part_1512 (by omega) (by omega)
  else if h : i < 1536 then ends_get part_1524 (by omega) (by omega)
  else if h : i < 1548 then ends_get part_1536 (by omega) (by omega)
  else if h : i < 1560 then ends_get part_1548 (by omega) (by omega)
  else if h : i < 1572 then ends_get part_1560 (by omega) (by omega)
  else if h : i < 1584 then ends_get part_1572 (by omega) (by omega)
  else if h : i < 1596 then ends_get part_1584 (by omega) (by omega)
  else if h : i < 1608 then ends_get part_1596 (by omega) (by omega)
  else if h : i < 1620 then ends_get part_1608 (by omega) (by omega)
  else if h : i < 1632 then ends_get part_1620 (by omega) (by omega)
  else if h : i < 1644 then ends_get part_1632 (by omega) (by omega)
  else if h : i < 1656 then ends_get part_1644 (by omega) (by omega)
  else if h : i < 1668 then ends_get part_1656 (by omega) (by omega)
  else ends_get part_1668 (by omega) (by omega)

end Domino.Motif.PageCells.End6
