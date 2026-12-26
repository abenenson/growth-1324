module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 1200 to 1439: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End5
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_1200 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1200 12 = true := by decide +kernel
theorem part_1212 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1212 12 = true := by decide +kernel
theorem part_1224 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1224 12 = true := by decide +kernel
theorem part_1236 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1236 12 = true := by decide +kernel
theorem part_1248 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1248 12 = true := by decide +kernel
theorem part_1260 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1260 12 = true := by decide +kernel
theorem part_1272 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1272 12 = true := by decide +kernel
theorem part_1284 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1284 12 = true := by decide +kernel
theorem part_1296 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1296 12 = true := by decide +kernel
theorem part_1308 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1308 12 = true := by decide +kernel
theorem part_1320 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1320 12 = true := by decide +kernel
theorem part_1332 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1332 12 = true := by decide +kernel
theorem part_1344 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1344 12 = true := by decide +kernel
theorem part_1356 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1356 12 = true := by decide +kernel
theorem part_1368 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1368 12 = true := by decide +kernel
theorem part_1380 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1380 12 = true := by decide +kernel
theorem part_1392 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1392 12 = true := by decide +kernel
theorem part_1404 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1404 12 = true := by decide +kernel
theorem part_1416 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1416 12 = true := by decide +kernel
theorem part_1428 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1428 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 1200 ≤ i) (b : i < 1440) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 1212 then ends_get part_1200 (by omega) (by omega)
  else if h : i < 1224 then ends_get part_1212 (by omega) (by omega)
  else if h : i < 1236 then ends_get part_1224 (by omega) (by omega)
  else if h : i < 1248 then ends_get part_1236 (by omega) (by omega)
  else if h : i < 1260 then ends_get part_1248 (by omega) (by omega)
  else if h : i < 1272 then ends_get part_1260 (by omega) (by omega)
  else if h : i < 1284 then ends_get part_1272 (by omega) (by omega)
  else if h : i < 1296 then ends_get part_1284 (by omega) (by omega)
  else if h : i < 1308 then ends_get part_1296 (by omega) (by omega)
  else if h : i < 1320 then ends_get part_1308 (by omega) (by omega)
  else if h : i < 1332 then ends_get part_1320 (by omega) (by omega)
  else if h : i < 1344 then ends_get part_1332 (by omega) (by omega)
  else if h : i < 1356 then ends_get part_1344 (by omega) (by omega)
  else if h : i < 1368 then ends_get part_1356 (by omega) (by omega)
  else if h : i < 1380 then ends_get part_1368 (by omega) (by omega)
  else if h : i < 1392 then ends_get part_1380 (by omega) (by omega)
  else if h : i < 1404 then ends_get part_1392 (by omega) (by omega)
  else if h : i < 1416 then ends_get part_1404 (by omega) (by omega)
  else if h : i < 1428 then ends_get part_1416 (by omega) (by omega)
  else ends_get part_1428 (by omega) (by omega)

end Domino.Motif.PageCells.End5
