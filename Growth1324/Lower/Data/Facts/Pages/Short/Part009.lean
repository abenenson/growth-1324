module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 2160 to 2399: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End9
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_2160 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2160 12 = true := by decide +kernel
theorem part_2172 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2172 12 = true := by decide +kernel
theorem part_2184 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2184 12 = true := by decide +kernel
theorem part_2196 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2196 12 = true := by decide +kernel
theorem part_2208 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2208 12 = true := by decide +kernel
theorem part_2220 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2220 12 = true := by decide +kernel
theorem part_2232 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2232 12 = true := by decide +kernel
theorem part_2244 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2244 12 = true := by decide +kernel
theorem part_2256 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2256 12 = true := by decide +kernel
theorem part_2268 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2268 12 = true := by decide +kernel
theorem part_2280 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2280 12 = true := by decide +kernel
theorem part_2292 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2292 12 = true := by decide +kernel
theorem part_2304 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2304 12 = true := by decide +kernel
theorem part_2316 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2316 12 = true := by decide +kernel
theorem part_2328 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2328 12 = true := by decide +kernel
theorem part_2340 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2340 12 = true := by decide +kernel
theorem part_2352 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2352 12 = true := by decide +kernel
theorem part_2364 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2364 12 = true := by decide +kernel
theorem part_2376 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2376 12 = true := by decide +kernel
theorem part_2388 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2388 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 2160 ≤ i) (b : i < 2400) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 2172 then ends_get part_2160 (by omega) (by omega)
  else if h : i < 2184 then ends_get part_2172 (by omega) (by omega)
  else if h : i < 2196 then ends_get part_2184 (by omega) (by omega)
  else if h : i < 2208 then ends_get part_2196 (by omega) (by omega)
  else if h : i < 2220 then ends_get part_2208 (by omega) (by omega)
  else if h : i < 2232 then ends_get part_2220 (by omega) (by omega)
  else if h : i < 2244 then ends_get part_2232 (by omega) (by omega)
  else if h : i < 2256 then ends_get part_2244 (by omega) (by omega)
  else if h : i < 2268 then ends_get part_2256 (by omega) (by omega)
  else if h : i < 2280 then ends_get part_2268 (by omega) (by omega)
  else if h : i < 2292 then ends_get part_2280 (by omega) (by omega)
  else if h : i < 2304 then ends_get part_2292 (by omega) (by omega)
  else if h : i < 2316 then ends_get part_2304 (by omega) (by omega)
  else if h : i < 2328 then ends_get part_2316 (by omega) (by omega)
  else if h : i < 2340 then ends_get part_2328 (by omega) (by omega)
  else if h : i < 2352 then ends_get part_2340 (by omega) (by omega)
  else if h : i < 2364 then ends_get part_2352 (by omega) (by omega)
  else if h : i < 2376 then ends_get part_2364 (by omega) (by omega)
  else if h : i < 2388 then ends_get part_2376 (by omega) (by omega)
  else ends_get part_2388 (by omega) (by omega)

end Domino.Motif.PageCells.End9
