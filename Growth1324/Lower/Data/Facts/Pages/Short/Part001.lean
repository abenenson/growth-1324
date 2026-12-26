module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 240 to 479: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End1
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_240 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 240 12 = true := by decide +kernel
theorem part_252 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 252 12 = true := by decide +kernel
theorem part_264 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 264 12 = true := by decide +kernel
theorem part_276 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 276 12 = true := by decide +kernel
theorem part_288 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 288 12 = true := by decide +kernel
theorem part_300 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 300 12 = true := by decide +kernel
theorem part_312 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 312 12 = true := by decide +kernel
theorem part_324 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 324 12 = true := by decide +kernel
theorem part_336 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 336 12 = true := by decide +kernel
theorem part_348 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 348 12 = true := by decide +kernel
theorem part_360 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 360 12 = true := by decide +kernel
theorem part_372 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 372 12 = true := by decide +kernel
theorem part_384 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 384 12 = true := by decide +kernel
theorem part_396 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 396 12 = true := by decide +kernel
theorem part_408 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 408 12 = true := by decide +kernel
theorem part_420 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 420 12 = true := by decide +kernel
theorem part_432 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 432 12 = true := by decide +kernel
theorem part_444 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 444 12 = true := by decide +kernel
theorem part_456 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 456 12 = true := by decide +kernel
theorem part_468 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 468 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 240 ≤ i) (b : i < 480) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 252 then ends_get part_240 (by omega) (by omega)
  else if h : i < 264 then ends_get part_252 (by omega) (by omega)
  else if h : i < 276 then ends_get part_264 (by omega) (by omega)
  else if h : i < 288 then ends_get part_276 (by omega) (by omega)
  else if h : i < 300 then ends_get part_288 (by omega) (by omega)
  else if h : i < 312 then ends_get part_300 (by omega) (by omega)
  else if h : i < 324 then ends_get part_312 (by omega) (by omega)
  else if h : i < 336 then ends_get part_324 (by omega) (by omega)
  else if h : i < 348 then ends_get part_336 (by omega) (by omega)
  else if h : i < 360 then ends_get part_348 (by omega) (by omega)
  else if h : i < 372 then ends_get part_360 (by omega) (by omega)
  else if h : i < 384 then ends_get part_372 (by omega) (by omega)
  else if h : i < 396 then ends_get part_384 (by omega) (by omega)
  else if h : i < 408 then ends_get part_396 (by omega) (by omega)
  else if h : i < 420 then ends_get part_408 (by omega) (by omega)
  else if h : i < 432 then ends_get part_420 (by omega) (by omega)
  else if h : i < 444 then ends_get part_432 (by omega) (by omega)
  else if h : i < 456 then ends_get part_444 (by omega) (by omega)
  else if h : i < 468 then ends_get part_456 (by omega) (by omega)
  else ends_get part_468 (by omega) (by omega)

end Domino.Motif.PageCells.End1
