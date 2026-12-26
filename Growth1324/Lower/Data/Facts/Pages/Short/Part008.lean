module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 1920 to 2159: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End8
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_1920 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1920 12 = true := by decide +kernel
theorem part_1932 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1932 12 = true := by decide +kernel
theorem part_1944 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1944 12 = true := by decide +kernel
theorem part_1956 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1956 12 = true := by decide +kernel
theorem part_1968 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1968 12 = true := by decide +kernel
theorem part_1980 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1980 12 = true := by decide +kernel
theorem part_1992 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1992 12 = true := by decide +kernel
theorem part_2004 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2004 12 = true := by decide +kernel
theorem part_2016 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2016 12 = true := by decide +kernel
theorem part_2028 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2028 12 = true := by decide +kernel
theorem part_2040 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2040 12 = true := by decide +kernel
theorem part_2052 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2052 12 = true := by decide +kernel
theorem part_2064 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2064 12 = true := by decide +kernel
theorem part_2076 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2076 12 = true := by decide +kernel
theorem part_2088 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2088 12 = true := by decide +kernel
theorem part_2100 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2100 12 = true := by decide +kernel
theorem part_2112 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2112 12 = true := by decide +kernel
theorem part_2124 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2124 12 = true := by decide +kernel
theorem part_2136 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2136 12 = true := by decide +kernel
theorem part_2148 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 2148 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 1920 ≤ i) (b : i < 2160) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 1932 then ends_get part_1920 (by omega) (by omega)
  else if h : i < 1944 then ends_get part_1932 (by omega) (by omega)
  else if h : i < 1956 then ends_get part_1944 (by omega) (by omega)
  else if h : i < 1968 then ends_get part_1956 (by omega) (by omega)
  else if h : i < 1980 then ends_get part_1968 (by omega) (by omega)
  else if h : i < 1992 then ends_get part_1980 (by omega) (by omega)
  else if h : i < 2004 then ends_get part_1992 (by omega) (by omega)
  else if h : i < 2016 then ends_get part_2004 (by omega) (by omega)
  else if h : i < 2028 then ends_get part_2016 (by omega) (by omega)
  else if h : i < 2040 then ends_get part_2028 (by omega) (by omega)
  else if h : i < 2052 then ends_get part_2040 (by omega) (by omega)
  else if h : i < 2064 then ends_get part_2052 (by omega) (by omega)
  else if h : i < 2076 then ends_get part_2064 (by omega) (by omega)
  else if h : i < 2088 then ends_get part_2076 (by omega) (by omega)
  else if h : i < 2100 then ends_get part_2088 (by omega) (by omega)
  else if h : i < 2112 then ends_get part_2100 (by omega) (by omega)
  else if h : i < 2124 then ends_get part_2112 (by omega) (by omega)
  else if h : i < 2136 then ends_get part_2124 (by omega) (by omega)
  else if h : i < 2148 then ends_get part_2136 (by omega) (by omega)
  else ends_get part_2148 (by omega) (by omega)

end Domino.Motif.PageCells.End8
