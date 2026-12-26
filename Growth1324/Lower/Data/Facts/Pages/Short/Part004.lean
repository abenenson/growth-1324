module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 960 to 1199: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End4
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_960 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 960 12 = true := by decide +kernel
theorem part_972 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 972 12 = true := by decide +kernel
theorem part_984 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 984 12 = true := by decide +kernel
theorem part_996 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 996 12 = true := by decide +kernel
theorem part_1008 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1008 12 = true := by decide +kernel
theorem part_1020 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1020 12 = true := by decide +kernel
theorem part_1032 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1032 12 = true := by decide +kernel
theorem part_1044 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1044 12 = true := by decide +kernel
theorem part_1056 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1056 12 = true := by decide +kernel
theorem part_1068 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1068 12 = true := by decide +kernel
theorem part_1080 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1080 12 = true := by decide +kernel
theorem part_1092 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1092 12 = true := by decide +kernel
theorem part_1104 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1104 12 = true := by decide +kernel
theorem part_1116 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1116 12 = true := by decide +kernel
theorem part_1128 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1128 12 = true := by decide +kernel
theorem part_1140 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1140 12 = true := by decide +kernel
theorem part_1152 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1152 12 = true := by decide +kernel
theorem part_1164 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1164 12 = true := by decide +kernel
theorem part_1176 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1176 12 = true := by decide +kernel
theorem part_1188 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 1188 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 960 ≤ i) (b : i < 1200) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 972 then ends_get part_960 (by omega) (by omega)
  else if h : i < 984 then ends_get part_972 (by omega) (by omega)
  else if h : i < 996 then ends_get part_984 (by omega) (by omega)
  else if h : i < 1008 then ends_get part_996 (by omega) (by omega)
  else if h : i < 1020 then ends_get part_1008 (by omega) (by omega)
  else if h : i < 1032 then ends_get part_1020 (by omega) (by omega)
  else if h : i < 1044 then ends_get part_1032 (by omega) (by omega)
  else if h : i < 1056 then ends_get part_1044 (by omega) (by omega)
  else if h : i < 1068 then ends_get part_1056 (by omega) (by omega)
  else if h : i < 1080 then ends_get part_1068 (by omega) (by omega)
  else if h : i < 1092 then ends_get part_1080 (by omega) (by omega)
  else if h : i < 1104 then ends_get part_1092 (by omega) (by omega)
  else if h : i < 1116 then ends_get part_1104 (by omega) (by omega)
  else if h : i < 1128 then ends_get part_1116 (by omega) (by omega)
  else if h : i < 1140 then ends_get part_1128 (by omega) (by omega)
  else if h : i < 1152 then ends_get part_1140 (by omega) (by omega)
  else if h : i < 1164 then ends_get part_1152 (by omega) (by omega)
  else if h : i < 1176 then ends_get part_1164 (by omega) (by omega)
  else if h : i < 1188 then ends_get part_1176 (by omega) (by omega)
  else ends_get part_1188 (by omega) (by omega)

end Domino.Motif.PageCells.End4
