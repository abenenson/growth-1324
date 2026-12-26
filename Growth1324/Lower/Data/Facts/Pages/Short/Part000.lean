module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 0 to 239: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End0
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_0 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 0 12 = true := by decide +kernel
theorem part_12 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 12 12 = true := by decide +kernel
theorem part_24 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 24 12 = true := by decide +kernel
theorem part_36 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 36 12 = true := by decide +kernel
theorem part_48 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 48 12 = true := by decide +kernel
theorem part_60 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 60 12 = true := by decide +kernel
theorem part_72 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 72 12 = true := by decide +kernel
theorem part_84 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 84 12 = true := by decide +kernel
theorem part_96 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 96 12 = true := by decide +kernel
theorem part_108 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 108 12 = true := by decide +kernel
theorem part_120 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 120 12 = true := by decide +kernel
theorem part_132 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 132 12 = true := by decide +kernel
theorem part_144 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 144 12 = true := by decide +kernel
theorem part_156 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 156 12 = true := by decide +kernel
theorem part_168 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 168 12 = true := by decide +kernel
theorem part_180 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 180 12 = true := by decide +kernel
theorem part_192 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 192 12 = true := by decide +kernel
theorem part_204 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 204 12 = true := by decide +kernel
theorem part_216 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 216 12 = true := by decide +kernel
theorem part_228 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 228 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 0 ≤ i) (b : i < 240) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 12 then ends_get part_0 (by omega) (by omega)
  else if h : i < 24 then ends_get part_12 (by omega) (by omega)
  else if h : i < 36 then ends_get part_24 (by omega) (by omega)
  else if h : i < 48 then ends_get part_36 (by omega) (by omega)
  else if h : i < 60 then ends_get part_48 (by omega) (by omega)
  else if h : i < 72 then ends_get part_60 (by omega) (by omega)
  else if h : i < 84 then ends_get part_72 (by omega) (by omega)
  else if h : i < 96 then ends_get part_84 (by omega) (by omega)
  else if h : i < 108 then ends_get part_96 (by omega) (by omega)
  else if h : i < 120 then ends_get part_108 (by omega) (by omega)
  else if h : i < 132 then ends_get part_120 (by omega) (by omega)
  else if h : i < 144 then ends_get part_132 (by omega) (by omega)
  else if h : i < 156 then ends_get part_144 (by omega) (by omega)
  else if h : i < 168 then ends_get part_156 (by omega) (by omega)
  else if h : i < 180 then ends_get part_168 (by omega) (by omega)
  else if h : i < 192 then ends_get part_180 (by omega) (by omega)
  else if h : i < 204 then ends_get part_192 (by omega) (by omega)
  else if h : i < 216 then ends_get part_204 (by omega) (by omega)
  else if h : i < 228 then ends_get part_216 (by omega) (by omega)
  else ends_get part_228 (by omega) (by omega)

end Domino.Motif.PageCells.End0
