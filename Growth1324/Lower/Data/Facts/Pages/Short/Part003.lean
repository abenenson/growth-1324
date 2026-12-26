module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 720 to 959: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End3
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_720 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 720 12 = true := by decide +kernel
theorem part_732 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 732 12 = true := by decide +kernel
theorem part_744 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 744 12 = true := by decide +kernel
theorem part_756 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 756 12 = true := by decide +kernel
theorem part_768 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 768 12 = true := by decide +kernel
theorem part_780 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 780 12 = true := by decide +kernel
theorem part_792 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 792 12 = true := by decide +kernel
theorem part_804 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 804 12 = true := by decide +kernel
theorem part_816 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 816 12 = true := by decide +kernel
theorem part_828 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 828 12 = true := by decide +kernel
theorem part_840 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 840 12 = true := by decide +kernel
theorem part_852 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 852 12 = true := by decide +kernel
theorem part_864 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 864 12 = true := by decide +kernel
theorem part_876 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 876 12 = true := by decide +kernel
theorem part_888 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 888 12 = true := by decide +kernel
theorem part_900 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 900 12 = true := by decide +kernel
theorem part_912 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 912 12 = true := by decide +kernel
theorem part_924 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 924 12 = true := by decide +kernel
theorem part_936 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 936 12 = true := by decide +kernel
theorem part_948 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 948 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 720 ≤ i) (b : i < 960) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 732 then ends_get part_720 (by omega) (by omega)
  else if h : i < 744 then ends_get part_732 (by omega) (by omega)
  else if h : i < 756 then ends_get part_744 (by omega) (by omega)
  else if h : i < 768 then ends_get part_756 (by omega) (by omega)
  else if h : i < 780 then ends_get part_768 (by omega) (by omega)
  else if h : i < 792 then ends_get part_780 (by omega) (by omega)
  else if h : i < 804 then ends_get part_792 (by omega) (by omega)
  else if h : i < 816 then ends_get part_804 (by omega) (by omega)
  else if h : i < 828 then ends_get part_816 (by omega) (by omega)
  else if h : i < 840 then ends_get part_828 (by omega) (by omega)
  else if h : i < 852 then ends_get part_840 (by omega) (by omega)
  else if h : i < 864 then ends_get part_852 (by omega) (by omega)
  else if h : i < 876 then ends_get part_864 (by omega) (by omega)
  else if h : i < 888 then ends_get part_876 (by omega) (by omega)
  else if h : i < 900 then ends_get part_888 (by omega) (by omega)
  else if h : i < 912 then ends_get part_900 (by omega) (by omega)
  else if h : i < 924 then ends_get part_912 (by omega) (by omega)
  else if h : i < 936 then ends_get part_924 (by omega) (by omega)
  else if h : i < 948 then ends_get part_936 (by omega) (by omega)
  else ends_get part_948 (by omega) (by omega)

end Domino.Motif.PageCells.End3
