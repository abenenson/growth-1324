module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FourRows
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks
public import Growth1324.Lower.Data.Prices.Packs.ShortPageLanes

/-! Short pages of the rows 480 to 719: the ordinary test with the stored lists. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.End2
open Domino.Motif.PageCells.Groups (ends ends_get endOk)
open Growth1324.Lower

theorem part_480 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 480 12 = true := by decide +kernel
theorem part_492 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 492 12 = true := by decide +kernel
theorem part_504 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 504 12 = true := by decide +kernel
theorem part_516 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 516 12 = true := by decide +kernel
theorem part_528 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 528 12 = true := by decide +kernel
theorem part_540 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 540 12 = true := by decide +kernel
theorem part_552 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 552 12 = true := by decide +kernel
theorem part_564 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 564 12 = true := by decide +kernel
theorem part_576 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 576 12 = true := by decide +kernel
theorem part_588 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 588 12 = true := by decide +kernel
theorem part_600 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 600 12 = true := by decide +kernel
theorem part_612 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 612 12 = true := by decide +kernel
theorem part_624 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 624 12 = true := by decide +kernel
theorem part_636 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 636 12 = true := by decide +kernel
theorem part_648 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 648 12 = true := by decide +kernel
theorem part_660 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 660 12 = true := by decide +kernel
theorem part_672 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 672 12 = true := by decide +kernel
theorem part_684 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 684 12 = true := by decide +kernel
theorem part_696 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 696 12 = true := by decide +kernel
theorem part_708 : ends Data.Quotes.all Data.Shards.Partners Data.ShortLists 708 12 = true := by decide +kernel
theorem rows {i : ℕ} (a : 480 ≤ i) (b : i < 720) :
    endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 492 then ends_get part_480 (by omega) (by omega)
  else if h : i < 504 then ends_get part_492 (by omega) (by omega)
  else if h : i < 516 then ends_get part_504 (by omega) (by omega)
  else if h : i < 528 then ends_get part_516 (by omega) (by omega)
  else if h : i < 540 then ends_get part_528 (by omega) (by omega)
  else if h : i < 552 then ends_get part_540 (by omega) (by omega)
  else if h : i < 564 then ends_get part_552 (by omega) (by omega)
  else if h : i < 576 then ends_get part_564 (by omega) (by omega)
  else if h : i < 588 then ends_get part_576 (by omega) (by omega)
  else if h : i < 600 then ends_get part_588 (by omega) (by omega)
  else if h : i < 612 then ends_get part_600 (by omega) (by omega)
  else if h : i < 624 then ends_get part_612 (by omega) (by omega)
  else if h : i < 636 then ends_get part_624 (by omega) (by omega)
  else if h : i < 648 then ends_get part_636 (by omega) (by omega)
  else if h : i < 660 then ends_get part_648 (by omega) (by omega)
  else if h : i < 672 then ends_get part_660 (by omega) (by omega)
  else if h : i < 684 then ends_get part_672 (by omega) (by omega)
  else if h : i < 696 then ends_get part_684 (by omega) (by omega)
  else if h : i < 708 then ends_get part_696 (by omega) (by omega)
  else ends_get part_708 (by omega) (by omega)

end Domino.Motif.PageCells.End2
