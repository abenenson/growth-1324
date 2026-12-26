module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 0. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip00
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_0_63 : sweep Data.Quotes.all Data.Shards.Partners 0 63 50 = true := by decide +kernel
theorem part_0_113 : sweep Data.Quotes.all Data.Shards.Partners 0 113 50 = true := by decide +kernel
theorem part_0_163 : sweep Data.Quotes.all Data.Shards.Partners 0 163 50 = true := by decide +kernel
theorem part_0_213 : sweep Data.Quotes.all Data.Shards.Partners 0 213 50 = true := by decide +kernel
theorem part_0_263 : sweep Data.Quotes.all Data.Shards.Partners 0 263 50 = true := by decide +kernel
theorem part_0_313 : sweep Data.Quotes.all Data.Shards.Partners 0 313 50 = true := by decide +kernel
theorem part_0_363 : sweep Data.Quotes.all Data.Shards.Partners 0 363 50 = true := by decide +kernel
theorem part_0_413 : sweep Data.Quotes.all Data.Shards.Partners 0 413 50 = true := by decide +kernel
theorem part_0_463 : sweep Data.Quotes.all Data.Shards.Partners 0 463 50 = true := by decide +kernel
theorem part_0_513 : sweep Data.Quotes.all Data.Shards.Partners 0 513 50 = true := by decide +kernel
theorem part_0_563 : sweep Data.Quotes.all Data.Shards.Partners 0 563 50 = true := by decide +kernel
theorem part_0_613 : sweep Data.Quotes.all Data.Shards.Partners 0 613 50 = true := by decide +kernel
theorem part_0_663 : sweep Data.Quotes.all Data.Shards.Partners 0 663 50 = true := by decide +kernel
theorem part_0_713 : sweep Data.Quotes.all Data.Shards.Partners 0 713 50 = true := by decide +kernel
theorem part_0_763 : sweep Data.Quotes.all Data.Shards.Partners 0 763 50 = true := by decide +kernel
theorem part_0_813 : sweep Data.Quotes.all Data.Shards.Partners 0 813 50 = true := by decide +kernel
theorem part_0_863 : sweep Data.Quotes.all Data.Shards.Partners 0 863 50 = true := by decide +kernel
theorem part_0_913 : sweep Data.Quotes.all Data.Shards.Partners 0 913 50 = true := by decide +kernel
theorem part_0_963 : sweep Data.Quotes.all Data.Shards.Partners 0 963 50 = true := by decide +kernel
theorem part_0_1013 : sweep Data.Quotes.all Data.Shards.Partners 0 1013 50 = true := by decide +kernel
/-- Partner page 0 in the rows 63 to 1062. -/
theorem at_0_63 {i : ℕ} (a : 63 ≤ i) (b : i < 1063) :
    rowTest Data.Quotes.all Data.Shards.Partners i 0 = true :=
  if h : i < 113 then sweep_get part_0_63 (by omega) (by omega)
  else if h : i < 163 then sweep_get part_0_113 (by omega) (by omega)
  else if h : i < 213 then sweep_get part_0_163 (by omega) (by omega)
  else if h : i < 263 then sweep_get part_0_213 (by omega) (by omega)
  else if h : i < 313 then sweep_get part_0_263 (by omega) (by omega)
  else if h : i < 363 then sweep_get part_0_313 (by omega) (by omega)
  else if h : i < 413 then sweep_get part_0_363 (by omega) (by omega)
  else if h : i < 463 then sweep_get part_0_413 (by omega) (by omega)
  else if h : i < 513 then sweep_get part_0_463 (by omega) (by omega)
  else if h : i < 563 then sweep_get part_0_513 (by omega) (by omega)
  else if h : i < 613 then sweep_get part_0_563 (by omega) (by omega)
  else if h : i < 663 then sweep_get part_0_613 (by omega) (by omega)
  else if h : i < 713 then sweep_get part_0_663 (by omega) (by omega)
  else if h : i < 763 then sweep_get part_0_713 (by omega) (by omega)
  else if h : i < 813 then sweep_get part_0_763 (by omega) (by omega)
  else if h : i < 863 then sweep_get part_0_813 (by omega) (by omega)
  else if h : i < 913 then sweep_get part_0_863 (by omega) (by omega)
  else if h : i < 963 then sweep_get part_0_913 (by omega) (by omega)
  else if h : i < 1013 then sweep_get part_0_963 (by omega) (by omega)
  else sweep_get part_0_1013 (by omega) (by omega)

end Domino.Motif.PageCells.Strip00
