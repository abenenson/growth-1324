module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 2. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip02
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_0_2063 : sweep Data.Quotes.all Data.Shards.Partners 0 2063 20 = true := by decide +kernel
theorem part_0_2083 : sweep Data.Quotes.all Data.Shards.Partners 0 2083 20 = true := by decide +kernel
theorem part_0_2103 : sweep Data.Quotes.all Data.Shards.Partners 0 2103 20 = true := by decide +kernel
theorem part_0_2123 : sweep Data.Quotes.all Data.Shards.Partners 0 2123 20 = true := by decide +kernel
theorem part_0_2143 : sweep Data.Quotes.all Data.Shards.Partners 0 2143 20 = true := by decide +kernel
theorem part_0_2163 : sweep Data.Quotes.all Data.Shards.Partners 0 2163 20 = true := by decide +kernel
theorem part_0_2183 : sweep Data.Quotes.all Data.Shards.Partners 0 2183 20 = true := by decide +kernel
theorem part_0_2203 : sweep Data.Quotes.all Data.Shards.Partners 0 2203 20 = true := by decide +kernel
theorem part_0_2223 : sweep Data.Quotes.all Data.Shards.Partners 0 2223 20 = true := by decide +kernel
theorem part_0_2243 : sweep Data.Quotes.all Data.Shards.Partners 0 2243 20 = true := by decide +kernel
theorem part_0_2263 : sweep Data.Quotes.all Data.Shards.Partners 0 2263 20 = true := by decide +kernel
theorem part_0_2283 : sweep Data.Quotes.all Data.Shards.Partners 0 2283 20 = true := by decide +kernel
theorem part_0_2303 : sweep Data.Quotes.all Data.Shards.Partners 0 2303 20 = true := by decide +kernel
theorem part_0_2323 : sweep Data.Quotes.all Data.Shards.Partners 0 2323 20 = true := by decide +kernel
theorem part_0_2343 : sweep Data.Quotes.all Data.Shards.Partners 0 2343 20 = true := by decide +kernel
theorem part_0_2363 : sweep Data.Quotes.all Data.Shards.Partners 0 2363 20 = true := by decide +kernel
theorem part_0_2383 : sweep Data.Quotes.all Data.Shards.Partners 0 2383 17 = true := by decide +kernel
/-- Partner page 0 in the rows 2063 to 2399. -/
theorem at_0_2063 {i : ℕ} (a : 2063 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 0 = true :=
  if h : i < 2083 then sweep_get part_0_2063 (by omega) (by omega)
  else if h : i < 2103 then sweep_get part_0_2083 (by omega) (by omega)
  else if h : i < 2123 then sweep_get part_0_2103 (by omega) (by omega)
  else if h : i < 2143 then sweep_get part_0_2123 (by omega) (by omega)
  else if h : i < 2163 then sweep_get part_0_2143 (by omega) (by omega)
  else if h : i < 2183 then sweep_get part_0_2163 (by omega) (by omega)
  else if h : i < 2203 then sweep_get part_0_2183 (by omega) (by omega)
  else if h : i < 2223 then sweep_get part_0_2203 (by omega) (by omega)
  else if h : i < 2243 then sweep_get part_0_2223 (by omega) (by omega)
  else if h : i < 2263 then sweep_get part_0_2243 (by omega) (by omega)
  else if h : i < 2283 then sweep_get part_0_2263 (by omega) (by omega)
  else if h : i < 2303 then sweep_get part_0_2283 (by omega) (by omega)
  else if h : i < 2323 then sweep_get part_0_2303 (by omega) (by omega)
  else if h : i < 2343 then sweep_get part_0_2323 (by omega) (by omega)
  else if h : i < 2363 then sweep_get part_0_2343 (by omega) (by omega)
  else if h : i < 2383 then sweep_get part_0_2363 (by omega) (by omega)
  else sweep_get part_0_2383 (by omega) (by omega)

theorem part_1_127 : sweep Data.Quotes.all Data.Shards.Partners 1 127 20 = true := by decide +kernel
theorem part_1_147 : sweep Data.Quotes.all Data.Shards.Partners 1 147 20 = true := by decide +kernel
theorem part_1_167 : sweep Data.Quotes.all Data.Shards.Partners 1 167 20 = true := by decide +kernel
theorem part_1_187 : sweep Data.Quotes.all Data.Shards.Partners 1 187 20 = true := by decide +kernel
theorem part_1_207 : sweep Data.Quotes.all Data.Shards.Partners 1 207 20 = true := by decide +kernel
theorem part_1_227 : sweep Data.Quotes.all Data.Shards.Partners 1 227 20 = true := by decide +kernel
theorem part_1_247 : sweep Data.Quotes.all Data.Shards.Partners 1 247 20 = true := by decide +kernel
theorem part_1_267 : sweep Data.Quotes.all Data.Shards.Partners 1 267 20 = true := by decide +kernel
theorem part_1_287 : sweep Data.Quotes.all Data.Shards.Partners 1 287 20 = true := by decide +kernel
theorem part_1_307 : sweep Data.Quotes.all Data.Shards.Partners 1 307 20 = true := by decide +kernel
theorem part_1_327 : sweep Data.Quotes.all Data.Shards.Partners 1 327 20 = true := by decide +kernel
theorem part_1_347 : sweep Data.Quotes.all Data.Shards.Partners 1 347 20 = true := by decide +kernel
theorem part_1_367 : sweep Data.Quotes.all Data.Shards.Partners 1 367 20 = true := by decide +kernel
theorem part_1_387 : sweep Data.Quotes.all Data.Shards.Partners 1 387 20 = true := by decide +kernel
theorem part_1_407 : sweep Data.Quotes.all Data.Shards.Partners 1 407 20 = true := by decide +kernel
theorem part_1_427 : sweep Data.Quotes.all Data.Shards.Partners 1 427 20 = true := by decide +kernel
theorem part_1_447 : sweep Data.Quotes.all Data.Shards.Partners 1 447 20 = true := by decide +kernel
theorem part_1_467 : sweep Data.Quotes.all Data.Shards.Partners 1 467 20 = true := by decide +kernel
theorem part_1_487 : sweep Data.Quotes.all Data.Shards.Partners 1 487 20 = true := by decide +kernel
theorem part_1_507 : sweep Data.Quotes.all Data.Shards.Partners 1 507 20 = true := by decide +kernel
theorem part_1_527 : sweep Data.Quotes.all Data.Shards.Partners 1 527 20 = true := by decide +kernel
theorem part_1_547 : sweep Data.Quotes.all Data.Shards.Partners 1 547 20 = true := by decide +kernel
theorem part_1_567 : sweep Data.Quotes.all Data.Shards.Partners 1 567 20 = true := by decide +kernel
theorem part_1_587 : sweep Data.Quotes.all Data.Shards.Partners 1 587 20 = true := by decide +kernel
theorem part_1_607 : sweep Data.Quotes.all Data.Shards.Partners 1 607 20 = true := by decide +kernel
theorem part_1_627 : sweep Data.Quotes.all Data.Shards.Partners 1 627 20 = true := by decide +kernel
theorem part_1_647 : sweep Data.Quotes.all Data.Shards.Partners 1 647 20 = true := by decide +kernel
theorem part_1_667 : sweep Data.Quotes.all Data.Shards.Partners 1 667 20 = true := by decide +kernel
theorem part_1_687 : sweep Data.Quotes.all Data.Shards.Partners 1 687 20 = true := by decide +kernel
theorem part_1_707 : sweep Data.Quotes.all Data.Shards.Partners 1 707 20 = true := by decide +kernel
theorem part_1_727 : sweep Data.Quotes.all Data.Shards.Partners 1 727 20 = true := by decide +kernel
theorem part_1_747 : sweep Data.Quotes.all Data.Shards.Partners 1 747 20 = true := by decide +kernel
theorem part_1_767 : sweep Data.Quotes.all Data.Shards.Partners 1 767 20 = true := by decide +kernel
theorem part_1_787 : sweep Data.Quotes.all Data.Shards.Partners 1 787 3 = true := by decide +kernel
/-- Partner page 1 in the rows 127 to 789. -/
theorem at_1_127 {i : ℕ} (a : 127 ≤ i) (b : i < 790) :
    rowTest Data.Quotes.all Data.Shards.Partners i 1 = true :=
  if h : i < 147 then sweep_get part_1_127 (by omega) (by omega)
  else if h : i < 167 then sweep_get part_1_147 (by omega) (by omega)
  else if h : i < 187 then sweep_get part_1_167 (by omega) (by omega)
  else if h : i < 207 then sweep_get part_1_187 (by omega) (by omega)
  else if h : i < 227 then sweep_get part_1_207 (by omega) (by omega)
  else if h : i < 247 then sweep_get part_1_227 (by omega) (by omega)
  else if h : i < 267 then sweep_get part_1_247 (by omega) (by omega)
  else if h : i < 287 then sweep_get part_1_267 (by omega) (by omega)
  else if h : i < 307 then sweep_get part_1_287 (by omega) (by omega)
  else if h : i < 327 then sweep_get part_1_307 (by omega) (by omega)
  else if h : i < 347 then sweep_get part_1_327 (by omega) (by omega)
  else if h : i < 367 then sweep_get part_1_347 (by omega) (by omega)
  else if h : i < 387 then sweep_get part_1_367 (by omega) (by omega)
  else if h : i < 407 then sweep_get part_1_387 (by omega) (by omega)
  else if h : i < 427 then sweep_get part_1_407 (by omega) (by omega)
  else if h : i < 447 then sweep_get part_1_427 (by omega) (by omega)
  else if h : i < 467 then sweep_get part_1_447 (by omega) (by omega)
  else if h : i < 487 then sweep_get part_1_467 (by omega) (by omega)
  else if h : i < 507 then sweep_get part_1_487 (by omega) (by omega)
  else if h : i < 527 then sweep_get part_1_507 (by omega) (by omega)
  else if h : i < 547 then sweep_get part_1_527 (by omega) (by omega)
  else if h : i < 567 then sweep_get part_1_547 (by omega) (by omega)
  else if h : i < 587 then sweep_get part_1_567 (by omega) (by omega)
  else if h : i < 607 then sweep_get part_1_587 (by omega) (by omega)
  else if h : i < 627 then sweep_get part_1_607 (by omega) (by omega)
  else if h : i < 647 then sweep_get part_1_627 (by omega) (by omega)
  else if h : i < 667 then sweep_get part_1_647 (by omega) (by omega)
  else if h : i < 687 then sweep_get part_1_667 (by omega) (by omega)
  else if h : i < 707 then sweep_get part_1_687 (by omega) (by omega)
  else if h : i < 727 then sweep_get part_1_707 (by omega) (by omega)
  else if h : i < 747 then sweep_get part_1_727 (by omega) (by omega)
  else if h : i < 767 then sweep_get part_1_747 (by omega) (by omega)
  else if h : i < 787 then sweep_get part_1_767 (by omega) (by omega)
  else sweep_get part_1_787 (by omega) (by omega)

end Domino.Motif.PageCells.Strip02
