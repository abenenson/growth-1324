module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1421 to 1436 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1421 : rowsAt 1421 2 = true := by decide +kernel
theorem rows1423 : rowsAt 1423 2 = true := by decide +kernel
theorem rows1425 : rowsAt 1425 2 = true := by decide +kernel
theorem rows1427 : rowsAt 1427 2 = true := by decide +kernel
theorem rows1429 : rowsAt 1429 2 = true := by decide +kernel
theorem rows1431 : rowsAt 1431 2 = true := by decide +kernel
theorem rows1433 : rowsAt 1433 2 = true := by decide +kernel
theorem rows1435 : rowsAt 1435 2 = true := by decide +kernel

theorem part1421 : shared.Region MenuPage.config 1421 1423 0 2498 := region_at (by decide) rows1421 rfl
theorem part1423 : shared.Region MenuPage.config 1423 1425 0 2498 := region_at (by decide) rows1423 rfl
theorem part1425 : shared.Region MenuPage.config 1425 1427 0 2498 := region_at (by decide) rows1425 rfl
theorem part1427 : shared.Region MenuPage.config 1427 1429 0 2498 := region_at (by decide) rows1427 rfl
theorem part1429 : shared.Region MenuPage.config 1429 1431 0 2498 := region_at (by decide) rows1429 rfl
theorem part1431 : shared.Region MenuPage.config 1431 1433 0 2498 := region_at (by decide) rows1431 rfl
theorem part1433 : shared.Region MenuPage.config 1433 1435 0 2498 := region_at (by decide) rows1433 rfl
theorem part1435 : shared.Region MenuPage.config 1435 1437 0 2498 := region_at (by decide) rows1435 rfl

theorem to1425 : shared.Region MenuPage.config 1421 1425 0 2498 := part1421.rows part1423
theorem to1427 : shared.Region MenuPage.config 1421 1427 0 2498 := to1425.rows part1425
theorem to1429 : shared.Region MenuPage.config 1421 1429 0 2498 := to1427.rows part1427
theorem to1431 : shared.Region MenuPage.config 1421 1431 0 2498 := to1429.rows part1429
theorem to1433 : shared.Region MenuPage.config 1421 1433 0 2498 := to1431.rows part1431
theorem to1435 : shared.Region MenuPage.config 1421 1435 0 2498 := to1433.rows part1433

/-- All rows of this module. -/
theorem region1421 : shared.Region MenuPage.config 1421 1437 0 2498 := to1435.rows part1435

end Domino.Motif.TreeChart
