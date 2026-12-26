module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1437 to 1452 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1437 : rowsAt 1437 2 = true := by decide +kernel
theorem rows1439 : rowsAt 1439 2 = true := by decide +kernel
theorem rows1441 : rowsAt 1441 2 = true := by decide +kernel
theorem rows1443 : rowsAt 1443 2 = true := by decide +kernel
theorem rows1445 : rowsAt 1445 2 = true := by decide +kernel
theorem rows1447 : rowsAt 1447 2 = true := by decide +kernel
theorem rows1449 : rowsAt 1449 2 = true := by decide +kernel
theorem rows1451 : rowsAt 1451 2 = true := by decide +kernel

theorem part1437 : shared.Region MenuPage.config 1437 1439 0 2498 := region_at (by decide) rows1437 rfl
theorem part1439 : shared.Region MenuPage.config 1439 1441 0 2498 := region_at (by decide) rows1439 rfl
theorem part1441 : shared.Region MenuPage.config 1441 1443 0 2498 := region_at (by decide) rows1441 rfl
theorem part1443 : shared.Region MenuPage.config 1443 1445 0 2498 := region_at (by decide) rows1443 rfl
theorem part1445 : shared.Region MenuPage.config 1445 1447 0 2498 := region_at (by decide) rows1445 rfl
theorem part1447 : shared.Region MenuPage.config 1447 1449 0 2498 := region_at (by decide) rows1447 rfl
theorem part1449 : shared.Region MenuPage.config 1449 1451 0 2498 := region_at (by decide) rows1449 rfl
theorem part1451 : shared.Region MenuPage.config 1451 1453 0 2498 := region_at (by decide) rows1451 rfl

theorem to1441 : shared.Region MenuPage.config 1437 1441 0 2498 := part1437.rows part1439
theorem to1443 : shared.Region MenuPage.config 1437 1443 0 2498 := to1441.rows part1441
theorem to1445 : shared.Region MenuPage.config 1437 1445 0 2498 := to1443.rows part1443
theorem to1447 : shared.Region MenuPage.config 1437 1447 0 2498 := to1445.rows part1445
theorem to1449 : shared.Region MenuPage.config 1437 1449 0 2498 := to1447.rows part1447
theorem to1451 : shared.Region MenuPage.config 1437 1451 0 2498 := to1449.rows part1449

/-- All rows of this module. -/
theorem region1437 : shared.Region MenuPage.config 1437 1453 0 2498 := to1451.rows part1451

end Domino.Motif.TreeChart
