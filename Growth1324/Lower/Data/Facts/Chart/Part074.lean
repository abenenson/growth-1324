module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1485 to 1500 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1485 : rowsAt 1485 2 = true := by decide +kernel
theorem rows1487 : rowsAt 1487 2 = true := by decide +kernel
theorem rows1489 : rowsAt 1489 2 = true := by decide +kernel
theorem rows1491 : rowsAt 1491 2 = true := by decide +kernel
theorem rows1493 : rowsAt 1493 2 = true := by decide +kernel
theorem rows1495 : rowsAt 1495 2 = true := by decide +kernel
theorem rows1497 : rowsAt 1497 2 = true := by decide +kernel
theorem rows1499 : rowsAt 1499 2 = true := by decide +kernel

theorem part1485 : shared.Region MenuPage.config 1485 1487 0 2498 := region_at (by decide) rows1485 rfl
theorem part1487 : shared.Region MenuPage.config 1487 1489 0 2498 := region_at (by decide) rows1487 rfl
theorem part1489 : shared.Region MenuPage.config 1489 1491 0 2498 := region_at (by decide) rows1489 rfl
theorem part1491 : shared.Region MenuPage.config 1491 1493 0 2498 := region_at (by decide) rows1491 rfl
theorem part1493 : shared.Region MenuPage.config 1493 1495 0 2498 := region_at (by decide) rows1493 rfl
theorem part1495 : shared.Region MenuPage.config 1495 1497 0 2498 := region_at (by decide) rows1495 rfl
theorem part1497 : shared.Region MenuPage.config 1497 1499 0 2498 := region_at (by decide) rows1497 rfl
theorem part1499 : shared.Region MenuPage.config 1499 1501 0 2498 := region_at (by decide) rows1499 rfl

theorem to1489 : shared.Region MenuPage.config 1485 1489 0 2498 := part1485.rows part1487
theorem to1491 : shared.Region MenuPage.config 1485 1491 0 2498 := to1489.rows part1489
theorem to1493 : shared.Region MenuPage.config 1485 1493 0 2498 := to1491.rows part1491
theorem to1495 : shared.Region MenuPage.config 1485 1495 0 2498 := to1493.rows part1493
theorem to1497 : shared.Region MenuPage.config 1485 1497 0 2498 := to1495.rows part1495
theorem to1499 : shared.Region MenuPage.config 1485 1499 0 2498 := to1497.rows part1497

/-- All rows of this module. -/
theorem region1485 : shared.Region MenuPage.config 1485 1501 0 2498 := to1499.rows part1499

end Domino.Motif.TreeChart
