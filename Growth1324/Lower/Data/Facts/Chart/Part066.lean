module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1357 to 1372 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1357 : rowsAt 1357 2 = true := by decide +kernel
theorem rows1359 : rowsAt 1359 2 = true := by decide +kernel
theorem rows1361 : rowsAt 1361 2 = true := by decide +kernel
theorem rows1363 : rowsAt 1363 2 = true := by decide +kernel
theorem rows1365 : rowsAt 1365 2 = true := by decide +kernel
theorem rows1367 : rowsAt 1367 2 = true := by decide +kernel
theorem rows1369 : rowsAt 1369 2 = true := by decide +kernel
theorem rows1371 : rowsAt 1371 2 = true := by decide +kernel

theorem part1357 : shared.Region MenuPage.config 1357 1359 0 2498 := region_at (by decide) rows1357 rfl
theorem part1359 : shared.Region MenuPage.config 1359 1361 0 2498 := region_at (by decide) rows1359 rfl
theorem part1361 : shared.Region MenuPage.config 1361 1363 0 2498 := region_at (by decide) rows1361 rfl
theorem part1363 : shared.Region MenuPage.config 1363 1365 0 2498 := region_at (by decide) rows1363 rfl
theorem part1365 : shared.Region MenuPage.config 1365 1367 0 2498 := region_at (by decide) rows1365 rfl
theorem part1367 : shared.Region MenuPage.config 1367 1369 0 2498 := region_at (by decide) rows1367 rfl
theorem part1369 : shared.Region MenuPage.config 1369 1371 0 2498 := region_at (by decide) rows1369 rfl
theorem part1371 : shared.Region MenuPage.config 1371 1373 0 2498 := region_at (by decide) rows1371 rfl

theorem to1361 : shared.Region MenuPage.config 1357 1361 0 2498 := part1357.rows part1359
theorem to1363 : shared.Region MenuPage.config 1357 1363 0 2498 := to1361.rows part1361
theorem to1365 : shared.Region MenuPage.config 1357 1365 0 2498 := to1363.rows part1363
theorem to1367 : shared.Region MenuPage.config 1357 1367 0 2498 := to1365.rows part1365
theorem to1369 : shared.Region MenuPage.config 1357 1369 0 2498 := to1367.rows part1367
theorem to1371 : shared.Region MenuPage.config 1357 1371 0 2498 := to1369.rows part1369

/-- All rows of this module. -/
theorem region1357 : shared.Region MenuPage.config 1357 1373 0 2498 := to1371.rows part1371

end Domino.Motif.TreeChart
