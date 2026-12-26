module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2349 to 2364 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2349 : rowsAt 2349 2 = true := by decide +kernel
theorem rows2351 : rowsAt 2351 2 = true := by decide +kernel
theorem rows2353 : rowsAt 2353 2 = true := by decide +kernel
theorem rows2355 : rowsAt 2355 2 = true := by decide +kernel
theorem rows2357 : rowsAt 2357 2 = true := by decide +kernel
theorem rows2359 : rowsAt 2359 2 = true := by decide +kernel
theorem rows2361 : rowsAt 2361 2 = true := by decide +kernel
theorem rows2363 : rowsAt 2363 2 = true := by decide +kernel

theorem part2349 : shared.Region MenuPage.config 2349 2351 0 2498 := region_at (by decide) rows2349 rfl
theorem part2351 : shared.Region MenuPage.config 2351 2353 0 2498 := region_at (by decide) rows2351 rfl
theorem part2353 : shared.Region MenuPage.config 2353 2355 0 2498 := region_at (by decide) rows2353 rfl
theorem part2355 : shared.Region MenuPage.config 2355 2357 0 2498 := region_at (by decide) rows2355 rfl
theorem part2357 : shared.Region MenuPage.config 2357 2359 0 2498 := region_at (by decide) rows2357 rfl
theorem part2359 : shared.Region MenuPage.config 2359 2361 0 2498 := region_at (by decide) rows2359 rfl
theorem part2361 : shared.Region MenuPage.config 2361 2363 0 2498 := region_at (by decide) rows2361 rfl
theorem part2363 : shared.Region MenuPage.config 2363 2365 0 2498 := region_at (by decide) rows2363 rfl

theorem to2353 : shared.Region MenuPage.config 2349 2353 0 2498 := part2349.rows part2351
theorem to2355 : shared.Region MenuPage.config 2349 2355 0 2498 := to2353.rows part2353
theorem to2357 : shared.Region MenuPage.config 2349 2357 0 2498 := to2355.rows part2355
theorem to2359 : shared.Region MenuPage.config 2349 2359 0 2498 := to2357.rows part2357
theorem to2361 : shared.Region MenuPage.config 2349 2361 0 2498 := to2359.rows part2359
theorem to2363 : shared.Region MenuPage.config 2349 2363 0 2498 := to2361.rows part2361

/-- All rows of this module. -/
theorem region2349 : shared.Region MenuPage.config 2349 2365 0 2498 := to2363.rows part2363

end Domino.Motif.TreeChart
