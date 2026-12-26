module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 49 to 72 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows49 : rowsAt 49 3 = true := by decide +kernel
theorem rows52 : rowsAt 52 3 = true := by decide +kernel
theorem rows55 : rowsAt 55 3 = true := by decide +kernel
theorem rows58 : rowsAt 58 3 = true := by decide +kernel
theorem rows61 : rowsAt 61 3 = true := by decide +kernel
theorem rows64 : rowsAt 64 3 = true := by decide +kernel
theorem rows67 : rowsAt 67 3 = true := by decide +kernel
theorem rows70 : rowsAt 70 3 = true := by decide +kernel

theorem part49 : shared.Region MenuPage.config 49 52 0 2498 := region_at (by decide) rows49 rfl
theorem part52 : shared.Region MenuPage.config 52 55 0 2498 := region_at (by decide) rows52 rfl
theorem part55 : shared.Region MenuPage.config 55 58 0 2498 := region_at (by decide) rows55 rfl
theorem part58 : shared.Region MenuPage.config 58 61 0 2498 := region_at (by decide) rows58 rfl
theorem part61 : shared.Region MenuPage.config 61 64 0 2498 := region_at (by decide) rows61 rfl
theorem part64 : shared.Region MenuPage.config 64 67 0 2498 := region_at (by decide) rows64 rfl
theorem part67 : shared.Region MenuPage.config 67 70 0 2498 := region_at (by decide) rows67 rfl
theorem part70 : shared.Region MenuPage.config 70 73 0 2498 := region_at (by decide) rows70 rfl

theorem to55 : shared.Region MenuPage.config 49 55 0 2498 := part49.rows part52
theorem to58 : shared.Region MenuPage.config 49 58 0 2498 := to55.rows part55
theorem to61 : shared.Region MenuPage.config 49 61 0 2498 := to58.rows part58
theorem to64 : shared.Region MenuPage.config 49 64 0 2498 := to61.rows part61
theorem to67 : shared.Region MenuPage.config 49 67 0 2498 := to64.rows part64
theorem to70 : shared.Region MenuPage.config 49 70 0 2498 := to67.rows part67

/-- All rows of this module. -/
theorem region49 : shared.Region MenuPage.config 49 73 0 2498 := to70.rows part70

end Domino.Motif.TreeChart
