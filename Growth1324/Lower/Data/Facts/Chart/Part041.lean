module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 957 to 972 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows957 : rowsAt 957 2 = true := by decide +kernel
theorem rows959 : rowsAt 959 2 = true := by decide +kernel
theorem rows961 : rowsAt 961 2 = true := by decide +kernel
theorem rows963 : rowsAt 963 2 = true := by decide +kernel
theorem rows965 : rowsAt 965 2 = true := by decide +kernel
theorem rows967 : rowsAt 967 2 = true := by decide +kernel
theorem rows969 : rowsAt 969 2 = true := by decide +kernel
theorem rows971 : rowsAt 971 2 = true := by decide +kernel

theorem part957 : shared.Region MenuPage.config 957 959 0 2498 := region_at (by decide) rows957 rfl
theorem part959 : shared.Region MenuPage.config 959 961 0 2498 := region_at (by decide) rows959 rfl
theorem part961 : shared.Region MenuPage.config 961 963 0 2498 := region_at (by decide) rows961 rfl
theorem part963 : shared.Region MenuPage.config 963 965 0 2498 := region_at (by decide) rows963 rfl
theorem part965 : shared.Region MenuPage.config 965 967 0 2498 := region_at (by decide) rows965 rfl
theorem part967 : shared.Region MenuPage.config 967 969 0 2498 := region_at (by decide) rows967 rfl
theorem part969 : shared.Region MenuPage.config 969 971 0 2498 := region_at (by decide) rows969 rfl
theorem part971 : shared.Region MenuPage.config 971 973 0 2498 := region_at (by decide) rows971 rfl

theorem to961 : shared.Region MenuPage.config 957 961 0 2498 := part957.rows part959
theorem to963 : shared.Region MenuPage.config 957 963 0 2498 := to961.rows part961
theorem to965 : shared.Region MenuPage.config 957 965 0 2498 := to963.rows part963
theorem to967 : shared.Region MenuPage.config 957 967 0 2498 := to965.rows part965
theorem to969 : shared.Region MenuPage.config 957 969 0 2498 := to967.rows part967
theorem to971 : shared.Region MenuPage.config 957 971 0 2498 := to969.rows part969

/-- All rows of this module. -/
theorem region957 : shared.Region MenuPage.config 957 973 0 2498 := to971.rows part971

end Domino.Motif.TreeChart
