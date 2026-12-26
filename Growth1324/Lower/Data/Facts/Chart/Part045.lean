module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1021 to 1036 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1021 : rowsAt 1021 2 = true := by decide +kernel
theorem rows1023 : rowsAt 1023 2 = true := by decide +kernel
theorem rows1025 : rowsAt 1025 2 = true := by decide +kernel
theorem rows1027 : rowsAt 1027 2 = true := by decide +kernel
theorem rows1029 : rowsAt 1029 2 = true := by decide +kernel
theorem rows1031 : rowsAt 1031 2 = true := by decide +kernel
theorem rows1033 : rowsAt 1033 2 = true := by decide +kernel
theorem rows1035 : rowsAt 1035 2 = true := by decide +kernel

theorem part1021 : shared.Region MenuPage.config 1021 1023 0 2498 := region_at (by decide) rows1021 rfl
theorem part1023 : shared.Region MenuPage.config 1023 1025 0 2498 := region_at (by decide) rows1023 rfl
theorem part1025 : shared.Region MenuPage.config 1025 1027 0 2498 := region_at (by decide) rows1025 rfl
theorem part1027 : shared.Region MenuPage.config 1027 1029 0 2498 := region_at (by decide) rows1027 rfl
theorem part1029 : shared.Region MenuPage.config 1029 1031 0 2498 := region_at (by decide) rows1029 rfl
theorem part1031 : shared.Region MenuPage.config 1031 1033 0 2498 := region_at (by decide) rows1031 rfl
theorem part1033 : shared.Region MenuPage.config 1033 1035 0 2498 := region_at (by decide) rows1033 rfl
theorem part1035 : shared.Region MenuPage.config 1035 1037 0 2498 := region_at (by decide) rows1035 rfl

theorem to1025 : shared.Region MenuPage.config 1021 1025 0 2498 := part1021.rows part1023
theorem to1027 : shared.Region MenuPage.config 1021 1027 0 2498 := to1025.rows part1025
theorem to1029 : shared.Region MenuPage.config 1021 1029 0 2498 := to1027.rows part1027
theorem to1031 : shared.Region MenuPage.config 1021 1031 0 2498 := to1029.rows part1029
theorem to1033 : shared.Region MenuPage.config 1021 1033 0 2498 := to1031.rows part1031
theorem to1035 : shared.Region MenuPage.config 1021 1035 0 2498 := to1033.rows part1033

/-- All rows of this module. -/
theorem region1021 : shared.Region MenuPage.config 1021 1037 0 2498 := to1035.rows part1035

end Domino.Motif.TreeChart
