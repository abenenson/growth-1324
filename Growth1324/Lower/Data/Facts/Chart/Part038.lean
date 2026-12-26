module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 909 to 924 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows909 : rowsAt 909 2 = true := by decide +kernel
theorem rows911 : rowsAt 911 2 = true := by decide +kernel
theorem rows913 : rowsAt 913 2 = true := by decide +kernel
theorem rows915 : rowsAt 915 2 = true := by decide +kernel
theorem rows917 : rowsAt 917 2 = true := by decide +kernel
theorem rows919 : rowsAt 919 2 = true := by decide +kernel
theorem rows921 : rowsAt 921 2 = true := by decide +kernel
theorem rows923 : rowsAt 923 2 = true := by decide +kernel

theorem part909 : shared.Region MenuPage.config 909 911 0 2498 := region_at (by decide) rows909 rfl
theorem part911 : shared.Region MenuPage.config 911 913 0 2498 := region_at (by decide) rows911 rfl
theorem part913 : shared.Region MenuPage.config 913 915 0 2498 := region_at (by decide) rows913 rfl
theorem part915 : shared.Region MenuPage.config 915 917 0 2498 := region_at (by decide) rows915 rfl
theorem part917 : shared.Region MenuPage.config 917 919 0 2498 := region_at (by decide) rows917 rfl
theorem part919 : shared.Region MenuPage.config 919 921 0 2498 := region_at (by decide) rows919 rfl
theorem part921 : shared.Region MenuPage.config 921 923 0 2498 := region_at (by decide) rows921 rfl
theorem part923 : shared.Region MenuPage.config 923 925 0 2498 := region_at (by decide) rows923 rfl

theorem to913 : shared.Region MenuPage.config 909 913 0 2498 := part909.rows part911
theorem to915 : shared.Region MenuPage.config 909 915 0 2498 := to913.rows part913
theorem to917 : shared.Region MenuPage.config 909 917 0 2498 := to915.rows part915
theorem to919 : shared.Region MenuPage.config 909 919 0 2498 := to917.rows part917
theorem to921 : shared.Region MenuPage.config 909 921 0 2498 := to919.rows part919
theorem to923 : shared.Region MenuPage.config 909 923 0 2498 := to921.rows part921

/-- All rows of this module. -/
theorem region909 : shared.Region MenuPage.config 909 925 0 2498 := to923.rows part923

end Domino.Motif.TreeChart
