module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 121 to 144 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows121 : rowsAt 121 3 = true := by decide +kernel
theorem rows124 : rowsAt 124 3 = true := by decide +kernel
theorem rows127 : rowsAt 127 3 = true := by decide +kernel
theorem rows130 : rowsAt 130 3 = true := by decide +kernel
theorem rows133 : rowsAt 133 3 = true := by decide +kernel
theorem rows136 : rowsAt 136 3 = true := by decide +kernel
theorem rows139 : rowsAt 139 3 = true := by decide +kernel
theorem rows142 : rowsAt 142 3 = true := by decide +kernel

theorem part121 : shared.Region MenuPage.config 121 124 0 2498 := region_at (by decide) rows121 rfl
theorem part124 : shared.Region MenuPage.config 124 127 0 2498 := region_at (by decide) rows124 rfl
theorem part127 : shared.Region MenuPage.config 127 130 0 2498 := region_at (by decide) rows127 rfl
theorem part130 : shared.Region MenuPage.config 130 133 0 2498 := region_at (by decide) rows130 rfl
theorem part133 : shared.Region MenuPage.config 133 136 0 2498 := region_at (by decide) rows133 rfl
theorem part136 : shared.Region MenuPage.config 136 139 0 2498 := region_at (by decide) rows136 rfl
theorem part139 : shared.Region MenuPage.config 139 142 0 2498 := region_at (by decide) rows139 rfl
theorem part142 : shared.Region MenuPage.config 142 145 0 2498 := region_at (by decide) rows142 rfl

theorem to127 : shared.Region MenuPage.config 121 127 0 2498 := part121.rows part124
theorem to130 : shared.Region MenuPage.config 121 130 0 2498 := to127.rows part127
theorem to133 : shared.Region MenuPage.config 121 133 0 2498 := to130.rows part130
theorem to136 : shared.Region MenuPage.config 121 136 0 2498 := to133.rows part133
theorem to139 : shared.Region MenuPage.config 121 139 0 2498 := to136.rows part136
theorem to142 : shared.Region MenuPage.config 121 142 0 2498 := to139.rows part139

/-- All rows of this module. -/
theorem region121 : shared.Region MenuPage.config 121 145 0 2498 := to142.rows part142

end Domino.Motif.TreeChart
