module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 73 to 96 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows73 : rowsAt 73 3 = true := by decide +kernel
theorem rows76 : rowsAt 76 3 = true := by decide +kernel
theorem rows79 : rowsAt 79 3 = true := by decide +kernel
theorem rows82 : rowsAt 82 3 = true := by decide +kernel
theorem rows85 : rowsAt 85 3 = true := by decide +kernel
theorem rows88 : rowsAt 88 3 = true := by decide +kernel
theorem rows91 : rowsAt 91 3 = true := by decide +kernel
theorem rows94 : rowsAt 94 3 = true := by decide +kernel

theorem part73 : shared.Region MenuPage.config 73 76 0 2498 := region_at (by decide) rows73 rfl
theorem part76 : shared.Region MenuPage.config 76 79 0 2498 := region_at (by decide) rows76 rfl
theorem part79 : shared.Region MenuPage.config 79 82 0 2498 := region_at (by decide) rows79 rfl
theorem part82 : shared.Region MenuPage.config 82 85 0 2498 := region_at (by decide) rows82 rfl
theorem part85 : shared.Region MenuPage.config 85 88 0 2498 := region_at (by decide) rows85 rfl
theorem part88 : shared.Region MenuPage.config 88 91 0 2498 := region_at (by decide) rows88 rfl
theorem part91 : shared.Region MenuPage.config 91 94 0 2498 := region_at (by decide) rows91 rfl
theorem part94 : shared.Region MenuPage.config 94 97 0 2498 := region_at (by decide) rows94 rfl

theorem to79 : shared.Region MenuPage.config 73 79 0 2498 := part73.rows part76
theorem to82 : shared.Region MenuPage.config 73 82 0 2498 := to79.rows part79
theorem to85 : shared.Region MenuPage.config 73 85 0 2498 := to82.rows part82
theorem to88 : shared.Region MenuPage.config 73 88 0 2498 := to85.rows part85
theorem to91 : shared.Region MenuPage.config 73 91 0 2498 := to88.rows part88
theorem to94 : shared.Region MenuPage.config 73 94 0 2498 := to91.rows part91

/-- All rows of this module. -/
theorem region73 : shared.Region MenuPage.config 73 97 0 2498 := to94.rows part94

end Domino.Motif.TreeChart
