module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3005 to 3020 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3005 : rowsAt 3005 2 = true := by decide +kernel
theorem rows3007 : rowsAt 3007 2 = true := by decide +kernel
theorem rows3009 : rowsAt 3009 2 = true := by decide +kernel
theorem rows3011 : rowsAt 3011 2 = true := by decide +kernel
theorem rows3013 : rowsAt 3013 2 = true := by decide +kernel
theorem rows3015 : rowsAt 3015 2 = true := by decide +kernel
theorem rows3017 : rowsAt 3017 2 = true := by decide +kernel
theorem rows3019 : rowsAt 3019 2 = true := by decide +kernel

theorem part3005 : shared.Region MenuPage.config 3005 3007 0 2498 := region_at (by decide) rows3005 rfl
theorem part3007 : shared.Region MenuPage.config 3007 3009 0 2498 := region_at (by decide) rows3007 rfl
theorem part3009 : shared.Region MenuPage.config 3009 3011 0 2498 := region_at (by decide) rows3009 rfl
theorem part3011 : shared.Region MenuPage.config 3011 3013 0 2498 := region_at (by decide) rows3011 rfl
theorem part3013 : shared.Region MenuPage.config 3013 3015 0 2498 := region_at (by decide) rows3013 rfl
theorem part3015 : shared.Region MenuPage.config 3015 3017 0 2498 := region_at (by decide) rows3015 rfl
theorem part3017 : shared.Region MenuPage.config 3017 3019 0 2498 := region_at (by decide) rows3017 rfl
theorem part3019 : shared.Region MenuPage.config 3019 3021 0 2498 := region_at (by decide) rows3019 rfl

theorem to3009 : shared.Region MenuPage.config 3005 3009 0 2498 := part3005.rows part3007
theorem to3011 : shared.Region MenuPage.config 3005 3011 0 2498 := to3009.rows part3009
theorem to3013 : shared.Region MenuPage.config 3005 3013 0 2498 := to3011.rows part3011
theorem to3015 : shared.Region MenuPage.config 3005 3015 0 2498 := to3013.rows part3013
theorem to3017 : shared.Region MenuPage.config 3005 3017 0 2498 := to3015.rows part3015
theorem to3019 : shared.Region MenuPage.config 3005 3019 0 2498 := to3017.rows part3017

/-- All rows of this module. -/
theorem region3005 : shared.Region MenuPage.config 3005 3021 0 2498 := to3019.rows part3019

end Domino.Motif.TreeChart
