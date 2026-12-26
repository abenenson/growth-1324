module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 925 to 940 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows925 : rowsAt 925 2 = true := by decide +kernel
theorem rows927 : rowsAt 927 2 = true := by decide +kernel
theorem rows929 : rowsAt 929 2 = true := by decide +kernel
theorem rows931 : rowsAt 931 2 = true := by decide +kernel
theorem rows933 : rowsAt 933 2 = true := by decide +kernel
theorem rows935 : rowsAt 935 2 = true := by decide +kernel
theorem rows937 : rowsAt 937 2 = true := by decide +kernel
theorem rows939 : rowsAt 939 2 = true := by decide +kernel

theorem part925 : shared.Region MenuPage.config 925 927 0 2498 := region_at (by decide) rows925 rfl
theorem part927 : shared.Region MenuPage.config 927 929 0 2498 := region_at (by decide) rows927 rfl
theorem part929 : shared.Region MenuPage.config 929 931 0 2498 := region_at (by decide) rows929 rfl
theorem part931 : shared.Region MenuPage.config 931 933 0 2498 := region_at (by decide) rows931 rfl
theorem part933 : shared.Region MenuPage.config 933 935 0 2498 := region_at (by decide) rows933 rfl
theorem part935 : shared.Region MenuPage.config 935 937 0 2498 := region_at (by decide) rows935 rfl
theorem part937 : shared.Region MenuPage.config 937 939 0 2498 := region_at (by decide) rows937 rfl
theorem part939 : shared.Region MenuPage.config 939 941 0 2498 := region_at (by decide) rows939 rfl

theorem to929 : shared.Region MenuPage.config 925 929 0 2498 := part925.rows part927
theorem to931 : shared.Region MenuPage.config 925 931 0 2498 := to929.rows part929
theorem to933 : shared.Region MenuPage.config 925 933 0 2498 := to931.rows part931
theorem to935 : shared.Region MenuPage.config 925 935 0 2498 := to933.rows part933
theorem to937 : shared.Region MenuPage.config 925 937 0 2498 := to935.rows part935
theorem to939 : shared.Region MenuPage.config 925 939 0 2498 := to937.rows part937

/-- All rows of this module. -/
theorem region925 : shared.Region MenuPage.config 925 941 0 2498 := to939.rows part939

end Domino.Motif.TreeChart
