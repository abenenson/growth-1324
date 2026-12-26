module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 973 to 988 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows973 : rowsAt 973 2 = true := by decide +kernel
theorem rows975 : rowsAt 975 2 = true := by decide +kernel
theorem rows977 : rowsAt 977 2 = true := by decide +kernel
theorem rows979 : rowsAt 979 2 = true := by decide +kernel
theorem rows981 : rowsAt 981 2 = true := by decide +kernel
theorem rows983 : rowsAt 983 2 = true := by decide +kernel
theorem rows985 : rowsAt 985 2 = true := by decide +kernel
theorem rows987 : rowsAt 987 2 = true := by decide +kernel

theorem part973 : shared.Region MenuPage.config 973 975 0 2498 := region_at (by decide) rows973 rfl
theorem part975 : shared.Region MenuPage.config 975 977 0 2498 := region_at (by decide) rows975 rfl
theorem part977 : shared.Region MenuPage.config 977 979 0 2498 := region_at (by decide) rows977 rfl
theorem part979 : shared.Region MenuPage.config 979 981 0 2498 := region_at (by decide) rows979 rfl
theorem part981 : shared.Region MenuPage.config 981 983 0 2498 := region_at (by decide) rows981 rfl
theorem part983 : shared.Region MenuPage.config 983 985 0 2498 := region_at (by decide) rows983 rfl
theorem part985 : shared.Region MenuPage.config 985 987 0 2498 := region_at (by decide) rows985 rfl
theorem part987 : shared.Region MenuPage.config 987 989 0 2498 := region_at (by decide) rows987 rfl

theorem to977 : shared.Region MenuPage.config 973 977 0 2498 := part973.rows part975
theorem to979 : shared.Region MenuPage.config 973 979 0 2498 := to977.rows part977
theorem to981 : shared.Region MenuPage.config 973 981 0 2498 := to979.rows part979
theorem to983 : shared.Region MenuPage.config 973 983 0 2498 := to981.rows part981
theorem to985 : shared.Region MenuPage.config 973 985 0 2498 := to983.rows part983
theorem to987 : shared.Region MenuPage.config 973 987 0 2498 := to985.rows part985

/-- All rows of this module. -/
theorem region973 : shared.Region MenuPage.config 973 989 0 2498 := to987.rows part987

end Domino.Motif.TreeChart
