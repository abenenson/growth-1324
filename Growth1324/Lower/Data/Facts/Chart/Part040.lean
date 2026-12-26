module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 941 to 956 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows941 : rowsAt 941 2 = true := by decide +kernel
theorem rows943 : rowsAt 943 2 = true := by decide +kernel
theorem rows945 : rowsAt 945 2 = true := by decide +kernel
theorem rows947 : rowsAt 947 2 = true := by decide +kernel
theorem rows949 : rowsAt 949 2 = true := by decide +kernel
theorem rows951 : rowsAt 951 2 = true := by decide +kernel
theorem rows953 : rowsAt 953 2 = true := by decide +kernel
theorem rows955 : rowsAt 955 2 = true := by decide +kernel

theorem part941 : shared.Region MenuPage.config 941 943 0 2498 := region_at (by decide) rows941 rfl
theorem part943 : shared.Region MenuPage.config 943 945 0 2498 := region_at (by decide) rows943 rfl
theorem part945 : shared.Region MenuPage.config 945 947 0 2498 := region_at (by decide) rows945 rfl
theorem part947 : shared.Region MenuPage.config 947 949 0 2498 := region_at (by decide) rows947 rfl
theorem part949 : shared.Region MenuPage.config 949 951 0 2498 := region_at (by decide) rows949 rfl
theorem part951 : shared.Region MenuPage.config 951 953 0 2498 := region_at (by decide) rows951 rfl
theorem part953 : shared.Region MenuPage.config 953 955 0 2498 := region_at (by decide) rows953 rfl
theorem part955 : shared.Region MenuPage.config 955 957 0 2498 := region_at (by decide) rows955 rfl

theorem to945 : shared.Region MenuPage.config 941 945 0 2498 := part941.rows part943
theorem to947 : shared.Region MenuPage.config 941 947 0 2498 := to945.rows part945
theorem to949 : shared.Region MenuPage.config 941 949 0 2498 := to947.rows part947
theorem to951 : shared.Region MenuPage.config 941 951 0 2498 := to949.rows part949
theorem to953 : shared.Region MenuPage.config 941 953 0 2498 := to951.rows part951
theorem to955 : shared.Region MenuPage.config 941 955 0 2498 := to953.rows part953

/-- All rows of this module. -/
theorem region941 : shared.Region MenuPage.config 941 957 0 2498 := to955.rows part955

end Domino.Motif.TreeChart
