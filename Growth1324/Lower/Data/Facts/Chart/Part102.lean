module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1933 to 1948 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1933 : rowsAt 1933 2 = true := by decide +kernel
theorem rows1935 : rowsAt 1935 2 = true := by decide +kernel
theorem rows1937 : rowsAt 1937 2 = true := by decide +kernel
theorem rows1939 : rowsAt 1939 2 = true := by decide +kernel
theorem rows1941 : rowsAt 1941 2 = true := by decide +kernel
theorem rows1943 : rowsAt 1943 2 = true := by decide +kernel
theorem rows1945 : rowsAt 1945 2 = true := by decide +kernel
theorem rows1947 : rowsAt 1947 2 = true := by decide +kernel

theorem part1933 : shared.Region MenuPage.config 1933 1935 0 2498 := region_at (by decide) rows1933 rfl
theorem part1935 : shared.Region MenuPage.config 1935 1937 0 2498 := region_at (by decide) rows1935 rfl
theorem part1937 : shared.Region MenuPage.config 1937 1939 0 2498 := region_at (by decide) rows1937 rfl
theorem part1939 : shared.Region MenuPage.config 1939 1941 0 2498 := region_at (by decide) rows1939 rfl
theorem part1941 : shared.Region MenuPage.config 1941 1943 0 2498 := region_at (by decide) rows1941 rfl
theorem part1943 : shared.Region MenuPage.config 1943 1945 0 2498 := region_at (by decide) rows1943 rfl
theorem part1945 : shared.Region MenuPage.config 1945 1947 0 2498 := region_at (by decide) rows1945 rfl
theorem part1947 : shared.Region MenuPage.config 1947 1949 0 2498 := region_at (by decide) rows1947 rfl

theorem to1937 : shared.Region MenuPage.config 1933 1937 0 2498 := part1933.rows part1935
theorem to1939 : shared.Region MenuPage.config 1933 1939 0 2498 := to1937.rows part1937
theorem to1941 : shared.Region MenuPage.config 1933 1941 0 2498 := to1939.rows part1939
theorem to1943 : shared.Region MenuPage.config 1933 1943 0 2498 := to1941.rows part1941
theorem to1945 : shared.Region MenuPage.config 1933 1945 0 2498 := to1943.rows part1943
theorem to1947 : shared.Region MenuPage.config 1933 1947 0 2498 := to1945.rows part1945

/-- All rows of this module. -/
theorem region1933 : shared.Region MenuPage.config 1933 1949 0 2498 := to1947.rows part1947

end Domino.Motif.TreeChart
