module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1181 to 1196 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1181 : rowsAt 1181 2 = true := by decide +kernel
theorem rows1183 : rowsAt 1183 2 = true := by decide +kernel
theorem rows1185 : rowsAt 1185 2 = true := by decide +kernel
theorem rows1187 : rowsAt 1187 2 = true := by decide +kernel
theorem rows1189 : rowsAt 1189 2 = true := by decide +kernel
theorem rows1191 : rowsAt 1191 2 = true := by decide +kernel
theorem rows1193 : rowsAt 1193 2 = true := by decide +kernel
theorem rows1195 : rowsAt 1195 2 = true := by decide +kernel

theorem part1181 : shared.Region MenuPage.config 1181 1183 0 2498 := region_at (by decide) rows1181 rfl
theorem part1183 : shared.Region MenuPage.config 1183 1185 0 2498 := region_at (by decide) rows1183 rfl
theorem part1185 : shared.Region MenuPage.config 1185 1187 0 2498 := region_at (by decide) rows1185 rfl
theorem part1187 : shared.Region MenuPage.config 1187 1189 0 2498 := region_at (by decide) rows1187 rfl
theorem part1189 : shared.Region MenuPage.config 1189 1191 0 2498 := region_at (by decide) rows1189 rfl
theorem part1191 : shared.Region MenuPage.config 1191 1193 0 2498 := region_at (by decide) rows1191 rfl
theorem part1193 : shared.Region MenuPage.config 1193 1195 0 2498 := region_at (by decide) rows1193 rfl
theorem part1195 : shared.Region MenuPage.config 1195 1197 0 2498 := region_at (by decide) rows1195 rfl

theorem to1185 : shared.Region MenuPage.config 1181 1185 0 2498 := part1181.rows part1183
theorem to1187 : shared.Region MenuPage.config 1181 1187 0 2498 := to1185.rows part1185
theorem to1189 : shared.Region MenuPage.config 1181 1189 0 2498 := to1187.rows part1187
theorem to1191 : shared.Region MenuPage.config 1181 1191 0 2498 := to1189.rows part1189
theorem to1193 : shared.Region MenuPage.config 1181 1193 0 2498 := to1191.rows part1191
theorem to1195 : shared.Region MenuPage.config 1181 1195 0 2498 := to1193.rows part1193

/-- All rows of this module. -/
theorem region1181 : shared.Region MenuPage.config 1181 1197 0 2498 := to1195.rows part1195

end Domino.Motif.TreeChart
