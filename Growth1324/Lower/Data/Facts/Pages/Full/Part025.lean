module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 25. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip25
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_12_2011 : sweep Data.Quotes.all Data.Shards.Partners 12 2011 20 = true := by decide +kernel
theorem part_12_2031 : sweep Data.Quotes.all Data.Shards.Partners 12 2031 20 = true := by decide +kernel
theorem part_12_2051 : sweep Data.Quotes.all Data.Shards.Partners 12 2051 20 = true := by decide +kernel
theorem part_12_2071 : sweep Data.Quotes.all Data.Shards.Partners 12 2071 20 = true := by decide +kernel
theorem part_12_2091 : sweep Data.Quotes.all Data.Shards.Partners 12 2091 20 = true := by decide +kernel
theorem part_12_2111 : sweep Data.Quotes.all Data.Shards.Partners 12 2111 20 = true := by decide +kernel
theorem part_12_2131 : sweep Data.Quotes.all Data.Shards.Partners 12 2131 20 = true := by decide +kernel
theorem part_12_2151 : sweep Data.Quotes.all Data.Shards.Partners 12 2151 20 = true := by decide +kernel
theorem part_12_2171 : sweep Data.Quotes.all Data.Shards.Partners 12 2171 20 = true := by decide +kernel
theorem part_12_2191 : sweep Data.Quotes.all Data.Shards.Partners 12 2191 20 = true := by decide +kernel
theorem part_12_2211 : sweep Data.Quotes.all Data.Shards.Partners 12 2211 20 = true := by decide +kernel
theorem part_12_2231 : sweep Data.Quotes.all Data.Shards.Partners 12 2231 20 = true := by decide +kernel
theorem part_12_2251 : sweep Data.Quotes.all Data.Shards.Partners 12 2251 20 = true := by decide +kernel
theorem part_12_2271 : sweep Data.Quotes.all Data.Shards.Partners 12 2271 20 = true := by decide +kernel
theorem part_12_2291 : sweep Data.Quotes.all Data.Shards.Partners 12 2291 20 = true := by decide +kernel
theorem part_12_2311 : sweep Data.Quotes.all Data.Shards.Partners 12 2311 20 = true := by decide +kernel
theorem part_12_2331 : sweep Data.Quotes.all Data.Shards.Partners 12 2331 20 = true := by decide +kernel
theorem part_12_2351 : sweep Data.Quotes.all Data.Shards.Partners 12 2351 20 = true := by decide +kernel
theorem part_12_2371 : sweep Data.Quotes.all Data.Shards.Partners 12 2371 20 = true := by decide +kernel
theorem part_12_2391 : sweep Data.Quotes.all Data.Shards.Partners 12 2391 9 = true := by decide +kernel
/-- Partner page 12 in the rows 2011 to 2399. -/
theorem at_12_2011 {i : ℕ} (a : 2011 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 12 = true :=
  if h : i < 2031 then sweep_get part_12_2011 (by omega) (by omega)
  else if h : i < 2051 then sweep_get part_12_2031 (by omega) (by omega)
  else if h : i < 2071 then sweep_get part_12_2051 (by omega) (by omega)
  else if h : i < 2091 then sweep_get part_12_2071 (by omega) (by omega)
  else if h : i < 2111 then sweep_get part_12_2091 (by omega) (by omega)
  else if h : i < 2131 then sweep_get part_12_2111 (by omega) (by omega)
  else if h : i < 2151 then sweep_get part_12_2131 (by omega) (by omega)
  else if h : i < 2171 then sweep_get part_12_2151 (by omega) (by omega)
  else if h : i < 2191 then sweep_get part_12_2171 (by omega) (by omega)
  else if h : i < 2211 then sweep_get part_12_2191 (by omega) (by omega)
  else if h : i < 2231 then sweep_get part_12_2211 (by omega) (by omega)
  else if h : i < 2251 then sweep_get part_12_2231 (by omega) (by omega)
  else if h : i < 2271 then sweep_get part_12_2251 (by omega) (by omega)
  else if h : i < 2291 then sweep_get part_12_2271 (by omega) (by omega)
  else if h : i < 2311 then sweep_get part_12_2291 (by omega) (by omega)
  else if h : i < 2331 then sweep_get part_12_2311 (by omega) (by omega)
  else if h : i < 2351 then sweep_get part_12_2331 (by omega) (by omega)
  else if h : i < 2371 then sweep_get part_12_2351 (by omega) (by omega)
  else if h : i < 2391 then sweep_get part_12_2371 (by omega) (by omega)
  else sweep_get part_12_2391 (by omega) (by omega)

theorem part_13_895 : sweep Data.Quotes.all Data.Shards.Partners 13 895 20 = true := by decide +kernel
theorem part_13_915 : sweep Data.Quotes.all Data.Shards.Partners 13 915 20 = true := by decide +kernel
theorem part_13_935 : sweep Data.Quotes.all Data.Shards.Partners 13 935 20 = true := by decide +kernel
theorem part_13_955 : sweep Data.Quotes.all Data.Shards.Partners 13 955 20 = true := by decide +kernel
theorem part_13_975 : sweep Data.Quotes.all Data.Shards.Partners 13 975 20 = true := by decide +kernel
theorem part_13_995 : sweep Data.Quotes.all Data.Shards.Partners 13 995 20 = true := by decide +kernel
theorem part_13_1015 : sweep Data.Quotes.all Data.Shards.Partners 13 1015 20 = true := by decide +kernel
theorem part_13_1035 : sweep Data.Quotes.all Data.Shards.Partners 13 1035 20 = true := by decide +kernel
theorem part_13_1055 : sweep Data.Quotes.all Data.Shards.Partners 13 1055 20 = true := by decide +kernel
theorem part_13_1075 : sweep Data.Quotes.all Data.Shards.Partners 13 1075 20 = true := by decide +kernel
theorem part_13_1095 : sweep Data.Quotes.all Data.Shards.Partners 13 1095 20 = true := by decide +kernel
theorem part_13_1115 : sweep Data.Quotes.all Data.Shards.Partners 13 1115 20 = true := by decide +kernel
theorem part_13_1135 : sweep Data.Quotes.all Data.Shards.Partners 13 1135 20 = true := by decide +kernel
theorem part_13_1155 : sweep Data.Quotes.all Data.Shards.Partners 13 1155 20 = true := by decide +kernel
theorem part_13_1175 : sweep Data.Quotes.all Data.Shards.Partners 13 1175 20 = true := by decide +kernel
theorem part_13_1195 : sweep Data.Quotes.all Data.Shards.Partners 13 1195 20 = true := by decide +kernel
theorem part_13_1215 : sweep Data.Quotes.all Data.Shards.Partners 13 1215 20 = true := by decide +kernel
theorem part_13_1235 : sweep Data.Quotes.all Data.Shards.Partners 13 1235 20 = true := by decide +kernel
theorem part_13_1255 : sweep Data.Quotes.all Data.Shards.Partners 13 1255 20 = true := by decide +kernel
theorem part_13_1275 : sweep Data.Quotes.all Data.Shards.Partners 13 1275 20 = true := by decide +kernel
theorem part_13_1295 : sweep Data.Quotes.all Data.Shards.Partners 13 1295 20 = true := by decide +kernel
theorem part_13_1315 : sweep Data.Quotes.all Data.Shards.Partners 13 1315 20 = true := by decide +kernel
theorem part_13_1335 : sweep Data.Quotes.all Data.Shards.Partners 13 1335 20 = true := by decide +kernel
theorem part_13_1355 : sweep Data.Quotes.all Data.Shards.Partners 13 1355 20 = true := by decide +kernel
theorem part_13_1375 : sweep Data.Quotes.all Data.Shards.Partners 13 1375 20 = true := by decide +kernel
theorem part_13_1395 : sweep Data.Quotes.all Data.Shards.Partners 13 1395 20 = true := by decide +kernel
theorem part_13_1415 : sweep Data.Quotes.all Data.Shards.Partners 13 1415 20 = true := by decide +kernel
theorem part_13_1435 : sweep Data.Quotes.all Data.Shards.Partners 13 1435 20 = true := by decide +kernel
theorem part_13_1455 : sweep Data.Quotes.all Data.Shards.Partners 13 1455 20 = true := by decide +kernel
theorem part_13_1475 : sweep Data.Quotes.all Data.Shards.Partners 13 1475 20 = true := by decide +kernel
theorem part_13_1495 : sweep Data.Quotes.all Data.Shards.Partners 13 1495 11 = true := by decide +kernel
/-- Partner page 13 in the rows 895 to 1505. -/
theorem at_13_895 {i : ℕ} (a : 895 ≤ i) (b : i < 1506) :
    rowTest Data.Quotes.all Data.Shards.Partners i 13 = true :=
  if h : i < 915 then sweep_get part_13_895 (by omega) (by omega)
  else if h : i < 935 then sweep_get part_13_915 (by omega) (by omega)
  else if h : i < 955 then sweep_get part_13_935 (by omega) (by omega)
  else if h : i < 975 then sweep_get part_13_955 (by omega) (by omega)
  else if h : i < 995 then sweep_get part_13_975 (by omega) (by omega)
  else if h : i < 1015 then sweep_get part_13_995 (by omega) (by omega)
  else if h : i < 1035 then sweep_get part_13_1015 (by omega) (by omega)
  else if h : i < 1055 then sweep_get part_13_1035 (by omega) (by omega)
  else if h : i < 1075 then sweep_get part_13_1055 (by omega) (by omega)
  else if h : i < 1095 then sweep_get part_13_1075 (by omega) (by omega)
  else if h : i < 1115 then sweep_get part_13_1095 (by omega) (by omega)
  else if h : i < 1135 then sweep_get part_13_1115 (by omega) (by omega)
  else if h : i < 1155 then sweep_get part_13_1135 (by omega) (by omega)
  else if h : i < 1175 then sweep_get part_13_1155 (by omega) (by omega)
  else if h : i < 1195 then sweep_get part_13_1175 (by omega) (by omega)
  else if h : i < 1215 then sweep_get part_13_1195 (by omega) (by omega)
  else if h : i < 1235 then sweep_get part_13_1215 (by omega) (by omega)
  else if h : i < 1255 then sweep_get part_13_1235 (by omega) (by omega)
  else if h : i < 1275 then sweep_get part_13_1255 (by omega) (by omega)
  else if h : i < 1295 then sweep_get part_13_1275 (by omega) (by omega)
  else if h : i < 1315 then sweep_get part_13_1295 (by omega) (by omega)
  else if h : i < 1335 then sweep_get part_13_1315 (by omega) (by omega)
  else if h : i < 1355 then sweep_get part_13_1335 (by omega) (by omega)
  else if h : i < 1375 then sweep_get part_13_1355 (by omega) (by omega)
  else if h : i < 1395 then sweep_get part_13_1375 (by omega) (by omega)
  else if h : i < 1415 then sweep_get part_13_1395 (by omega) (by omega)
  else if h : i < 1435 then sweep_get part_13_1415 (by omega) (by omega)
  else if h : i < 1455 then sweep_get part_13_1435 (by omega) (by omega)
  else if h : i < 1475 then sweep_get part_13_1455 (by omega) (by omega)
  else if h : i < 1495 then sweep_get part_13_1475 (by omega) (by omega)
  else sweep_get part_13_1495 (by omega) (by omega)

end Domino.Motif.PageCells.Strip25
