module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.FullPages
public import Growth1324.Lower.Data.Prices.Quotes.Table
public import Growth1324.Lower.Data.Prices.Packs.SourceMarks

/-! Full pages, unit 18. The price test passes for all 64 lanes of 1,000 pages. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Strip18
open Domino.Motif.PageCells.Full (sweep sweep_get rowTest)
open Growth1324.Lower

theorem part_8_1671 : sweep Data.Quotes.all Data.Shards.Partners 8 1671 20 = true := by decide +kernel
theorem part_8_1691 : sweep Data.Quotes.all Data.Shards.Partners 8 1691 20 = true := by decide +kernel
theorem part_8_1711 : sweep Data.Quotes.all Data.Shards.Partners 8 1711 20 = true := by decide +kernel
theorem part_8_1731 : sweep Data.Quotes.all Data.Shards.Partners 8 1731 20 = true := by decide +kernel
theorem part_8_1751 : sweep Data.Quotes.all Data.Shards.Partners 8 1751 20 = true := by decide +kernel
theorem part_8_1771 : sweep Data.Quotes.all Data.Shards.Partners 8 1771 20 = true := by decide +kernel
theorem part_8_1791 : sweep Data.Quotes.all Data.Shards.Partners 8 1791 20 = true := by decide +kernel
theorem part_8_1811 : sweep Data.Quotes.all Data.Shards.Partners 8 1811 20 = true := by decide +kernel
theorem part_8_1831 : sweep Data.Quotes.all Data.Shards.Partners 8 1831 20 = true := by decide +kernel
theorem part_8_1851 : sweep Data.Quotes.all Data.Shards.Partners 8 1851 20 = true := by decide +kernel
theorem part_8_1871 : sweep Data.Quotes.all Data.Shards.Partners 8 1871 20 = true := by decide +kernel
theorem part_8_1891 : sweep Data.Quotes.all Data.Shards.Partners 8 1891 20 = true := by decide +kernel
theorem part_8_1911 : sweep Data.Quotes.all Data.Shards.Partners 8 1911 20 = true := by decide +kernel
theorem part_8_1931 : sweep Data.Quotes.all Data.Shards.Partners 8 1931 20 = true := by decide +kernel
theorem part_8_1951 : sweep Data.Quotes.all Data.Shards.Partners 8 1951 20 = true := by decide +kernel
theorem part_8_1971 : sweep Data.Quotes.all Data.Shards.Partners 8 1971 20 = true := by decide +kernel
theorem part_8_1991 : sweep Data.Quotes.all Data.Shards.Partners 8 1991 20 = true := by decide +kernel
theorem part_8_2011 : sweep Data.Quotes.all Data.Shards.Partners 8 2011 20 = true := by decide +kernel
theorem part_8_2031 : sweep Data.Quotes.all Data.Shards.Partners 8 2031 20 = true := by decide +kernel
theorem part_8_2051 : sweep Data.Quotes.all Data.Shards.Partners 8 2051 20 = true := by decide +kernel
theorem part_8_2071 : sweep Data.Quotes.all Data.Shards.Partners 8 2071 20 = true := by decide +kernel
theorem part_8_2091 : sweep Data.Quotes.all Data.Shards.Partners 8 2091 20 = true := by decide +kernel
theorem part_8_2111 : sweep Data.Quotes.all Data.Shards.Partners 8 2111 20 = true := by decide +kernel
theorem part_8_2131 : sweep Data.Quotes.all Data.Shards.Partners 8 2131 20 = true := by decide +kernel
theorem part_8_2151 : sweep Data.Quotes.all Data.Shards.Partners 8 2151 20 = true := by decide +kernel
theorem part_8_2171 : sweep Data.Quotes.all Data.Shards.Partners 8 2171 20 = true := by decide +kernel
theorem part_8_2191 : sweep Data.Quotes.all Data.Shards.Partners 8 2191 20 = true := by decide +kernel
theorem part_8_2211 : sweep Data.Quotes.all Data.Shards.Partners 8 2211 20 = true := by decide +kernel
theorem part_8_2231 : sweep Data.Quotes.all Data.Shards.Partners 8 2231 20 = true := by decide +kernel
theorem part_8_2251 : sweep Data.Quotes.all Data.Shards.Partners 8 2251 20 = true := by decide +kernel
theorem part_8_2271 : sweep Data.Quotes.all Data.Shards.Partners 8 2271 20 = true := by decide +kernel
theorem part_8_2291 : sweep Data.Quotes.all Data.Shards.Partners 8 2291 20 = true := by decide +kernel
theorem part_8_2311 : sweep Data.Quotes.all Data.Shards.Partners 8 2311 20 = true := by decide +kernel
theorem part_8_2331 : sweep Data.Quotes.all Data.Shards.Partners 8 2331 20 = true := by decide +kernel
theorem part_8_2351 : sweep Data.Quotes.all Data.Shards.Partners 8 2351 20 = true := by decide +kernel
theorem part_8_2371 : sweep Data.Quotes.all Data.Shards.Partners 8 2371 20 = true := by decide +kernel
theorem part_8_2391 : sweep Data.Quotes.all Data.Shards.Partners 8 2391 9 = true := by decide +kernel
/-- Partner page 8 in the rows 1671 to 2399. -/
theorem at_8_1671 {i : ℕ} (a : 1671 ≤ i) (b : i < 2400) :
    rowTest Data.Quotes.all Data.Shards.Partners i 8 = true :=
  if h : i < 1691 then sweep_get part_8_1671 (by omega) (by omega)
  else if h : i < 1711 then sweep_get part_8_1691 (by omega) (by omega)
  else if h : i < 1731 then sweep_get part_8_1711 (by omega) (by omega)
  else if h : i < 1751 then sweep_get part_8_1731 (by omega) (by omega)
  else if h : i < 1771 then sweep_get part_8_1751 (by omega) (by omega)
  else if h : i < 1791 then sweep_get part_8_1771 (by omega) (by omega)
  else if h : i < 1811 then sweep_get part_8_1791 (by omega) (by omega)
  else if h : i < 1831 then sweep_get part_8_1811 (by omega) (by omega)
  else if h : i < 1851 then sweep_get part_8_1831 (by omega) (by omega)
  else if h : i < 1871 then sweep_get part_8_1851 (by omega) (by omega)
  else if h : i < 1891 then sweep_get part_8_1871 (by omega) (by omega)
  else if h : i < 1911 then sweep_get part_8_1891 (by omega) (by omega)
  else if h : i < 1931 then sweep_get part_8_1911 (by omega) (by omega)
  else if h : i < 1951 then sweep_get part_8_1931 (by omega) (by omega)
  else if h : i < 1971 then sweep_get part_8_1951 (by omega) (by omega)
  else if h : i < 1991 then sweep_get part_8_1971 (by omega) (by omega)
  else if h : i < 2011 then sweep_get part_8_1991 (by omega) (by omega)
  else if h : i < 2031 then sweep_get part_8_2011 (by omega) (by omega)
  else if h : i < 2051 then sweep_get part_8_2031 (by omega) (by omega)
  else if h : i < 2071 then sweep_get part_8_2051 (by omega) (by omega)
  else if h : i < 2091 then sweep_get part_8_2071 (by omega) (by omega)
  else if h : i < 2111 then sweep_get part_8_2091 (by omega) (by omega)
  else if h : i < 2131 then sweep_get part_8_2111 (by omega) (by omega)
  else if h : i < 2151 then sweep_get part_8_2131 (by omega) (by omega)
  else if h : i < 2171 then sweep_get part_8_2151 (by omega) (by omega)
  else if h : i < 2191 then sweep_get part_8_2171 (by omega) (by omega)
  else if h : i < 2211 then sweep_get part_8_2191 (by omega) (by omega)
  else if h : i < 2231 then sweep_get part_8_2211 (by omega) (by omega)
  else if h : i < 2251 then sweep_get part_8_2231 (by omega) (by omega)
  else if h : i < 2271 then sweep_get part_8_2251 (by omega) (by omega)
  else if h : i < 2291 then sweep_get part_8_2271 (by omega) (by omega)
  else if h : i < 2311 then sweep_get part_8_2291 (by omega) (by omega)
  else if h : i < 2331 then sweep_get part_8_2311 (by omega) (by omega)
  else if h : i < 2351 then sweep_get part_8_2331 (by omega) (by omega)
  else if h : i < 2371 then sweep_get part_8_2351 (by omega) (by omega)
  else if h : i < 2391 then sweep_get part_8_2371 (by omega) (by omega)
  else sweep_get part_8_2391 (by omega) (by omega)

theorem part_9_639 : sweep Data.Quotes.all Data.Shards.Partners 9 639 20 = true := by decide +kernel
theorem part_9_659 : sweep Data.Quotes.all Data.Shards.Partners 9 659 20 = true := by decide +kernel
theorem part_9_679 : sweep Data.Quotes.all Data.Shards.Partners 9 679 20 = true := by decide +kernel
theorem part_9_699 : sweep Data.Quotes.all Data.Shards.Partners 9 699 20 = true := by decide +kernel
theorem part_9_719 : sweep Data.Quotes.all Data.Shards.Partners 9 719 20 = true := by decide +kernel
theorem part_9_739 : sweep Data.Quotes.all Data.Shards.Partners 9 739 20 = true := by decide +kernel
theorem part_9_759 : sweep Data.Quotes.all Data.Shards.Partners 9 759 20 = true := by decide +kernel
theorem part_9_779 : sweep Data.Quotes.all Data.Shards.Partners 9 779 20 = true := by decide +kernel
theorem part_9_799 : sweep Data.Quotes.all Data.Shards.Partners 9 799 20 = true := by decide +kernel
theorem part_9_819 : sweep Data.Quotes.all Data.Shards.Partners 9 819 20 = true := by decide +kernel
theorem part_9_839 : sweep Data.Quotes.all Data.Shards.Partners 9 839 20 = true := by decide +kernel
theorem part_9_859 : sweep Data.Quotes.all Data.Shards.Partners 9 859 20 = true := by decide +kernel
theorem part_9_879 : sweep Data.Quotes.all Data.Shards.Partners 9 879 20 = true := by decide +kernel
theorem part_9_899 : sweep Data.Quotes.all Data.Shards.Partners 9 899 11 = true := by decide +kernel
/-- Partner page 9 in the rows 639 to 909. -/
theorem at_9_639 {i : ℕ} (a : 639 ≤ i) (b : i < 910) :
    rowTest Data.Quotes.all Data.Shards.Partners i 9 = true :=
  if h : i < 659 then sweep_get part_9_639 (by omega) (by omega)
  else if h : i < 679 then sweep_get part_9_659 (by omega) (by omega)
  else if h : i < 699 then sweep_get part_9_679 (by omega) (by omega)
  else if h : i < 719 then sweep_get part_9_699 (by omega) (by omega)
  else if h : i < 739 then sweep_get part_9_719 (by omega) (by omega)
  else if h : i < 759 then sweep_get part_9_739 (by omega) (by omega)
  else if h : i < 779 then sweep_get part_9_759 (by omega) (by omega)
  else if h : i < 799 then sweep_get part_9_779 (by omega) (by omega)
  else if h : i < 819 then sweep_get part_9_799 (by omega) (by omega)
  else if h : i < 839 then sweep_get part_9_819 (by omega) (by omega)
  else if h : i < 859 then sweep_get part_9_839 (by omega) (by omega)
  else if h : i < 879 then sweep_get part_9_859 (by omega) (by omega)
  else if h : i < 899 then sweep_get part_9_879 (by omega) (by omega)
  else sweep_get part_9_899 (by omega) (by omega)

end Domino.Motif.PageCells.Strip18
