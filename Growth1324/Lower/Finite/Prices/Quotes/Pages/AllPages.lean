module

public import Growth1324.Lower.Data.Facts.Pages.Full.Part000
public import Growth1324.Lower.Data.Facts.Pages.Full.Part001
public import Growth1324.Lower.Data.Facts.Pages.Full.Part002
public import Growth1324.Lower.Data.Facts.Pages.Full.Part003
public import Growth1324.Lower.Data.Facts.Pages.Full.Part004
public import Growth1324.Lower.Data.Facts.Pages.Full.Part005
public import Growth1324.Lower.Data.Facts.Pages.Full.Part006
public import Growth1324.Lower.Data.Facts.Pages.Full.Part007
public import Growth1324.Lower.Data.Facts.Pages.Full.Part008
public import Growth1324.Lower.Data.Facts.Pages.Full.Part009
public import Growth1324.Lower.Data.Facts.Pages.Full.Part010
public import Growth1324.Lower.Data.Facts.Pages.Full.Part011
public import Growth1324.Lower.Data.Facts.Pages.Full.Part012
public import Growth1324.Lower.Data.Facts.Pages.Full.Part013
public import Growth1324.Lower.Data.Facts.Pages.Full.Part014
public import Growth1324.Lower.Data.Facts.Pages.Full.Part015
public import Growth1324.Lower.Data.Facts.Pages.Full.Part016
public import Growth1324.Lower.Data.Facts.Pages.Full.Part017
public import Growth1324.Lower.Data.Facts.Pages.Full.Part018
public import Growth1324.Lower.Data.Facts.Pages.Full.Part019
public import Growth1324.Lower.Data.Facts.Pages.Full.Part020
public import Growth1324.Lower.Data.Facts.Pages.Full.Part021
public import Growth1324.Lower.Data.Facts.Pages.Full.Part022
public import Growth1324.Lower.Data.Facts.Pages.Full.Part023
public import Growth1324.Lower.Data.Facts.Pages.Full.Part024
public import Growth1324.Lower.Data.Facts.Pages.Full.Part025
public import Growth1324.Lower.Data.Facts.Pages.Full.Part026
public import Growth1324.Lower.Data.Facts.Pages.Full.Part027
public import Growth1324.Lower.Data.Facts.Pages.Full.Part028
public import Growth1324.Lower.Data.Facts.Pages.Full.Part029
public import Growth1324.Lower.Data.Facts.Pages.Full.Part030
public import Growth1324.Lower.Data.Facts.Pages.Full.Part031
public import Growth1324.Lower.Data.Facts.Pages.Full.Part032
public import Growth1324.Lower.Data.Facts.Pages.Full.Part033
public import Growth1324.Lower.Data.Facts.Pages.Full.Part034
public import Growth1324.Lower.Data.Facts.Pages.Full.Part035
public import Growth1324.Lower.Data.Facts.Pages.Full.Part036
public import Growth1324.Lower.Data.Facts.Pages.Full.Part037
public import Growth1324.Lower.Data.Facts.Pages.Full.Part038
public import Growth1324.Lower.Data.Facts.Pages.Full.Part039
public import Growth1324.Lower.Data.Facts.Pages.Full.Part040
public import Growth1324.Lower.Data.Facts.Pages.Full.Part041
public import Growth1324.Lower.Data.Facts.Pages.Full.Part042
public import Growth1324.Lower.Data.Facts.Pages.Full.Part043
public import Growth1324.Lower.Data.Facts.Pages.Short.Part000
public import Growth1324.Lower.Data.Facts.Pages.Short.Part001
public import Growth1324.Lower.Data.Facts.Pages.Short.Part002
public import Growth1324.Lower.Data.Facts.Pages.Short.Part003
public import Growth1324.Lower.Data.Facts.Pages.Short.Part004
public import Growth1324.Lower.Data.Facts.Pages.Short.Part005
public import Growth1324.Lower.Data.Facts.Pages.Short.Part006
public import Growth1324.Lower.Data.Facts.Pages.Short.Part007
public import Growth1324.Lower.Data.Facts.Pages.Short.Part008
public import Growth1324.Lower.Data.Facts.Pages.Short.Part009

/-! All 43,845 full pages and all short pages of the 2,400 rows, from the units. -/
public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Units
open Domino.Motif.PageCells.Full (rowTest)
open Domino.Motif.PageCells.Groups (endOk)
open Growth1324.Lower

theorem page_0 {i : ℕ} (hi : i < 2400) (lo : 63 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 0 = true :=
  if h : i < 1063 then Strip00.at_0_63 (by omega) (by omega)
  else if h : i < 2063 then Strip01.at_0_1063 (by omega) (by omega)
  else Strip02.at_0_2063 (by omega) (by omega)

theorem page_1 {i : ℕ} (hi : i < 2400) (lo : 127 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 1 = true :=
  if h : i < 790 then Strip02.at_1_127 (by omega) (by omega)
  else if h : i < 1790 then Strip03.at_1_790 (by omega) (by omega)
  else Strip04.at_1_1790 (by omega) (by omega)

theorem page_2 {i : ℕ} (hi : i < 2400) (lo : 191 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 2 = true :=
  if h : i < 581 then Strip04.at_2_191 (by omega) (by omega)
  else if h : i < 1581 then Strip05.at_2_581 (by omega) (by omega)
  else Strip06.at_2_1581 (by omega) (by omega)

theorem page_3 {i : ℕ} (hi : i < 2400) (lo : 255 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 3 = true :=
  if h : i < 436 then Strip06.at_3_255 (by omega) (by omega)
  else if h : i < 1436 then Strip07.at_3_436 (by omega) (by omega)
  else Strip08.at_3_1436 (by omega) (by omega)

theorem page_4 {i : ℕ} (hi : i < 2400) (lo : 319 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 4 = true :=
  if h : i < 355 then Strip08.at_4_319 (by omega) (by omega)
  else if h : i < 1355 then Strip09.at_4_355 (by omega) (by omega)
  else if h : i < 2355 then Strip10.at_4_1355 (by omega) (by omega)
  else Strip11.at_4_2355 (by omega) (by omega)

theorem page_5 {i : ℕ} (hi : i < 2400) (lo : 383 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 5 = true :=
  if h : i < 1338 then Strip11.at_5_383 (by omega) (by omega)
  else if h : i < 2338 then Strip12.at_5_1338 (by omega) (by omega)
  else Strip13.at_5_2338 (by omega) (by omega)

theorem page_6 {i : ℕ} (hi : i < 2400) (lo : 447 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 6 = true :=
  if h : i < 1385 then Strip13.at_6_447 (by omega) (by omega)
  else if h : i < 2385 then Strip14.at_6_1385 (by omega) (by omega)
  else Strip15.at_6_2385 (by omega) (by omega)

theorem page_7 {i : ℕ} (hi : i < 2400) (lo : 511 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 7 = true :=
  if h : i < 1496 then Strip15.at_7_511 (by omega) (by omega)
  else Strip16.at_7_1496 (by omega) (by omega)

theorem page_8 {i : ℕ} (hi : i < 2400) (lo : 575 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 8 = true :=
  if h : i < 671 then Strip16.at_8_575 (by omega) (by omega)
  else if h : i < 1671 then Strip17.at_8_671 (by omega) (by omega)
  else Strip18.at_8_1671 (by omega) (by omega)

theorem page_9 {i : ℕ} (hi : i < 2400) (lo : 639 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 9 = true :=
  if h : i < 910 then Strip18.at_9_639 (by omega) (by omega)
  else if h : i < 1910 then Strip19.at_9_910 (by omega) (by omega)
  else Strip20.at_9_1910 (by omega) (by omega)

theorem page_10 {i : ℕ} (hi : i < 2400) (lo : 703 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 10 = true :=
  if h : i < 1213 then Strip20.at_10_703 (by omega) (by omega)
  else if h : i < 2213 then Strip21.at_10_1213 (by omega) (by omega)
  else Strip22.at_10_2213 (by omega) (by omega)

theorem page_11 {i : ℕ} (hi : i < 2400) (lo : 767 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 11 = true :=
  if h : i < 1580 then Strip22.at_11_767 (by omega) (by omega)
  else Strip23.at_11_1580 (by omega) (by omega)

theorem page_12 {i : ℕ} (hi : i < 2400) (lo : 831 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 12 = true :=
  if h : i < 1011 then Strip23.at_12_831 (by omega) (by omega)
  else if h : i < 2011 then Strip24.at_12_1011 (by omega) (by omega)
  else Strip25.at_12_2011 (by omega) (by omega)

theorem page_13 {i : ℕ} (hi : i < 2400) (lo : 895 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 13 = true :=
  if h : i < 1506 then Strip25.at_13_895 (by omega) (by omega)
  else Strip26.at_13_1506 (by omega) (by omega)

theorem page_14 {i : ℕ} (hi : i < 2400) (lo : 959 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 14 = true :=
  if h : i < 1065 then Strip26.at_14_959 (by omega) (by omega)
  else if h : i < 2065 then Strip27.at_14_1065 (by omega) (by omega)
  else Strip28.at_14_2065 (by omega) (by omega)

theorem page_15 {i : ℕ} (hi : i < 2400) (lo : 1023 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 15 = true :=
  if h : i < 1688 then Strip28.at_15_1023 (by omega) (by omega)
  else Strip29.at_15_1688 (by omega) (by omega)

theorem page_16 {i : ℕ} (hi : i < 2400) (lo : 1087 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 16 = true :=
  if h : i < 1375 then Strip29.at_16_1087 (by omega) (by omega)
  else if h : i < 2375 then Strip30.at_16_1375 (by omega) (by omega)
  else Strip31.at_16_2375 (by omega) (by omega)

theorem page_17 {i : ℕ} (hi : i < 2400) (lo : 1151 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 17 = true :=
  if h : i < 2126 then Strip31.at_17_1151 (by omega) (by omega)
  else Strip32.at_17_2126 (by omega) (by omega)

theorem page_18 {i : ℕ} (hi : i < 2400) (lo : 1215 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 18 = true :=
  if h : i < 1941 then Strip32.at_18_1215 (by omega) (by omega)
  else Strip33.at_18_1941 (by omega) (by omega)

theorem page_19 {i : ℕ} (hi : i < 2400) (lo : 1279 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 19 = true :=
  if h : i < 1820 then Strip33.at_19_1279 (by omega) (by omega)
  else Strip34.at_19_1820 (by omega) (by omega)

theorem page_20 {i : ℕ} (hi : i < 2400) (lo : 1343 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 20 = true :=
  if h : i < 1763 then Strip34.at_20_1343 (by omega) (by omega)
  else Strip35.at_20_1763 (by omega) (by omega)

theorem page_21 {i : ℕ} (hi : i < 2400) (lo : 1407 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 21 = true :=
  if h : i < 1770 then Strip35.at_21_1407 (by omega) (by omega)
  else Strip36.at_21_1770 (by omega) (by omega)

theorem page_22 {i : ℕ} (hi : i < 2400) (lo : 1471 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 22 = true :=
  if h : i < 1841 then Strip36.at_22_1471 (by omega) (by omega)
  else Strip37.at_22_1841 (by omega) (by omega)

theorem page_23 {i : ℕ} (hi : i < 2400) (lo : 1535 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 23 = true :=
  if h : i < 1976 then Strip37.at_23_1535 (by omega) (by omega)
  else Strip38.at_23_1976 (by omega) (by omega)

theorem page_24 {i : ℕ} (hi : i < 2400) (lo : 1599 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 24 = true :=
  if h : i < 2175 then Strip38.at_24_1599 (by omega) (by omega)
  else Strip39.at_24_2175 (by omega) (by omega)

theorem page_25 {i : ℕ} (hi : i < 2400) (lo : 1663 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 25 = true :=
  Strip39.at_25_1663 (by omega) (by omega)

theorem page_26 {i : ℕ} (hi : i < 2400) (lo : 1727 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 26 = true :=
  if h : i < 1765 then Strip39.at_26_1727 (by omega) (by omega)
  else Strip40.at_26_1765 (by omega) (by omega)

theorem page_27 {i : ℕ} (hi : i < 2400) (lo : 1791 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 27 = true :=
  if h : i < 2156 then Strip40.at_27_1791 (by omega) (by omega)
  else Strip41.at_27_2156 (by omega) (by omega)

theorem page_28 {i : ℕ} (hi : i < 2400) (lo : 1855 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 28 = true :=
  Strip41.at_28_1855 (by omega) (by omega)

theorem page_29 {i : ℕ} (hi : i < 2400) (lo : 1919 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 29 = true :=
  if h : i < 2130 then Strip41.at_29_1919 (by omega) (by omega)
  else Strip42.at_29_2130 (by omega) (by omega)

theorem page_30 {i : ℕ} (hi : i < 2400) (lo : 1983 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 30 = true :=
  Strip42.at_30_1983 (by omega) (by omega)

theorem page_31 {i : ℕ} (hi : i < 2400) (lo : 2047 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 31 = true :=
  if h : i < 2360 then Strip42.at_31_2047 (by omega) (by omega)
  else Strip43.at_31_2360 (by omega) (by omega)

theorem page_32 {i : ℕ} (hi : i < 2400) (lo : 2111 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 32 = true :=
  Strip43.at_32_2111 (by omega) (by omega)

theorem page_33 {i : ℕ} (hi : i < 2400) (lo : 2175 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 33 = true :=
  Strip43.at_33_2175 (by omega) (by omega)

theorem page_34 {i : ℕ} (hi : i < 2400) (lo : 2239 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 34 = true :=
  Strip43.at_34_2239 (by omega) (by omega)

theorem page_35 {i : ℕ} (hi : i < 2400) (lo : 2303 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 35 = true :=
  Strip43.at_35_2303 (by omega) (by omega)

theorem page_36 {i : ℕ} (hi : i < 2400) (lo : 2367 ≤ i) :
    rowTest Data.Quotes.all Data.Shards.Partners i 36 = true :=
  Strip43.at_36_2367 (by omega) (by omega)

/-- The exact test holds on every full page. -/
theorem full {i : ℕ} (hi : i < 2400) : ∀ n, 64*n+63 ≤ i → rowTest Data.Quotes.all Data.Shards.Partners i n = true
  | 0,lo => page_0 hi (by omega)
  | 1,lo => page_1 hi (by omega)
  | 2,lo => page_2 hi (by omega)
  | 3,lo => page_3 hi (by omega)
  | 4,lo => page_4 hi (by omega)
  | 5,lo => page_5 hi (by omega)
  | 6,lo => page_6 hi (by omega)
  | 7,lo => page_7 hi (by omega)
  | 8,lo => page_8 hi (by omega)
  | 9,lo => page_9 hi (by omega)
  | 10,lo => page_10 hi (by omega)
  | 11,lo => page_11 hi (by omega)
  | 12,lo => page_12 hi (by omega)
  | 13,lo => page_13 hi (by omega)
  | 14,lo => page_14 hi (by omega)
  | 15,lo => page_15 hi (by omega)
  | 16,lo => page_16 hi (by omega)
  | 17,lo => page_17 hi (by omega)
  | 18,lo => page_18 hi (by omega)
  | 19,lo => page_19 hi (by omega)
  | 20,lo => page_20 hi (by omega)
  | 21,lo => page_21 hi (by omega)
  | 22,lo => page_22 hi (by omega)
  | 23,lo => page_23 hi (by omega)
  | 24,lo => page_24 hi (by omega)
  | 25,lo => page_25 hi (by omega)
  | 26,lo => page_26 hi (by omega)
  | 27,lo => page_27 hi (by omega)
  | 28,lo => page_28 hi (by omega)
  | 29,lo => page_29 hi (by omega)
  | 30,lo => page_30 hi (by omega)
  | 31,lo => page_31 hi (by omega)
  | 32,lo => page_32 hi (by omega)
  | 33,lo => page_33 hi (by omega)
  | 34,lo => page_34 hi (by omega)
  | 35,lo => page_35 hi (by omega)
  | 36,lo => page_36 hi (by omega)
  | n+37,lo => absurd lo (by omega)

/-- The ordinary test holds on the last page of every row, unless that page is full. -/
theorem last {i : ℕ} (hi : i < 2400) : endOk Data.Quotes.all Data.Shards.Partners Data.ShortLists i = true :=
  if h : i < 240 then  End0.rows (by omega) (by omega)
  else if h : i < 480 then  End1.rows (by omega) (by omega)
  else if h : i < 720 then  End2.rows (by omega) (by omega)
  else if h : i < 960 then  End3.rows (by omega) (by omega)
  else if h : i < 1200 then  End4.rows (by omega) (by omega)
  else if h : i < 1440 then  End5.rows (by omega) (by omega)
  else if h : i < 1680 then  End6.rows (by omega) (by omega)
  else if h : i < 1920 then  End7.rows (by omega) (by omega)
  else if h : i < 2160 then  End8.rows (by omega) (by omega)
  else  End9.rows (by omega) (by omega)

end Domino.Motif.PageCells.Units
