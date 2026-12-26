module

public import Growth1324.Lower.Finite.Prices.Quotes.RowsFromPrices
public import Growth1324.Lower.Data.Facts.Quotes.Part000
public import Growth1324.Lower.Data.Facts.Quotes.Part001
public import Growth1324.Lower.Data.Facts.Quotes.Part002
public import Growth1324.Lower.Data.Facts.Quotes.Part003
public import Growth1324.Lower.Data.Facts.Quotes.Part004
public import Growth1324.Lower.Data.Facts.Quotes.Part005
public import Growth1324.Lower.Data.Facts.Quotes.Part006
public import Growth1324.Lower.Data.Facts.Quotes.Part007
public import Growth1324.Lower.Data.Facts.Quotes.Part008
public import Growth1324.Lower.Data.Facts.Quotes.Part009
public import Growth1324.Lower.Data.Facts.Quotes.Part010
public import Growth1324.Lower.Data.Facts.Quotes.Part011
public import Growth1324.Lower.Data.Facts.Quotes.Part012
public import Growth1324.Lower.Data.Facts.Quotes.Part013
public import Growth1324.Lower.Data.Facts.Quotes.Part014
public import Growth1324.Lower.Data.Facts.Quotes.Part015
public import Growth1324.Lower.Data.Facts.Quotes.Part016
public import Growth1324.Lower.Data.Facts.Quotes.Part017
public import Growth1324.Lower.Data.Facts.Quotes.Part018
public import Growth1324.Lower.Data.Facts.Quotes.Part019
public import Growth1324.Lower.Data.Facts.Quotes.Part020
public import Growth1324.Lower.Data.Facts.Quotes.Part021
public import Growth1324.Lower.Data.Facts.Quotes.Part022
public import Growth1324.Lower.Data.Facts.Quotes.Part023
public import Growth1324.Lower.Data.Facts.Quotes.Part024
public import Growth1324.Lower.Data.Facts.Quotes.Part025
public import Growth1324.Lower.Data.Facts.Quotes.Part026
public import Growth1324.Lower.Data.Facts.Quotes.Part027
public import Growth1324.Lower.Data.Facts.Quotes.Part028
public import Growth1324.Lower.Data.Facts.Quotes.Part029
public import Growth1324.Lower.Data.Facts.Quotes.Part030
public import Growth1324.Lower.Data.Facts.Quotes.Part031
public import Growth1324.Lower.Data.Facts.Quotes.Part032
public import Growth1324.Lower.Data.Facts.Quotes.Part033
public import Growth1324.Lower.Data.Facts.Quotes.Part034
public import Growth1324.Lower.Data.Facts.Quotes.Part035
public import Growth1324.Lower.Data.Facts.Quotes.Part036
public import Growth1324.Lower.Data.Facts.Quotes.Part037
public import Growth1324.Lower.Data.Facts.Quotes.Part038
public import Growth1324.Lower.Data.Facts.Quotes.Part039
public import Growth1324.Lower.Data.Facts.Quotes.Part040
public import Growth1324.Lower.Data.Facts.Quotes.Part041
public import Growth1324.Lower.Data.Facts.Quotes.Part042
public import Growth1324.Lower.Data.Facts.Quotes.Part043
public import Growth1324.Lower.Data.Facts.Quotes.Part044
public import Growth1324.Lower.Data.Facts.Quotes.Part045
public import Growth1324.Lower.Data.Facts.Quotes.Part046
public import Growth1324.Lower.Data.Facts.Quotes.Part047
public import Growth1324.Lower.Data.Facts.Quotes.Part048
public import Growth1324.Lower.Data.Facts.Quotes.Part049
public import Growth1324.Lower.Data.Facts.Quotes.Part050
public import Growth1324.Lower.Data.Facts.Quotes.Part051
public import Growth1324.Lower.Data.Facts.Quotes.Part052
public import Growth1324.Lower.Data.Facts.Quotes.Part053
public import Growth1324.Lower.Data.Facts.Quotes.Part054
public import Growth1324.Lower.Data.Facts.Quotes.Part055
public import Growth1324.Lower.Data.Facts.Quotes.Part056

/-! # All 2,881,200 quotes are paid

The 707 kernel tests of `Growth1324.Lower.Data.Facts.Quotes` cover the rows 0 to 2399 without a gap. `paid_rows` is the
premise `paid` of the finite record. Its only argument is the region of the chart. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Bind.Ticks.Real (ps)
open QuoteRows

theorem QuotesPaid.step {a m n : ℕ} (l : QuotesPaid a m) (r : QuotesPaid (a+m) n) : QuotesPaid a (m+n) := quotes_step l r

theorem part_0 : QuotesPaid 0 512 :=
  (((((quotes_of rows_0_32).step (quotes_of rows_32_32)).step ((quotes_of rows_64_32).step (quotes_of rows_96_32))).step
  (((quotes_of rows_128_32).step (quotes_of rows_160_32)).step ((quotes_of rows_192_32).step ((quotes_of rows_224_32).step
  (quotes_of rows_256_32))))).step ((((quotes_of rows_288_31).step (quotes_of rows_319_28)).step ((quotes_of rows_347_27).step
  ((quotes_of rows_374_24).step (quotes_of rows_398_23)))).step (((quotes_of rows_421_21).step (quotes_of rows_442_19)).step
  ((quotes_of rows_461_18).step ((quotes_of rows_479_17).step (quotes_of rows_496_16))))))

theorem part_512 : QuotesPaid 512 196 :=
  ((((quotes_of rows_512_16).step ((quotes_of rows_528_14).step (quotes_of rows_542_15))).step (((quotes_of rows_557_15).step
  (quotes_of rows_572_14)).step ((quotes_of rows_586_14).step (quotes_of rows_600_14)))).step ((((quotes_of rows_614_13).step
  (quotes_of rows_627_13)).step ((quotes_of rows_640_12).step (quotes_of rows_652_12))).step (((quotes_of rows_664_11).step
  (quotes_of rows_675_11)).step ((quotes_of rows_686_11).step (quotes_of rows_697_11)))))

theorem part_708 : QuotesPaid 708 147 :=
  ((((quotes_of rows_708_11).step ((quotes_of rows_719_11).step (quotes_of rows_730_10))).step (((quotes_of rows_740_11).step
  (quotes_of rows_751_11)).step ((quotes_of rows_762_10).step (quotes_of rows_772_10)))).step ((((quotes_of rows_782_10).step
  (quotes_of rows_792_10)).step ((quotes_of rows_802_9).step (quotes_of rows_811_9))).step (((quotes_of rows_820_9).step (quotes_of
  rows_829_9)).step ((quotes_of rows_838_8).step (quotes_of rows_846_9)))))

theorem part_855 : QuotesPaid 855 104 :=
  ((((quotes_of rows_855_9).step ((quotes_of rows_864_9).step (quotes_of rows_873_7))).step (((quotes_of rows_880_7).step (quotes_of
  rows_887_7)).step ((quotes_of rows_894_8).step (quotes_of rows_902_8)))).step (((quotes_of rows_910_8).step ((quotes_of
  rows_918_8).step (quotes_of rows_926_7))).step (((quotes_of rows_933_6).step (quotes_of rows_939_7)).step ((quotes_of
  rows_946_7).step (quotes_of rows_953_6)))))

theorem part_959 : QuotesPaid 959 102 :=
  ((((quotes_of rows_959_7).step ((quotes_of rows_966_7).step (quotes_of rows_973_7))).step (((quotes_of rows_980_7).step (quotes_of
  rows_987_6)).step ((quotes_of rows_993_7).step (quotes_of rows_1000_7)))).step ((((quotes_of rows_1007_7).step (quotes_of
  rows_1014_6)).step ((quotes_of rows_1020_7).step (quotes_of rows_1027_7))).step (((quotes_of rows_1034_7).step (quotes_of
  rows_1041_6)).step ((quotes_of rows_1047_7).step (quotes_of rows_1054_7)))))

theorem part_1061 : QuotesPaid 1061 82 :=
  ((((quotes_of rows_1061_6).step ((quotes_of rows_1067_6).step (quotes_of rows_1073_7))).step (((quotes_of rows_1080_6).step
  (quotes_of rows_1086_5)).step ((quotes_of rows_1091_6).step (quotes_of rows_1097_6)))).step (((quotes_of rows_1103_6).step
  ((quotes_of rows_1109_6).step (quotes_of rows_1115_5))).step (((quotes_of rows_1120_5).step (quotes_of rows_1125_6)).step
  ((quotes_of rows_1131_6).step (quotes_of rows_1137_6)))))

theorem part_1143 : QuotesPaid 1143 78 :=
  ((((quotes_of rows_1143_6).step ((quotes_of rows_1149_5).step (quotes_of rows_1154_5))).step (((quotes_of rows_1159_5).step
  (quotes_of rows_1164_5)).step ((quotes_of rows_1169_6).step (quotes_of rows_1175_5)))).step ((((quotes_of rows_1180_6).step
  (quotes_of rows_1186_5)).step ((quotes_of rows_1191_5).step (quotes_of rows_1196_6))).step (((quotes_of rows_1202_4).step
  (quotes_of rows_1206_5)).step ((quotes_of rows_1211_5).step (quotes_of rows_1216_5)))))

theorem part_1221 : QuotesPaid 1221 74 :=
  ((((quotes_of rows_1221_5).step ((quotes_of rows_1226_5).step (quotes_of rows_1231_5))).step (((quotes_of rows_1236_5).step
  (quotes_of rows_1241_5)).step ((quotes_of rows_1246_4).step (quotes_of rows_1250_5)))).step ((((quotes_of rows_1255_5).step
  (quotes_of rows_1260_5)).step ((quotes_of rows_1265_5).step (quotes_of rows_1270_5))).step (((quotes_of rows_1275_5).step
  (quotes_of rows_1280_5)).step ((quotes_of rows_1285_5).step (quotes_of rows_1290_5)))))

theorem part_1295 : QuotesPaid 1295 59 :=
  ((((quotes_of rows_1295_5).step ((quotes_of rows_1300_5).step (quotes_of rows_1305_4))).step (((quotes_of rows_1309_4).step
  (quotes_of rows_1313_4)).step ((quotes_of rows_1317_5).step (quotes_of rows_1322_5)))).step (((quotes_of rows_1327_3).step
  ((quotes_of rows_1330_4).step (quotes_of rows_1334_4))).step (((quotes_of rows_1338_4).step (quotes_of rows_1342_4)).step
  ((quotes_of rows_1346_4).step (quotes_of rows_1350_4)))))

theorem part_1354 : QuotesPaid 1354 51 :=
  ((((quotes_of rows_1354_5).step ((quotes_of rows_1359_4).step (quotes_of rows_1363_3))).step ((quotes_of rows_1366_3).step
  ((quotes_of rows_1369_4).step (quotes_of rows_1373_4)))).step (((quotes_of rows_1377_4).step ((quotes_of rows_1381_4).step
  (quotes_of rows_1385_4))).step (((quotes_of rows_1389_4).step (quotes_of rows_1393_4)).step ((quotes_of rows_1397_4).step
  (quotes_of rows_1401_4)))))

theorem part_1405 : QuotesPaid 1405 47 :=
  ((((quotes_of rows_1405_4).step ((quotes_of rows_1409_4).step (quotes_of rows_1413_3))).step ((quotes_of rows_1416_4).step
  ((quotes_of rows_1420_3).step (quotes_of rows_1423_4)))).step (((quotes_of rows_1427_4).step ((quotes_of rows_1431_4).step
  (quotes_of rows_1435_4))).step (((quotes_of rows_1439_3).step (quotes_of rows_1442_3)).step ((quotes_of rows_1445_4).step
  (quotes_of rows_1449_3)))))

theorem part_1452 : QuotesPaid 1452 49 :=
  ((((quotes_of rows_1452_3).step ((quotes_of rows_1455_4).step (quotes_of rows_1459_4))).step ((quotes_of rows_1463_4).step
  ((quotes_of rows_1467_4).step (quotes_of rows_1471_4)))).step (((quotes_of rows_1475_4).step ((quotes_of rows_1479_4).step
  (quotes_of rows_1483_4))).step (((quotes_of rows_1487_4).step (quotes_of rows_1491_3)).step ((quotes_of rows_1494_3).step
  (quotes_of rows_1497_4)))))

theorem part_1501 : QuotesPaid 1501 48 :=
  ((((quotes_of rows_1501_4).step ((quotes_of rows_1505_3).step (quotes_of rows_1508_4))).step (((quotes_of rows_1512_4).step
  (quotes_of rows_1516_4)).step ((quotes_of rows_1520_3).step (quotes_of rows_1523_4)))).step (((quotes_of rows_1527_3).step
  ((quotes_of rows_1530_3).step (quotes_of rows_1533_4))).step (((quotes_of rows_1537_3).step (quotes_of rows_1540_3)).step
  ((quotes_of rows_1543_3).step (quotes_of rows_1546_3)))))

theorem part_1549 : QuotesPaid 1549 42 :=
  ((((quotes_of rows_1549_4).step ((quotes_of rows_1553_2).step (quotes_of rows_1555_3))).step (((quotes_of rows_1558_3).step
  (quotes_of rows_1561_3)).step ((quotes_of rows_1564_3).step (quotes_of rows_1567_4)))).step (((quotes_of rows_1571_3).step
  ((quotes_of rows_1574_3).step (quotes_of rows_1577_3))).step (((quotes_of rows_1580_3).step (quotes_of rows_1583_2)).step
  ((quotes_of rows_1585_3).step (quotes_of rows_1588_3)))))

theorem part_1591 : QuotesPaid 1591 42 :=
  ((((quotes_of rows_1591_3).step ((quotes_of rows_1594_3).step (quotes_of rows_1597_3))).step (((quotes_of rows_1600_3).step
  (quotes_of rows_1603_3)).step ((quotes_of rows_1606_3).step (quotes_of rows_1609_3)))).step (((quotes_of rows_1612_3).step
  ((quotes_of rows_1615_3).step (quotes_of rows_1618_3))).step (((quotes_of rows_1621_3).step (quotes_of rows_1624_3)).step
  ((quotes_of rows_1627_3).step (quotes_of rows_1630_3)))))

theorem part_1633 : QuotesPaid 1633 42 :=
  ((((quotes_of rows_1633_3).step ((quotes_of rows_1636_3).step (quotes_of rows_1639_3))).step (((quotes_of rows_1642_3).step
  (quotes_of rows_1645_3)).step ((quotes_of rows_1648_3).step (quotes_of rows_1651_3)))).step (((quotes_of rows_1654_3).step
  ((quotes_of rows_1657_3).step (quotes_of rows_1660_3))).step (((quotes_of rows_1663_3).step (quotes_of rows_1666_3)).step
  ((quotes_of rows_1669_3).step (quotes_of rows_1672_3)))))

theorem part_1675 : QuotesPaid 1675 41 :=
  ((((quotes_of rows_1675_3).step ((quotes_of rows_1678_2).step (quotes_of rows_1680_3))).step (((quotes_of rows_1683_3).step
  (quotes_of rows_1686_3)).step ((quotes_of rows_1689_3).step (quotes_of rows_1692_3)))).step (((quotes_of rows_1695_3).step
  ((quotes_of rows_1698_3).step (quotes_of rows_1701_3))).step (((quotes_of rows_1704_3).step (quotes_of rows_1707_3)).step
  ((quotes_of rows_1710_3).step (quotes_of rows_1713_3)))))

theorem part_1716 : QuotesPaid 1716 41 :=
  ((((quotes_of rows_1716_3).step ((quotes_of rows_1719_3).step (quotes_of rows_1722_3))).step (((quotes_of rows_1725_3).step
  (quotes_of rows_1728_2)).step ((quotes_of rows_1730_3).step (quotes_of rows_1733_3)))).step (((quotes_of rows_1736_3).step
  ((quotes_of rows_1739_3).step (quotes_of rows_1742_3))).step (((quotes_of rows_1745_3).step (quotes_of rows_1748_3)).step
  ((quotes_of rows_1751_3).step (quotes_of rows_1754_3)))))

theorem part_1757 : QuotesPaid 1757 34 :=
  ((((quotes_of rows_1757_2).step ((quotes_of rows_1759_3).step (quotes_of rows_1762_3))).step ((quotes_of rows_1765_3).step
  ((quotes_of rows_1768_3).step (quotes_of rows_1771_3)))).step (((quotes_of rows_1774_3).step ((quotes_of rows_1777_2).step
  (quotes_of rows_1779_3))).step (((quotes_of rows_1782_3).step (quotes_of rows_1785_2)).step ((quotes_of rows_1787_2).step
  (quotes_of rows_1789_2)))))

theorem part_1791 : QuotesPaid 1791 29 :=
  ((((quotes_of rows_1791_3).step ((quotes_of rows_1794_2).step (quotes_of rows_1796_2))).step (((quotes_of rows_1798_2).step
  (quotes_of rows_1800_2)).step ((quotes_of rows_1802_2).step (quotes_of rows_1804_2)))).step (((quotes_of rows_1806_2).step
  ((quotes_of rows_1808_2).step (quotes_of rows_1810_2))).step (((quotes_of rows_1812_2).step (quotes_of rows_1814_2)).step
  ((quotes_of rows_1816_2).step (quotes_of rows_1818_2)))))

theorem part_1820 : QuotesPaid 1820 26 :=
  ((((quotes_of rows_1820_2).step ((quotes_of rows_1822_2).step (quotes_of rows_1824_2))).step ((quotes_of rows_1826_2).step
  ((quotes_of rows_1828_2).step (quotes_of rows_1830_2)))).step (((quotes_of rows_1832_2).step ((quotes_of rows_1834_2).step
  (quotes_of rows_1836_2))).step (((quotes_of rows_1838_2).step (quotes_of rows_1840_2)).step ((quotes_of rows_1842_2).step
  (quotes_of rows_1844_2)))))

theorem part_1846 : QuotesPaid 1846 25 :=
  ((((quotes_of rows_1846_2).step ((quotes_of rows_1848_2).step (quotes_of rows_1850_2))).step ((quotes_of rows_1852_2).step
  ((quotes_of rows_1854_2).step (quotes_of rows_1856_2)))).step (((quotes_of rows_1858_2).step ((quotes_of rows_1860_2).step
  (quotes_of rows_1862_2))).step (((quotes_of rows_1864_1).step (quotes_of rows_1865_2)).step ((quotes_of rows_1867_2).step
  (quotes_of rows_1869_2)))))

theorem part_1871 : QuotesPaid 1871 24 :=
  ((((quotes_of rows_1871_2).step ((quotes_of rows_1873_2).step (quotes_of rows_1875_2))).step ((quotes_of rows_1877_2).step
  ((quotes_of rows_1879_2).step (quotes_of rows_1881_2)))).step (((quotes_of rows_1883_2).step ((quotes_of rows_1885_2).step
  (quotes_of rows_1887_2))).step ((quotes_of rows_1889_2).step ((quotes_of rows_1891_2).step (quotes_of rows_1893_2)))))

theorem part_1895 : QuotesPaid 1895 26 :=
  ((((quotes_of rows_1895_2).step ((quotes_of rows_1897_2).step (quotes_of rows_1899_2))).step ((quotes_of rows_1901_2).step
  ((quotes_of rows_1903_2).step (quotes_of rows_1905_2)))).step (((quotes_of rows_1907_2).step ((quotes_of rows_1909_2).step
  (quotes_of rows_1911_2))).step (((quotes_of rows_1913_2).step (quotes_of rows_1915_2)).step ((quotes_of rows_1917_2).step
  (quotes_of rows_1919_2)))))

theorem part_1921 : QuotesPaid 1921 24 :=
  ((((quotes_of rows_1921_2).step ((quotes_of rows_1923_2).step (quotes_of rows_1925_2))).step ((quotes_of rows_1927_2).step
  ((quotes_of rows_1929_2).step (quotes_of rows_1931_2)))).step (((quotes_of rows_1933_2).step ((quotes_of rows_1935_2).step
  (quotes_of rows_1937_2))).step ((quotes_of rows_1939_2).step ((quotes_of rows_1941_2).step (quotes_of rows_1943_2)))))

theorem part_1945 : QuotesPaid 1945 24 :=
  ((((quotes_of rows_1945_2).step ((quotes_of rows_1947_2).step (quotes_of rows_1949_2))).step ((quotes_of rows_1951_2).step
  ((quotes_of rows_1953_2).step (quotes_of rows_1955_2)))).step (((quotes_of rows_1957_2).step ((quotes_of rows_1959_2).step
  (quotes_of rows_1961_2))).step ((quotes_of rows_1963_2).step ((quotes_of rows_1965_2).step (quotes_of rows_1967_2)))))

theorem part_1969 : QuotesPaid 1969 22 :=
  ((((quotes_of rows_1969_2).step (quotes_of rows_1971_2)).step ((quotes_of rows_1973_2).step ((quotes_of rows_1975_2).step
  (quotes_of rows_1977_2)))).step (((quotes_of rows_1979_2).step ((quotes_of rows_1981_2).step (quotes_of rows_1983_2))).step
  ((quotes_of rows_1985_2).step ((quotes_of rows_1987_2).step (quotes_of rows_1989_2)))))

theorem part_1991 : QuotesPaid 1991 23 :=
  ((((quotes_of rows_1991_2).step ((quotes_of rows_1993_2).step (quotes_of rows_1995_2))).step ((quotes_of rows_1997_2).step
  ((quotes_of rows_1999_2).step (quotes_of rows_2001_2)))).step (((quotes_of rows_2003_2).step ((quotes_of rows_2005_2).step
  (quotes_of rows_2007_1))).step ((quotes_of rows_2008_2).step ((quotes_of rows_2010_2).step (quotes_of rows_2012_2)))))

theorem part_2014 : QuotesPaid 2014 23 :=
  ((((quotes_of rows_2014_2).step ((quotes_of rows_2016_2).step (quotes_of rows_2018_2))).step ((quotes_of rows_2020_2).step
  ((quotes_of rows_2022_2).step (quotes_of rows_2024_2)))).step (((quotes_of rows_2026_2).step ((quotes_of rows_2028_2).step
  (quotes_of rows_2030_2))).step ((quotes_of rows_2032_1).step ((quotes_of rows_2033_2).step (quotes_of rows_2035_2)))))

theorem part_2037 : QuotesPaid 2037 22 :=
  ((((quotes_of rows_2037_2).step (quotes_of rows_2039_2)).step ((quotes_of rows_2041_2).step ((quotes_of rows_2043_2).step
  (quotes_of rows_2045_2)))).step (((quotes_of rows_2047_2).step ((quotes_of rows_2049_2).step (quotes_of rows_2051_2))).step
  ((quotes_of rows_2053_2).step ((quotes_of rows_2055_2).step (quotes_of rows_2057_2)))))

theorem part_2059 : QuotesPaid 2059 23 :=
  ((((quotes_of rows_2059_2).step ((quotes_of rows_2061_2).step (quotes_of rows_2063_2))).step ((quotes_of rows_2065_2).step
  ((quotes_of rows_2067_1).step (quotes_of rows_2068_2)))).step (((quotes_of rows_2070_2).step ((quotes_of rows_2072_2).step
  (quotes_of rows_2074_2))).step ((quotes_of rows_2076_2).step ((quotes_of rows_2078_2).step (quotes_of rows_2080_2)))))

theorem part_2082 : QuotesPaid 2082 22 :=
  ((((quotes_of rows_2082_2).step (quotes_of rows_2084_2)).step ((quotes_of rows_2086_2).step ((quotes_of rows_2088_2).step
  (quotes_of rows_2090_2)))).step (((quotes_of rows_2092_2).step ((quotes_of rows_2094_2).step (quotes_of rows_2096_2))).step
  ((quotes_of rows_2098_2).step ((quotes_of rows_2100_2).step (quotes_of rows_2102_2)))))

theorem part_2104 : QuotesPaid 2104 22 :=
  ((((quotes_of rows_2104_2).step (quotes_of rows_2106_2)).step ((quotes_of rows_2108_2).step ((quotes_of rows_2110_2).step
  (quotes_of rows_2112_2)))).step (((quotes_of rows_2114_2).step ((quotes_of rows_2116_2).step (quotes_of rows_2118_2))).step
  ((quotes_of rows_2120_2).step ((quotes_of rows_2122_2).step (quotes_of rows_2124_2)))))

theorem part_2126 : QuotesPaid 2126 18 :=
  ((((quotes_of rows_2126_2).step ((quotes_of rows_2128_2).step (quotes_of rows_2130_1))).step ((quotes_of rows_2131_2).step
  ((quotes_of rows_2133_2).step (quotes_of rows_2135_2)))).step (((quotes_of rows_2137_1).step ((quotes_of rows_2138_1).step
  (quotes_of rows_2139_1))).step (((quotes_of rows_2140_1).step (quotes_of rows_2141_1)).step ((quotes_of rows_2142_1).step
  (quotes_of rows_2143_1)))))

theorem part_2144 : QuotesPaid 2144 17 :=
  ((((quotes_of rows_2144_1).step ((quotes_of rows_2145_1).step (quotes_of rows_2146_2))).step (((quotes_of rows_2148_1).step
  (quotes_of rows_2149_1)).step ((quotes_of rows_2150_1).step (quotes_of rows_2151_1)))).step ((((quotes_of rows_2152_1).step
  (quotes_of rows_2153_1)).step ((quotes_of rows_2154_1).step (quotes_of rows_2155_1))).step (((quotes_of rows_2156_1).step
  (quotes_of rows_2157_1)).step ((quotes_of rows_2158_2).step (quotes_of rows_2160_1)))))

theorem part_2161 : QuotesPaid 2161 15 :=
  ((((quotes_of rows_2161_1).step ((quotes_of rows_2162_1).step (quotes_of rows_2163_1))).step (((quotes_of rows_2164_1).step
  (quotes_of rows_2165_2)).step ((quotes_of rows_2167_1).step (quotes_of rows_2168_1)))).step (((quotes_of rows_2169_1).step
  ((quotes_of rows_2170_1).step (quotes_of rows_2171_1))).step (((quotes_of rows_2172_1).step (quotes_of rows_2173_1)).step
  ((quotes_of rows_2174_1).step (quotes_of rows_2175_1)))))

theorem part_2176 : QuotesPaid 2176 13 :=
  ((((quotes_of rows_2176_1).step ((quotes_of rows_2177_1).step (quotes_of rows_2178_1))).step ((quotes_of rows_2179_1).step
  ((quotes_of rows_2180_1).step (quotes_of rows_2181_1)))).step (((quotes_of rows_2182_1).step ((quotes_of rows_2183_1).step
  (quotes_of rows_2184_1))).step (((quotes_of rows_2185_1).step (quotes_of rows_2186_1)).step ((quotes_of rows_2187_1).step
  (quotes_of rows_2188_1)))))

theorem part_2189 : QuotesPaid 2189 13 :=
  ((((quotes_of rows_2189_1).step ((quotes_of rows_2190_1).step (quotes_of rows_2191_1))).step ((quotes_of rows_2192_1).step
  ((quotes_of rows_2193_1).step (quotes_of rows_2194_1)))).step (((quotes_of rows_2195_1).step ((quotes_of rows_2196_1).step
  (quotes_of rows_2197_1))).step (((quotes_of rows_2198_1).step (quotes_of rows_2199_1)).step ((quotes_of rows_2200_1).step
  (quotes_of rows_2201_1)))))

theorem part_2202 : QuotesPaid 2202 13 :=
  ((((quotes_of rows_2202_1).step ((quotes_of rows_2203_1).step (quotes_of rows_2204_1))).step ((quotes_of rows_2205_1).step
  ((quotes_of rows_2206_1).step (quotes_of rows_2207_1)))).step (((quotes_of rows_2208_1).step ((quotes_of rows_2209_1).step
  (quotes_of rows_2210_1))).step (((quotes_of rows_2211_1).step (quotes_of rows_2212_1)).step ((quotes_of rows_2213_1).step
  (quotes_of rows_2214_1)))))

theorem part_2215 : QuotesPaid 2215 13 :=
  ((((quotes_of rows_2215_1).step ((quotes_of rows_2216_1).step (quotes_of rows_2217_1))).step ((quotes_of rows_2218_1).step
  ((quotes_of rows_2219_1).step (quotes_of rows_2220_1)))).step (((quotes_of rows_2221_1).step ((quotes_of rows_2222_1).step
  (quotes_of rows_2223_1))).step (((quotes_of rows_2224_1).step (quotes_of rows_2225_1)).step ((quotes_of rows_2226_1).step
  (quotes_of rows_2227_1)))))

theorem part_2228 : QuotesPaid 2228 12 :=
  ((((quotes_of rows_2228_1).step ((quotes_of rows_2229_1).step (quotes_of rows_2230_1))).step ((quotes_of rows_2231_1).step
  ((quotes_of rows_2232_1).step (quotes_of rows_2233_1)))).step (((quotes_of rows_2234_1).step ((quotes_of rows_2235_1).step
  (quotes_of rows_2236_1))).step ((quotes_of rows_2237_1).step ((quotes_of rows_2238_1).step (quotes_of rows_2239_1)))))

theorem part_2240 : QuotesPaid 2240 12 :=
  ((((quotes_of rows_2240_1).step ((quotes_of rows_2241_1).step (quotes_of rows_2242_1))).step ((quotes_of rows_2243_1).step
  ((quotes_of rows_2244_1).step (quotes_of rows_2245_1)))).step (((quotes_of rows_2246_1).step ((quotes_of rows_2247_1).step
  (quotes_of rows_2248_1))).step ((quotes_of rows_2249_1).step ((quotes_of rows_2250_1).step (quotes_of rows_2251_1)))))

theorem part_2252 : QuotesPaid 2252 12 :=
  ((((quotes_of rows_2252_1).step ((quotes_of rows_2253_1).step (quotes_of rows_2254_1))).step ((quotes_of rows_2255_1).step
  ((quotes_of rows_2256_1).step (quotes_of rows_2257_1)))).step (((quotes_of rows_2258_1).step ((quotes_of rows_2259_1).step
  (quotes_of rows_2260_1))).step ((quotes_of rows_2261_1).step ((quotes_of rows_2262_1).step (quotes_of rows_2263_1)))))

theorem part_2264 : QuotesPaid 2264 12 :=
  ((((quotes_of rows_2264_1).step ((quotes_of rows_2265_1).step (quotes_of rows_2266_1))).step ((quotes_of rows_2267_1).step
  ((quotes_of rows_2268_1).step (quotes_of rows_2269_1)))).step (((quotes_of rows_2270_1).step ((quotes_of rows_2271_1).step
  (quotes_of rows_2272_1))).step ((quotes_of rows_2273_1).step ((quotes_of rows_2274_1).step (quotes_of rows_2275_1)))))

theorem part_2276 : QuotesPaid 2276 12 :=
  ((((quotes_of rows_2276_1).step ((quotes_of rows_2277_1).step (quotes_of rows_2278_1))).step ((quotes_of rows_2279_1).step
  ((quotes_of rows_2280_1).step (quotes_of rows_2281_1)))).step (((quotes_of rows_2282_1).step ((quotes_of rows_2283_1).step
  (quotes_of rows_2284_1))).step ((quotes_of rows_2285_1).step ((quotes_of rows_2286_1).step (quotes_of rows_2287_1)))))

theorem part_2288 : QuotesPaid 2288 12 :=
  ((((quotes_of rows_2288_1).step ((quotes_of rows_2289_1).step (quotes_of rows_2290_1))).step ((quotes_of rows_2291_1).step
  ((quotes_of rows_2292_1).step (quotes_of rows_2293_1)))).step (((quotes_of rows_2294_1).step ((quotes_of rows_2295_1).step
  (quotes_of rows_2296_1))).step ((quotes_of rows_2297_1).step ((quotes_of rows_2298_1).step (quotes_of rows_2299_1)))))

theorem part_2300 : QuotesPaid 2300 11 :=
  ((((quotes_of rows_2300_1).step (quotes_of rows_2301_1)).step ((quotes_of rows_2302_1).step ((quotes_of rows_2303_1).step
  (quotes_of rows_2304_1)))).step (((quotes_of rows_2305_1).step ((quotes_of rows_2306_1).step (quotes_of rows_2307_1))).step
  ((quotes_of rows_2308_1).step ((quotes_of rows_2309_1).step (quotes_of rows_2310_1)))))

theorem part_2311 : QuotesPaid 2311 10 :=
  ((((quotes_of rows_2311_1).step (quotes_of rows_2312_1)).step ((quotes_of rows_2313_1).step ((quotes_of rows_2314_1).step
  (quotes_of rows_2315_1)))).step (((quotes_of rows_2316_1).step (quotes_of rows_2317_1)).step ((quotes_of rows_2318_1).step
  ((quotes_of rows_2319_1).step (quotes_of rows_2320_1)))))

theorem part_2321 : QuotesPaid 2321 11 :=
  ((((quotes_of rows_2321_1).step (quotes_of rows_2322_1)).step ((quotes_of rows_2323_1).step ((quotes_of rows_2324_1).step
  (quotes_of rows_2325_1)))).step (((quotes_of rows_2326_1).step ((quotes_of rows_2327_1).step (quotes_of rows_2328_1))).step
  ((quotes_of rows_2329_1).step ((quotes_of rows_2330_1).step (quotes_of rows_2331_1)))))

theorem part_2332 : QuotesPaid 2332 11 :=
  ((((quotes_of rows_2332_1).step (quotes_of rows_2333_1)).step ((quotes_of rows_2334_1).step ((quotes_of rows_2335_1).step
  (quotes_of rows_2336_1)))).step (((quotes_of rows_2337_1).step ((quotes_of rows_2338_1).step (quotes_of rows_2339_1))).step
  ((quotes_of rows_2340_1).step ((quotes_of rows_2341_1).step (quotes_of rows_2342_1)))))

theorem part_2343 : QuotesPaid 2343 10 :=
  ((((quotes_of rows_2343_1).step (quotes_of rows_2344_1)).step ((quotes_of rows_2345_1).step ((quotes_of rows_2346_1).step
  (quotes_of rows_2347_1)))).step (((quotes_of rows_2348_1).step (quotes_of rows_2349_1)).step ((quotes_of rows_2350_1).step
  ((quotes_of rows_2351_1).step (quotes_of rows_2352_1)))))

theorem part_2353 : QuotesPaid 2353 10 :=
  ((((quotes_of rows_2353_1).step (quotes_of rows_2354_1)).step ((quotes_of rows_2355_1).step ((quotes_of rows_2356_1).step
  (quotes_of rows_2357_1)))).step (((quotes_of rows_2358_1).step (quotes_of rows_2359_1)).step ((quotes_of rows_2360_1).step
  ((quotes_of rows_2361_1).step (quotes_of rows_2362_1)))))

theorem part_2363 : QuotesPaid 2363 10 :=
  ((((quotes_of rows_2363_1).step (quotes_of rows_2364_1)).step ((quotes_of rows_2365_1).step ((quotes_of rows_2366_1).step
  (quotes_of rows_2367_1)))).step (((quotes_of rows_2368_1).step (quotes_of rows_2369_1)).step ((quotes_of rows_2370_1).step
  ((quotes_of rows_2371_1).step (quotes_of rows_2372_1)))))

theorem part_2373 : QuotesPaid 2373 9 :=
  ((((quotes_of rows_2373_1).step (quotes_of rows_2374_1)).step ((quotes_of rows_2375_1).step (quotes_of rows_2376_1))).step
  (((quotes_of rows_2377_1).step (quotes_of rows_2378_1)).step ((quotes_of rows_2379_1).step ((quotes_of rows_2380_1).step
  (quotes_of rows_2381_1)))))

theorem part_2382 : QuotesPaid 2382 9 :=
  ((((quotes_of rows_2382_1).step (quotes_of rows_2383_1)).step ((quotes_of rows_2384_1).step (quotes_of rows_2385_1))).step
  (((quotes_of rows_2386_1).step (quotes_of rows_2387_1)).step ((quotes_of rows_2388_1).step ((quotes_of rows_2389_1).step
  (quotes_of rows_2390_1)))))

theorem part_2391 : QuotesPaid 2391 8 :=
  ((((quotes_of rows_2391_1).step (quotes_of rows_2392_1)).step ((quotes_of rows_2393_1).step (quotes_of rows_2394_1))).step
  (((quotes_of rows_2395_1).step (quotes_of rows_2396_1)).step ((quotes_of rows_2397_1).step (quotes_of rows_2398_1))))

theorem part_2399 : QuotesPaid 2399 1 :=
  (quotes_of rows_2399_1)

theorem range_0 : QuotesPaid 0 1501 :=
  (((part_0.step (part_512.step part_708)).step (part_855.step (part_959.step part_1061))).step ((part_1143.step (part_1221.step
  part_1295)).step (part_1354.step (part_1405.step part_1452))))

theorem range_1501 : QuotesPaid 1501 420 :=
  (((part_1501.step (part_1549.step part_1591)).step (part_1633.step (part_1675.step part_1716))).step ((part_1757.step
  (part_1791.step part_1820)).step (part_1846.step (part_1871.step part_1895))))

theorem range_1921 : QuotesPaid 1921 255 :=
  (((part_1921.step (part_1945.step part_1969)).step (part_1991.step (part_2014.step part_2037))).step ((part_2059.step
  (part_2082.step part_2104)).step (part_2126.step (part_2144.step part_2161))))

theorem range_2176 : QuotesPaid 2176 145 :=
  (((part_2176.step (part_2189.step part_2202)).step (part_2215.step (part_2228.step part_2240))).step ((part_2252.step
  (part_2264.step part_2276)).step (part_2288.step (part_2300.step part_2311))))

theorem range_2321 : QuotesPaid 2321 79 :=
  (((part_2321.step part_2332).step (part_2343.step part_2353)).step ((part_2363.step part_2373).step (part_2382.step
  (part_2391.step part_2399))))

/-- **Every quote of the 2,400 rows is the price of its pair of sources.** -/
theorem payment : QuotesPaid 0 2400 := ((range_0.step range_1501).step (range_1921.step (range_2176.step range_2321)))

/-- **What the price rows must supply.** The statement is `LowerTop.PaidRows`, and the region of the chart is the only premise. -/
theorem paid_rows (region : shared.Region MenuPage.config 1 3321 0 2498) :
    RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400 := rows_of_payment payment region

end Domino.Motif.TreeChart
