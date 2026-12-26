import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part039

/-! Rows 73728 to 74751 of the row test, window 72 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part072` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part072
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[16,17,18,19,20,21,23,24,26,28,29,31,32,34,35,36,37,38,39,40,41,42,43,
    44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,69,287,288,289,290,291],[72],[2,3,4,5,6,7,8,
    35,36],[531,532,533,534,535,536,537,539,540,547,548,549,550,551,552,553,554,556,564,565,566,567,568,569,570,578,
    579,580,581,582,633,634,641,642,656,663,664,666,667,668,669,670,671,672,673,674,683,684,685,686,687,688,696,697,
    698,699,700,701,752,753,760,775,782,783,786,787,788,789,790,791,842,843,844,845,846,847,898,899,949,1049,1099,
    1100,1101,1103,1104,1105,1112,1119,1120,1134,1141,1149,1163,1170,1177,1184,1199,1206,1207,1208,1210,1211,1213,
    1214,1215,1216,1217,1219,1220,1221,1222,1223,1224,1225,1226,1234,1235,1236,1237,1239,1240,1248,1249,1250,1251,
    1252,1260,1261,1262,1269,1283,1291,1292,1295,1296,1297,1298,1299,1300,1308,1309,1310,1311,1312,1313,1321,1322,
    1329,1337,1344,1352,1353,1355,1356,1364,1371,1385,1393,1400,1415,1429,1436,1450,1458,1459,1461,1462,1464,1465,
    1466,1467,1468,1469,1470,1471,1472,1479,1480,1487,1494,1509,1516,1523,1524,1531,1545,1553,1560,1575,1582,1589,
    1596,1610,1617,1618,1625,1633,1647,1654,1662,1669,1676,1683,1690,1697,1705,1712,1719,1726,1733,1747,1754,1769,
    1776,1783,1790,1811,1819,1820,1821,1822,1824,1825,1826,1828,1829,1830,1832,1833,1834,1835,1837,1838,1839,1841,
    1842,1843,1844,1846,1847,1848,1849,1851,1852,1854,1855,1857,1861,1862,1863,1864,1865,1866,1867,1869,1870,1871,
    1872,1873,1874,1875,1877,1878,1879,1880,1881,1883,1884,1885,1886,1888,1889,1890,1893,1894,1895,1896,1897,1898,
    1900,1901,1902,1903,1904,1906,1907,1908,1909,1911,1912,1913,1914,1916,1917,1918,1919,1920,1922,1923,1924,1925,
    1927,1929,1930,1932,1934,1935,1937,1938,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1954,
    1955,1956,1958,1960,1961,1962,1963,1964,1966,1967,1969,1970,1971,1972,1973,1975,1976,1977,1978,1979,1980,1981,
    1982,1985,1986,1987,1988,1990,1991,1993,1994,1996,1997,2000,2001,2002,2003,2005,2006,2007,2008,2009,2010,2011,
    2013,2014,2015,2016,2017,2018,2019,2020,2021,2022,2023,2024,2025,2026,2027,2029,2030,2032,2033,2035,2036,2038,
    2039,2042,2043,2044,2045,2046,2047,2048,2049,2050,2051,2053,2054,2055,2056,2057,2058,2059,2061,2062,2063,2064,
    2065,2067,2068,2069,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2084,2085,2086,2087,2089,
    2090,2091,2092,2093,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109,2112,2114,2115,
    2117,2119,2120,2122,2123,2125,2126,2128,2129,2132,2133,2134,2135,2136,2137,2138,2139,2227,2228,3101,3102,3103,
    3104,3105,3106,3107,3108,3109,3110,3111,3112,3113,3114,3115,3116,3117],[2,3,4,5,6,7,8,36],[172,173,174,175,176,
    177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,
    205,206,207,208,209,210,211,212,213,214,215,216,217,219,220,221,223,224,226,227,228,229,249],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 46 (.fork 32 (.fork 23 (.fork 19 (.fork 17 (.fork 16 (.one 16 Edges.chunk00016)
    (.one 17 Edges.chunk00017)) (.fork 18 (.one 18 Edges.chunk00018) (.one 19 Edges.chunk00019))) (.fork 21 (.fork 20
    (.one 20 Edges.chunk00020) (.one 21 Edges.chunk00021)) (.one 23 Edges.chunk00023))) (.fork 28 (.fork 26 (.fork 24
    (.one 24 Edges.chunk00024) (.one 26 Edges.chunk00026)) (.one 28 Edges.chunk00028)) (.fork 31 (.fork 29 (.one 29
    Edges.chunk00029) (.one 31 Edges.chunk00031)) (.one 32 Edges.chunk00032)))) (.fork 40 (.fork 37 (.fork 35
    (.fork 34 (.one 34 Edges.chunk00034) (.one 35 Edges.chunk00035)) (.fork 36 (.one 36 Edges.chunk00036) (.one 37
    Edges.chunk00037))) (.fork 39 (.fork 38 (.one 38 Edges.chunk00038) (.one 39 Edges.chunk00039)) (.one 40
    Edges.chunk00040))) (.fork 43 (.fork 42 (.fork 41 (.one 41 Edges.chunk00041) (.one 42 Edges.chunk00042)) (.one 43
    Edges.chunk00043)) (.fork 45 (.fork 44 (.one 44 Edges.chunk00044) (.one 45 Edges.chunk00045)) (.one 46
    Edges.chunk00046))))) (.fork 59 (.fork 53 (.fork 50 (.fork 48 (.fork 47 (.one 47 Edges.chunk00047) (.one 48
    Edges.chunk00048)) (.fork 49 (.one 49 Edges.chunk00049) (.one 50 Edges.chunk00050))) (.fork 52 (.fork 51 (.one 51
    Edges.chunk00051) (.one 52 Edges.chunk00052)) (.one 53 Edges.chunk00053))) (.fork 56 (.fork 55 (.fork 54 (.one 54
    Edges.chunk00054) (.one 55 Edges.chunk00055)) (.one 56 Edges.chunk00056)) (.fork 58 (.fork 57 (.one 57
    Edges.chunk00057) (.one 58 Edges.chunk00058)) (.one 59 Edges.chunk00059)))) (.fork 66 (.fork 63 (.fork 61
    (.fork 60 (.one 60 Edges.chunk00060) (.one 61 Edges.chunk00061)) (.fork 62 (.one 62 Edges.chunk00062) (.one 63
    Edges.chunk00063))) (.fork 65 (.fork 64 (.one 64 Edges.chunk00064) (.one 65 Edges.chunk00065)) (.one 66
    Edges.chunk00066))) (.fork 288 (.fork 287 (.fork 69 (.one 69 Edges.chunk00069) (.one 287 Edges.chunk00287))
    (.one 288 Edges.chunk00288)) (.fork 290 (.fork 289 (.one 289 Edges.chunk00289) (.one 290 Edges.chunk00290))
    (.one 291 Edges.chunk00291))))))
  gauge := ChunkTree.get (.one 72 Gauges.chunk00072)
  start := ChunkTree.get (.fork 6 (.fork 4 (.fork 3 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 3
    OutputStarts.chunk00003)) (.one 4 OutputStarts.chunk00004)) (.fork 5 (.one 5 OutputStarts.chunk00005) (.one 6
    OutputStarts.chunk00006))) (.fork 8 (.fork 7 (.one 7 OutputStarts.chunk00007) (.one 8 OutputStarts.chunk00008))
    (.fork 35 (.one 35 OutputStarts.chunk00035) (.one 36 OutputStarts.chunk00036))))
  out := ChunkTree.get (.fork 1855 (.fork 1249 (.fork 775 (.fork 633 (.fork 553 (.fork 539 (.fork 534 (.fork 532
    (.fork 531 (.one 531 Outputs.chunk00531) (.one 532 Outputs.chunk00532)) (.fork 533 (.one 533 Outputs.chunk00533)
    (.one 534 Outputs.chunk00534))) (.fork 536 (.fork 535 (.one 535 Outputs.chunk00535) (.one 536
    Outputs.chunk00536)) (.fork 537 (.one 537 Outputs.chunk00537) (.one 539 Outputs.chunk00539)))) (.fork 549
    (.fork 547 (.fork 540 (.one 540 Outputs.chunk00540) (.one 547 Outputs.chunk00547)) (.fork 548 (.one 548
    Outputs.chunk00548) (.one 549 Outputs.chunk00549))) (.fork 551 (.fork 550 (.one 550 Outputs.chunk00550) (.one 551
    Outputs.chunk00551)) (.fork 552 (.one 552 Outputs.chunk00552) (.one 553 Outputs.chunk00553))))) (.fork 569
    (.fork 565 (.fork 556 (.fork 554 (.one 554 Outputs.chunk00554) (.one 556 Outputs.chunk00556)) (.fork 564
    (.one 564 Outputs.chunk00564) (.one 565 Outputs.chunk00565))) (.fork 567 (.fork 566 (.one 566 Outputs.chunk00566)
    (.one 567 Outputs.chunk00567)) (.fork 568 (.one 568 Outputs.chunk00568) (.one 569 Outputs.chunk00569))))
    (.fork 580 (.fork 578 (.fork 570 (.one 570 Outputs.chunk00570) (.one 578 Outputs.chunk00578)) (.fork 579
    (.one 579 Outputs.chunk00579) (.one 580 Outputs.chunk00580))) (.fork 582 (.fork 581 (.one 581 Outputs.chunk00581)
    (.one 582 Outputs.chunk00582)) (.one 633 Outputs.chunk00633))))) (.fork 683 (.fork 667 (.fork 656 (.fork 641
    (.fork 634 (.one 634 Outputs.chunk00634) (.one 641 Outputs.chunk00641)) (.fork 642 (.one 642 Outputs.chunk00642)
    (.one 656 Outputs.chunk00656))) (.fork 664 (.fork 663 (.one 663 Outputs.chunk00663) (.one 664
    Outputs.chunk00664)) (.fork 666 (.one 666 Outputs.chunk00666) (.one 667 Outputs.chunk00667)))) (.fork 671
    (.fork 669 (.fork 668 (.one 668 Outputs.chunk00668) (.one 669 Outputs.chunk00669)) (.fork 670 (.one 670
    Outputs.chunk00670) (.one 671 Outputs.chunk00671))) (.fork 673 (.fork 672 (.one 672 Outputs.chunk00672) (.one 673
    Outputs.chunk00673)) (.fork 674 (.one 674 Outputs.chunk00674) (.one 683 Outputs.chunk00683))))) (.fork 698
    (.fork 687 (.fork 685 (.fork 684 (.one 684 Outputs.chunk00684) (.one 685 Outputs.chunk00685)) (.fork 686
    (.one 686 Outputs.chunk00686) (.one 687 Outputs.chunk00687))) (.fork 696 (.fork 688 (.one 688 Outputs.chunk00688)
    (.one 696 Outputs.chunk00696)) (.fork 697 (.one 697 Outputs.chunk00697) (.one 698 Outputs.chunk00698))))
    (.fork 752 (.fork 700 (.fork 699 (.one 699 Outputs.chunk00699) (.one 700 Outputs.chunk00700)) (.fork 701
    (.one 701 Outputs.chunk00701) (.one 752 Outputs.chunk00752))) (.fork 760 (.fork 753 (.one 753 Outputs.chunk00753)
    (.one 760 Outputs.chunk00760)) (.one 775 Outputs.chunk00775)))))) (.fork 1163 (.fork 899 (.fork 791 (.fork 787
    (.fork 783 (.fork 782 (.one 782 Outputs.chunk00782) (.one 783 Outputs.chunk00783)) (.fork 786 (.one 786
    Outputs.chunk00786) (.one 787 Outputs.chunk00787))) (.fork 789 (.fork 788 (.one 788 Outputs.chunk00788) (.one 789
    Outputs.chunk00789)) (.fork 790 (.one 790 Outputs.chunk00790) (.one 791 Outputs.chunk00791)))) (.fork 845
    (.fork 843 (.fork 842 (.one 842 Outputs.chunk00842) (.one 843 Outputs.chunk00843)) (.fork 844 (.one 844
    Outputs.chunk00844) (.one 845 Outputs.chunk00845))) (.fork 847 (.fork 846 (.one 846 Outputs.chunk00846) (.one 847
    Outputs.chunk00847)) (.fork 898 (.one 898 Outputs.chunk00898) (.one 899 Outputs.chunk00899))))) (.fork 1105
    (.fork 1100 (.fork 1049 (.fork 949 (.one 949 Outputs.chunk00949) (.one 1049 Outputs.chunk01049)) (.fork 1099
    (.one 1099 Outputs.chunk01099) (.one 1100 Outputs.chunk01100))) (.fork 1103 (.fork 1101 (.one 1101
    Outputs.chunk01101) (.one 1103 Outputs.chunk01103)) (.fork 1104 (.one 1104 Outputs.chunk01104) (.one 1105
    Outputs.chunk01105)))) (.fork 1134 (.fork 1119 (.fork 1112 (.one 1112 Outputs.chunk01112) (.one 1119
    Outputs.chunk01119)) (.fork 1120 (.one 1120 Outputs.chunk01120) (.one 1134 Outputs.chunk01134))) (.fork 1149
    (.fork 1141 (.one 1141 Outputs.chunk01141) (.one 1149 Outputs.chunk01149)) (.one 1163 Outputs.chunk01163)))))
    (.fork 1219 (.fork 1210 (.fork 1199 (.fork 1177 (.fork 1170 (.one 1170 Outputs.chunk01170) (.one 1177
    Outputs.chunk01177)) (.fork 1184 (.one 1184 Outputs.chunk01184) (.one 1199 Outputs.chunk01199))) (.fork 1207
    (.fork 1206 (.one 1206 Outputs.chunk01206) (.one 1207 Outputs.chunk01207)) (.fork 1208 (.one 1208
    Outputs.chunk01208) (.one 1210 Outputs.chunk01210)))) (.fork 1215 (.fork 1213 (.fork 1211 (.one 1211
    Outputs.chunk01211) (.one 1213 Outputs.chunk01213)) (.fork 1214 (.one 1214 Outputs.chunk01214) (.one 1215
    Outputs.chunk01215))) (.fork 1217 (.fork 1216 (.one 1216 Outputs.chunk01216) (.one 1217 Outputs.chunk01217))
    (.one 1219 Outputs.chunk01219)))) (.fork 1234 (.fork 1223 (.fork 1221 (.fork 1220 (.one 1220 Outputs.chunk01220)
    (.one 1221 Outputs.chunk01221)) (.fork 1222 (.one 1222 Outputs.chunk01222) (.one 1223 Outputs.chunk01223)))
    (.fork 1225 (.fork 1224 (.one 1224 Outputs.chunk01224) (.one 1225 Outputs.chunk01225)) (.fork 1226 (.one 1226
    Outputs.chunk01226) (.one 1234 Outputs.chunk01234)))) (.fork 1239 (.fork 1236 (.fork 1235 (.one 1235
    Outputs.chunk01235) (.one 1236 Outputs.chunk01236)) (.fork 1237 (.one 1237 Outputs.chunk01237) (.one 1239
    Outputs.chunk01239))) (.fork 1248 (.fork 1240 (.one 1240 Outputs.chunk01240) (.one 1248 Outputs.chunk01248))
    (.one 1249 Outputs.chunk01249))))))) (.fork 1531 (.fork 1356 (.fork 1300 (.fork 1283 (.fork 1260 (.fork 1251
    (.fork 1250 (.one 1250 Outputs.chunk01250) (.one 1251 Outputs.chunk01251)) (.fork 1252 (.one 1252
    Outputs.chunk01252) (.one 1260 Outputs.chunk01260))) (.fork 1262 (.fork 1261 (.one 1261 Outputs.chunk01261)
    (.one 1262 Outputs.chunk01262)) (.fork 1269 (.one 1269 Outputs.chunk01269) (.one 1283 Outputs.chunk01283))))
    (.fork 1296 (.fork 1292 (.fork 1291 (.one 1291 Outputs.chunk01291) (.one 1292 Outputs.chunk01292)) (.fork 1295
    (.one 1295 Outputs.chunk01295) (.one 1296 Outputs.chunk01296))) (.fork 1298 (.fork 1297 (.one 1297
    Outputs.chunk01297) (.one 1298 Outputs.chunk01298)) (.fork 1299 (.one 1299 Outputs.chunk01299) (.one 1300
    Outputs.chunk01300))))) (.fork 1322 (.fork 1311 (.fork 1309 (.fork 1308 (.one 1308 Outputs.chunk01308) (.one 1309
    Outputs.chunk01309)) (.fork 1310 (.one 1310 Outputs.chunk01310) (.one 1311 Outputs.chunk01311))) (.fork 1313
    (.fork 1312 (.one 1312 Outputs.chunk01312) (.one 1313 Outputs.chunk01313)) (.fork 1321 (.one 1321
    Outputs.chunk01321) (.one 1322 Outputs.chunk01322)))) (.fork 1352 (.fork 1337 (.fork 1329 (.one 1329
    Outputs.chunk01329) (.one 1337 Outputs.chunk01337)) (.fork 1344 (.one 1344 Outputs.chunk01344) (.one 1352
    Outputs.chunk01352))) (.fork 1355 (.fork 1353 (.one 1353 Outputs.chunk01353) (.one 1355 Outputs.chunk01355))
    (.one 1356 Outputs.chunk01356))))) (.fork 1466 (.fork 1436 (.fork 1393 (.fork 1371 (.fork 1364 (.one 1364
    Outputs.chunk01364) (.one 1371 Outputs.chunk01371)) (.fork 1385 (.one 1385 Outputs.chunk01385) (.one 1393
    Outputs.chunk01393))) (.fork 1415 (.fork 1400 (.one 1400 Outputs.chunk01400) (.one 1415 Outputs.chunk01415))
    (.fork 1429 (.one 1429 Outputs.chunk01429) (.one 1436 Outputs.chunk01436)))) (.fork 1461 (.fork 1458 (.fork 1450
    (.one 1450 Outputs.chunk01450) (.one 1458 Outputs.chunk01458)) (.fork 1459 (.one 1459 Outputs.chunk01459)
    (.one 1461 Outputs.chunk01461))) (.fork 1464 (.fork 1462 (.one 1462 Outputs.chunk01462) (.one 1464
    Outputs.chunk01464)) (.fork 1465 (.one 1465 Outputs.chunk01465) (.one 1466 Outputs.chunk01466))))) (.fork 1480
    (.fork 1470 (.fork 1468 (.fork 1467 (.one 1467 Outputs.chunk01467) (.one 1468 Outputs.chunk01468)) (.fork 1469
    (.one 1469 Outputs.chunk01469) (.one 1470 Outputs.chunk01470))) (.fork 1472 (.fork 1471 (.one 1471
    Outputs.chunk01471) (.one 1472 Outputs.chunk01472)) (.fork 1479 (.one 1479 Outputs.chunk01479) (.one 1480
    Outputs.chunk01480)))) (.fork 1516 (.fork 1494 (.fork 1487 (.one 1487 Outputs.chunk01487) (.one 1494
    Outputs.chunk01494)) (.fork 1509 (.one 1509 Outputs.chunk01509) (.one 1516 Outputs.chunk01516))) (.fork 1524
    (.fork 1523 (.one 1523 Outputs.chunk01523) (.one 1524 Outputs.chunk01524)) (.one 1531 Outputs.chunk01531))))))
    (.fork 1790 (.fork 1669 (.fork 1610 (.fork 1575 (.fork 1553 (.fork 1545 (.one 1545 Outputs.chunk01545) (.one 1553
    Outputs.chunk01553)) (.fork 1560 (.one 1560 Outputs.chunk01560) (.one 1575 Outputs.chunk01575))) (.fork 1589
    (.fork 1582 (.one 1582 Outputs.chunk01582) (.one 1589 Outputs.chunk01589)) (.fork 1596 (.one 1596
    Outputs.chunk01596) (.one 1610 Outputs.chunk01610)))) (.fork 1633 (.fork 1618 (.fork 1617 (.one 1617
    Outputs.chunk01617) (.one 1618 Outputs.chunk01618)) (.fork 1625 (.one 1625 Outputs.chunk01625) (.one 1633
    Outputs.chunk01633))) (.fork 1654 (.fork 1647 (.one 1647 Outputs.chunk01647) (.one 1654 Outputs.chunk01654))
    (.fork 1662 (.one 1662 Outputs.chunk01662) (.one 1669 Outputs.chunk01669))))) (.fork 1726 (.fork 1697 (.fork 1683
    (.fork 1676 (.one 1676 Outputs.chunk01676) (.one 1683 Outputs.chunk01683)) (.fork 1690 (.one 1690
    Outputs.chunk01690) (.one 1697 Outputs.chunk01697))) (.fork 1712 (.fork 1705 (.one 1705 Outputs.chunk01705)
    (.one 1712 Outputs.chunk01712)) (.fork 1719 (.one 1719 Outputs.chunk01719) (.one 1726 Outputs.chunk01726))))
    (.fork 1769 (.fork 1747 (.fork 1733 (.one 1733 Outputs.chunk01733) (.one 1747 Outputs.chunk01747)) (.fork 1754
    (.one 1754 Outputs.chunk01754) (.one 1769 Outputs.chunk01769))) (.fork 1783 (.fork 1776 (.one 1776
    Outputs.chunk01776) (.one 1783 Outputs.chunk01783)) (.one 1790 Outputs.chunk01790))))) (.fork 1835 (.fork 1826
    (.fork 1821 (.fork 1819 (.fork 1811 (.one 1811 Outputs.chunk01811) (.one 1819 Outputs.chunk01819)) (.fork 1820
    (.one 1820 Outputs.chunk01820) (.one 1821 Outputs.chunk01821))) (.fork 1824 (.fork 1822 (.one 1822
    Outputs.chunk01822) (.one 1824 Outputs.chunk01824)) (.fork 1825 (.one 1825 Outputs.chunk01825) (.one 1826
    Outputs.chunk01826)))) (.fork 1832 (.fork 1829 (.fork 1828 (.one 1828 Outputs.chunk01828) (.one 1829
    Outputs.chunk01829)) (.fork 1830 (.one 1830 Outputs.chunk01830) (.one 1832 Outputs.chunk01832))) (.fork 1834
    (.fork 1833 (.one 1833 Outputs.chunk01833) (.one 1834 Outputs.chunk01834)) (.one 1835 Outputs.chunk01835))))
    (.fork 1846 (.fork 1841 (.fork 1838 (.fork 1837 (.one 1837 Outputs.chunk01837) (.one 1838 Outputs.chunk01838))
    (.fork 1839 (.one 1839 Outputs.chunk01839) (.one 1841 Outputs.chunk01841))) (.fork 1843 (.fork 1842 (.one 1842
    Outputs.chunk01842) (.one 1843 Outputs.chunk01843)) (.fork 1844 (.one 1844 Outputs.chunk01844) (.one 1846
    Outputs.chunk01846)))) (.fork 1851 (.fork 1848 (.fork 1847 (.one 1847 Outputs.chunk01847) (.one 1848
    Outputs.chunk01848)) (.fork 1849 (.one 1849 Outputs.chunk01849) (.one 1851 Outputs.chunk01851))) (.fork 1854
    (.fork 1852 (.one 1852 Outputs.chunk01852) (.one 1854 Outputs.chunk01854)) (.one 1855 Outputs.chunk01855))))))))
    (.fork 2014 (.fork 1937 (.fork 1896 (.fork 1877 (.fork 1867 (.fork 1863 (.fork 1861 (.fork 1857 (.one 1857
    Outputs.chunk01857) (.one 1861 Outputs.chunk01861)) (.fork 1862 (.one 1862 Outputs.chunk01862) (.one 1863
    Outputs.chunk01863))) (.fork 1865 (.fork 1864 (.one 1864 Outputs.chunk01864) (.one 1865 Outputs.chunk01865))
    (.fork 1866 (.one 1866 Outputs.chunk01866) (.one 1867 Outputs.chunk01867)))) (.fork 1872 (.fork 1870 (.fork 1869
    (.one 1869 Outputs.chunk01869) (.one 1870 Outputs.chunk01870)) (.fork 1871 (.one 1871 Outputs.chunk01871)
    (.one 1872 Outputs.chunk01872))) (.fork 1874 (.fork 1873 (.one 1873 Outputs.chunk01873) (.one 1874
    Outputs.chunk01874)) (.fork 1875 (.one 1875 Outputs.chunk01875) (.one 1877 Outputs.chunk01877))))) (.fork 1886
    (.fork 1881 (.fork 1879 (.fork 1878 (.one 1878 Outputs.chunk01878) (.one 1879 Outputs.chunk01879)) (.fork 1880
    (.one 1880 Outputs.chunk01880) (.one 1881 Outputs.chunk01881))) (.fork 1884 (.fork 1883 (.one 1883
    Outputs.chunk01883) (.one 1884 Outputs.chunk01884)) (.fork 1885 (.one 1885 Outputs.chunk01885) (.one 1886
    Outputs.chunk01886)))) (.fork 1893 (.fork 1889 (.fork 1888 (.one 1888 Outputs.chunk01888) (.one 1889
    Outputs.chunk01889)) (.fork 1890 (.one 1890 Outputs.chunk01890) (.one 1893 Outputs.chunk01893))) (.fork 1895
    (.fork 1894 (.one 1894 Outputs.chunk01894) (.one 1895 Outputs.chunk01895)) (.one 1896 Outputs.chunk01896)))))
    (.fork 1916 (.fork 1906 (.fork 1901 (.fork 1898 (.fork 1897 (.one 1897 Outputs.chunk01897) (.one 1898
    Outputs.chunk01898)) (.fork 1900 (.one 1900 Outputs.chunk01900) (.one 1901 Outputs.chunk01901))) (.fork 1903
    (.fork 1902 (.one 1902 Outputs.chunk01902) (.one 1903 Outputs.chunk01903)) (.fork 1904 (.one 1904
    Outputs.chunk01904) (.one 1906 Outputs.chunk01906)))) (.fork 1911 (.fork 1908 (.fork 1907 (.one 1907
    Outputs.chunk01907) (.one 1908 Outputs.chunk01908)) (.fork 1909 (.one 1909 Outputs.chunk01909) (.one 1911
    Outputs.chunk01911))) (.fork 1913 (.fork 1912 (.one 1912 Outputs.chunk01912) (.one 1913 Outputs.chunk01913))
    (.fork 1914 (.one 1914 Outputs.chunk01914) (.one 1916 Outputs.chunk01916))))) (.fork 1925 (.fork 1920 (.fork 1918
    (.fork 1917 (.one 1917 Outputs.chunk01917) (.one 1918 Outputs.chunk01918)) (.fork 1919 (.one 1919
    Outputs.chunk01919) (.one 1920 Outputs.chunk01920))) (.fork 1923 (.fork 1922 (.one 1922 Outputs.chunk01922)
    (.one 1923 Outputs.chunk01923)) (.fork 1924 (.one 1924 Outputs.chunk01924) (.one 1925 Outputs.chunk01925))))
    (.fork 1932 (.fork 1929 (.fork 1927 (.one 1927 Outputs.chunk01927) (.one 1929 Outputs.chunk01929)) (.fork 1930
    (.one 1930 Outputs.chunk01930) (.one 1932 Outputs.chunk01932))) (.fork 1935 (.fork 1934 (.one 1934
    Outputs.chunk01934) (.one 1935 Outputs.chunk01935)) (.one 1937 Outputs.chunk01937)))))) (.fork 1975 (.fork 1955
    (.fork 1946 (.fork 1942 (.fork 1940 (.fork 1938 (.one 1938 Outputs.chunk01938) (.one 1940 Outputs.chunk01940))
    (.fork 1941 (.one 1941 Outputs.chunk01941) (.one 1942 Outputs.chunk01942))) (.fork 1944 (.fork 1943 (.one 1943
    Outputs.chunk01943) (.one 1944 Outputs.chunk01944)) (.fork 1945 (.one 1945 Outputs.chunk01945) (.one 1946
    Outputs.chunk01946)))) (.fork 1950 (.fork 1948 (.fork 1947 (.one 1947 Outputs.chunk01947) (.one 1948
    Outputs.chunk01948)) (.fork 1949 (.one 1949 Outputs.chunk01949) (.one 1950 Outputs.chunk01950))) (.fork 1952
    (.fork 1951 (.one 1951 Outputs.chunk01951) (.one 1952 Outputs.chunk01952)) (.fork 1954 (.one 1954
    Outputs.chunk01954) (.one 1955 Outputs.chunk01955))))) (.fork 1966 (.fork 1961 (.fork 1958 (.fork 1956 (.one 1956
    Outputs.chunk01956) (.one 1958 Outputs.chunk01958)) (.fork 1960 (.one 1960 Outputs.chunk01960) (.one 1961
    Outputs.chunk01961))) (.fork 1963 (.fork 1962 (.one 1962 Outputs.chunk01962) (.one 1963 Outputs.chunk01963))
    (.fork 1964 (.one 1964 Outputs.chunk01964) (.one 1966 Outputs.chunk01966)))) (.fork 1971 (.fork 1969 (.fork 1967
    (.one 1967 Outputs.chunk01967) (.one 1969 Outputs.chunk01969)) (.fork 1970 (.one 1970 Outputs.chunk01970)
    (.one 1971 Outputs.chunk01971))) (.fork 1973 (.fork 1972 (.one 1972 Outputs.chunk01972) (.one 1973
    Outputs.chunk01973)) (.one 1975 Outputs.chunk01975))))) (.fork 1994 (.fork 1985 (.fork 1979 (.fork 1977
    (.fork 1976 (.one 1976 Outputs.chunk01976) (.one 1977 Outputs.chunk01977)) (.fork 1978 (.one 1978
    Outputs.chunk01978) (.one 1979 Outputs.chunk01979))) (.fork 1981 (.fork 1980 (.one 1980 Outputs.chunk01980)
    (.one 1981 Outputs.chunk01981)) (.fork 1982 (.one 1982 Outputs.chunk01982) (.one 1985 Outputs.chunk01985))))
    (.fork 1990 (.fork 1987 (.fork 1986 (.one 1986 Outputs.chunk01986) (.one 1987 Outputs.chunk01987)) (.fork 1988
    (.one 1988 Outputs.chunk01988) (.one 1990 Outputs.chunk01990))) (.fork 1993 (.fork 1991 (.one 1991
    Outputs.chunk01991) (.one 1993 Outputs.chunk01993)) (.one 1994 Outputs.chunk01994)))) (.fork 2006 (.fork 2001
    (.fork 1997 (.fork 1996 (.one 1996 Outputs.chunk01996) (.one 1997 Outputs.chunk01997)) (.fork 2000 (.one 2000
    Outputs.chunk02000) (.one 2001 Outputs.chunk02001))) (.fork 2003 (.fork 2002 (.one 2002 Outputs.chunk02002)
    (.one 2003 Outputs.chunk02003)) (.fork 2005 (.one 2005 Outputs.chunk02005) (.one 2006 Outputs.chunk02006))))
    (.fork 2010 (.fork 2008 (.fork 2007 (.one 2007 Outputs.chunk02007) (.one 2008 Outputs.chunk02008)) (.fork 2009
    (.one 2009 Outputs.chunk02009) (.one 2010 Outputs.chunk02010))) (.fork 2013 (.fork 2011 (.one 2011
    Outputs.chunk02011) (.one 2013 Outputs.chunk02013)) (.one 2014 Outputs.chunk02014))))))) (.fork 2085 (.fork 2051
    (.fork 2032 (.fork 2022 (.fork 2018 (.fork 2016 (.fork 2015 (.one 2015 Outputs.chunk02015) (.one 2016
    Outputs.chunk02016)) (.fork 2017 (.one 2017 Outputs.chunk02017) (.one 2018 Outputs.chunk02018))) (.fork 2020
    (.fork 2019 (.one 2019 Outputs.chunk02019) (.one 2020 Outputs.chunk02020)) (.fork 2021 (.one 2021
    Outputs.chunk02021) (.one 2022 Outputs.chunk02022)))) (.fork 2026 (.fork 2024 (.fork 2023 (.one 2023
    Outputs.chunk02023) (.one 2024 Outputs.chunk02024)) (.fork 2025 (.one 2025 Outputs.chunk02025) (.one 2026
    Outputs.chunk02026))) (.fork 2029 (.fork 2027 (.one 2027 Outputs.chunk02027) (.one 2029 Outputs.chunk02029))
    (.fork 2030 (.one 2030 Outputs.chunk02030) (.one 2032 Outputs.chunk02032))))) (.fork 2044 (.fork 2038 (.fork 2035
    (.fork 2033 (.one 2033 Outputs.chunk02033) (.one 2035 Outputs.chunk02035)) (.fork 2036 (.one 2036
    Outputs.chunk02036) (.one 2038 Outputs.chunk02038))) (.fork 2042 (.fork 2039 (.one 2039 Outputs.chunk02039)
    (.one 2042 Outputs.chunk02042)) (.fork 2043 (.one 2043 Outputs.chunk02043) (.one 2044 Outputs.chunk02044))))
    (.fork 2048 (.fork 2046 (.fork 2045 (.one 2045 Outputs.chunk02045) (.one 2046 Outputs.chunk02046)) (.fork 2047
    (.one 2047 Outputs.chunk02047) (.one 2048 Outputs.chunk02048))) (.fork 2050 (.fork 2049 (.one 2049
    Outputs.chunk02049) (.one 2050 Outputs.chunk02050)) (.one 2051 Outputs.chunk02051))))) (.fork 2069 (.fork 2061
    (.fork 2056 (.fork 2054 (.fork 2053 (.one 2053 Outputs.chunk02053) (.one 2054 Outputs.chunk02054)) (.fork 2055
    (.one 2055 Outputs.chunk02055) (.one 2056 Outputs.chunk02056))) (.fork 2058 (.fork 2057 (.one 2057
    Outputs.chunk02057) (.one 2058 Outputs.chunk02058)) (.fork 2059 (.one 2059 Outputs.chunk02059) (.one 2061
    Outputs.chunk02061)))) (.fork 2065 (.fork 2063 (.fork 2062 (.one 2062 Outputs.chunk02062) (.one 2063
    Outputs.chunk02063)) (.fork 2064 (.one 2064 Outputs.chunk02064) (.one 2065 Outputs.chunk02065))) (.fork 2068
    (.fork 2067 (.one 2067 Outputs.chunk02067) (.one 2068 Outputs.chunk02068)) (.one 2069 Outputs.chunk02069))))
    (.fork 2077 (.fork 2073 (.fork 2071 (.fork 2070 (.one 2070 Outputs.chunk02070) (.one 2071 Outputs.chunk02071))
    (.fork 2072 (.one 2072 Outputs.chunk02072) (.one 2073 Outputs.chunk02073))) (.fork 2075 (.fork 2074 (.one 2074
    Outputs.chunk02074) (.one 2075 Outputs.chunk02075)) (.fork 2076 (.one 2076 Outputs.chunk02076) (.one 2077
    Outputs.chunk02077)))) (.fork 2081 (.fork 2079 (.fork 2078 (.one 2078 Outputs.chunk02078) (.one 2079
    Outputs.chunk02079)) (.fork 2080 (.one 2080 Outputs.chunk02080) (.one 2081 Outputs.chunk02081))) (.fork 2084
    (.fork 2082 (.one 2082 Outputs.chunk02082) (.one 2084 Outputs.chunk02084)) (.one 2085 Outputs.chunk02085))))))
    (.fork 2125 (.fork 2103 (.fork 2095 (.fork 2090 (.fork 2087 (.fork 2086 (.one 2086 Outputs.chunk02086) (.one 2087
    Outputs.chunk02087)) (.fork 2089 (.one 2089 Outputs.chunk02089) (.one 2090 Outputs.chunk02090))) (.fork 2092
    (.fork 2091 (.one 2091 Outputs.chunk02091) (.one 2092 Outputs.chunk02092)) (.fork 2093 (.one 2093
    Outputs.chunk02093) (.one 2095 Outputs.chunk02095)))) (.fork 2099 (.fork 2097 (.fork 2096 (.one 2096
    Outputs.chunk02096) (.one 2097 Outputs.chunk02097)) (.fork 2098 (.one 2098 Outputs.chunk02098) (.one 2099
    Outputs.chunk02099))) (.fork 2101 (.fork 2100 (.one 2100 Outputs.chunk02100) (.one 2101 Outputs.chunk02101))
    (.fork 2102 (.one 2102 Outputs.chunk02102) (.one 2103 Outputs.chunk02103))))) (.fork 2114 (.fork 2107 (.fork 2105
    (.fork 2104 (.one 2104 Outputs.chunk02104) (.one 2105 Outputs.chunk02105)) (.fork 2106 (.one 2106
    Outputs.chunk02106) (.one 2107 Outputs.chunk02107))) (.fork 2109 (.fork 2108 (.one 2108 Outputs.chunk02108)
    (.one 2109 Outputs.chunk02109)) (.fork 2112 (.one 2112 Outputs.chunk02112) (.one 2114 Outputs.chunk02114))))
    (.fork 2120 (.fork 2117 (.fork 2115 (.one 2115 Outputs.chunk02115) (.one 2117 Outputs.chunk02117)) (.fork 2119
    (.one 2119 Outputs.chunk02119) (.one 2120 Outputs.chunk02120))) (.fork 2123 (.fork 2122 (.one 2122
    Outputs.chunk02122) (.one 2123 Outputs.chunk02123)) (.one 2125 Outputs.chunk02125))))) (.fork 3102 (.fork 2136
    (.fork 2132 (.fork 2128 (.fork 2126 (.one 2126 Outputs.chunk02126) (.one 2128 Outputs.chunk02128)) (.fork 2129
    (.one 2129 Outputs.chunk02129) (.one 2132 Outputs.chunk02132))) (.fork 2134 (.fork 2133 (.one 2133
    Outputs.chunk02133) (.one 2134 Outputs.chunk02134)) (.fork 2135 (.one 2135 Outputs.chunk02135) (.one 2136
    Outputs.chunk02136)))) (.fork 2227 (.fork 2138 (.fork 2137 (.one 2137 Outputs.chunk02137) (.one 2138
    Outputs.chunk02138)) (.fork 2139 (.one 2139 Outputs.chunk02139) (.one 2227 Outputs.chunk02227))) (.fork 3101
    (.fork 2228 (.one 2228 Outputs.chunk02228) (.one 3101 Outputs.chunk03101)) (.one 3102 Outputs.chunk03102))))
    (.fork 3110 (.fork 3106 (.fork 3104 (.fork 3103 (.one 3103 Outputs.chunk03103) (.one 3104 Outputs.chunk03104))
    (.fork 3105 (.one 3105 Outputs.chunk03105) (.one 3106 Outputs.chunk03106))) (.fork 3108 (.fork 3107 (.one 3107
    Outputs.chunk03107) (.one 3108 Outputs.chunk03108)) (.fork 3109 (.one 3109 Outputs.chunk03109) (.one 3110
    Outputs.chunk03110)))) (.fork 3114 (.fork 3112 (.fork 3111 (.one 3111 Outputs.chunk03111) (.one 3112
    Outputs.chunk03112)) (.fork 3113 (.one 3113 Outputs.chunk03113) (.one 3114 Outputs.chunk03114))) (.fork 3116
    (.fork 3115 (.one 3115 Outputs.chunk03115) (.one 3116 Outputs.chunk03116)) (.one 3117 Outputs.chunk03117)))))))))
  cstart := ChunkTree.get (.fork 5 (.fork 3 (.fork 2 (.one 2 CopyStarts.chunk00002) (.one 3 CopyStarts.chunk00003))
    (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 5 CopyStarts.chunk00005))) (.fork 7 (.fork 6 (.one 6
    CopyStarts.chunk00006) (.one 7 CopyStarts.chunk00007)) (.fork 8 (.one 8 CopyStarts.chunk00008) (.one 36
    CopyStarts.chunk00036))))
  copy := ChunkTree.get (.fork 199 (.fork 185 (.fork 178 (.fork 175 (.fork 173 (.fork 172 (.one 172
    Copies.chunk00172) (.one 173 Copies.chunk00173)) (.fork 174 (.one 174 Copies.chunk00174) (.one 175
    Copies.chunk00175))) (.fork 177 (.fork 176 (.one 176 Copies.chunk00176) (.one 177 Copies.chunk00177)) (.one 178
    Copies.chunk00178))) (.fork 182 (.fork 180 (.fork 179 (.one 179 Copies.chunk00179) (.one 180 Copies.chunk00180))
    (.fork 181 (.one 181 Copies.chunk00181) (.one 182 Copies.chunk00182))) (.fork 184 (.fork 183 (.one 183
    Copies.chunk00183) (.one 184 Copies.chunk00184)) (.one 185 Copies.chunk00185)))) (.fork 192 (.fork 189 (.fork 187
    (.fork 186 (.one 186 Copies.chunk00186) (.one 187 Copies.chunk00187)) (.fork 188 (.one 188 Copies.chunk00188)
    (.one 189 Copies.chunk00189))) (.fork 191 (.fork 190 (.one 190 Copies.chunk00190) (.one 191 Copies.chunk00191))
    (.one 192 Copies.chunk00192))) (.fork 196 (.fork 194 (.fork 193 (.one 193 Copies.chunk00193) (.one 194
    Copies.chunk00194)) (.fork 195 (.one 195 Copies.chunk00195) (.one 196 Copies.chunk00196))) (.fork 198 (.fork 197
    (.one 197 Copies.chunk00197) (.one 198 Copies.chunk00198)) (.one 199 Copies.chunk00199))))) (.fork 213 (.fork 206
    (.fork 203 (.fork 201 (.fork 200 (.one 200 Copies.chunk00200) (.one 201 Copies.chunk00201)) (.fork 202 (.one 202
    Copies.chunk00202) (.one 203 Copies.chunk00203))) (.fork 205 (.fork 204 (.one 204 Copies.chunk00204) (.one 205
    Copies.chunk00205)) (.one 206 Copies.chunk00206))) (.fork 210 (.fork 208 (.fork 207 (.one 207 Copies.chunk00207)
    (.one 208 Copies.chunk00208)) (.fork 209 (.one 209 Copies.chunk00209) (.one 210 Copies.chunk00210))) (.fork 212
    (.fork 211 (.one 211 Copies.chunk00211) (.one 212 Copies.chunk00212)) (.one 213 Copies.chunk00213)))) (.fork 221
    (.fork 217 (.fork 215 (.fork 214 (.one 214 Copies.chunk00214) (.one 215 Copies.chunk00215)) (.fork 216 (.one 216
    Copies.chunk00216) (.one 217 Copies.chunk00217))) (.fork 220 (.fork 219 (.one 219 Copies.chunk00219) (.one 220
    Copies.chunk00220)) (.one 221 Copies.chunk00221))) (.fork 227 (.fork 224 (.fork 223 (.one 223 Copies.chunk00223)
    (.one 224 Copies.chunk00224)) (.fork 226 (.one 226 Copies.chunk00226) (.one 227 Copies.chunk00227))) (.fork 229
    (.fork 228 (.one 228 Copies.chunk00228) (.one 229 Copies.chunk00229)) (.one 249 Copies.chunk00249))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 73728 to 73735. -/
theorem rows000 : run test 73728 8 = true := by decide +kernel
/-- Rows 73736 to 73743. -/
theorem rows001 : run test 73736 8 = true := by decide +kernel
/-- Rows 73744 to 73751. -/
theorem rows002 : run test 73744 8 = true := by decide +kernel
/-- Rows 73752 to 73759. -/
theorem rows003 : run test 73752 8 = true := by decide +kernel
/-- Rows 73760 to 73767. -/
theorem rows004 : run test 73760 8 = true := by decide +kernel
/-- Rows 73768 to 73775. -/
theorem rows005 : run test 73768 8 = true := by decide +kernel
/-- Rows 73776 to 73783. -/
theorem rows006 : run test 73776 8 = true := by decide +kernel
/-- Rows 73784 to 73791. -/
theorem rows007 : run test 73784 8 = true := by decide +kernel
/-- Rows 73792 to 73799. -/
theorem rows008 : run test 73792 8 = true := by decide +kernel
/-- Rows 73800 to 73807. -/
theorem rows009 : run test 73800 8 = true := by decide +kernel
/-- Rows 73808 to 73815. -/
theorem rows010 : run test 73808 8 = true := by decide +kernel
/-- Rows 73816 to 73823. -/
theorem rows011 : run test 73816 8 = true := by decide +kernel
/-- Rows 73824 to 73831. -/
theorem rows012 : run test 73824 8 = true := by decide +kernel
/-- Rows 73832 to 73839. -/
theorem rows013 : run test 73832 8 = true := by decide +kernel
/-- Rows 73840 to 73847. -/
theorem rows014 : run test 73840 8 = true := by decide +kernel
/-- Rows 73848 to 73855. -/
theorem rows015 : run test 73848 8 = true := by decide +kernel
/-- Rows 73856 to 73863. -/
theorem rows016 : run test 73856 8 = true := by decide +kernel
/-- Rows 73864 to 73871. -/
theorem rows017 : run test 73864 8 = true := by decide +kernel
/-- Rows 73872 to 73879. -/
theorem rows018 : run test 73872 8 = true := by decide +kernel
/-- Rows 73880 to 73887. -/
theorem rows019 : run test 73880 8 = true := by decide +kernel
/-- Rows 73888 to 73895. -/
theorem rows020 : run test 73888 8 = true := by decide +kernel
/-- Rows 73896 to 73903. -/
theorem rows021 : run test 73896 8 = true := by decide +kernel
/-- Rows 73904 to 73911. -/
theorem rows022 : run test 73904 8 = true := by decide +kernel
/-- Rows 73912 to 73919. -/
theorem rows023 : run test 73912 8 = true := by decide +kernel
/-- Rows 73920 to 73927. -/
theorem rows024 : run test 73920 8 = true := by decide +kernel
/-- Rows 73928 to 73935. -/
theorem rows025 : run test 73928 8 = true := by decide +kernel
/-- Rows 73936 to 73943. -/
theorem rows026 : run test 73936 8 = true := by decide +kernel
/-- Rows 73944 to 73951. -/
theorem rows027 : run test 73944 8 = true := by decide +kernel
/-- Rows 73952 to 73959. -/
theorem rows028 : run test 73952 8 = true := by decide +kernel
/-- Rows 73960 to 73967. -/
theorem rows029 : run test 73960 8 = true := by decide +kernel
/-- Rows 73968 to 73975. -/
theorem rows030 : run test 73968 8 = true := by decide +kernel
/-- Rows 73976 to 73983. -/
theorem rows031 : run test 73976 8 = true := by decide +kernel
/-- Rows 73984 to 73991. -/
theorem rows032 : run test 73984 8 = true := by decide +kernel
/-- Rows 73992 to 73999. -/
theorem rows033 : run test 73992 8 = true := by decide +kernel
/-- Rows 74000 to 74007. -/
theorem rows034 : run test 74000 8 = true := by decide +kernel
/-- Rows 74008 to 74015. -/
theorem rows035 : run test 74008 8 = true := by decide +kernel
/-- Rows 74016 to 74023. -/
theorem rows036 : run test 74016 8 = true := by decide +kernel
/-- Rows 74024 to 74031. -/
theorem rows037 : run test 74024 8 = true := by decide +kernel
/-- Rows 74032 to 74039. -/
theorem rows038 : run test 74032 8 = true := by decide +kernel
/-- Rows 74040 to 74047. -/
theorem rows039 : run test 74040 8 = true := by decide +kernel
/-- Rows 74048 to 74055. -/
theorem rows040 : run test 74048 8 = true := by decide +kernel
/-- Rows 74056 to 74063. -/
theorem rows041 : run test 74056 8 = true := by decide +kernel
/-- Rows 74064 to 74071. -/
theorem rows042 : run test 74064 8 = true := by decide +kernel
/-- Rows 74072 to 74079. -/
theorem rows043 : run test 74072 8 = true := by decide +kernel
/-- Rows 74080 to 74087. -/
theorem rows044 : run test 74080 8 = true := by decide +kernel
/-- Rows 74088 to 74095. -/
theorem rows045 : run test 74088 8 = true := by decide +kernel
/-- Rows 74096 to 74103. -/
theorem rows046 : run test 74096 8 = true := by decide +kernel
/-- Rows 74104 to 74111. -/
theorem rows047 : run test 74104 8 = true := by decide +kernel
/-- Rows 74112 to 74119. -/
theorem rows048 : run test 74112 8 = true := by decide +kernel
/-- Rows 74120 to 74127. -/
theorem rows049 : run test 74120 8 = true := by decide +kernel
/-- Rows 74128 to 74135. -/
theorem rows050 : run test 74128 8 = true := by decide +kernel
/-- Rows 74136 to 74143. -/
theorem rows051 : run test 74136 8 = true := by decide +kernel
/-- Rows 74144 to 74151. -/
theorem rows052 : run test 74144 8 = true := by decide +kernel
/-- Rows 74152 to 74159. -/
theorem rows053 : run test 74152 8 = true := by decide +kernel
/-- Rows 74160 to 74167. -/
theorem rows054 : run test 74160 8 = true := by decide +kernel
/-- Rows 74168 to 74175. -/
theorem rows055 : run test 74168 8 = true := by decide +kernel
/-- Rows 74176 to 74183. -/
theorem rows056 : run test 74176 8 = true := by decide +kernel
/-- Rows 74184 to 74191. -/
theorem rows057 : run test 74184 8 = true := by decide +kernel
/-- Rows 74192 to 74199. -/
theorem rows058 : run test 74192 8 = true := by decide +kernel
/-- Rows 74200 to 74207. -/
theorem rows059 : run test 74200 8 = true := by decide +kernel
/-- Rows 74208 to 74215. -/
theorem rows060 : run test 74208 8 = true := by decide +kernel
/-- Rows 74216 to 74223. -/
theorem rows061 : run test 74216 8 = true := by decide +kernel
/-- Rows 74224 to 74231. -/
theorem rows062 : run test 74224 8 = true := by decide +kernel
/-- Rows 74232 to 74239. -/
theorem rows063 : run test 74232 8 = true := by decide +kernel
/-- Rows 74240 to 74247. -/
theorem rows064 : run test 74240 8 = true := by decide +kernel
/-- Rows 74248 to 74255. -/
theorem rows065 : run test 74248 8 = true := by decide +kernel
/-- Rows 74256 to 74263. -/
theorem rows066 : run test 74256 8 = true := by decide +kernel
/-- Rows 74264 to 74271. -/
theorem rows067 : run test 74264 8 = true := by decide +kernel
/-- Rows 74272 to 74279. -/
theorem rows068 : run test 74272 8 = true := by decide +kernel
/-- Rows 74280 to 74287. -/
theorem rows069 : run test 74280 8 = true := by decide +kernel
/-- Rows 74288 to 74295. -/
theorem rows070 : run test 74288 8 = true := by decide +kernel
/-- Rows 74296 to 74303. -/
theorem rows071 : run test 74296 8 = true := by decide +kernel
/-- Rows 74304 to 74311. -/
theorem rows072 : run test 74304 8 = true := by decide +kernel
/-- Rows 74312 to 74319. -/
theorem rows073 : run test 74312 8 = true := by decide +kernel
/-- Rows 74320 to 74327. -/
theorem rows074 : run test 74320 8 = true := by decide +kernel
/-- Rows 74328 to 74335. -/
theorem rows075 : run test 74328 8 = true := by decide +kernel
/-- Rows 74336 to 74343. -/
theorem rows076 : run test 74336 8 = true := by decide +kernel
/-- Rows 74344 to 74351. -/
theorem rows077 : run test 74344 8 = true := by decide +kernel
/-- Rows 74352 to 74359. -/
theorem rows078 : run test 74352 8 = true := by decide +kernel
/-- Rows 74360 to 74367. -/
theorem rows079 : run test 74360 8 = true := by decide +kernel
/-- Rows 74368 to 74375. -/
theorem rows080 : run test 74368 8 = true := by decide +kernel
/-- Rows 74376 to 74383. -/
theorem rows081 : run test 74376 8 = true := by decide +kernel
/-- Rows 74384 to 74391. -/
theorem rows082 : run test 74384 8 = true := by decide +kernel
/-- Rows 74392 to 74399. -/
theorem rows083 : run test 74392 8 = true := by decide +kernel
/-- Rows 74400 to 74407. -/
theorem rows084 : run test 74400 8 = true := by decide +kernel
/-- Rows 74408 to 74415. -/
theorem rows085 : run test 74408 8 = true := by decide +kernel
/-- Rows 74416 to 74423. -/
theorem rows086 : run test 74416 8 = true := by decide +kernel
/-- Rows 74424 to 74431. -/
theorem rows087 : run test 74424 8 = true := by decide +kernel
/-- Rows 74432 to 74439. -/
theorem rows088 : run test 74432 8 = true := by decide +kernel
/-- Rows 74440 to 74447. -/
theorem rows089 : run test 74440 8 = true := by decide +kernel
/-- Rows 74448 to 74455. -/
theorem rows090 : run test 74448 8 = true := by decide +kernel
/-- Rows 74456 to 74463. -/
theorem rows091 : run test 74456 8 = true := by decide +kernel
/-- Rows 74464 to 74471. -/
theorem rows092 : run test 74464 8 = true := by decide +kernel
/-- Rows 74472 to 74479. -/
theorem rows093 : run test 74472 8 = true := by decide +kernel
/-- Rows 74480 to 74487. -/
theorem rows094 : run test 74480 8 = true := by decide +kernel
/-- Rows 74488 to 74495. -/
theorem rows095 : run test 74488 8 = true := by decide +kernel
/-- Rows 74496 to 74503. -/
theorem rows096 : run test 74496 8 = true := by decide +kernel
/-- Rows 74504 to 74511. -/
theorem rows097 : run test 74504 8 = true := by decide +kernel
/-- Rows 74512 to 74519. -/
theorem rows098 : run test 74512 8 = true := by decide +kernel
/-- Rows 74520 to 74527. -/
theorem rows099 : run test 74520 8 = true := by decide +kernel
/-- Rows 74528 to 74535. -/
theorem rows100 : run test 74528 8 = true := by decide +kernel
/-- Rows 74536 to 74543. -/
theorem rows101 : run test 74536 8 = true := by decide +kernel
/-- Rows 74544 to 74551. -/
theorem rows102 : run test 74544 8 = true := by decide +kernel
/-- Rows 74552 to 74559. -/
theorem rows103 : run test 74552 8 = true := by decide +kernel
/-- Rows 74560 to 74567. -/
theorem rows104 : run test 74560 8 = true := by decide +kernel
/-- Rows 74568 to 74575. -/
theorem rows105 : run test 74568 8 = true := by decide +kernel
/-- Rows 74576 to 74583. -/
theorem rows106 : run test 74576 8 = true := by decide +kernel
/-- Rows 74584 to 74591. -/
theorem rows107 : run test 74584 8 = true := by decide +kernel
/-- Rows 74592 to 74599. -/
theorem rows108 : run test 74592 8 = true := by decide +kernel
/-- Rows 74600 to 74607. -/
theorem rows109 : run test 74600 8 = true := by decide +kernel
/-- Rows 74608 to 74615. -/
theorem rows110 : run test 74608 8 = true := by decide +kernel
/-- Rows 74616 to 74623. -/
theorem rows111 : run test 74616 8 = true := by decide +kernel
/-- Rows 74624 to 74631. -/
theorem rows112 : run test 74624 8 = true := by decide +kernel
/-- Rows 74632 to 74639. -/
theorem rows113 : run test 74632 8 = true := by decide +kernel
/-- Rows 74640 to 74647. -/
theorem rows114 : run test 74640 8 = true := by decide +kernel
/-- Rows 74648 to 74655. -/
theorem rows115 : run test 74648 8 = true := by decide +kernel
/-- Rows 74656 to 74663. -/
theorem rows116 : run test 74656 8 = true := by decide +kernel
/-- Rows 74664 to 74671. -/
theorem rows117 : run test 74664 8 = true := by decide +kernel
/-- Rows 74672 to 74679. -/
theorem rows118 : run test 74672 8 = true := by decide +kernel
/-- Rows 74680 to 74687. -/
theorem rows119 : run test 74680 8 = true := by decide +kernel
/-- Rows 74688 to 74695. -/
theorem rows120 : run test 74688 8 = true := by decide +kernel
/-- Rows 74696 to 74703. -/
theorem rows121 : run test 74696 8 = true := by decide +kernel
/-- Rows 74704 to 74711. -/
theorem rows122 : run test 74704 8 = true := by decide +kernel
/-- Rows 74712 to 74719. -/
theorem rows123 : run test 74712 8 = true := by decide +kernel
/-- Rows 74720 to 74727. -/
theorem rows124 : run test 74720 8 = true := by decide +kernel
/-- Rows 74728 to 74735. -/
theorem rows125 : run test 74728 8 = true := by decide +kernel
/-- Rows 74736 to 74743. -/
theorem rows126 : run test 74736 8 = true := by decide +kernel
/-- Rows 74744 to 74751. -/
theorem rows127 : run test 74744 8 = true := by decide +kernel

/-- Rows 73728 to 73855 pass. -/
theorem upto0016 : Upto test 73728 128 :=
  Upto.nil (p := test) (a := 73728) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 73728 to 73983 pass. -/
theorem upto0032 : Upto test 73728 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 73728 to 74111 pass. -/
theorem upto0048 : Upto test 73728 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 73728 to 74239 pass. -/
theorem upto0064 : Upto test 73728 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 73728 to 74367 pass. -/
theorem upto0080 : Upto test 73728 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 73728 to 74495 pass. -/
theorem upto0096 : Upto test 73728 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 73728 to 74623 pass. -/
theorem upto0112 : Upto test 73728 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 73728 to 74751 pass. -/
theorem rows : Upto test 73728 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part072
