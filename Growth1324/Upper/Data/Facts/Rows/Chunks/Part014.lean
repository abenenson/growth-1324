import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part024

/-! Rows 14336 to 15359 of the row test, window 14 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part014` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part014
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[3,4,5,6,7,8,9,14,15,16,55,56,57,58,59],[14],[0,1,2,6,7],[117,118,119,
    120,126,127,128,129,130,131,132,135,136,137,138,139,140,141,142,143,144,145,149,150,151,152,153,154,155,156,157,
    158,179,187,194,201,208,209,210,213,214,215,216,217,221,222,223,224,225,229,230,231,232,236,237,238,239,240,241,
    242,243,244,245,246,247,248,249,252,253,254,255,256,257,258,259,260,261,264,265,266,267,268,269,270,274,275,276,
    277,278,281,282,283,284,285,289,290,291,292,296,297,298,299,300,301,302,303,304,308,309,310,311,312,315,316,470,
    471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,
    499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,
    1791,1792,1793,1794,1795,1796,1797,1798,1799,1800,1801,1802,1803,1804,1805,1806,1807,1808,1809,1810,1811,1812,
    1813,1814,1815,1816,1817,1818,1819,1820,1821,1822,1823,1824,1825,1826,1827,1828,1829,1830,1831,1832,1833,1834,
    1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1845,1846,1847,1848,1849,1850,1851,1852,1853,1854,1855,1856,
    1857,1858,1859,1860,1861,1862,1863,1864,1865,1866,1867,1868,1869,1870,1871,1872,1873,1874,1875,1876,1877,1878,
    1879,1880,1881,1882,1883,1884,1885,1886,1887,1888,1889,1890,1891,1892,1893,1894,1895,1896,1897,1898,1899,1900,
    1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911,1912,1913,1914,1915,1916,1917,1918,1919],[0,1,2,7],[59,60,
    61,62,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,133,134,135,136,
    137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 14 (.fork 6 (.fork 4 (.fork 3 (.one 3 Edges.chunk00003) (.one 4 Edges.chunk00004))
    (.fork 5 (.one 5 Edges.chunk00005) (.one 6 Edges.chunk00006))) (.fork 8 (.fork 7 (.one 7 Edges.chunk00007)
    (.one 8 Edges.chunk00008)) (.fork 9 (.one 9 Edges.chunk00009) (.one 14 Edges.chunk00014)))) (.fork 56 (.fork 16
    (.fork 15 (.one 15 Edges.chunk00015) (.one 16 Edges.chunk00016)) (.fork 55 (.one 55 Edges.chunk00055) (.one 56
    Edges.chunk00056))) (.fork 58 (.fork 57 (.one 57 Edges.chunk00057) (.one 58 Edges.chunk00058)) (.one 59
    Edges.chunk00059))))
  gauge := ChunkTree.get (.one 14 Gauges.chunk00014)
  start := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 2 OutputStarts.chunk00002)) (.fork 6 (.one 6 OutputStarts.chunk00006) (.one 7
    OutputStarts.chunk00007)))
  out := ChunkTree.get (.fork 505 (.fork 259 (.fork 209 (.fork 142 (.fork 131 (.fork 126 (.fork 119 (.fork 118
    (.fork 117 (.one 117 Outputs.chunk00117) (.one 118 Outputs.chunk00118)) (.one 119 Outputs.chunk00119)) (.fork 120
    (.one 120 Outputs.chunk00120) (.one 126 Outputs.chunk00126))) (.fork 129 (.fork 128 (.fork 127 (.one 127
    Outputs.chunk00127) (.one 128 Outputs.chunk00128)) (.one 129 Outputs.chunk00129)) (.fork 130 (.one 130
    Outputs.chunk00130) (.one 131 Outputs.chunk00131)))) (.fork 138 (.fork 136 (.fork 135 (.fork 132 (.one 132
    Outputs.chunk00132) (.one 135 Outputs.chunk00135)) (.one 136 Outputs.chunk00136)) (.fork 137 (.one 137
    Outputs.chunk00137) (.one 138 Outputs.chunk00138))) (.fork 140 (.fork 139 (.one 139 Outputs.chunk00139) (.one 140
    Outputs.chunk00140)) (.fork 141 (.one 141 Outputs.chunk00141) (.one 142 Outputs.chunk00142))))) (.fork 155
    (.fork 150 (.fork 145 (.fork 144 (.fork 143 (.one 143 Outputs.chunk00143) (.one 144 Outputs.chunk00144))
    (.one 145 Outputs.chunk00145)) (.fork 149 (.one 149 Outputs.chunk00149) (.one 150 Outputs.chunk00150)))
    (.fork 153 (.fork 152 (.fork 151 (.one 151 Outputs.chunk00151) (.one 152 Outputs.chunk00152)) (.one 153
    Outputs.chunk00153)) (.fork 154 (.one 154 Outputs.chunk00154) (.one 155 Outputs.chunk00155)))) (.fork 187
    (.fork 158 (.fork 157 (.fork 156 (.one 156 Outputs.chunk00156) (.one 157 Outputs.chunk00157)) (.one 158
    Outputs.chunk00158)) (.fork 179 (.one 179 Outputs.chunk00179) (.one 187 Outputs.chunk00187))) (.fork 201
    (.fork 194 (.one 194 Outputs.chunk00194) (.one 201 Outputs.chunk00201)) (.fork 208 (.one 208 Outputs.chunk00208)
    (.one 209 Outputs.chunk00209)))))) (.fork 239 (.fork 224 (.fork 216 (.fork 214 (.fork 213 (.fork 210 (.one 210
    Outputs.chunk00210) (.one 213 Outputs.chunk00213)) (.one 214 Outputs.chunk00214)) (.fork 215 (.one 215
    Outputs.chunk00215) (.one 216 Outputs.chunk00216))) (.fork 222 (.fork 221 (.fork 217 (.one 217
    Outputs.chunk00217) (.one 221 Outputs.chunk00221)) (.one 222 Outputs.chunk00222)) (.fork 223 (.one 223
    Outputs.chunk00223) (.one 224 Outputs.chunk00224)))) (.fork 232 (.fork 230 (.fork 229 (.fork 225 (.one 225
    Outputs.chunk00225) (.one 229 Outputs.chunk00229)) (.one 230 Outputs.chunk00230)) (.fork 231 (.one 231
    Outputs.chunk00231) (.one 232 Outputs.chunk00232))) (.fork 237 (.fork 236 (.one 236 Outputs.chunk00236) (.one 237
    Outputs.chunk00237)) (.fork 238 (.one 238 Outputs.chunk00238) (.one 239 Outputs.chunk00239))))) (.fork 248
    (.fork 244 (.fork 242 (.fork 241 (.fork 240 (.one 240 Outputs.chunk00240) (.one 241 Outputs.chunk00241))
    (.one 242 Outputs.chunk00242)) (.fork 243 (.one 243 Outputs.chunk00243) (.one 244 Outputs.chunk00244)))
    (.fork 246 (.fork 245 (.one 245 Outputs.chunk00245) (.one 246 Outputs.chunk00246)) (.fork 247 (.one 247
    Outputs.chunk00247) (.one 248 Outputs.chunk00248)))) (.fork 255 (.fork 253 (.fork 252 (.fork 249 (.one 249
    Outputs.chunk00249) (.one 252 Outputs.chunk00252)) (.one 253 Outputs.chunk00253)) (.fork 254 (.one 254
    Outputs.chunk00254) (.one 255 Outputs.chunk00255))) (.fork 257 (.fork 256 (.one 256 Outputs.chunk00256) (.one 257
    Outputs.chunk00257)) (.fork 258 (.one 258 Outputs.chunk00258) (.one 259 Outputs.chunk00259))))))) (.fork 315
    (.fork 285 (.fork 274 (.fork 266 (.fork 264 (.fork 261 (.fork 260 (.one 260 Outputs.chunk00260) (.one 261
    Outputs.chunk00261)) (.one 264 Outputs.chunk00264)) (.fork 265 (.one 265 Outputs.chunk00265) (.one 266
    Outputs.chunk00266))) (.fork 269 (.fork 268 (.fork 267 (.one 267 Outputs.chunk00267) (.one 268
    Outputs.chunk00268)) (.one 269 Outputs.chunk00269)) (.fork 270 (.one 270 Outputs.chunk00270) (.one 274
    Outputs.chunk00274)))) (.fork 281 (.fork 277 (.fork 276 (.fork 275 (.one 275 Outputs.chunk00275) (.one 276
    Outputs.chunk00276)) (.one 277 Outputs.chunk00277)) (.fork 278 (.one 278 Outputs.chunk00278) (.one 281
    Outputs.chunk00281))) (.fork 283 (.fork 282 (.one 282 Outputs.chunk00282) (.one 283 Outputs.chunk00283))
    (.fork 284 (.one 284 Outputs.chunk00284) (.one 285 Outputs.chunk00285))))) (.fork 301 (.fork 296 (.fork 291
    (.fork 290 (.fork 289 (.one 289 Outputs.chunk00289) (.one 290 Outputs.chunk00290)) (.one 291 Outputs.chunk00291))
    (.fork 292 (.one 292 Outputs.chunk00292) (.one 296 Outputs.chunk00296))) (.fork 299 (.fork 298 (.fork 297
    (.one 297 Outputs.chunk00297) (.one 298 Outputs.chunk00298)) (.one 299 Outputs.chunk00299)) (.fork 300 (.one 300
    Outputs.chunk00300) (.one 301 Outputs.chunk00301)))) (.fork 309 (.fork 304 (.fork 303 (.fork 302 (.one 302
    Outputs.chunk00302) (.one 303 Outputs.chunk00303)) (.one 304 Outputs.chunk00304)) (.fork 308 (.one 308
    Outputs.chunk00308) (.one 309 Outputs.chunk00309))) (.fork 311 (.fork 310 (.one 310 Outputs.chunk00310) (.one 311
    Outputs.chunk00311)) (.fork 312 (.one 312 Outputs.chunk00312) (.one 315 Outputs.chunk00315)))))) (.fork 487
    (.fork 478 (.fork 473 (.fork 471 (.fork 470 (.fork 316 (.one 316 Outputs.chunk00316) (.one 470
    Outputs.chunk00470)) (.one 471 Outputs.chunk00471)) (.fork 472 (.one 472 Outputs.chunk00472) (.one 473
    Outputs.chunk00473))) (.fork 476 (.fork 475 (.fork 474 (.one 474 Outputs.chunk00474) (.one 475
    Outputs.chunk00475)) (.one 476 Outputs.chunk00476)) (.fork 477 (.one 477 Outputs.chunk00477) (.one 478
    Outputs.chunk00478)))) (.fork 483 (.fork 481 (.fork 480 (.fork 479 (.one 479 Outputs.chunk00479) (.one 480
    Outputs.chunk00480)) (.one 481 Outputs.chunk00481)) (.fork 482 (.one 482 Outputs.chunk00482) (.one 483
    Outputs.chunk00483))) (.fork 485 (.fork 484 (.one 484 Outputs.chunk00484) (.one 485 Outputs.chunk00485))
    (.fork 486 (.one 486 Outputs.chunk00486) (.one 487 Outputs.chunk00487))))) (.fork 496 (.fork 492 (.fork 490
    (.fork 489 (.fork 488 (.one 488 Outputs.chunk00488) (.one 489 Outputs.chunk00489)) (.one 490 Outputs.chunk00490))
    (.fork 491 (.one 491 Outputs.chunk00491) (.one 492 Outputs.chunk00492))) (.fork 494 (.fork 493 (.one 493
    Outputs.chunk00493) (.one 494 Outputs.chunk00494)) (.fork 495 (.one 495 Outputs.chunk00495) (.one 496
    Outputs.chunk00496)))) (.fork 501 (.fork 499 (.fork 498 (.fork 497 (.one 497 Outputs.chunk00497) (.one 498
    Outputs.chunk00498)) (.one 499 Outputs.chunk00499)) (.fork 500 (.one 500 Outputs.chunk00500) (.one 501
    Outputs.chunk00501))) (.fork 503 (.fork 502 (.one 502 Outputs.chunk00502) (.one 503 Outputs.chunk00503))
    (.fork 504 (.one 504 Outputs.chunk00504) (.one 505 Outputs.chunk00505)))))))) (.fork 1844 (.fork 1807 (.fork 524
    (.fork 515 (.fork 510 (.fork 508 (.fork 507 (.fork 506 (.one 506 Outputs.chunk00506) (.one 507
    Outputs.chunk00507)) (.one 508 Outputs.chunk00508)) (.fork 509 (.one 509 Outputs.chunk00509) (.one 510
    Outputs.chunk00510))) (.fork 513 (.fork 512 (.fork 511 (.one 511 Outputs.chunk00511) (.one 512
    Outputs.chunk00512)) (.one 513 Outputs.chunk00513)) (.fork 514 (.one 514 Outputs.chunk00514) (.one 515
    Outputs.chunk00515)))) (.fork 520 (.fork 518 (.fork 517 (.fork 516 (.one 516 Outputs.chunk00516) (.one 517
    Outputs.chunk00517)) (.one 518 Outputs.chunk00518)) (.fork 519 (.one 519 Outputs.chunk00519) (.one 520
    Outputs.chunk00520))) (.fork 522 (.fork 521 (.one 521 Outputs.chunk00521) (.one 522 Outputs.chunk00522))
    (.fork 523 (.one 523 Outputs.chunk00523) (.one 524 Outputs.chunk00524))))) (.fork 1798 (.fork 1793 (.fork 1791
    (.fork 526 (.fork 525 (.one 525 Outputs.chunk00525) (.one 526 Outputs.chunk00526)) (.one 1791
    Outputs.chunk01791)) (.fork 1792 (.one 1792 Outputs.chunk01792) (.one 1793 Outputs.chunk01793))) (.fork 1796
    (.fork 1795 (.fork 1794 (.one 1794 Outputs.chunk01794) (.one 1795 Outputs.chunk01795)) (.one 1796
    Outputs.chunk01796)) (.fork 1797 (.one 1797 Outputs.chunk01797) (.one 1798 Outputs.chunk01798)))) (.fork 1803
    (.fork 1801 (.fork 1800 (.fork 1799 (.one 1799 Outputs.chunk01799) (.one 1800 Outputs.chunk01800)) (.one 1801
    Outputs.chunk01801)) (.fork 1802 (.one 1802 Outputs.chunk01802) (.one 1803 Outputs.chunk01803))) (.fork 1805
    (.fork 1804 (.one 1804 Outputs.chunk01804) (.one 1805 Outputs.chunk01805)) (.fork 1806 (.one 1806
    Outputs.chunk01806) (.one 1807 Outputs.chunk01807)))))) (.fork 1826 (.fork 1817 (.fork 1812 (.fork 1810
    (.fork 1809 (.fork 1808 (.one 1808 Outputs.chunk01808) (.one 1809 Outputs.chunk01809)) (.one 1810
    Outputs.chunk01810)) (.fork 1811 (.one 1811 Outputs.chunk01811) (.one 1812 Outputs.chunk01812))) (.fork 1815
    (.fork 1814 (.fork 1813 (.one 1813 Outputs.chunk01813) (.one 1814 Outputs.chunk01814)) (.one 1815
    Outputs.chunk01815)) (.fork 1816 (.one 1816 Outputs.chunk01816) (.one 1817 Outputs.chunk01817)))) (.fork 1822
    (.fork 1820 (.fork 1819 (.fork 1818 (.one 1818 Outputs.chunk01818) (.one 1819 Outputs.chunk01819)) (.one 1820
    Outputs.chunk01820)) (.fork 1821 (.one 1821 Outputs.chunk01821) (.one 1822 Outputs.chunk01822))) (.fork 1824
    (.fork 1823 (.one 1823 Outputs.chunk01823) (.one 1824 Outputs.chunk01824)) (.fork 1825 (.one 1825
    Outputs.chunk01825) (.one 1826 Outputs.chunk01826))))) (.fork 1835 (.fork 1831 (.fork 1829 (.fork 1828
    (.fork 1827 (.one 1827 Outputs.chunk01827) (.one 1828 Outputs.chunk01828)) (.one 1829 Outputs.chunk01829))
    (.fork 1830 (.one 1830 Outputs.chunk01830) (.one 1831 Outputs.chunk01831))) (.fork 1833 (.fork 1832 (.one 1832
    Outputs.chunk01832) (.one 1833 Outputs.chunk01833)) (.fork 1834 (.one 1834 Outputs.chunk01834) (.one 1835
    Outputs.chunk01835)))) (.fork 1840 (.fork 1838 (.fork 1837 (.fork 1836 (.one 1836 Outputs.chunk01836) (.one 1837
    Outputs.chunk01837)) (.one 1838 Outputs.chunk01838)) (.fork 1839 (.one 1839 Outputs.chunk01839) (.one 1840
    Outputs.chunk01840))) (.fork 1842 (.fork 1841 (.one 1841 Outputs.chunk01841) (.one 1842 Outputs.chunk01842))
    (.fork 1843 (.one 1843 Outputs.chunk01843) (.one 1844 Outputs.chunk01844))))))) (.fork 1882 (.fork 1863
    (.fork 1854 (.fork 1849 (.fork 1847 (.fork 1846 (.fork 1845 (.one 1845 Outputs.chunk01845) (.one 1846
    Outputs.chunk01846)) (.one 1847 Outputs.chunk01847)) (.fork 1848 (.one 1848 Outputs.chunk01848) (.one 1849
    Outputs.chunk01849))) (.fork 1852 (.fork 1851 (.fork 1850 (.one 1850 Outputs.chunk01850) (.one 1851
    Outputs.chunk01851)) (.one 1852 Outputs.chunk01852)) (.fork 1853 (.one 1853 Outputs.chunk01853) (.one 1854
    Outputs.chunk01854)))) (.fork 1859 (.fork 1857 (.fork 1856 (.fork 1855 (.one 1855 Outputs.chunk01855) (.one 1856
    Outputs.chunk01856)) (.one 1857 Outputs.chunk01857)) (.fork 1858 (.one 1858 Outputs.chunk01858) (.one 1859
    Outputs.chunk01859))) (.fork 1861 (.fork 1860 (.one 1860 Outputs.chunk01860) (.one 1861 Outputs.chunk01861))
    (.fork 1862 (.one 1862 Outputs.chunk01862) (.one 1863 Outputs.chunk01863))))) (.fork 1873 (.fork 1868 (.fork 1866
    (.fork 1865 (.fork 1864 (.one 1864 Outputs.chunk01864) (.one 1865 Outputs.chunk01865)) (.one 1866
    Outputs.chunk01866)) (.fork 1867 (.one 1867 Outputs.chunk01867) (.one 1868 Outputs.chunk01868))) (.fork 1871
    (.fork 1870 (.fork 1869 (.one 1869 Outputs.chunk01869) (.one 1870 Outputs.chunk01870)) (.one 1871
    Outputs.chunk01871)) (.fork 1872 (.one 1872 Outputs.chunk01872) (.one 1873 Outputs.chunk01873)))) (.fork 1878
    (.fork 1876 (.fork 1875 (.fork 1874 (.one 1874 Outputs.chunk01874) (.one 1875 Outputs.chunk01875)) (.one 1876
    Outputs.chunk01876)) (.fork 1877 (.one 1877 Outputs.chunk01877) (.one 1878 Outputs.chunk01878))) (.fork 1880
    (.fork 1879 (.one 1879 Outputs.chunk01879) (.one 1880 Outputs.chunk01880)) (.fork 1881 (.one 1881
    Outputs.chunk01881) (.one 1882 Outputs.chunk01882)))))) (.fork 1901 (.fork 1892 (.fork 1887 (.fork 1885
    (.fork 1884 (.fork 1883 (.one 1883 Outputs.chunk01883) (.one 1884 Outputs.chunk01884)) (.one 1885
    Outputs.chunk01885)) (.fork 1886 (.one 1886 Outputs.chunk01886) (.one 1887 Outputs.chunk01887))) (.fork 1890
    (.fork 1889 (.fork 1888 (.one 1888 Outputs.chunk01888) (.one 1889 Outputs.chunk01889)) (.one 1890
    Outputs.chunk01890)) (.fork 1891 (.one 1891 Outputs.chunk01891) (.one 1892 Outputs.chunk01892)))) (.fork 1897
    (.fork 1895 (.fork 1894 (.fork 1893 (.one 1893 Outputs.chunk01893) (.one 1894 Outputs.chunk01894)) (.one 1895
    Outputs.chunk01895)) (.fork 1896 (.one 1896 Outputs.chunk01896) (.one 1897 Outputs.chunk01897))) (.fork 1899
    (.fork 1898 (.one 1898 Outputs.chunk01898) (.one 1899 Outputs.chunk01899)) (.fork 1900 (.one 1900
    Outputs.chunk01900) (.one 1901 Outputs.chunk01901))))) (.fork 1910 (.fork 1906 (.fork 1904 (.fork 1903
    (.fork 1902 (.one 1902 Outputs.chunk01902) (.one 1903 Outputs.chunk01903)) (.one 1904 Outputs.chunk01904))
    (.fork 1905 (.one 1905 Outputs.chunk01905) (.one 1906 Outputs.chunk01906))) (.fork 1908 (.fork 1907 (.one 1907
    Outputs.chunk01907) (.one 1908 Outputs.chunk01908)) (.fork 1909 (.one 1909 Outputs.chunk01909) (.one 1910
    Outputs.chunk01910)))) (.fork 1915 (.fork 1913 (.fork 1912 (.fork 1911 (.one 1911 Outputs.chunk01911) (.one 1912
    Outputs.chunk01912)) (.one 1913 Outputs.chunk01913)) (.fork 1914 (.one 1914 Outputs.chunk01914) (.one 1915
    Outputs.chunk01915))) (.fork 1917 (.fork 1916 (.one 1916 Outputs.chunk01916) (.one 1917 Outputs.chunk01917))
    (.fork 1918 (.one 1918 Outputs.chunk01918) (.one 1919 Outputs.chunk01919)))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.fork 2
    (.one 2 CopyStarts.chunk00002) (.one 7 CopyStarts.chunk00007)))
  copy := ChunkTree.get (.fork 92 (.fork 77 (.fork 69 (.fork 62 (.fork 60 (.fork 59 (.one 59 Copies.chunk00059)
    (.one 60 Copies.chunk00060)) (.fork 61 (.one 61 Copies.chunk00061) (.one 62 Copies.chunk00062))) (.fork 67
    (.fork 66 (.one 66 Copies.chunk00066) (.one 67 Copies.chunk00067)) (.fork 68 (.one 68 Copies.chunk00068) (.one 69
    Copies.chunk00069)))) (.fork 73 (.fork 71 (.fork 70 (.one 70 Copies.chunk00070) (.one 71 Copies.chunk00071))
    (.fork 72 (.one 72 Copies.chunk00072) (.one 73 Copies.chunk00073))) (.fork 75 (.fork 74 (.one 74
    Copies.chunk00074) (.one 75 Copies.chunk00075)) (.fork 76 (.one 76 Copies.chunk00076) (.one 77
    Copies.chunk00077))))) (.fork 85 (.fork 81 (.fork 79 (.fork 78 (.one 78 Copies.chunk00078) (.one 79
    Copies.chunk00079)) (.fork 80 (.one 80 Copies.chunk00080) (.one 81 Copies.chunk00081))) (.fork 83 (.fork 82
    (.one 82 Copies.chunk00082) (.one 83 Copies.chunk00083)) (.fork 84 (.one 84 Copies.chunk00084) (.one 85
    Copies.chunk00085)))) (.fork 89 (.fork 87 (.fork 86 (.one 86 Copies.chunk00086) (.one 87 Copies.chunk00087))
    (.fork 88 (.one 88 Copies.chunk00088) (.one 89 Copies.chunk00089))) (.fork 91 (.fork 90 (.one 90
    Copies.chunk00090) (.one 91 Copies.chunk00091)) (.one 92 Copies.chunk00092))))) (.fork 144 (.fork 137 (.fork 133
    (.fork 94 (.fork 93 (.one 93 Copies.chunk00093) (.one 94 Copies.chunk00094)) (.fork 95 (.one 95
    Copies.chunk00095) (.one 133 Copies.chunk00133))) (.fork 135 (.fork 134 (.one 134 Copies.chunk00134) (.one 135
    Copies.chunk00135)) (.fork 136 (.one 136 Copies.chunk00136) (.one 137 Copies.chunk00137)))) (.fork 141 (.fork 139
    (.fork 138 (.one 138 Copies.chunk00138) (.one 139 Copies.chunk00139)) (.fork 140 (.one 140 Copies.chunk00140)
    (.one 141 Copies.chunk00141))) (.fork 143 (.fork 142 (.one 142 Copies.chunk00142) (.one 143 Copies.chunk00143))
    (.one 144 Copies.chunk00144)))) (.fork 152 (.fork 148 (.fork 146 (.fork 145 (.one 145 Copies.chunk00145)
    (.one 146 Copies.chunk00146)) (.fork 147 (.one 147 Copies.chunk00147) (.one 148 Copies.chunk00148))) (.fork 150
    (.fork 149 (.one 149 Copies.chunk00149) (.one 150 Copies.chunk00150)) (.fork 151 (.one 151 Copies.chunk00151)
    (.one 152 Copies.chunk00152)))) (.fork 156 (.fork 154 (.fork 153 (.one 153 Copies.chunk00153) (.one 154
    Copies.chunk00154)) (.fork 155 (.one 155 Copies.chunk00155) (.one 156 Copies.chunk00156))) (.fork 158 (.fork 157
    (.one 157 Copies.chunk00157) (.one 158 Copies.chunk00158)) (.one 159 Copies.chunk00159))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 14336 to 14343. -/
theorem rows000 : run test 14336 8 = true := by decide +kernel
/-- Rows 14344 to 14351. -/
theorem rows001 : run test 14344 8 = true := by decide +kernel
/-- Rows 14352 to 14359. -/
theorem rows002 : run test 14352 8 = true := by decide +kernel
/-- Rows 14360 to 14367. -/
theorem rows003 : run test 14360 8 = true := by decide +kernel
/-- Rows 14368 to 14375. -/
theorem rows004 : run test 14368 8 = true := by decide +kernel
/-- Rows 14376 to 14383. -/
theorem rows005 : run test 14376 8 = true := by decide +kernel
/-- Rows 14384 to 14391. -/
theorem rows006 : run test 14384 8 = true := by decide +kernel
/-- Rows 14392 to 14399. -/
theorem rows007 : run test 14392 8 = true := by decide +kernel
/-- Rows 14400 to 14407. -/
theorem rows008 : run test 14400 8 = true := by decide +kernel
/-- Rows 14408 to 14415. -/
theorem rows009 : run test 14408 8 = true := by decide +kernel
/-- Rows 14416 to 14423. -/
theorem rows010 : run test 14416 8 = true := by decide +kernel
/-- Rows 14424 to 14431. -/
theorem rows011 : run test 14424 8 = true := by decide +kernel
/-- Rows 14432 to 14439. -/
theorem rows012 : run test 14432 8 = true := by decide +kernel
/-- Rows 14440 to 14447. -/
theorem rows013 : run test 14440 8 = true := by decide +kernel
/-- Rows 14448 to 14455. -/
theorem rows014 : run test 14448 8 = true := by decide +kernel
/-- Rows 14456 to 14463. -/
theorem rows015 : run test 14456 8 = true := by decide +kernel
/-- Rows 14464 to 14471. -/
theorem rows016 : run test 14464 8 = true := by decide +kernel
/-- Rows 14472 to 14479. -/
theorem rows017 : run test 14472 8 = true := by decide +kernel
/-- Rows 14480 to 14487. -/
theorem rows018 : run test 14480 8 = true := by decide +kernel
/-- Rows 14488 to 14495. -/
theorem rows019 : run test 14488 8 = true := by decide +kernel
/-- Rows 14496 to 14503. -/
theorem rows020 : run test 14496 8 = true := by decide +kernel
/-- Rows 14504 to 14511. -/
theorem rows021 : run test 14504 8 = true := by decide +kernel
/-- Rows 14512 to 14519. -/
theorem rows022 : run test 14512 8 = true := by decide +kernel
/-- Rows 14520 to 14527. -/
theorem rows023 : run test 14520 8 = true := by decide +kernel
/-- Rows 14528 to 14535. -/
theorem rows024 : run test 14528 8 = true := by decide +kernel
/-- Rows 14536 to 14543. -/
theorem rows025 : run test 14536 8 = true := by decide +kernel
/-- Rows 14544 to 14551. -/
theorem rows026 : run test 14544 8 = true := by decide +kernel
/-- Rows 14552 to 14559. -/
theorem rows027 : run test 14552 8 = true := by decide +kernel
/-- Rows 14560 to 14567. -/
theorem rows028 : run test 14560 8 = true := by decide +kernel
/-- Rows 14568 to 14575. -/
theorem rows029 : run test 14568 8 = true := by decide +kernel
/-- Rows 14576 to 14583. -/
theorem rows030 : run test 14576 8 = true := by decide +kernel
/-- Rows 14584 to 14591. -/
theorem rows031 : run test 14584 8 = true := by decide +kernel
/-- Rows 14592 to 14599. -/
theorem rows032 : run test 14592 8 = true := by decide +kernel
/-- Rows 14600 to 14607. -/
theorem rows033 : run test 14600 8 = true := by decide +kernel
/-- Rows 14608 to 14615. -/
theorem rows034 : run test 14608 8 = true := by decide +kernel
/-- Rows 14616 to 14623. -/
theorem rows035 : run test 14616 8 = true := by decide +kernel
/-- Rows 14624 to 14631. -/
theorem rows036 : run test 14624 8 = true := by decide +kernel
/-- Rows 14632 to 14639. -/
theorem rows037 : run test 14632 8 = true := by decide +kernel
/-- Rows 14640 to 14647. -/
theorem rows038 : run test 14640 8 = true := by decide +kernel
/-- Rows 14648 to 14655. -/
theorem rows039 : run test 14648 8 = true := by decide +kernel
/-- Rows 14656 to 14663. -/
theorem rows040 : run test 14656 8 = true := by decide +kernel
/-- Rows 14664 to 14671. -/
theorem rows041 : run test 14664 8 = true := by decide +kernel
/-- Rows 14672 to 14679. -/
theorem rows042 : run test 14672 8 = true := by decide +kernel
/-- Rows 14680 to 14687. -/
theorem rows043 : run test 14680 8 = true := by decide +kernel
/-- Rows 14688 to 14695. -/
theorem rows044 : run test 14688 8 = true := by decide +kernel
/-- Rows 14696 to 14703. -/
theorem rows045 : run test 14696 8 = true := by decide +kernel
/-- Rows 14704 to 14711. -/
theorem rows046 : run test 14704 8 = true := by decide +kernel
/-- Rows 14712 to 14719. -/
theorem rows047 : run test 14712 8 = true := by decide +kernel
/-- Rows 14720 to 14727. -/
theorem rows048 : run test 14720 8 = true := by decide +kernel
/-- Rows 14728 to 14735. -/
theorem rows049 : run test 14728 8 = true := by decide +kernel
/-- Rows 14736 to 14743. -/
theorem rows050 : run test 14736 8 = true := by decide +kernel
/-- Rows 14744 to 14751. -/
theorem rows051 : run test 14744 8 = true := by decide +kernel
/-- Rows 14752 to 14759. -/
theorem rows052 : run test 14752 8 = true := by decide +kernel
/-- Rows 14760 to 14767. -/
theorem rows053 : run test 14760 8 = true := by decide +kernel
/-- Rows 14768 to 14775. -/
theorem rows054 : run test 14768 8 = true := by decide +kernel
/-- Rows 14776 to 14783. -/
theorem rows055 : run test 14776 8 = true := by decide +kernel
/-- Rows 14784 to 14791. -/
theorem rows056 : run test 14784 8 = true := by decide +kernel
/-- Rows 14792 to 14799. -/
theorem rows057 : run test 14792 8 = true := by decide +kernel
/-- Rows 14800 to 14807. -/
theorem rows058 : run test 14800 8 = true := by decide +kernel
/-- Rows 14808 to 14815. -/
theorem rows059 : run test 14808 8 = true := by decide +kernel
/-- Rows 14816 to 14823. -/
theorem rows060 : run test 14816 8 = true := by decide +kernel
/-- Rows 14824 to 14831. -/
theorem rows061 : run test 14824 8 = true := by decide +kernel
/-- Rows 14832 to 14839. -/
theorem rows062 : run test 14832 8 = true := by decide +kernel
/-- Rows 14840 to 14847. -/
theorem rows063 : run test 14840 8 = true := by decide +kernel
/-- Rows 14848 to 14855. -/
theorem rows064 : run test 14848 8 = true := by decide +kernel
/-- Rows 14856 to 14863. -/
theorem rows065 : run test 14856 8 = true := by decide +kernel
/-- Rows 14864 to 14871. -/
theorem rows066 : run test 14864 8 = true := by decide +kernel
/-- Rows 14872 to 14879. -/
theorem rows067 : run test 14872 8 = true := by decide +kernel
/-- Rows 14880 to 14887. -/
theorem rows068 : run test 14880 8 = true := by decide +kernel
/-- Rows 14888 to 14895. -/
theorem rows069 : run test 14888 8 = true := by decide +kernel
/-- Rows 14896 to 14903. -/
theorem rows070 : run test 14896 8 = true := by decide +kernel
/-- Rows 14904 to 14911. -/
theorem rows071 : run test 14904 8 = true := by decide +kernel
/-- Rows 14912 to 14919. -/
theorem rows072 : run test 14912 8 = true := by decide +kernel
/-- Rows 14920 to 14927. -/
theorem rows073 : run test 14920 8 = true := by decide +kernel
/-- Rows 14928 to 14935. -/
theorem rows074 : run test 14928 8 = true := by decide +kernel
/-- Rows 14936 to 14943. -/
theorem rows075 : run test 14936 8 = true := by decide +kernel
/-- Rows 14944 to 14951. -/
theorem rows076 : run test 14944 8 = true := by decide +kernel
/-- Rows 14952 to 14959. -/
theorem rows077 : run test 14952 8 = true := by decide +kernel
/-- Rows 14960 to 14967. -/
theorem rows078 : run test 14960 8 = true := by decide +kernel
/-- Rows 14968 to 14975. -/
theorem rows079 : run test 14968 8 = true := by decide +kernel
/-- Rows 14976 to 14983. -/
theorem rows080 : run test 14976 8 = true := by decide +kernel
/-- Rows 14984 to 14991. -/
theorem rows081 : run test 14984 8 = true := by decide +kernel
/-- Rows 14992 to 14999. -/
theorem rows082 : run test 14992 8 = true := by decide +kernel
/-- Rows 15000 to 15007. -/
theorem rows083 : run test 15000 8 = true := by decide +kernel
/-- Rows 15008 to 15015. -/
theorem rows084 : run test 15008 8 = true := by decide +kernel
/-- Rows 15016 to 15023. -/
theorem rows085 : run test 15016 8 = true := by decide +kernel
/-- Rows 15024 to 15031. -/
theorem rows086 : run test 15024 8 = true := by decide +kernel
/-- Rows 15032 to 15039. -/
theorem rows087 : run test 15032 8 = true := by decide +kernel
/-- Rows 15040 to 15047. -/
theorem rows088 : run test 15040 8 = true := by decide +kernel
/-- Rows 15048 to 15055. -/
theorem rows089 : run test 15048 8 = true := by decide +kernel
/-- Rows 15056 to 15063. -/
theorem rows090 : run test 15056 8 = true := by decide +kernel
/-- Rows 15064 to 15071. -/
theorem rows091 : run test 15064 8 = true := by decide +kernel
/-- Rows 15072 to 15079. -/
theorem rows092 : run test 15072 8 = true := by decide +kernel
/-- Rows 15080 to 15087. -/
theorem rows093 : run test 15080 8 = true := by decide +kernel
/-- Rows 15088 to 15095. -/
theorem rows094 : run test 15088 8 = true := by decide +kernel
/-- Rows 15096 to 15103. -/
theorem rows095 : run test 15096 8 = true := by decide +kernel
/-- Rows 15104 to 15111. -/
theorem rows096 : run test 15104 8 = true := by decide +kernel
/-- Rows 15112 to 15119. -/
theorem rows097 : run test 15112 8 = true := by decide +kernel
/-- Rows 15120 to 15127. -/
theorem rows098 : run test 15120 8 = true := by decide +kernel
/-- Rows 15128 to 15135. -/
theorem rows099 : run test 15128 8 = true := by decide +kernel
/-- Rows 15136 to 15143. -/
theorem rows100 : run test 15136 8 = true := by decide +kernel
/-- Rows 15144 to 15151. -/
theorem rows101 : run test 15144 8 = true := by decide +kernel
/-- Rows 15152 to 15159. -/
theorem rows102 : run test 15152 8 = true := by decide +kernel
/-- Rows 15160 to 15167. -/
theorem rows103 : run test 15160 8 = true := by decide +kernel
/-- Rows 15168 to 15175. -/
theorem rows104 : run test 15168 8 = true := by decide +kernel
/-- Rows 15176 to 15183. -/
theorem rows105 : run test 15176 8 = true := by decide +kernel
/-- Rows 15184 to 15191. -/
theorem rows106 : run test 15184 8 = true := by decide +kernel
/-- Rows 15192 to 15199. -/
theorem rows107 : run test 15192 8 = true := by decide +kernel
/-- Rows 15200 to 15207. -/
theorem rows108 : run test 15200 8 = true := by decide +kernel
/-- Rows 15208 to 15215. -/
theorem rows109 : run test 15208 8 = true := by decide +kernel
/-- Rows 15216 to 15223. -/
theorem rows110 : run test 15216 8 = true := by decide +kernel
/-- Rows 15224 to 15231. -/
theorem rows111 : run test 15224 8 = true := by decide +kernel
/-- Rows 15232 to 15239. -/
theorem rows112 : run test 15232 8 = true := by decide +kernel
/-- Rows 15240 to 15247. -/
theorem rows113 : run test 15240 8 = true := by decide +kernel
/-- Rows 15248 to 15255. -/
theorem rows114 : run test 15248 8 = true := by decide +kernel
/-- Rows 15256 to 15263. -/
theorem rows115 : run test 15256 8 = true := by decide +kernel
/-- Rows 15264 to 15271. -/
theorem rows116 : run test 15264 8 = true := by decide +kernel
/-- Rows 15272 to 15279. -/
theorem rows117 : run test 15272 8 = true := by decide +kernel
/-- Rows 15280 to 15287. -/
theorem rows118 : run test 15280 8 = true := by decide +kernel
/-- Rows 15288 to 15295. -/
theorem rows119 : run test 15288 8 = true := by decide +kernel
/-- Rows 15296 to 15303. -/
theorem rows120 : run test 15296 8 = true := by decide +kernel
/-- Rows 15304 to 15311. -/
theorem rows121 : run test 15304 8 = true := by decide +kernel
/-- Rows 15312 to 15319. -/
theorem rows122 : run test 15312 8 = true := by decide +kernel
/-- Rows 15320 to 15327. -/
theorem rows123 : run test 15320 8 = true := by decide +kernel
/-- Rows 15328 to 15335. -/
theorem rows124 : run test 15328 8 = true := by decide +kernel
/-- Rows 15336 to 15343. -/
theorem rows125 : run test 15336 8 = true := by decide +kernel
/-- Rows 15344 to 15351. -/
theorem rows126 : run test 15344 8 = true := by decide +kernel
/-- Rows 15352 to 15359. -/
theorem rows127 : run test 15352 8 = true := by decide +kernel

/-- Rows 14336 to 14463 pass. -/
theorem upto0016 : Upto test 14336 128 :=
  Upto.nil (p := test) (a := 14336) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 14336 to 14591 pass. -/
theorem upto0032 : Upto test 14336 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 14336 to 14719 pass. -/
theorem upto0048 : Upto test 14336 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 14336 to 14847 pass. -/
theorem upto0064 : Upto test 14336 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 14336 to 14975 pass. -/
theorem upto0080 : Upto test 14336 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 14336 to 15103 pass. -/
theorem upto0096 : Upto test 14336 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 14336 to 15231 pass. -/
theorem upto0112 : Upto test 14336 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 14336 to 15359 pass. -/
theorem rows : Upto test 14336 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part014
