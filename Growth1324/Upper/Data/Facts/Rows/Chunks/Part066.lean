import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part038

/-! Rows 67584 to 68607 of the row test, window 66 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part066` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part066
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[57,58,59,60,61,68,69,263,264,265,266,267],[66],[7,8,32,33],[1828,
    1829,1830,1831,1832,1833,1834,1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1845,1846,1847,1848,1849,1850,
    1851,1852,1853,1854,1855,1856,1857,1858,1859,1860,1862,1863,1864,1865,1866,1867,1868,1869,1870,1871,1872,1873,
    1874,1875,1876,1877,1878,1879,1880,1881,1882,1883,1884,1885,1886,1887,1888,1889,1890,1891,1892,1893,1894,1895,
    1896,1897,1898,1899,1900,1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911,1912,1913,1914,1915,1916,1917,
    1918,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,1930,1931,1932,1933,1934,1935,1936,1937,1938,1939,
    1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953,1954,1955,1956,2207,2208,2209,2210,2211,
    2212,2213,2214,2215,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,3005,3006,3007,3008,3009,3010,3011,3012,
    3013,3014,3015,3016,3017,3018,3019,3020,3021],[7,8,33],[195,196,197,198,199,200,201,202,203,204,205,206,207,242,
    243,244,245,246,247],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 68 (.fork 59 (.fork 58 (.fork 57 (.one 57 Edges.chunk00057) (.one 58
    Edges.chunk00058)) (.one 59 Edges.chunk00059)) (.fork 61 (.fork 60 (.one 60 Edges.chunk00060) (.one 61
    Edges.chunk00061)) (.one 68 Edges.chunk00068))) (.fork 264 (.fork 263 (.fork 69 (.one 69 Edges.chunk00069)
    (.one 263 Edges.chunk00263)) (.one 264 Edges.chunk00264)) (.fork 266 (.fork 265 (.one 265 Edges.chunk00265)
    (.one 266 Edges.chunk00266)) (.one 267 Edges.chunk00267))))
  gauge := ChunkTree.get (.one 66 Gauges.chunk00066)
  start := ChunkTree.get (.fork 8 (.fork 7 (.one 7 OutputStarts.chunk00007) (.one 8 OutputStarts.chunk00008))
    (.fork 32 (.one 32 OutputStarts.chunk00032) (.one 33 OutputStarts.chunk00033)))
  out := ChunkTree.get (.fork 1910 (.fork 1869 (.fork 1848 (.fork 1838 (.fork 1833 (.fork 1830 (.fork 1829
    (.fork 1828 (.one 1828 Outputs.chunk01828) (.one 1829 Outputs.chunk01829)) (.one 1830 Outputs.chunk01830))
    (.fork 1832 (.fork 1831 (.one 1831 Outputs.chunk01831) (.one 1832 Outputs.chunk01832)) (.one 1833
    Outputs.chunk01833))) (.fork 1836 (.fork 1835 (.fork 1834 (.one 1834 Outputs.chunk01834) (.one 1835
    Outputs.chunk01835)) (.one 1836 Outputs.chunk01836)) (.fork 1837 (.one 1837 Outputs.chunk01837) (.one 1838
    Outputs.chunk01838)))) (.fork 1843 (.fork 1841 (.fork 1840 (.fork 1839 (.one 1839 Outputs.chunk01839) (.one 1840
    Outputs.chunk01840)) (.one 1841 Outputs.chunk01841)) (.fork 1842 (.one 1842 Outputs.chunk01842) (.one 1843
    Outputs.chunk01843))) (.fork 1846 (.fork 1845 (.fork 1844 (.one 1844 Outputs.chunk01844) (.one 1845
    Outputs.chunk01845)) (.one 1846 Outputs.chunk01846)) (.fork 1847 (.one 1847 Outputs.chunk01847) (.one 1848
    Outputs.chunk01848))))) (.fork 1858 (.fork 1853 (.fork 1851 (.fork 1850 (.fork 1849 (.one 1849
    Outputs.chunk01849) (.one 1850 Outputs.chunk01850)) (.one 1851 Outputs.chunk01851)) (.fork 1852 (.one 1852
    Outputs.chunk01852) (.one 1853 Outputs.chunk01853))) (.fork 1856 (.fork 1855 (.fork 1854 (.one 1854
    Outputs.chunk01854) (.one 1855 Outputs.chunk01855)) (.one 1856 Outputs.chunk01856)) (.fork 1857 (.one 1857
    Outputs.chunk01857) (.one 1858 Outputs.chunk01858)))) (.fork 1864 (.fork 1862 (.fork 1860 (.fork 1859 (.one 1859
    Outputs.chunk01859) (.one 1860 Outputs.chunk01860)) (.one 1862 Outputs.chunk01862)) (.fork 1863 (.one 1863
    Outputs.chunk01863) (.one 1864 Outputs.chunk01864))) (.fork 1867 (.fork 1866 (.fork 1865 (.one 1865
    Outputs.chunk01865) (.one 1866 Outputs.chunk01866)) (.one 1867 Outputs.chunk01867)) (.fork 1868 (.one 1868
    Outputs.chunk01868) (.one 1869 Outputs.chunk01869)))))) (.fork 1890 (.fork 1880 (.fork 1875 (.fork 1872
    (.fork 1871 (.fork 1870 (.one 1870 Outputs.chunk01870) (.one 1871 Outputs.chunk01871)) (.one 1872
    Outputs.chunk01872)) (.fork 1874 (.fork 1873 (.one 1873 Outputs.chunk01873) (.one 1874 Outputs.chunk01874))
    (.one 1875 Outputs.chunk01875))) (.fork 1878 (.fork 1877 (.fork 1876 (.one 1876 Outputs.chunk01876) (.one 1877
    Outputs.chunk01877)) (.one 1878 Outputs.chunk01878)) (.fork 1879 (.one 1879 Outputs.chunk01879) (.one 1880
    Outputs.chunk01880)))) (.fork 1885 (.fork 1883 (.fork 1882 (.fork 1881 (.one 1881 Outputs.chunk01881) (.one 1882
    Outputs.chunk01882)) (.one 1883 Outputs.chunk01883)) (.fork 1884 (.one 1884 Outputs.chunk01884) (.one 1885
    Outputs.chunk01885))) (.fork 1888 (.fork 1887 (.fork 1886 (.one 1886 Outputs.chunk01886) (.one 1887
    Outputs.chunk01887)) (.one 1888 Outputs.chunk01888)) (.fork 1889 (.one 1889 Outputs.chunk01889) (.one 1890
    Outputs.chunk01890))))) (.fork 1900 (.fork 1895 (.fork 1893 (.fork 1892 (.fork 1891 (.one 1891
    Outputs.chunk01891) (.one 1892 Outputs.chunk01892)) (.one 1893 Outputs.chunk01893)) (.fork 1894 (.one 1894
    Outputs.chunk01894) (.one 1895 Outputs.chunk01895))) (.fork 1898 (.fork 1897 (.fork 1896 (.one 1896
    Outputs.chunk01896) (.one 1897 Outputs.chunk01897)) (.one 1898 Outputs.chunk01898)) (.fork 1899 (.one 1899
    Outputs.chunk01899) (.one 1900 Outputs.chunk01900)))) (.fork 1905 (.fork 1903 (.fork 1902 (.fork 1901 (.one 1901
    Outputs.chunk01901) (.one 1902 Outputs.chunk01902)) (.one 1903 Outputs.chunk01903)) (.fork 1904 (.one 1904
    Outputs.chunk01904) (.one 1905 Outputs.chunk01905))) (.fork 1908 (.fork 1907 (.fork 1906 (.one 1906
    Outputs.chunk01906) (.one 1907 Outputs.chunk01907)) (.one 1908 Outputs.chunk01908)) (.fork 1909 (.one 1909
    Outputs.chunk01909) (.one 1910 Outputs.chunk01910))))))) (.fork 1951 (.fork 1931 (.fork 1921 (.fork 1916
    (.fork 1913 (.fork 1912 (.fork 1911 (.one 1911 Outputs.chunk01911) (.one 1912 Outputs.chunk01912)) (.one 1913
    Outputs.chunk01913)) (.fork 1915 (.fork 1914 (.one 1914 Outputs.chunk01914) (.one 1915 Outputs.chunk01915))
    (.one 1916 Outputs.chunk01916))) (.fork 1919 (.fork 1918 (.fork 1917 (.one 1917 Outputs.chunk01917) (.one 1918
    Outputs.chunk01918)) (.one 1919 Outputs.chunk01919)) (.fork 1920 (.one 1920 Outputs.chunk01920) (.one 1921
    Outputs.chunk01921)))) (.fork 1926 (.fork 1924 (.fork 1923 (.fork 1922 (.one 1922 Outputs.chunk01922) (.one 1923
    Outputs.chunk01923)) (.one 1924 Outputs.chunk01924)) (.fork 1925 (.one 1925 Outputs.chunk01925) (.one 1926
    Outputs.chunk01926))) (.fork 1929 (.fork 1928 (.fork 1927 (.one 1927 Outputs.chunk01927) (.one 1928
    Outputs.chunk01928)) (.one 1929 Outputs.chunk01929)) (.fork 1930 (.one 1930 Outputs.chunk01930) (.one 1931
    Outputs.chunk01931))))) (.fork 1941 (.fork 1936 (.fork 1934 (.fork 1933 (.fork 1932 (.one 1932
    Outputs.chunk01932) (.one 1933 Outputs.chunk01933)) (.one 1934 Outputs.chunk01934)) (.fork 1935 (.one 1935
    Outputs.chunk01935) (.one 1936 Outputs.chunk01936))) (.fork 1939 (.fork 1938 (.fork 1937 (.one 1937
    Outputs.chunk01937) (.one 1938 Outputs.chunk01938)) (.one 1939 Outputs.chunk01939)) (.fork 1940 (.one 1940
    Outputs.chunk01940) (.one 1941 Outputs.chunk01941)))) (.fork 1946 (.fork 1944 (.fork 1943 (.fork 1942 (.one 1942
    Outputs.chunk01942) (.one 1943 Outputs.chunk01943)) (.one 1944 Outputs.chunk01944)) (.fork 1945 (.one 1945
    Outputs.chunk01945) (.one 1946 Outputs.chunk01946))) (.fork 1949 (.fork 1948 (.fork 1947 (.one 1947
    Outputs.chunk01947) (.one 1948 Outputs.chunk01948)) (.one 1949 Outputs.chunk01949)) (.fork 1950 (.one 1950
    Outputs.chunk01950) (.one 1951 Outputs.chunk01951)))))) (.fork 2222 (.fork 2212 (.fork 2207 (.fork 1954
    (.fork 1953 (.fork 1952 (.one 1952 Outputs.chunk01952) (.one 1953 Outputs.chunk01953)) (.one 1954
    Outputs.chunk01954)) (.fork 1956 (.fork 1955 (.one 1955 Outputs.chunk01955) (.one 1956 Outputs.chunk01956))
    (.one 2207 Outputs.chunk02207))) (.fork 2210 (.fork 2209 (.fork 2208 (.one 2208 Outputs.chunk02208) (.one 2209
    Outputs.chunk02209)) (.one 2210 Outputs.chunk02210)) (.fork 2211 (.one 2211 Outputs.chunk02211) (.one 2212
    Outputs.chunk02212)))) (.fork 2217 (.fork 2215 (.fork 2214 (.fork 2213 (.one 2213 Outputs.chunk02213) (.one 2214
    Outputs.chunk02214)) (.one 2215 Outputs.chunk02215)) (.fork 2216 (.one 2216 Outputs.chunk02216) (.one 2217
    Outputs.chunk02217))) (.fork 2220 (.fork 2219 (.fork 2218 (.one 2218 Outputs.chunk02218) (.one 2219
    Outputs.chunk02219)) (.one 2220 Outputs.chunk02220)) (.fork 2221 (.one 2221 Outputs.chunk02221) (.one 2222
    Outputs.chunk02222))))) (.fork 3011 (.fork 3006 (.fork 2225 (.fork 2224 (.fork 2223 (.one 2223
    Outputs.chunk02223) (.one 2224 Outputs.chunk02224)) (.one 2225 Outputs.chunk02225)) (.fork 3005 (.one 3005
    Outputs.chunk03005) (.one 3006 Outputs.chunk03006))) (.fork 3009 (.fork 3008 (.fork 3007 (.one 3007
    Outputs.chunk03007) (.one 3008 Outputs.chunk03008)) (.one 3009 Outputs.chunk03009)) (.fork 3010 (.one 3010
    Outputs.chunk03010) (.one 3011 Outputs.chunk03011)))) (.fork 3016 (.fork 3014 (.fork 3013 (.fork 3012 (.one 3012
    Outputs.chunk03012) (.one 3013 Outputs.chunk03013)) (.one 3014 Outputs.chunk03014)) (.fork 3015 (.one 3015
    Outputs.chunk03015) (.one 3016 Outputs.chunk03016))) (.fork 3019 (.fork 3018 (.fork 3017 (.one 3017
    Outputs.chunk03017) (.one 3018 Outputs.chunk03018)) (.one 3019 Outputs.chunk03019)) (.fork 3020 (.one 3020
    Outputs.chunk03020) (.one 3021 Outputs.chunk03021))))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 8 CopyStarts.chunk00008)) (.one 33
    CopyStarts.chunk00033))
  copy := ChunkTree.get (.fork 204 (.fork 199 (.fork 197 (.fork 196 (.fork 195 (.one 195 Copies.chunk00195) (.one 196
    Copies.chunk00196)) (.one 197 Copies.chunk00197)) (.fork 198 (.one 198 Copies.chunk00198) (.one 199
    Copies.chunk00199))) (.fork 202 (.fork 201 (.fork 200 (.one 200 Copies.chunk00200) (.one 201 Copies.chunk00201))
    (.one 202 Copies.chunk00202)) (.fork 203 (.one 203 Copies.chunk00203) (.one 204 Copies.chunk00204)))) (.fork 243
    (.fork 207 (.fork 206 (.fork 205 (.one 205 Copies.chunk00205) (.one 206 Copies.chunk00206)) (.one 207
    Copies.chunk00207)) (.fork 242 (.one 242 Copies.chunk00242) (.one 243 Copies.chunk00243))) (.fork 245 (.fork 244
    (.one 244 Copies.chunk00244) (.one 245 Copies.chunk00245)) (.fork 246 (.one 246 Copies.chunk00246) (.one 247
    Copies.chunk00247)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 67584 to 67591. -/
theorem rows000 : run test 67584 8 = true := by decide +kernel
/-- Rows 67592 to 67599. -/
theorem rows001 : run test 67592 8 = true := by decide +kernel
/-- Rows 67600 to 67607. -/
theorem rows002 : run test 67600 8 = true := by decide +kernel
/-- Rows 67608 to 67615. -/
theorem rows003 : run test 67608 8 = true := by decide +kernel
/-- Rows 67616 to 67623. -/
theorem rows004 : run test 67616 8 = true := by decide +kernel
/-- Rows 67624 to 67631. -/
theorem rows005 : run test 67624 8 = true := by decide +kernel
/-- Rows 67632 to 67639. -/
theorem rows006 : run test 67632 8 = true := by decide +kernel
/-- Rows 67640 to 67647. -/
theorem rows007 : run test 67640 8 = true := by decide +kernel
/-- Rows 67648 to 67655. -/
theorem rows008 : run test 67648 8 = true := by decide +kernel
/-- Rows 67656 to 67663. -/
theorem rows009 : run test 67656 8 = true := by decide +kernel
/-- Rows 67664 to 67671. -/
theorem rows010 : run test 67664 8 = true := by decide +kernel
/-- Rows 67672 to 67679. -/
theorem rows011 : run test 67672 8 = true := by decide +kernel
/-- Rows 67680 to 67687. -/
theorem rows012 : run test 67680 8 = true := by decide +kernel
/-- Rows 67688 to 67695. -/
theorem rows013 : run test 67688 8 = true := by decide +kernel
/-- Rows 67696 to 67703. -/
theorem rows014 : run test 67696 8 = true := by decide +kernel
/-- Rows 67704 to 67711. -/
theorem rows015 : run test 67704 8 = true := by decide +kernel
/-- Rows 67712 to 67719. -/
theorem rows016 : run test 67712 8 = true := by decide +kernel
/-- Rows 67720 to 67727. -/
theorem rows017 : run test 67720 8 = true := by decide +kernel
/-- Rows 67728 to 67735. -/
theorem rows018 : run test 67728 8 = true := by decide +kernel
/-- Rows 67736 to 67743. -/
theorem rows019 : run test 67736 8 = true := by decide +kernel
/-- Rows 67744 to 67751. -/
theorem rows020 : run test 67744 8 = true := by decide +kernel
/-- Rows 67752 to 67759. -/
theorem rows021 : run test 67752 8 = true := by decide +kernel
/-- Rows 67760 to 67767. -/
theorem rows022 : run test 67760 8 = true := by decide +kernel
/-- Rows 67768 to 67775. -/
theorem rows023 : run test 67768 8 = true := by decide +kernel
/-- Rows 67776 to 67783. -/
theorem rows024 : run test 67776 8 = true := by decide +kernel
/-- Rows 67784 to 67791. -/
theorem rows025 : run test 67784 8 = true := by decide +kernel
/-- Rows 67792 to 67799. -/
theorem rows026 : run test 67792 8 = true := by decide +kernel
/-- Rows 67800 to 67807. -/
theorem rows027 : run test 67800 8 = true := by decide +kernel
/-- Rows 67808 to 67815. -/
theorem rows028 : run test 67808 8 = true := by decide +kernel
/-- Rows 67816 to 67823. -/
theorem rows029 : run test 67816 8 = true := by decide +kernel
/-- Rows 67824 to 67831. -/
theorem rows030 : run test 67824 8 = true := by decide +kernel
/-- Rows 67832 to 67839. -/
theorem rows031 : run test 67832 8 = true := by decide +kernel
/-- Rows 67840 to 67847. -/
theorem rows032 : run test 67840 8 = true := by decide +kernel
/-- Rows 67848 to 67855. -/
theorem rows033 : run test 67848 8 = true := by decide +kernel
/-- Rows 67856 to 67863. -/
theorem rows034 : run test 67856 8 = true := by decide +kernel
/-- Rows 67864 to 67871. -/
theorem rows035 : run test 67864 8 = true := by decide +kernel
/-- Rows 67872 to 67879. -/
theorem rows036 : run test 67872 8 = true := by decide +kernel
/-- Rows 67880 to 67887. -/
theorem rows037 : run test 67880 8 = true := by decide +kernel
/-- Rows 67888 to 67895. -/
theorem rows038 : run test 67888 8 = true := by decide +kernel
/-- Rows 67896 to 67903. -/
theorem rows039 : run test 67896 8 = true := by decide +kernel
/-- Rows 67904 to 67911. -/
theorem rows040 : run test 67904 8 = true := by decide +kernel
/-- Rows 67912 to 67919. -/
theorem rows041 : run test 67912 8 = true := by decide +kernel
/-- Rows 67920 to 67927. -/
theorem rows042 : run test 67920 8 = true := by decide +kernel
/-- Rows 67928 to 67935. -/
theorem rows043 : run test 67928 8 = true := by decide +kernel
/-- Rows 67936 to 67943. -/
theorem rows044 : run test 67936 8 = true := by decide +kernel
/-- Rows 67944 to 67951. -/
theorem rows045 : run test 67944 8 = true := by decide +kernel
/-- Rows 67952 to 67959. -/
theorem rows046 : run test 67952 8 = true := by decide +kernel
/-- Rows 67960 to 67967. -/
theorem rows047 : run test 67960 8 = true := by decide +kernel
/-- Rows 67968 to 67975. -/
theorem rows048 : run test 67968 8 = true := by decide +kernel
/-- Rows 67976 to 67983. -/
theorem rows049 : run test 67976 8 = true := by decide +kernel
/-- Rows 67984 to 67991. -/
theorem rows050 : run test 67984 8 = true := by decide +kernel
/-- Rows 67992 to 67999. -/
theorem rows051 : run test 67992 8 = true := by decide +kernel
/-- Rows 68000 to 68007. -/
theorem rows052 : run test 68000 8 = true := by decide +kernel
/-- Rows 68008 to 68015. -/
theorem rows053 : run test 68008 8 = true := by decide +kernel
/-- Rows 68016 to 68023. -/
theorem rows054 : run test 68016 8 = true := by decide +kernel
/-- Rows 68024 to 68031. -/
theorem rows055 : run test 68024 8 = true := by decide +kernel
/-- Rows 68032 to 68039. -/
theorem rows056 : run test 68032 8 = true := by decide +kernel
/-- Rows 68040 to 68047. -/
theorem rows057 : run test 68040 8 = true := by decide +kernel
/-- Rows 68048 to 68055. -/
theorem rows058 : run test 68048 8 = true := by decide +kernel
/-- Rows 68056 to 68063. -/
theorem rows059 : run test 68056 8 = true := by decide +kernel
/-- Rows 68064 to 68071. -/
theorem rows060 : run test 68064 8 = true := by decide +kernel
/-- Rows 68072 to 68079. -/
theorem rows061 : run test 68072 8 = true := by decide +kernel
/-- Rows 68080 to 68087. -/
theorem rows062 : run test 68080 8 = true := by decide +kernel
/-- Rows 68088 to 68095. -/
theorem rows063 : run test 68088 8 = true := by decide +kernel
/-- Rows 68096 to 68103. -/
theorem rows064 : run test 68096 8 = true := by decide +kernel
/-- Rows 68104 to 68111. -/
theorem rows065 : run test 68104 8 = true := by decide +kernel
/-- Rows 68112 to 68119. -/
theorem rows066 : run test 68112 8 = true := by decide +kernel
/-- Rows 68120 to 68127. -/
theorem rows067 : run test 68120 8 = true := by decide +kernel
/-- Rows 68128 to 68135. -/
theorem rows068 : run test 68128 8 = true := by decide +kernel
/-- Rows 68136 to 68143. -/
theorem rows069 : run test 68136 8 = true := by decide +kernel
/-- Rows 68144 to 68151. -/
theorem rows070 : run test 68144 8 = true := by decide +kernel
/-- Rows 68152 to 68159. -/
theorem rows071 : run test 68152 8 = true := by decide +kernel
/-- Rows 68160 to 68167. -/
theorem rows072 : run test 68160 8 = true := by decide +kernel
/-- Rows 68168 to 68175. -/
theorem rows073 : run test 68168 8 = true := by decide +kernel
/-- Rows 68176 to 68183. -/
theorem rows074 : run test 68176 8 = true := by decide +kernel
/-- Rows 68184 to 68191. -/
theorem rows075 : run test 68184 8 = true := by decide +kernel
/-- Rows 68192 to 68199. -/
theorem rows076 : run test 68192 8 = true := by decide +kernel
/-- Rows 68200 to 68207. -/
theorem rows077 : run test 68200 8 = true := by decide +kernel
/-- Rows 68208 to 68215. -/
theorem rows078 : run test 68208 8 = true := by decide +kernel
/-- Rows 68216 to 68223. -/
theorem rows079 : run test 68216 8 = true := by decide +kernel
/-- Rows 68224 to 68231. -/
theorem rows080 : run test 68224 8 = true := by decide +kernel
/-- Rows 68232 to 68239. -/
theorem rows081 : run test 68232 8 = true := by decide +kernel
/-- Rows 68240 to 68247. -/
theorem rows082 : run test 68240 8 = true := by decide +kernel
/-- Rows 68248 to 68255. -/
theorem rows083 : run test 68248 8 = true := by decide +kernel
/-- Rows 68256 to 68263. -/
theorem rows084 : run test 68256 8 = true := by decide +kernel
/-- Rows 68264 to 68271. -/
theorem rows085 : run test 68264 8 = true := by decide +kernel
/-- Rows 68272 to 68279. -/
theorem rows086 : run test 68272 8 = true := by decide +kernel
/-- Rows 68280 to 68287. -/
theorem rows087 : run test 68280 8 = true := by decide +kernel
/-- Rows 68288 to 68295. -/
theorem rows088 : run test 68288 8 = true := by decide +kernel
/-- Rows 68296 to 68303. -/
theorem rows089 : run test 68296 8 = true := by decide +kernel
/-- Rows 68304 to 68311. -/
theorem rows090 : run test 68304 8 = true := by decide +kernel
/-- Rows 68312 to 68319. -/
theorem rows091 : run test 68312 8 = true := by decide +kernel
/-- Rows 68320 to 68327. -/
theorem rows092 : run test 68320 8 = true := by decide +kernel
/-- Rows 68328 to 68335. -/
theorem rows093 : run test 68328 8 = true := by decide +kernel
/-- Rows 68336 to 68343. -/
theorem rows094 : run test 68336 8 = true := by decide +kernel
/-- Rows 68344 to 68351. -/
theorem rows095 : run test 68344 8 = true := by decide +kernel
/-- Rows 68352 to 68359. -/
theorem rows096 : run test 68352 8 = true := by decide +kernel
/-- Rows 68360 to 68367. -/
theorem rows097 : run test 68360 8 = true := by decide +kernel
/-- Rows 68368 to 68375. -/
theorem rows098 : run test 68368 8 = true := by decide +kernel
/-- Rows 68376 to 68383. -/
theorem rows099 : run test 68376 8 = true := by decide +kernel
/-- Rows 68384 to 68391. -/
theorem rows100 : run test 68384 8 = true := by decide +kernel
/-- Rows 68392 to 68399. -/
theorem rows101 : run test 68392 8 = true := by decide +kernel
/-- Rows 68400 to 68407. -/
theorem rows102 : run test 68400 8 = true := by decide +kernel
/-- Rows 68408 to 68415. -/
theorem rows103 : run test 68408 8 = true := by decide +kernel
/-- Rows 68416 to 68423. -/
theorem rows104 : run test 68416 8 = true := by decide +kernel
/-- Rows 68424 to 68431. -/
theorem rows105 : run test 68424 8 = true := by decide +kernel
/-- Rows 68432 to 68439. -/
theorem rows106 : run test 68432 8 = true := by decide +kernel
/-- Rows 68440 to 68447. -/
theorem rows107 : run test 68440 8 = true := by decide +kernel
/-- Rows 68448 to 68455. -/
theorem rows108 : run test 68448 8 = true := by decide +kernel
/-- Rows 68456 to 68463. -/
theorem rows109 : run test 68456 8 = true := by decide +kernel
/-- Rows 68464 to 68471. -/
theorem rows110 : run test 68464 8 = true := by decide +kernel
/-- Rows 68472 to 68479. -/
theorem rows111 : run test 68472 8 = true := by decide +kernel
/-- Rows 68480 to 68487. -/
theorem rows112 : run test 68480 8 = true := by decide +kernel
/-- Rows 68488 to 68495. -/
theorem rows113 : run test 68488 8 = true := by decide +kernel
/-- Rows 68496 to 68503. -/
theorem rows114 : run test 68496 8 = true := by decide +kernel
/-- Rows 68504 to 68511. -/
theorem rows115 : run test 68504 8 = true := by decide +kernel
/-- Rows 68512 to 68519. -/
theorem rows116 : run test 68512 8 = true := by decide +kernel
/-- Rows 68520 to 68527. -/
theorem rows117 : run test 68520 8 = true := by decide +kernel
/-- Rows 68528 to 68535. -/
theorem rows118 : run test 68528 8 = true := by decide +kernel
/-- Rows 68536 to 68543. -/
theorem rows119 : run test 68536 8 = true := by decide +kernel
/-- Rows 68544 to 68551. -/
theorem rows120 : run test 68544 8 = true := by decide +kernel
/-- Rows 68552 to 68559. -/
theorem rows121 : run test 68552 8 = true := by decide +kernel
/-- Rows 68560 to 68567. -/
theorem rows122 : run test 68560 8 = true := by decide +kernel
/-- Rows 68568 to 68575. -/
theorem rows123 : run test 68568 8 = true := by decide +kernel
/-- Rows 68576 to 68583. -/
theorem rows124 : run test 68576 8 = true := by decide +kernel
/-- Rows 68584 to 68591. -/
theorem rows125 : run test 68584 8 = true := by decide +kernel
/-- Rows 68592 to 68599. -/
theorem rows126 : run test 68592 8 = true := by decide +kernel
/-- Rows 68600 to 68607. -/
theorem rows127 : run test 68600 8 = true := by decide +kernel

/-- Rows 67584 to 67711 pass. -/
theorem upto0016 : Upto test 67584 128 :=
  Upto.nil (p := test) (a := 67584) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 67584 to 67839 pass. -/
theorem upto0032 : Upto test 67584 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 67584 to 67967 pass. -/
theorem upto0048 : Upto test 67584 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 67584 to 68095 pass. -/
theorem upto0064 : Upto test 67584 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 67584 to 68223 pass. -/
theorem upto0080 : Upto test 67584 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 67584 to 68351 pass. -/
theorem upto0096 : Upto test 67584 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 67584 to 68479 pass. -/
theorem upto0112 : Upto test 67584 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 67584 to 68607 pass. -/
theorem rows : Upto test 67584 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part066
