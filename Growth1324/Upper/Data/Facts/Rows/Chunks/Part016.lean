import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part027

/-! Rows 16384 to 17407 of the row test, window 16 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part016` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part016
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1,2,3,4,16,63,64,65,66,67],[16],[0,2,7,8],[32,33,34,35,43,44,46,47,
    55,56,57,64,85,86,87,89,90,91,92,93,96,97,98,100,102,103,105,107,108,110,111,113,114,116,117,119,120,121,122,123,
    124,125,126,127,128,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,2047,2048,2049,2050,2051,
    2052,2053,2054,2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,2065,2066,2067,2068,2069,2070,2071,2072,2073,
    2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,
    2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109,2110,2111,2112,2113,2114,2115,2116,2117,
    2118,2119,2120,2121,2122,2123,2124,2125,2126,2127,2128,2129,2130,2131,2132,2133,2134,2135,2136,2137,2138,2139,
    2140,2141,2142,2143,2144,2145,2146,2147,2148,2149,2150,2151,2152,2153,2154,2155,2156,2157,2158,2159,2160,2161,
    2162,2163,2164,2165,2166,2167,2168,2169,2170,2171,2172,2173,2174,2175],[0,8],[19,20,21,22,23,24,25,26,27,28,29,30,
    31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 16 (.fork 3 (.fork 2 (.fork 1 (.one 1 Edges.chunk00001) (.one 2 Edges.chunk00002))
    (.one 3 Edges.chunk00003)) (.fork 4 (.one 4 Edges.chunk00004) (.one 16 Edges.chunk00016))) (.fork 65 (.fork 64
    (.fork 63 (.one 63 Edges.chunk00063) (.one 64 Edges.chunk00064)) (.one 65 Edges.chunk00065)) (.fork 66 (.one 66
    Edges.chunk00066) (.one 67 Edges.chunk00067))))
  gauge := ChunkTree.get (.one 16 Gauges.chunk00016)
  start := ChunkTree.get (.fork 2 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 2 OutputStarts.chunk00002))
    (.fork 7 (.one 7 OutputStarts.chunk00007) (.one 8 OutputStarts.chunk00008)))
  out := ChunkTree.get (.fork 2080 (.fork 518 (.fork 100 (.fork 64 (.fork 44 (.fork 34 (.fork 33 (.fork 32 (.one 32
    Outputs.chunk00032) (.one 33 Outputs.chunk00033)) (.one 34 Outputs.chunk00034)) (.fork 43 (.fork 35 (.one 35
    Outputs.chunk00035) (.one 43 Outputs.chunk00043)) (.one 44 Outputs.chunk00044))) (.fork 55 (.fork 47 (.fork 46
    (.one 46 Outputs.chunk00046) (.one 47 Outputs.chunk00047)) (.one 55 Outputs.chunk00055)) (.fork 57 (.fork 56
    (.one 56 Outputs.chunk00056) (.one 57 Outputs.chunk00057)) (.one 64 Outputs.chunk00064)))) (.fork 91 (.fork 87
    (.fork 86 (.fork 85 (.one 85 Outputs.chunk00085) (.one 86 Outputs.chunk00086)) (.one 87 Outputs.chunk00087))
    (.fork 90 (.fork 89 (.one 89 Outputs.chunk00089) (.one 90 Outputs.chunk00090)) (.one 91 Outputs.chunk00091)))
    (.fork 96 (.fork 93 (.fork 92 (.one 92 Outputs.chunk00092) (.one 93 Outputs.chunk00093)) (.one 96
    Outputs.chunk00096)) (.fork 98 (.fork 97 (.one 97 Outputs.chunk00097) (.one 98 Outputs.chunk00098)) (.one 100
    Outputs.chunk00100))))) (.fork 119 (.fork 110 (.fork 105 (.fork 103 (.fork 102 (.one 102 Outputs.chunk00102)
    (.one 103 Outputs.chunk00103)) (.one 105 Outputs.chunk00105)) (.fork 108 (.fork 107 (.one 107 Outputs.chunk00107)
    (.one 108 Outputs.chunk00108)) (.one 110 Outputs.chunk00110))) (.fork 114 (.fork 113 (.fork 111 (.one 111
    Outputs.chunk00111) (.one 113 Outputs.chunk00113)) (.one 114 Outputs.chunk00114)) (.fork 117 (.fork 116 (.one 116
    Outputs.chunk00116) (.one 117 Outputs.chunk00117)) (.one 119 Outputs.chunk00119)))) (.fork 125 (.fork 122
    (.fork 121 (.fork 120 (.one 120 Outputs.chunk00120) (.one 121 Outputs.chunk00121)) (.one 122 Outputs.chunk00122))
    (.fork 124 (.fork 123 (.one 123 Outputs.chunk00123) (.one 124 Outputs.chunk00124)) (.one 125
    Outputs.chunk00125))) (.fork 128 (.fork 127 (.fork 126 (.one 126 Outputs.chunk00126) (.one 127
    Outputs.chunk00127)) (.one 128 Outputs.chunk00128)) (.fork 517 (.fork 516 (.one 516 Outputs.chunk00516) (.one 517
    Outputs.chunk00517)) (.one 518 Outputs.chunk00518)))))) (.fork 2056 (.fork 530 (.fork 524 (.fork 521 (.fork 520
    (.fork 519 (.one 519 Outputs.chunk00519) (.one 520 Outputs.chunk00520)) (.one 521 Outputs.chunk00521)) (.fork 523
    (.fork 522 (.one 522 Outputs.chunk00522) (.one 523 Outputs.chunk00523)) (.one 524 Outputs.chunk00524)))
    (.fork 527 (.fork 526 (.fork 525 (.one 525 Outputs.chunk00525) (.one 526 Outputs.chunk00526)) (.one 527
    Outputs.chunk00527)) (.fork 529 (.fork 528 (.one 528 Outputs.chunk00528) (.one 529 Outputs.chunk00529)) (.one 530
    Outputs.chunk00530)))) (.fork 2050 (.fork 2047 (.fork 532 (.fork 531 (.one 531 Outputs.chunk00531) (.one 532
    Outputs.chunk00532)) (.one 2047 Outputs.chunk02047)) (.fork 2049 (.fork 2048 (.one 2048 Outputs.chunk02048)
    (.one 2049 Outputs.chunk02049)) (.one 2050 Outputs.chunk02050))) (.fork 2053 (.fork 2052 (.fork 2051 (.one 2051
    Outputs.chunk02051) (.one 2052 Outputs.chunk02052)) (.one 2053 Outputs.chunk02053)) (.fork 2055 (.fork 2054
    (.one 2054 Outputs.chunk02054) (.one 2055 Outputs.chunk02055)) (.one 2056 Outputs.chunk02056))))) (.fork 2068
    (.fork 2062 (.fork 2059 (.fork 2058 (.fork 2057 (.one 2057 Outputs.chunk02057) (.one 2058 Outputs.chunk02058))
    (.one 2059 Outputs.chunk02059)) (.fork 2061 (.fork 2060 (.one 2060 Outputs.chunk02060) (.one 2061
    Outputs.chunk02061)) (.one 2062 Outputs.chunk02062))) (.fork 2065 (.fork 2064 (.fork 2063 (.one 2063
    Outputs.chunk02063) (.one 2064 Outputs.chunk02064)) (.one 2065 Outputs.chunk02065)) (.fork 2067 (.fork 2066
    (.one 2066 Outputs.chunk02066) (.one 2067 Outputs.chunk02067)) (.one 2068 Outputs.chunk02068)))) (.fork 2074
    (.fork 2071 (.fork 2070 (.fork 2069 (.one 2069 Outputs.chunk02069) (.one 2070 Outputs.chunk02070)) (.one 2071
    Outputs.chunk02071)) (.fork 2073 (.fork 2072 (.one 2072 Outputs.chunk02072) (.one 2073 Outputs.chunk02073))
    (.one 2074 Outputs.chunk02074))) (.fork 2077 (.fork 2076 (.fork 2075 (.one 2075 Outputs.chunk02075) (.one 2076
    Outputs.chunk02076)) (.one 2077 Outputs.chunk02077)) (.fork 2079 (.fork 2078 (.one 2078 Outputs.chunk02078)
    (.one 2079 Outputs.chunk02079)) (.one 2080 Outputs.chunk02080))))))) (.fork 2128 (.fork 2104 (.fork 2092
    (.fork 2086 (.fork 2083 (.fork 2082 (.fork 2081 (.one 2081 Outputs.chunk02081) (.one 2082 Outputs.chunk02082))
    (.one 2083 Outputs.chunk02083)) (.fork 2085 (.fork 2084 (.one 2084 Outputs.chunk02084) (.one 2085
    Outputs.chunk02085)) (.one 2086 Outputs.chunk02086))) (.fork 2089 (.fork 2088 (.fork 2087 (.one 2087
    Outputs.chunk02087) (.one 2088 Outputs.chunk02088)) (.one 2089 Outputs.chunk02089)) (.fork 2091 (.fork 2090
    (.one 2090 Outputs.chunk02090) (.one 2091 Outputs.chunk02091)) (.one 2092 Outputs.chunk02092)))) (.fork 2098
    (.fork 2095 (.fork 2094 (.fork 2093 (.one 2093 Outputs.chunk02093) (.one 2094 Outputs.chunk02094)) (.one 2095
    Outputs.chunk02095)) (.fork 2097 (.fork 2096 (.one 2096 Outputs.chunk02096) (.one 2097 Outputs.chunk02097))
    (.one 2098 Outputs.chunk02098))) (.fork 2101 (.fork 2100 (.fork 2099 (.one 2099 Outputs.chunk02099) (.one 2100
    Outputs.chunk02100)) (.one 2101 Outputs.chunk02101)) (.fork 2103 (.fork 2102 (.one 2102 Outputs.chunk02102)
    (.one 2103 Outputs.chunk02103)) (.one 2104 Outputs.chunk02104))))) (.fork 2116 (.fork 2110 (.fork 2107
    (.fork 2106 (.fork 2105 (.one 2105 Outputs.chunk02105) (.one 2106 Outputs.chunk02106)) (.one 2107
    Outputs.chunk02107)) (.fork 2109 (.fork 2108 (.one 2108 Outputs.chunk02108) (.one 2109 Outputs.chunk02109))
    (.one 2110 Outputs.chunk02110))) (.fork 2113 (.fork 2112 (.fork 2111 (.one 2111 Outputs.chunk02111) (.one 2112
    Outputs.chunk02112)) (.one 2113 Outputs.chunk02113)) (.fork 2115 (.fork 2114 (.one 2114 Outputs.chunk02114)
    (.one 2115 Outputs.chunk02115)) (.one 2116 Outputs.chunk02116)))) (.fork 2122 (.fork 2119 (.fork 2118 (.fork 2117
    (.one 2117 Outputs.chunk02117) (.one 2118 Outputs.chunk02118)) (.one 2119 Outputs.chunk02119)) (.fork 2121
    (.fork 2120 (.one 2120 Outputs.chunk02120) (.one 2121 Outputs.chunk02121)) (.one 2122 Outputs.chunk02122)))
    (.fork 2125 (.fork 2124 (.fork 2123 (.one 2123 Outputs.chunk02123) (.one 2124 Outputs.chunk02124)) (.one 2125
    Outputs.chunk02125)) (.fork 2127 (.fork 2126 (.one 2126 Outputs.chunk02126) (.one 2127 Outputs.chunk02127))
    (.one 2128 Outputs.chunk02128)))))) (.fork 2152 (.fork 2140 (.fork 2134 (.fork 2131 (.fork 2130 (.fork 2129
    (.one 2129 Outputs.chunk02129) (.one 2130 Outputs.chunk02130)) (.one 2131 Outputs.chunk02131)) (.fork 2133
    (.fork 2132 (.one 2132 Outputs.chunk02132) (.one 2133 Outputs.chunk02133)) (.one 2134 Outputs.chunk02134)))
    (.fork 2137 (.fork 2136 (.fork 2135 (.one 2135 Outputs.chunk02135) (.one 2136 Outputs.chunk02136)) (.one 2137
    Outputs.chunk02137)) (.fork 2139 (.fork 2138 (.one 2138 Outputs.chunk02138) (.one 2139 Outputs.chunk02139))
    (.one 2140 Outputs.chunk02140)))) (.fork 2146 (.fork 2143 (.fork 2142 (.fork 2141 (.one 2141 Outputs.chunk02141)
    (.one 2142 Outputs.chunk02142)) (.one 2143 Outputs.chunk02143)) (.fork 2145 (.fork 2144 (.one 2144
    Outputs.chunk02144) (.one 2145 Outputs.chunk02145)) (.one 2146 Outputs.chunk02146))) (.fork 2149 (.fork 2148
    (.fork 2147 (.one 2147 Outputs.chunk02147) (.one 2148 Outputs.chunk02148)) (.one 2149 Outputs.chunk02149))
    (.fork 2151 (.fork 2150 (.one 2150 Outputs.chunk02150) (.one 2151 Outputs.chunk02151)) (.one 2152
    Outputs.chunk02152))))) (.fork 2164 (.fork 2158 (.fork 2155 (.fork 2154 (.fork 2153 (.one 2153
    Outputs.chunk02153) (.one 2154 Outputs.chunk02154)) (.one 2155 Outputs.chunk02155)) (.fork 2157 (.fork 2156
    (.one 2156 Outputs.chunk02156) (.one 2157 Outputs.chunk02157)) (.one 2158 Outputs.chunk02158))) (.fork 2161
    (.fork 2160 (.fork 2159 (.one 2159 Outputs.chunk02159) (.one 2160 Outputs.chunk02160)) (.one 2161
    Outputs.chunk02161)) (.fork 2163 (.fork 2162 (.one 2162 Outputs.chunk02162) (.one 2163 Outputs.chunk02163))
    (.one 2164 Outputs.chunk02164)))) (.fork 2170 (.fork 2167 (.fork 2166 (.fork 2165 (.one 2165 Outputs.chunk02165)
    (.one 2166 Outputs.chunk02166)) (.one 2167 Outputs.chunk02167)) (.fork 2169 (.fork 2168 (.one 2168
    Outputs.chunk02168) (.one 2169 Outputs.chunk02169)) (.one 2170 Outputs.chunk02170))) (.fork 2173 (.fork 2172
    (.fork 2171 (.one 2171 Outputs.chunk02171) (.one 2172 Outputs.chunk02172)) (.one 2173 Outputs.chunk02173))
    (.fork 2174 (.one 2174 Outputs.chunk02174) (.one 2175 Outputs.chunk02175))))))))
  cstart := ChunkTree.get (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 8 CopyStarts.chunk00008))
  copy := ChunkTree.get (.fork 42 (.fork 30 (.fork 24 (.fork 21 (.fork 20 (.fork 19 (.one 19 Copies.chunk00019)
    (.one 20 Copies.chunk00020)) (.one 21 Copies.chunk00021)) (.fork 23 (.fork 22 (.one 22 Copies.chunk00022)
    (.one 23 Copies.chunk00023)) (.one 24 Copies.chunk00024))) (.fork 27 (.fork 26 (.fork 25 (.one 25
    Copies.chunk00025) (.one 26 Copies.chunk00026)) (.one 27 Copies.chunk00027)) (.fork 29 (.fork 28 (.one 28
    Copies.chunk00028) (.one 29 Copies.chunk00029)) (.one 30 Copies.chunk00030)))) (.fork 37 (.fork 34 (.fork 33
    (.fork 31 (.one 31 Copies.chunk00031) (.one 33 Copies.chunk00033)) (.one 34 Copies.chunk00034)) (.fork 36
    (.fork 35 (.one 35 Copies.chunk00035) (.one 36 Copies.chunk00036)) (.one 37 Copies.chunk00037))) (.fork 40
    (.fork 39 (.fork 38 (.one 38 Copies.chunk00038) (.one 39 Copies.chunk00039)) (.one 40 Copies.chunk00040))
    (.fork 41 (.one 41 Copies.chunk00041) (.one 42 Copies.chunk00042))))) (.fork 54 (.fork 48 (.fork 45 (.fork 44
    (.fork 43 (.one 43 Copies.chunk00043) (.one 44 Copies.chunk00044)) (.one 45 Copies.chunk00045)) (.fork 47
    (.fork 46 (.one 46 Copies.chunk00046) (.one 47 Copies.chunk00047)) (.one 48 Copies.chunk00048))) (.fork 51
    (.fork 50 (.fork 49 (.one 49 Copies.chunk00049) (.one 50 Copies.chunk00050)) (.one 51 Copies.chunk00051))
    (.fork 53 (.fork 52 (.one 52 Copies.chunk00052) (.one 53 Copies.chunk00053)) (.one 54 Copies.chunk00054))))
    (.fork 60 (.fork 57 (.fork 56 (.fork 55 (.one 55 Copies.chunk00055) (.one 56 Copies.chunk00056)) (.one 57
    Copies.chunk00057)) (.fork 59 (.fork 58 (.one 58 Copies.chunk00058) (.one 59 Copies.chunk00059)) (.one 60
    Copies.chunk00060))) (.fork 63 (.fork 62 (.fork 61 (.one 61 Copies.chunk00061) (.one 62 Copies.chunk00062))
    (.one 63 Copies.chunk00063)) (.fork 64 (.one 64 Copies.chunk00064) (.one 65 Copies.chunk00065))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 16384 to 16391. -/
theorem rows000 : run test 16384 8 = true := by decide +kernel
/-- Rows 16392 to 16399. -/
theorem rows001 : run test 16392 8 = true := by decide +kernel
/-- Rows 16400 to 16407. -/
theorem rows002 : run test 16400 8 = true := by decide +kernel
/-- Rows 16408 to 16415. -/
theorem rows003 : run test 16408 8 = true := by decide +kernel
/-- Rows 16416 to 16423. -/
theorem rows004 : run test 16416 8 = true := by decide +kernel
/-- Rows 16424 to 16431. -/
theorem rows005 : run test 16424 8 = true := by decide +kernel
/-- Rows 16432 to 16439. -/
theorem rows006 : run test 16432 8 = true := by decide +kernel
/-- Rows 16440 to 16447. -/
theorem rows007 : run test 16440 8 = true := by decide +kernel
/-- Rows 16448 to 16455. -/
theorem rows008 : run test 16448 8 = true := by decide +kernel
/-- Rows 16456 to 16463. -/
theorem rows009 : run test 16456 8 = true := by decide +kernel
/-- Rows 16464 to 16471. -/
theorem rows010 : run test 16464 8 = true := by decide +kernel
/-- Rows 16472 to 16479. -/
theorem rows011 : run test 16472 8 = true := by decide +kernel
/-- Rows 16480 to 16487. -/
theorem rows012 : run test 16480 8 = true := by decide +kernel
/-- Rows 16488 to 16495. -/
theorem rows013 : run test 16488 8 = true := by decide +kernel
/-- Rows 16496 to 16503. -/
theorem rows014 : run test 16496 8 = true := by decide +kernel
/-- Rows 16504 to 16511. -/
theorem rows015 : run test 16504 8 = true := by decide +kernel
/-- Rows 16512 to 16519. -/
theorem rows016 : run test 16512 8 = true := by decide +kernel
/-- Rows 16520 to 16527. -/
theorem rows017 : run test 16520 8 = true := by decide +kernel
/-- Rows 16528 to 16535. -/
theorem rows018 : run test 16528 8 = true := by decide +kernel
/-- Rows 16536 to 16543. -/
theorem rows019 : run test 16536 8 = true := by decide +kernel
/-- Rows 16544 to 16551. -/
theorem rows020 : run test 16544 8 = true := by decide +kernel
/-- Rows 16552 to 16559. -/
theorem rows021 : run test 16552 8 = true := by decide +kernel
/-- Rows 16560 to 16567. -/
theorem rows022 : run test 16560 8 = true := by decide +kernel
/-- Rows 16568 to 16575. -/
theorem rows023 : run test 16568 8 = true := by decide +kernel
/-- Rows 16576 to 16583. -/
theorem rows024 : run test 16576 8 = true := by decide +kernel
/-- Rows 16584 to 16591. -/
theorem rows025 : run test 16584 8 = true := by decide +kernel
/-- Rows 16592 to 16599. -/
theorem rows026 : run test 16592 8 = true := by decide +kernel
/-- Rows 16600 to 16607. -/
theorem rows027 : run test 16600 8 = true := by decide +kernel
/-- Rows 16608 to 16615. -/
theorem rows028 : run test 16608 8 = true := by decide +kernel
/-- Rows 16616 to 16623. -/
theorem rows029 : run test 16616 8 = true := by decide +kernel
/-- Rows 16624 to 16631. -/
theorem rows030 : run test 16624 8 = true := by decide +kernel
/-- Rows 16632 to 16639. -/
theorem rows031 : run test 16632 8 = true := by decide +kernel
/-- Rows 16640 to 16647. -/
theorem rows032 : run test 16640 8 = true := by decide +kernel
/-- Rows 16648 to 16655. -/
theorem rows033 : run test 16648 8 = true := by decide +kernel
/-- Rows 16656 to 16663. -/
theorem rows034 : run test 16656 8 = true := by decide +kernel
/-- Rows 16664 to 16671. -/
theorem rows035 : run test 16664 8 = true := by decide +kernel
/-- Rows 16672 to 16679. -/
theorem rows036 : run test 16672 8 = true := by decide +kernel
/-- Rows 16680 to 16687. -/
theorem rows037 : run test 16680 8 = true := by decide +kernel
/-- Rows 16688 to 16695. -/
theorem rows038 : run test 16688 8 = true := by decide +kernel
/-- Rows 16696 to 16703. -/
theorem rows039 : run test 16696 8 = true := by decide +kernel
/-- Rows 16704 to 16711. -/
theorem rows040 : run test 16704 8 = true := by decide +kernel
/-- Rows 16712 to 16719. -/
theorem rows041 : run test 16712 8 = true := by decide +kernel
/-- Rows 16720 to 16727. -/
theorem rows042 : run test 16720 8 = true := by decide +kernel
/-- Rows 16728 to 16735. -/
theorem rows043 : run test 16728 8 = true := by decide +kernel
/-- Rows 16736 to 16743. -/
theorem rows044 : run test 16736 8 = true := by decide +kernel
/-- Rows 16744 to 16751. -/
theorem rows045 : run test 16744 8 = true := by decide +kernel
/-- Rows 16752 to 16759. -/
theorem rows046 : run test 16752 8 = true := by decide +kernel
/-- Rows 16760 to 16767. -/
theorem rows047 : run test 16760 8 = true := by decide +kernel
/-- Rows 16768 to 16775. -/
theorem rows048 : run test 16768 8 = true := by decide +kernel
/-- Rows 16776 to 16783. -/
theorem rows049 : run test 16776 8 = true := by decide +kernel
/-- Rows 16784 to 16791. -/
theorem rows050 : run test 16784 8 = true := by decide +kernel
/-- Rows 16792 to 16799. -/
theorem rows051 : run test 16792 8 = true := by decide +kernel
/-- Rows 16800 to 16807. -/
theorem rows052 : run test 16800 8 = true := by decide +kernel
/-- Rows 16808 to 16815. -/
theorem rows053 : run test 16808 8 = true := by decide +kernel
/-- Rows 16816 to 16823. -/
theorem rows054 : run test 16816 8 = true := by decide +kernel
/-- Rows 16824 to 16831. -/
theorem rows055 : run test 16824 8 = true := by decide +kernel
/-- Rows 16832 to 16839. -/
theorem rows056 : run test 16832 8 = true := by decide +kernel
/-- Rows 16840 to 16847. -/
theorem rows057 : run test 16840 8 = true := by decide +kernel
/-- Rows 16848 to 16855. -/
theorem rows058 : run test 16848 8 = true := by decide +kernel
/-- Rows 16856 to 16863. -/
theorem rows059 : run test 16856 8 = true := by decide +kernel
/-- Rows 16864 to 16871. -/
theorem rows060 : run test 16864 8 = true := by decide +kernel
/-- Rows 16872 to 16879. -/
theorem rows061 : run test 16872 8 = true := by decide +kernel
/-- Rows 16880 to 16887. -/
theorem rows062 : run test 16880 8 = true := by decide +kernel
/-- Rows 16888 to 16895. -/
theorem rows063 : run test 16888 8 = true := by decide +kernel
/-- Rows 16896 to 16903. -/
theorem rows064 : run test 16896 8 = true := by decide +kernel
/-- Rows 16904 to 16911. -/
theorem rows065 : run test 16904 8 = true := by decide +kernel
/-- Rows 16912 to 16919. -/
theorem rows066 : run test 16912 8 = true := by decide +kernel
/-- Rows 16920 to 16927. -/
theorem rows067 : run test 16920 8 = true := by decide +kernel
/-- Rows 16928 to 16935. -/
theorem rows068 : run test 16928 8 = true := by decide +kernel
/-- Rows 16936 to 16943. -/
theorem rows069 : run test 16936 8 = true := by decide +kernel
/-- Rows 16944 to 16951. -/
theorem rows070 : run test 16944 8 = true := by decide +kernel
/-- Rows 16952 to 16959. -/
theorem rows071 : run test 16952 8 = true := by decide +kernel
/-- Rows 16960 to 16967. -/
theorem rows072 : run test 16960 8 = true := by decide +kernel
/-- Rows 16968 to 16975. -/
theorem rows073 : run test 16968 8 = true := by decide +kernel
/-- Rows 16976 to 16983. -/
theorem rows074 : run test 16976 8 = true := by decide +kernel
/-- Rows 16984 to 16991. -/
theorem rows075 : run test 16984 8 = true := by decide +kernel
/-- Rows 16992 to 16999. -/
theorem rows076 : run test 16992 8 = true := by decide +kernel
/-- Rows 17000 to 17007. -/
theorem rows077 : run test 17000 8 = true := by decide +kernel
/-- Rows 17008 to 17015. -/
theorem rows078 : run test 17008 8 = true := by decide +kernel
/-- Rows 17016 to 17023. -/
theorem rows079 : run test 17016 8 = true := by decide +kernel
/-- Rows 17024 to 17031. -/
theorem rows080 : run test 17024 8 = true := by decide +kernel
/-- Rows 17032 to 17039. -/
theorem rows081 : run test 17032 8 = true := by decide +kernel
/-- Rows 17040 to 17047. -/
theorem rows082 : run test 17040 8 = true := by decide +kernel
/-- Rows 17048 to 17055. -/
theorem rows083 : run test 17048 8 = true := by decide +kernel
/-- Rows 17056 to 17063. -/
theorem rows084 : run test 17056 8 = true := by decide +kernel
/-- Rows 17064 to 17071. -/
theorem rows085 : run test 17064 8 = true := by decide +kernel
/-- Rows 17072 to 17079. -/
theorem rows086 : run test 17072 8 = true := by decide +kernel
/-- Rows 17080 to 17087. -/
theorem rows087 : run test 17080 8 = true := by decide +kernel
/-- Rows 17088 to 17095. -/
theorem rows088 : run test 17088 8 = true := by decide +kernel
/-- Rows 17096 to 17103. -/
theorem rows089 : run test 17096 8 = true := by decide +kernel
/-- Rows 17104 to 17111. -/
theorem rows090 : run test 17104 8 = true := by decide +kernel
/-- Rows 17112 to 17119. -/
theorem rows091 : run test 17112 8 = true := by decide +kernel
/-- Rows 17120 to 17127. -/
theorem rows092 : run test 17120 8 = true := by decide +kernel
/-- Rows 17128 to 17135. -/
theorem rows093 : run test 17128 8 = true := by decide +kernel
/-- Rows 17136 to 17143. -/
theorem rows094 : run test 17136 8 = true := by decide +kernel
/-- Rows 17144 to 17151. -/
theorem rows095 : run test 17144 8 = true := by decide +kernel
/-- Rows 17152 to 17159. -/
theorem rows096 : run test 17152 8 = true := by decide +kernel
/-- Rows 17160 to 17167. -/
theorem rows097 : run test 17160 8 = true := by decide +kernel
/-- Rows 17168 to 17175. -/
theorem rows098 : run test 17168 8 = true := by decide +kernel
/-- Rows 17176 to 17183. -/
theorem rows099 : run test 17176 8 = true := by decide +kernel
/-- Rows 17184 to 17191. -/
theorem rows100 : run test 17184 8 = true := by decide +kernel
/-- Rows 17192 to 17199. -/
theorem rows101 : run test 17192 8 = true := by decide +kernel
/-- Rows 17200 to 17207. -/
theorem rows102 : run test 17200 8 = true := by decide +kernel
/-- Rows 17208 to 17215. -/
theorem rows103 : run test 17208 8 = true := by decide +kernel
/-- Rows 17216 to 17223. -/
theorem rows104 : run test 17216 8 = true := by decide +kernel
/-- Rows 17224 to 17231. -/
theorem rows105 : run test 17224 8 = true := by decide +kernel
/-- Rows 17232 to 17239. -/
theorem rows106 : run test 17232 8 = true := by decide +kernel
/-- Rows 17240 to 17247. -/
theorem rows107 : run test 17240 8 = true := by decide +kernel
/-- Rows 17248 to 17255. -/
theorem rows108 : run test 17248 8 = true := by decide +kernel
/-- Rows 17256 to 17263. -/
theorem rows109 : run test 17256 8 = true := by decide +kernel
/-- Rows 17264 to 17271. -/
theorem rows110 : run test 17264 8 = true := by decide +kernel
/-- Rows 17272 to 17279. -/
theorem rows111 : run test 17272 8 = true := by decide +kernel
/-- Rows 17280 to 17287. -/
theorem rows112 : run test 17280 8 = true := by decide +kernel
/-- Rows 17288 to 17295. -/
theorem rows113 : run test 17288 8 = true := by decide +kernel
/-- Rows 17296 to 17303. -/
theorem rows114 : run test 17296 8 = true := by decide +kernel
/-- Rows 17304 to 17311. -/
theorem rows115 : run test 17304 8 = true := by decide +kernel
/-- Rows 17312 to 17319. -/
theorem rows116 : run test 17312 8 = true := by decide +kernel
/-- Rows 17320 to 17327. -/
theorem rows117 : run test 17320 8 = true := by decide +kernel
/-- Rows 17328 to 17335. -/
theorem rows118 : run test 17328 8 = true := by decide +kernel
/-- Rows 17336 to 17343. -/
theorem rows119 : run test 17336 8 = true := by decide +kernel
/-- Rows 17344 to 17351. -/
theorem rows120 : run test 17344 8 = true := by decide +kernel
/-- Rows 17352 to 17359. -/
theorem rows121 : run test 17352 8 = true := by decide +kernel
/-- Rows 17360 to 17367. -/
theorem rows122 : run test 17360 8 = true := by decide +kernel
/-- Rows 17368 to 17375. -/
theorem rows123 : run test 17368 8 = true := by decide +kernel
/-- Rows 17376 to 17383. -/
theorem rows124 : run test 17376 8 = true := by decide +kernel
/-- Rows 17384 to 17391. -/
theorem rows125 : run test 17384 8 = true := by decide +kernel
/-- Rows 17392 to 17399. -/
theorem rows126 : run test 17392 8 = true := by decide +kernel
/-- Rows 17400 to 17407. -/
theorem rows127 : run test 17400 8 = true := by decide +kernel

/-- Rows 16384 to 16511 pass. -/
theorem upto0016 : Upto test 16384 128 :=
  Upto.nil (p := test) (a := 16384) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 16384 to 16639 pass. -/
theorem upto0032 : Upto test 16384 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 16384 to 16767 pass. -/
theorem upto0048 : Upto test 16384 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 16384 to 16895 pass. -/
theorem upto0064 : Upto test 16384 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 16384 to 17023 pass. -/
theorem upto0080 : Upto test 16384 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 16384 to 17151 pass. -/
theorem upto0096 : Upto test 16384 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 16384 to 17279 pass. -/
theorem upto0112 : Upto test 16384 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 16384 to 17407 pass. -/
theorem rows : Upto test 16384 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part016
