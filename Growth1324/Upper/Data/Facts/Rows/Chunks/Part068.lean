import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part038
import Growth1324.Upper.Data.Rows.Outputs.Part039

/-! Rows 69632 to 70655 of the row test, window 68 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part068` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part068
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[3,4,65,66,67,68,69,271,272,273,274,275],[68],[0,8,33,34],[126,127,
    2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,
    2106,2107,2108,2109,2110,2111,2112,2113,2114,2115,2116,2117,2118,2119,2120,2121,2122,2123,2124,2125,2126,2127,
    2128,2129,2130,2131,2132,2133,2134,2135,2136,2137,2138,2139,2140,2141,2142,2143,2144,2145,2146,2147,2148,2149,
    2150,2151,2152,2153,2154,2155,2156,2157,2158,2159,2160,2161,2162,2163,2164,2165,2166,2167,2168,2169,2170,2171,
    2172,2173,2174,2175,2176,2177,2178,2179,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,2226,2227,2228,3037,
    3038,3039,3040,3041,3042,3043,3044,3045,3046,3047,3048,3049,3050,3051,3052,3053],[0,8,34],[65,66,67,68,69,70,71,
    72,73,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,244,245,246,247,248,249],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 68 (.fork 65 (.fork 4 (.fork 3 (.one 3 Edges.chunk00003) (.one 4 Edges.chunk00004))
    (.one 65 Edges.chunk00065)) (.fork 67 (.fork 66 (.one 66 Edges.chunk00066) (.one 67 Edges.chunk00067)) (.one 68
    Edges.chunk00068))) (.fork 272 (.fork 271 (.fork 69 (.one 69 Edges.chunk00069) (.one 271 Edges.chunk00271))
    (.one 272 Edges.chunk00272)) (.fork 274 (.fork 273 (.one 273 Edges.chunk00273) (.one 274 Edges.chunk00274))
    (.one 275 Edges.chunk00275))))
  gauge := ChunkTree.get (.one 68 Gauges.chunk00068)
  start := ChunkTree.get (.fork 8 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 8 OutputStarts.chunk00008))
    (.fork 33 (.one 33 OutputStarts.chunk00033) (.one 34 OutputStarts.chunk00034)))
  out := ChunkTree.get (.fork 2145 (.fork 2113 (.fork 2097 (.fork 2089 (.fork 2085 (.fork 127 (.fork 126 (.one 126
    Outputs.chunk00126) (.one 127 Outputs.chunk00127)) (.fork 2084 (.one 2084 Outputs.chunk02084) (.one 2085
    Outputs.chunk02085))) (.fork 2087 (.fork 2086 (.one 2086 Outputs.chunk02086) (.one 2087 Outputs.chunk02087))
    (.fork 2088 (.one 2088 Outputs.chunk02088) (.one 2089 Outputs.chunk02089)))) (.fork 2093 (.fork 2091 (.fork 2090
    (.one 2090 Outputs.chunk02090) (.one 2091 Outputs.chunk02091)) (.fork 2092 (.one 2092 Outputs.chunk02092)
    (.one 2093 Outputs.chunk02093))) (.fork 2095 (.fork 2094 (.one 2094 Outputs.chunk02094) (.one 2095
    Outputs.chunk02095)) (.fork 2096 (.one 2096 Outputs.chunk02096) (.one 2097 Outputs.chunk02097))))) (.fork 2105
    (.fork 2101 (.fork 2099 (.fork 2098 (.one 2098 Outputs.chunk02098) (.one 2099 Outputs.chunk02099)) (.fork 2100
    (.one 2100 Outputs.chunk02100) (.one 2101 Outputs.chunk02101))) (.fork 2103 (.fork 2102 (.one 2102
    Outputs.chunk02102) (.one 2103 Outputs.chunk02103)) (.fork 2104 (.one 2104 Outputs.chunk02104) (.one 2105
    Outputs.chunk02105)))) (.fork 2109 (.fork 2107 (.fork 2106 (.one 2106 Outputs.chunk02106) (.one 2107
    Outputs.chunk02107)) (.fork 2108 (.one 2108 Outputs.chunk02108) (.one 2109 Outputs.chunk02109))) (.fork 2111
    (.fork 2110 (.one 2110 Outputs.chunk02110) (.one 2111 Outputs.chunk02111)) (.fork 2112 (.one 2112
    Outputs.chunk02112) (.one 2113 Outputs.chunk02113)))))) (.fork 2129 (.fork 2121 (.fork 2117 (.fork 2115
    (.fork 2114 (.one 2114 Outputs.chunk02114) (.one 2115 Outputs.chunk02115)) (.fork 2116 (.one 2116
    Outputs.chunk02116) (.one 2117 Outputs.chunk02117))) (.fork 2119 (.fork 2118 (.one 2118 Outputs.chunk02118)
    (.one 2119 Outputs.chunk02119)) (.fork 2120 (.one 2120 Outputs.chunk02120) (.one 2121 Outputs.chunk02121))))
    (.fork 2125 (.fork 2123 (.fork 2122 (.one 2122 Outputs.chunk02122) (.one 2123 Outputs.chunk02123)) (.fork 2124
    (.one 2124 Outputs.chunk02124) (.one 2125 Outputs.chunk02125))) (.fork 2127 (.fork 2126 (.one 2126
    Outputs.chunk02126) (.one 2127 Outputs.chunk02127)) (.fork 2128 (.one 2128 Outputs.chunk02128) (.one 2129
    Outputs.chunk02129))))) (.fork 2137 (.fork 2133 (.fork 2131 (.fork 2130 (.one 2130 Outputs.chunk02130) (.one 2131
    Outputs.chunk02131)) (.fork 2132 (.one 2132 Outputs.chunk02132) (.one 2133 Outputs.chunk02133))) (.fork 2135
    (.fork 2134 (.one 2134 Outputs.chunk02134) (.one 2135 Outputs.chunk02135)) (.fork 2136 (.one 2136
    Outputs.chunk02136) (.one 2137 Outputs.chunk02137)))) (.fork 2141 (.fork 2139 (.fork 2138 (.one 2138
    Outputs.chunk02138) (.one 2139 Outputs.chunk02139)) (.fork 2140 (.one 2140 Outputs.chunk02140) (.one 2141
    Outputs.chunk02141))) (.fork 2143 (.fork 2142 (.one 2142 Outputs.chunk02142) (.one 2143 Outputs.chunk02143))
    (.fork 2144 (.one 2144 Outputs.chunk02144) (.one 2145 Outputs.chunk02145))))))) (.fork 2177 (.fork 2161
    (.fork 2153 (.fork 2149 (.fork 2147 (.fork 2146 (.one 2146 Outputs.chunk02146) (.one 2147 Outputs.chunk02147))
    (.fork 2148 (.one 2148 Outputs.chunk02148) (.one 2149 Outputs.chunk02149))) (.fork 2151 (.fork 2150 (.one 2150
    Outputs.chunk02150) (.one 2151 Outputs.chunk02151)) (.fork 2152 (.one 2152 Outputs.chunk02152) (.one 2153
    Outputs.chunk02153)))) (.fork 2157 (.fork 2155 (.fork 2154 (.one 2154 Outputs.chunk02154) (.one 2155
    Outputs.chunk02155)) (.fork 2156 (.one 2156 Outputs.chunk02156) (.one 2157 Outputs.chunk02157))) (.fork 2159
    (.fork 2158 (.one 2158 Outputs.chunk02158) (.one 2159 Outputs.chunk02159)) (.fork 2160 (.one 2160
    Outputs.chunk02160) (.one 2161 Outputs.chunk02161))))) (.fork 2169 (.fork 2165 (.fork 2163 (.fork 2162 (.one 2162
    Outputs.chunk02162) (.one 2163 Outputs.chunk02163)) (.fork 2164 (.one 2164 Outputs.chunk02164) (.one 2165
    Outputs.chunk02165))) (.fork 2167 (.fork 2166 (.one 2166 Outputs.chunk02166) (.one 2167 Outputs.chunk02167))
    (.fork 2168 (.one 2168 Outputs.chunk02168) (.one 2169 Outputs.chunk02169)))) (.fork 2173 (.fork 2171 (.fork 2170
    (.one 2170 Outputs.chunk02170) (.one 2171 Outputs.chunk02171)) (.fork 2172 (.one 2172 Outputs.chunk02172)
    (.one 2173 Outputs.chunk02173))) (.fork 2175 (.fork 2174 (.one 2174 Outputs.chunk02174) (.one 2175
    Outputs.chunk02175)) (.fork 2176 (.one 2176 Outputs.chunk02176) (.one 2177 Outputs.chunk02177)))))) (.fork 3037
    (.fork 2221 (.fork 2217 (.fork 2179 (.fork 2178 (.one 2178 Outputs.chunk02178) (.one 2179 Outputs.chunk02179))
    (.fork 2216 (.one 2216 Outputs.chunk02216) (.one 2217 Outputs.chunk02217))) (.fork 2219 (.fork 2218 (.one 2218
    Outputs.chunk02218) (.one 2219 Outputs.chunk02219)) (.fork 2220 (.one 2220 Outputs.chunk02220) (.one 2221
    Outputs.chunk02221)))) (.fork 2225 (.fork 2223 (.fork 2222 (.one 2222 Outputs.chunk02222) (.one 2223
    Outputs.chunk02223)) (.fork 2224 (.one 2224 Outputs.chunk02224) (.one 2225 Outputs.chunk02225))) (.fork 2227
    (.fork 2226 (.one 2226 Outputs.chunk02226) (.one 2227 Outputs.chunk02227)) (.fork 2228 (.one 2228
    Outputs.chunk02228) (.one 3037 Outputs.chunk03037))))) (.fork 3045 (.fork 3041 (.fork 3039 (.fork 3038 (.one 3038
    Outputs.chunk03038) (.one 3039 Outputs.chunk03039)) (.fork 3040 (.one 3040 Outputs.chunk03040) (.one 3041
    Outputs.chunk03041))) (.fork 3043 (.fork 3042 (.one 3042 Outputs.chunk03042) (.one 3043 Outputs.chunk03043))
    (.fork 3044 (.one 3044 Outputs.chunk03044) (.one 3045 Outputs.chunk03045)))) (.fork 3049 (.fork 3047 (.fork 3046
    (.one 3046 Outputs.chunk03046) (.one 3047 Outputs.chunk03047)) (.fork 3048 (.one 3048 Outputs.chunk03048)
    (.one 3049 Outputs.chunk03049))) (.fork 3051 (.fork 3050 (.one 3050 Outputs.chunk03050) (.one 3051
    Outputs.chunk03051)) (.fork 3052 (.one 3052 Outputs.chunk03052) (.one 3053 Outputs.chunk03053))))))))
  cstart := ChunkTree.get (.fork 8 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 8 CopyStarts.chunk00008)) (.one 34
    CopyStarts.chunk00034))
  copy := ChunkTree.get (.fork 228 (.fork 72 (.fork 68 (.fork 66 (.fork 65 (.one 65 Copies.chunk00065) (.one 66
    Copies.chunk00066)) (.fork 67 (.one 67 Copies.chunk00067) (.one 68 Copies.chunk00068))) (.fork 70 (.fork 69
    (.one 69 Copies.chunk00069) (.one 70 Copies.chunk00070)) (.fork 71 (.one 71 Copies.chunk00071) (.one 72
    Copies.chunk00072)))) (.fork 225 (.fork 223 (.fork 73 (.one 73 Copies.chunk00073) (.one 223 Copies.chunk00223))
    (.fork 224 (.one 224 Copies.chunk00224) (.one 225 Copies.chunk00225))) (.fork 227 (.fork 226 (.one 226
    Copies.chunk00226) (.one 227 Copies.chunk00227)) (.one 228 Copies.chunk00228)))) (.fork 236 (.fork 232 (.fork 230
    (.fork 229 (.one 229 Copies.chunk00229) (.one 230 Copies.chunk00230)) (.fork 231 (.one 231 Copies.chunk00231)
    (.one 232 Copies.chunk00232))) (.fork 234 (.fork 233 (.one 233 Copies.chunk00233) (.one 234 Copies.chunk00234))
    (.fork 235 (.one 235 Copies.chunk00235) (.one 236 Copies.chunk00236)))) (.fork 246 (.fork 244 (.fork 237
    (.one 237 Copies.chunk00237) (.one 244 Copies.chunk00244)) (.fork 245 (.one 245 Copies.chunk00245) (.one 246
    Copies.chunk00246))) (.fork 248 (.fork 247 (.one 247 Copies.chunk00247) (.one 248 Copies.chunk00248)) (.one 249
    Copies.chunk00249)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 69632 to 69639. -/
theorem rows000 : run test 69632 8 = true := by decide +kernel
/-- Rows 69640 to 69647. -/
theorem rows001 : run test 69640 8 = true := by decide +kernel
/-- Rows 69648 to 69655. -/
theorem rows002 : run test 69648 8 = true := by decide +kernel
/-- Rows 69656 to 69663. -/
theorem rows003 : run test 69656 8 = true := by decide +kernel
/-- Rows 69664 to 69671. -/
theorem rows004 : run test 69664 8 = true := by decide +kernel
/-- Rows 69672 to 69679. -/
theorem rows005 : run test 69672 8 = true := by decide +kernel
/-- Rows 69680 to 69687. -/
theorem rows006 : run test 69680 8 = true := by decide +kernel
/-- Rows 69688 to 69695. -/
theorem rows007 : run test 69688 8 = true := by decide +kernel
/-- Rows 69696 to 69703. -/
theorem rows008 : run test 69696 8 = true := by decide +kernel
/-- Rows 69704 to 69711. -/
theorem rows009 : run test 69704 8 = true := by decide +kernel
/-- Rows 69712 to 69719. -/
theorem rows010 : run test 69712 8 = true := by decide +kernel
/-- Rows 69720 to 69727. -/
theorem rows011 : run test 69720 8 = true := by decide +kernel
/-- Rows 69728 to 69735. -/
theorem rows012 : run test 69728 8 = true := by decide +kernel
/-- Rows 69736 to 69743. -/
theorem rows013 : run test 69736 8 = true := by decide +kernel
/-- Rows 69744 to 69751. -/
theorem rows014 : run test 69744 8 = true := by decide +kernel
/-- Rows 69752 to 69759. -/
theorem rows015 : run test 69752 8 = true := by decide +kernel
/-- Rows 69760 to 69767. -/
theorem rows016 : run test 69760 8 = true := by decide +kernel
/-- Rows 69768 to 69775. -/
theorem rows017 : run test 69768 8 = true := by decide +kernel
/-- Rows 69776 to 69783. -/
theorem rows018 : run test 69776 8 = true := by decide +kernel
/-- Rows 69784 to 69791. -/
theorem rows019 : run test 69784 8 = true := by decide +kernel
/-- Rows 69792 to 69799. -/
theorem rows020 : run test 69792 8 = true := by decide +kernel
/-- Rows 69800 to 69807. -/
theorem rows021 : run test 69800 8 = true := by decide +kernel
/-- Rows 69808 to 69815. -/
theorem rows022 : run test 69808 8 = true := by decide +kernel
/-- Rows 69816 to 69823. -/
theorem rows023 : run test 69816 8 = true := by decide +kernel
/-- Rows 69824 to 69831. -/
theorem rows024 : run test 69824 8 = true := by decide +kernel
/-- Rows 69832 to 69839. -/
theorem rows025 : run test 69832 8 = true := by decide +kernel
/-- Rows 69840 to 69847. -/
theorem rows026 : run test 69840 8 = true := by decide +kernel
/-- Rows 69848 to 69855. -/
theorem rows027 : run test 69848 8 = true := by decide +kernel
/-- Rows 69856 to 69863. -/
theorem rows028 : run test 69856 8 = true := by decide +kernel
/-- Rows 69864 to 69871. -/
theorem rows029 : run test 69864 8 = true := by decide +kernel
/-- Rows 69872 to 69879. -/
theorem rows030 : run test 69872 8 = true := by decide +kernel
/-- Rows 69880 to 69887. -/
theorem rows031 : run test 69880 8 = true := by decide +kernel
/-- Rows 69888 to 69895. -/
theorem rows032 : run test 69888 8 = true := by decide +kernel
/-- Rows 69896 to 69903. -/
theorem rows033 : run test 69896 8 = true := by decide +kernel
/-- Rows 69904 to 69911. -/
theorem rows034 : run test 69904 8 = true := by decide +kernel
/-- Rows 69912 to 69919. -/
theorem rows035 : run test 69912 8 = true := by decide +kernel
/-- Rows 69920 to 69927. -/
theorem rows036 : run test 69920 8 = true := by decide +kernel
/-- Rows 69928 to 69935. -/
theorem rows037 : run test 69928 8 = true := by decide +kernel
/-- Rows 69936 to 69943. -/
theorem rows038 : run test 69936 8 = true := by decide +kernel
/-- Rows 69944 to 69951. -/
theorem rows039 : run test 69944 8 = true := by decide +kernel
/-- Rows 69952 to 69959. -/
theorem rows040 : run test 69952 8 = true := by decide +kernel
/-- Rows 69960 to 69967. -/
theorem rows041 : run test 69960 8 = true := by decide +kernel
/-- Rows 69968 to 69975. -/
theorem rows042 : run test 69968 8 = true := by decide +kernel
/-- Rows 69976 to 69983. -/
theorem rows043 : run test 69976 8 = true := by decide +kernel
/-- Rows 69984 to 69991. -/
theorem rows044 : run test 69984 8 = true := by decide +kernel
/-- Rows 69992 to 69999. -/
theorem rows045 : run test 69992 8 = true := by decide +kernel
/-- Rows 70000 to 70007. -/
theorem rows046 : run test 70000 8 = true := by decide +kernel
/-- Rows 70008 to 70015. -/
theorem rows047 : run test 70008 8 = true := by decide +kernel
/-- Rows 70016 to 70023. -/
theorem rows048 : run test 70016 8 = true := by decide +kernel
/-- Rows 70024 to 70031. -/
theorem rows049 : run test 70024 8 = true := by decide +kernel
/-- Rows 70032 to 70039. -/
theorem rows050 : run test 70032 8 = true := by decide +kernel
/-- Rows 70040 to 70047. -/
theorem rows051 : run test 70040 8 = true := by decide +kernel
/-- Rows 70048 to 70055. -/
theorem rows052 : run test 70048 8 = true := by decide +kernel
/-- Rows 70056 to 70063. -/
theorem rows053 : run test 70056 8 = true := by decide +kernel
/-- Rows 70064 to 70071. -/
theorem rows054 : run test 70064 8 = true := by decide +kernel
/-- Rows 70072 to 70079. -/
theorem rows055 : run test 70072 8 = true := by decide +kernel
/-- Rows 70080 to 70087. -/
theorem rows056 : run test 70080 8 = true := by decide +kernel
/-- Rows 70088 to 70095. -/
theorem rows057 : run test 70088 8 = true := by decide +kernel
/-- Rows 70096 to 70103. -/
theorem rows058 : run test 70096 8 = true := by decide +kernel
/-- Rows 70104 to 70111. -/
theorem rows059 : run test 70104 8 = true := by decide +kernel
/-- Rows 70112 to 70119. -/
theorem rows060 : run test 70112 8 = true := by decide +kernel
/-- Rows 70120 to 70127. -/
theorem rows061 : run test 70120 8 = true := by decide +kernel
/-- Rows 70128 to 70135. -/
theorem rows062 : run test 70128 8 = true := by decide +kernel
/-- Rows 70136 to 70143. -/
theorem rows063 : run test 70136 8 = true := by decide +kernel
/-- Rows 70144 to 70151. -/
theorem rows064 : run test 70144 8 = true := by decide +kernel
/-- Rows 70152 to 70159. -/
theorem rows065 : run test 70152 8 = true := by decide +kernel
/-- Rows 70160 to 70167. -/
theorem rows066 : run test 70160 8 = true := by decide +kernel
/-- Rows 70168 to 70175. -/
theorem rows067 : run test 70168 8 = true := by decide +kernel
/-- Rows 70176 to 70183. -/
theorem rows068 : run test 70176 8 = true := by decide +kernel
/-- Rows 70184 to 70191. -/
theorem rows069 : run test 70184 8 = true := by decide +kernel
/-- Rows 70192 to 70199. -/
theorem rows070 : run test 70192 8 = true := by decide +kernel
/-- Rows 70200 to 70207. -/
theorem rows071 : run test 70200 8 = true := by decide +kernel
/-- Rows 70208 to 70215. -/
theorem rows072 : run test 70208 8 = true := by decide +kernel
/-- Rows 70216 to 70223. -/
theorem rows073 : run test 70216 8 = true := by decide +kernel
/-- Rows 70224 to 70231. -/
theorem rows074 : run test 70224 8 = true := by decide +kernel
/-- Rows 70232 to 70239. -/
theorem rows075 : run test 70232 8 = true := by decide +kernel
/-- Rows 70240 to 70247. -/
theorem rows076 : run test 70240 8 = true := by decide +kernel
/-- Rows 70248 to 70255. -/
theorem rows077 : run test 70248 8 = true := by decide +kernel
/-- Rows 70256 to 70263. -/
theorem rows078 : run test 70256 8 = true := by decide +kernel
/-- Rows 70264 to 70271. -/
theorem rows079 : run test 70264 8 = true := by decide +kernel
/-- Rows 70272 to 70279. -/
theorem rows080 : run test 70272 8 = true := by decide +kernel
/-- Rows 70280 to 70287. -/
theorem rows081 : run test 70280 8 = true := by decide +kernel
/-- Rows 70288 to 70295. -/
theorem rows082 : run test 70288 8 = true := by decide +kernel
/-- Rows 70296 to 70303. -/
theorem rows083 : run test 70296 8 = true := by decide +kernel
/-- Rows 70304 to 70311. -/
theorem rows084 : run test 70304 8 = true := by decide +kernel
/-- Rows 70312 to 70319. -/
theorem rows085 : run test 70312 8 = true := by decide +kernel
/-- Rows 70320 to 70327. -/
theorem rows086 : run test 70320 8 = true := by decide +kernel
/-- Rows 70328 to 70335. -/
theorem rows087 : run test 70328 8 = true := by decide +kernel
/-- Rows 70336 to 70343. -/
theorem rows088 : run test 70336 8 = true := by decide +kernel
/-- Rows 70344 to 70351. -/
theorem rows089 : run test 70344 8 = true := by decide +kernel
/-- Rows 70352 to 70359. -/
theorem rows090 : run test 70352 8 = true := by decide +kernel
/-- Rows 70360 to 70367. -/
theorem rows091 : run test 70360 8 = true := by decide +kernel
/-- Rows 70368 to 70375. -/
theorem rows092 : run test 70368 8 = true := by decide +kernel
/-- Rows 70376 to 70383. -/
theorem rows093 : run test 70376 8 = true := by decide +kernel
/-- Rows 70384 to 70391. -/
theorem rows094 : run test 70384 8 = true := by decide +kernel
/-- Rows 70392 to 70399. -/
theorem rows095 : run test 70392 8 = true := by decide +kernel
/-- Rows 70400 to 70407. -/
theorem rows096 : run test 70400 8 = true := by decide +kernel
/-- Rows 70408 to 70415. -/
theorem rows097 : run test 70408 8 = true := by decide +kernel
/-- Rows 70416 to 70423. -/
theorem rows098 : run test 70416 8 = true := by decide +kernel
/-- Rows 70424 to 70431. -/
theorem rows099 : run test 70424 8 = true := by decide +kernel
/-- Rows 70432 to 70439. -/
theorem rows100 : run test 70432 8 = true := by decide +kernel
/-- Rows 70440 to 70447. -/
theorem rows101 : run test 70440 8 = true := by decide +kernel
/-- Rows 70448 to 70455. -/
theorem rows102 : run test 70448 8 = true := by decide +kernel
/-- Rows 70456 to 70463. -/
theorem rows103 : run test 70456 8 = true := by decide +kernel
/-- Rows 70464 to 70471. -/
theorem rows104 : run test 70464 8 = true := by decide +kernel
/-- Rows 70472 to 70479. -/
theorem rows105 : run test 70472 8 = true := by decide +kernel
/-- Rows 70480 to 70487. -/
theorem rows106 : run test 70480 8 = true := by decide +kernel
/-- Rows 70488 to 70495. -/
theorem rows107 : run test 70488 8 = true := by decide +kernel
/-- Rows 70496 to 70503. -/
theorem rows108 : run test 70496 8 = true := by decide +kernel
/-- Rows 70504 to 70511. -/
theorem rows109 : run test 70504 8 = true := by decide +kernel
/-- Rows 70512 to 70519. -/
theorem rows110 : run test 70512 8 = true := by decide +kernel
/-- Rows 70520 to 70527. -/
theorem rows111 : run test 70520 8 = true := by decide +kernel
/-- Rows 70528 to 70535. -/
theorem rows112 : run test 70528 8 = true := by decide +kernel
/-- Rows 70536 to 70543. -/
theorem rows113 : run test 70536 8 = true := by decide +kernel
/-- Rows 70544 to 70551. -/
theorem rows114 : run test 70544 8 = true := by decide +kernel
/-- Rows 70552 to 70559. -/
theorem rows115 : run test 70552 8 = true := by decide +kernel
/-- Rows 70560 to 70567. -/
theorem rows116 : run test 70560 8 = true := by decide +kernel
/-- Rows 70568 to 70575. -/
theorem rows117 : run test 70568 8 = true := by decide +kernel
/-- Rows 70576 to 70583. -/
theorem rows118 : run test 70576 8 = true := by decide +kernel
/-- Rows 70584 to 70591. -/
theorem rows119 : run test 70584 8 = true := by decide +kernel
/-- Rows 70592 to 70599. -/
theorem rows120 : run test 70592 8 = true := by decide +kernel
/-- Rows 70600 to 70607. -/
theorem rows121 : run test 70600 8 = true := by decide +kernel
/-- Rows 70608 to 70615. -/
theorem rows122 : run test 70608 8 = true := by decide +kernel
/-- Rows 70616 to 70623. -/
theorem rows123 : run test 70616 8 = true := by decide +kernel
/-- Rows 70624 to 70631. -/
theorem rows124 : run test 70624 8 = true := by decide +kernel
/-- Rows 70632 to 70639. -/
theorem rows125 : run test 70632 8 = true := by decide +kernel
/-- Rows 70640 to 70647. -/
theorem rows126 : run test 70640 8 = true := by decide +kernel
/-- Rows 70648 to 70655. -/
theorem rows127 : run test 70648 8 = true := by decide +kernel

/-- Rows 69632 to 69759 pass. -/
theorem upto0016 : Upto test 69632 128 :=
  Upto.nil (p := test) (a := 69632) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 69632 to 69887 pass. -/
theorem upto0032 : Upto test 69632 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 69632 to 70015 pass. -/
theorem upto0048 : Upto test 69632 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 69632 to 70143 pass. -/
theorem upto0064 : Upto test 69632 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 69632 to 70271 pass. -/
theorem upto0080 : Upto test 69632 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 69632 to 70399 pass. -/
theorem upto0096 : Upto test 69632 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 69632 to 70527 pass. -/
theorem upto0112 : Upto test 69632 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 69632 to 70655 pass. -/
theorem rows : Upto test 69632 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part068
