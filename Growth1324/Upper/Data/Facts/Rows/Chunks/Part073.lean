import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part039
import Growth1324.Upper.Data.Rows.Outputs.Part040

/-! Rows 74752 to 75775 of the row test, window 73 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part073` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part073
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[66,67,68,69,292,293,294,295],[73],[8,36,37],[2140,2141,2142,2143,
    2144,2145,2146,2147,2148,2149,2150,2151,2154,2156,2159,2160,2161,2162,2164,2165,2168,2169,2170,2172,2173,2174,
    2175,2176,2177,2178,2179,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,2196,
    2197,2198,2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,2211,2212,2213,2214,2215,2216,2217,2218,
    2219,2220,2221,2222,2223,2224,2225,2226,2227,2228,3117,3118,3119,3120,3121,3122,3123,3124,3125,3126,3127,3128,
    3129,3130,3131,3132,3133,3134,3135,3136,3137,3138,3139,3140,3141,3142,3143,3144,3145,3146,3147,3148,3149,3150,
    3151,3152,3153,3154,3155,3156,3157,3158,3159,3160,3161,3162,3163,3164,3165,3166,3167,3168,3169,3170,3171,3172,
    3173,3174,3175,3176,3177,3178,3179,3180,3181,3182,3183,3184,3185],[8,36,37],[233,234,235,236,237,238,239,240,241,
    242,243,244,245,246,247,248,249,250,251,252,253,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272],[0],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 69 (.fork 67 (.fork 66 (.one 66 Edges.chunk00066) (.one 67 Edges.chunk00067))
    (.fork 68 (.one 68 Edges.chunk00068) (.one 69 Edges.chunk00069))) (.fork 293 (.fork 292 (.one 292
    Edges.chunk00292) (.one 293 Edges.chunk00293)) (.fork 294 (.one 294 Edges.chunk00294) (.one 295
    Edges.chunk00295))))
  gauge := ChunkTree.get (.one 73 Gauges.chunk00073)
  start := ChunkTree.get (.fork 36 (.fork 8 (.one 8 OutputStarts.chunk00008) (.one 36 OutputStarts.chunk00036))
    (.one 37 OutputStarts.chunk00037))
  out := ChunkTree.get (.fork 2223 (.fork 2186 (.fork 2164 (.fork 2149 (.fork 2144 (.fork 2142 (.fork 2141
    (.fork 2140 (.one 2140 Outputs.chunk02140) (.one 2141 Outputs.chunk02141)) (.one 2142 Outputs.chunk02142))
    (.fork 2143 (.one 2143 Outputs.chunk02143) (.one 2144 Outputs.chunk02144))) (.fork 2147 (.fork 2146 (.fork 2145
    (.one 2145 Outputs.chunk02145) (.one 2146 Outputs.chunk02146)) (.one 2147 Outputs.chunk02147)) (.fork 2148
    (.one 2148 Outputs.chunk02148) (.one 2149 Outputs.chunk02149)))) (.fork 2159 (.fork 2154 (.fork 2151 (.fork 2150
    (.one 2150 Outputs.chunk02150) (.one 2151 Outputs.chunk02151)) (.one 2154 Outputs.chunk02154)) (.fork 2156
    (.one 2156 Outputs.chunk02156) (.one 2159 Outputs.chunk02159))) (.fork 2161 (.fork 2160 (.one 2160
    Outputs.chunk02160) (.one 2161 Outputs.chunk02161)) (.fork 2162 (.one 2162 Outputs.chunk02162) (.one 2164
    Outputs.chunk02164))))) (.fork 2177 (.fork 2172 (.fork 2169 (.fork 2168 (.fork 2165 (.one 2165
    Outputs.chunk02165) (.one 2168 Outputs.chunk02168)) (.one 2169 Outputs.chunk02169)) (.fork 2170 (.one 2170
    Outputs.chunk02170) (.one 2172 Outputs.chunk02172))) (.fork 2175 (.fork 2174 (.fork 2173 (.one 2173
    Outputs.chunk02173) (.one 2174 Outputs.chunk02174)) (.one 2175 Outputs.chunk02175)) (.fork 2176 (.one 2176
    Outputs.chunk02176) (.one 2177 Outputs.chunk02177)))) (.fork 2182 (.fork 2180 (.fork 2179 (.fork 2178 (.one 2178
    Outputs.chunk02178) (.one 2179 Outputs.chunk02179)) (.one 2180 Outputs.chunk02180)) (.fork 2181 (.one 2181
    Outputs.chunk02181) (.one 2182 Outputs.chunk02182))) (.fork 2184 (.fork 2183 (.one 2183 Outputs.chunk02183)
    (.one 2184 Outputs.chunk02184)) (.fork 2185 (.one 2185 Outputs.chunk02185) (.one 2186 Outputs.chunk02186))))))
    (.fork 2205 (.fork 2196 (.fork 2191 (.fork 2189 (.fork 2188 (.fork 2187 (.one 2187 Outputs.chunk02187) (.one 2188
    Outputs.chunk02188)) (.one 2189 Outputs.chunk02189)) (.fork 2190 (.one 2190 Outputs.chunk02190) (.one 2191
    Outputs.chunk02191))) (.fork 2194 (.fork 2193 (.fork 2192 (.one 2192 Outputs.chunk02192) (.one 2193
    Outputs.chunk02193)) (.one 2194 Outputs.chunk02194)) (.fork 2195 (.one 2195 Outputs.chunk02195) (.one 2196
    Outputs.chunk02196)))) (.fork 2201 (.fork 2199 (.fork 2198 (.fork 2197 (.one 2197 Outputs.chunk02197) (.one 2198
    Outputs.chunk02198)) (.one 2199 Outputs.chunk02199)) (.fork 2200 (.one 2200 Outputs.chunk02200) (.one 2201
    Outputs.chunk02201))) (.fork 2203 (.fork 2202 (.one 2202 Outputs.chunk02202) (.one 2203 Outputs.chunk02203))
    (.fork 2204 (.one 2204 Outputs.chunk02204) (.one 2205 Outputs.chunk02205))))) (.fork 2214 (.fork 2210 (.fork 2208
    (.fork 2207 (.fork 2206 (.one 2206 Outputs.chunk02206) (.one 2207 Outputs.chunk02207)) (.one 2208
    Outputs.chunk02208)) (.fork 2209 (.one 2209 Outputs.chunk02209) (.one 2210 Outputs.chunk02210))) (.fork 2212
    (.fork 2211 (.one 2211 Outputs.chunk02211) (.one 2212 Outputs.chunk02212)) (.fork 2213 (.one 2213
    Outputs.chunk02213) (.one 2214 Outputs.chunk02214)))) (.fork 2219 (.fork 2217 (.fork 2216 (.fork 2215 (.one 2215
    Outputs.chunk02215) (.one 2216 Outputs.chunk02216)) (.one 2217 Outputs.chunk02217)) (.fork 2218 (.one 2218
    Outputs.chunk02218) (.one 2219 Outputs.chunk02219))) (.fork 2221 (.fork 2220 (.one 2220 Outputs.chunk02220)
    (.one 2221 Outputs.chunk02221)) (.fork 2222 (.one 2222 Outputs.chunk02222) (.one 2223 Outputs.chunk02223)))))))
    (.fork 3148 (.fork 3130 (.fork 3121 (.fork 2228 (.fork 2226 (.fork 2225 (.fork 2224 (.one 2224
    Outputs.chunk02224) (.one 2225 Outputs.chunk02225)) (.one 2226 Outputs.chunk02226)) (.fork 2227 (.one 2227
    Outputs.chunk02227) (.one 2228 Outputs.chunk02228))) (.fork 3119 (.fork 3118 (.fork 3117 (.one 3117
    Outputs.chunk03117) (.one 3118 Outputs.chunk03118)) (.one 3119 Outputs.chunk03119)) (.fork 3120 (.one 3120
    Outputs.chunk03120) (.one 3121 Outputs.chunk03121)))) (.fork 3126 (.fork 3124 (.fork 3123 (.fork 3122 (.one 3122
    Outputs.chunk03122) (.one 3123 Outputs.chunk03123)) (.one 3124 Outputs.chunk03124)) (.fork 3125 (.one 3125
    Outputs.chunk03125) (.one 3126 Outputs.chunk03126))) (.fork 3128 (.fork 3127 (.one 3127 Outputs.chunk03127)
    (.one 3128 Outputs.chunk03128)) (.fork 3129 (.one 3129 Outputs.chunk03129) (.one 3130 Outputs.chunk03130)))))
    (.fork 3139 (.fork 3135 (.fork 3133 (.fork 3132 (.fork 3131 (.one 3131 Outputs.chunk03131) (.one 3132
    Outputs.chunk03132)) (.one 3133 Outputs.chunk03133)) (.fork 3134 (.one 3134 Outputs.chunk03134) (.one 3135
    Outputs.chunk03135))) (.fork 3137 (.fork 3136 (.one 3136 Outputs.chunk03136) (.one 3137 Outputs.chunk03137))
    (.fork 3138 (.one 3138 Outputs.chunk03138) (.one 3139 Outputs.chunk03139)))) (.fork 3144 (.fork 3142 (.fork 3141
    (.fork 3140 (.one 3140 Outputs.chunk03140) (.one 3141 Outputs.chunk03141)) (.one 3142 Outputs.chunk03142))
    (.fork 3143 (.one 3143 Outputs.chunk03143) (.one 3144 Outputs.chunk03144))) (.fork 3146 (.fork 3145 (.one 3145
    Outputs.chunk03145) (.one 3146 Outputs.chunk03146)) (.fork 3147 (.one 3147 Outputs.chunk03147) (.one 3148
    Outputs.chunk03148)))))) (.fork 3167 (.fork 3158 (.fork 3153 (.fork 3151 (.fork 3150 (.fork 3149 (.one 3149
    Outputs.chunk03149) (.one 3150 Outputs.chunk03150)) (.one 3151 Outputs.chunk03151)) (.fork 3152 (.one 3152
    Outputs.chunk03152) (.one 3153 Outputs.chunk03153))) (.fork 3156 (.fork 3155 (.fork 3154 (.one 3154
    Outputs.chunk03154) (.one 3155 Outputs.chunk03155)) (.one 3156 Outputs.chunk03156)) (.fork 3157 (.one 3157
    Outputs.chunk03157) (.one 3158 Outputs.chunk03158)))) (.fork 3163 (.fork 3161 (.fork 3160 (.fork 3159 (.one 3159
    Outputs.chunk03159) (.one 3160 Outputs.chunk03160)) (.one 3161 Outputs.chunk03161)) (.fork 3162 (.one 3162
    Outputs.chunk03162) (.one 3163 Outputs.chunk03163))) (.fork 3165 (.fork 3164 (.one 3164 Outputs.chunk03164)
    (.one 3165 Outputs.chunk03165)) (.fork 3166 (.one 3166 Outputs.chunk03166) (.one 3167 Outputs.chunk03167)))))
    (.fork 3176 (.fork 3172 (.fork 3170 (.fork 3169 (.fork 3168 (.one 3168 Outputs.chunk03168) (.one 3169
    Outputs.chunk03169)) (.one 3170 Outputs.chunk03170)) (.fork 3171 (.one 3171 Outputs.chunk03171) (.one 3172
    Outputs.chunk03172))) (.fork 3174 (.fork 3173 (.one 3173 Outputs.chunk03173) (.one 3174 Outputs.chunk03174))
    (.fork 3175 (.one 3175 Outputs.chunk03175) (.one 3176 Outputs.chunk03176)))) (.fork 3181 (.fork 3179 (.fork 3178
    (.fork 3177 (.one 3177 Outputs.chunk03177) (.one 3178 Outputs.chunk03178)) (.one 3179 Outputs.chunk03179))
    (.fork 3180 (.one 3180 Outputs.chunk03180) (.one 3181 Outputs.chunk03181))) (.fork 3183 (.fork 3182 (.one 3182
    Outputs.chunk03182) (.one 3183 Outputs.chunk03183)) (.fork 3184 (.one 3184 Outputs.chunk03184) (.one 3185
    Outputs.chunk03185))))))))
  cstart := ChunkTree.get (.fork 36 (.fork 8 (.one 8 CopyStarts.chunk00008) (.one 36 CopyStarts.chunk00036)) (.one 37
    CopyStarts.chunk00037))
  copy := ChunkTree.get (.fork 250 (.fork 241 (.fork 237 (.fork 235 (.fork 234 (.fork 233 (.one 233
    Copies.chunk00233) (.one 234 Copies.chunk00234)) (.one 235 Copies.chunk00235)) (.fork 236 (.one 236
    Copies.chunk00236) (.one 237 Copies.chunk00237))) (.fork 239 (.fork 238 (.one 238 Copies.chunk00238) (.one 239
    Copies.chunk00239)) (.fork 240 (.one 240 Copies.chunk00240) (.one 241 Copies.chunk00241)))) (.fork 246 (.fork 244
    (.fork 243 (.fork 242 (.one 242 Copies.chunk00242) (.one 243 Copies.chunk00243)) (.one 244 Copies.chunk00244))
    (.fork 245 (.one 245 Copies.chunk00245) (.one 246 Copies.chunk00246))) (.fork 248 (.fork 247 (.one 247
    Copies.chunk00247) (.one 248 Copies.chunk00248)) (.fork 249 (.one 249 Copies.chunk00249) (.one 250
    Copies.chunk00250))))) (.fork 263 (.fork 259 (.fork 253 (.fork 252 (.fork 251 (.one 251 Copies.chunk00251)
    (.one 252 Copies.chunk00252)) (.one 253 Copies.chunk00253)) (.fork 258 (.one 258 Copies.chunk00258) (.one 259
    Copies.chunk00259))) (.fork 261 (.fork 260 (.one 260 Copies.chunk00260) (.one 261 Copies.chunk00261)) (.fork 262
    (.one 262 Copies.chunk00262) (.one 263 Copies.chunk00263)))) (.fork 268 (.fork 266 (.fork 265 (.fork 264
    (.one 264 Copies.chunk00264) (.one 265 Copies.chunk00265)) (.one 266 Copies.chunk00266)) (.fork 267 (.one 267
    Copies.chunk00267) (.one 268 Copies.chunk00268))) (.fork 270 (.fork 269 (.one 269 Copies.chunk00269) (.one 270
    Copies.chunk00270)) (.fork 271 (.one 271 Copies.chunk00271) (.one 272 Copies.chunk00272))))))
  label := ChunkTree.get (.one 0 Labels.chunk00000)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 74752 to 74759. -/
theorem rows000 : run test 74752 8 = true := by decide +kernel
/-- Rows 74760 to 74767. -/
theorem rows001 : run test 74760 8 = true := by decide +kernel
/-- Rows 74768 to 74775. -/
theorem rows002 : run test 74768 8 = true := by decide +kernel
/-- Rows 74776 to 74783. -/
theorem rows003 : run test 74776 8 = true := by decide +kernel
/-- Rows 74784 to 74791. -/
theorem rows004 : run test 74784 8 = true := by decide +kernel
/-- Rows 74792 to 74799. -/
theorem rows005 : run test 74792 8 = true := by decide +kernel
/-- Rows 74800 to 74807. -/
theorem rows006 : run test 74800 8 = true := by decide +kernel
/-- Rows 74808 to 74815. -/
theorem rows007 : run test 74808 8 = true := by decide +kernel
/-- Rows 74816 to 74823. -/
theorem rows008 : run test 74816 8 = true := by decide +kernel
/-- Rows 74824 to 74831. -/
theorem rows009 : run test 74824 8 = true := by decide +kernel
/-- Rows 74832 to 74839. -/
theorem rows010 : run test 74832 8 = true := by decide +kernel
/-- Rows 74840 to 74847. -/
theorem rows011 : run test 74840 8 = true := by decide +kernel
/-- Rows 74848 to 74855. -/
theorem rows012 : run test 74848 8 = true := by decide +kernel
/-- Rows 74856 to 74863. -/
theorem rows013 : run test 74856 8 = true := by decide +kernel
/-- Rows 74864 to 74871. -/
theorem rows014 : run test 74864 8 = true := by decide +kernel
/-- Rows 74872 to 74879. -/
theorem rows015 : run test 74872 8 = true := by decide +kernel
/-- Rows 74880 to 74887. -/
theorem rows016 : run test 74880 8 = true := by decide +kernel
/-- Rows 74888 to 74895. -/
theorem rows017 : run test 74888 8 = true := by decide +kernel
/-- Rows 74896 to 74903. -/
theorem rows018 : run test 74896 8 = true := by decide +kernel
/-- Rows 74904 to 74911. -/
theorem rows019 : run test 74904 8 = true := by decide +kernel
/-- Rows 74912 to 74919. -/
theorem rows020 : run test 74912 8 = true := by decide +kernel
/-- Rows 74920 to 74927. -/
theorem rows021 : run test 74920 8 = true := by decide +kernel
/-- Rows 74928 to 74935. -/
theorem rows022 : run test 74928 8 = true := by decide +kernel
/-- Rows 74936 to 74943. -/
theorem rows023 : run test 74936 8 = true := by decide +kernel
/-- Rows 74944 to 74951. -/
theorem rows024 : run test 74944 8 = true := by decide +kernel
/-- Rows 74952 to 74959. -/
theorem rows025 : run test 74952 8 = true := by decide +kernel
/-- Rows 74960 to 74967. -/
theorem rows026 : run test 74960 8 = true := by decide +kernel
/-- Rows 74968 to 74975. -/
theorem rows027 : run test 74968 8 = true := by decide +kernel
/-- Rows 74976 to 74983. -/
theorem rows028 : run test 74976 8 = true := by decide +kernel
/-- Rows 74984 to 74991. -/
theorem rows029 : run test 74984 8 = true := by decide +kernel
/-- Rows 74992 to 74999. -/
theorem rows030 : run test 74992 8 = true := by decide +kernel
/-- Rows 75000 to 75007. -/
theorem rows031 : run test 75000 8 = true := by decide +kernel
/-- Rows 75008 to 75015. -/
theorem rows032 : run test 75008 8 = true := by decide +kernel
/-- Rows 75016 to 75023. -/
theorem rows033 : run test 75016 8 = true := by decide +kernel
/-- Rows 75024 to 75031. -/
theorem rows034 : run test 75024 8 = true := by decide +kernel
/-- Rows 75032 to 75039. -/
theorem rows035 : run test 75032 8 = true := by decide +kernel
/-- Rows 75040 to 75047. -/
theorem rows036 : run test 75040 8 = true := by decide +kernel
/-- Rows 75048 to 75055. -/
theorem rows037 : run test 75048 8 = true := by decide +kernel
/-- Rows 75056 to 75063. -/
theorem rows038 : run test 75056 8 = true := by decide +kernel
/-- Rows 75064 to 75071. -/
theorem rows039 : run test 75064 8 = true := by decide +kernel
/-- Rows 75072 to 75079. -/
theorem rows040 : run test 75072 8 = true := by decide +kernel
/-- Rows 75080 to 75087. -/
theorem rows041 : run test 75080 8 = true := by decide +kernel
/-- Rows 75088 to 75095. -/
theorem rows042 : run test 75088 8 = true := by decide +kernel
/-- Rows 75096 to 75103. -/
theorem rows043 : run test 75096 8 = true := by decide +kernel
/-- Rows 75104 to 75111. -/
theorem rows044 : run test 75104 8 = true := by decide +kernel
/-- Rows 75112 to 75119. -/
theorem rows045 : run test 75112 8 = true := by decide +kernel
/-- Rows 75120 to 75127. -/
theorem rows046 : run test 75120 8 = true := by decide +kernel
/-- Rows 75128 to 75135. -/
theorem rows047 : run test 75128 8 = true := by decide +kernel
/-- Rows 75136 to 75143. -/
theorem rows048 : run test 75136 8 = true := by decide +kernel
/-- Rows 75144 to 75151. -/
theorem rows049 : run test 75144 8 = true := by decide +kernel
/-- Rows 75152 to 75159. -/
theorem rows050 : run test 75152 8 = true := by decide +kernel
/-- Rows 75160 to 75167. -/
theorem rows051 : run test 75160 8 = true := by decide +kernel
/-- Rows 75168 to 75175. -/
theorem rows052 : run test 75168 8 = true := by decide +kernel
/-- Rows 75176 to 75183. -/
theorem rows053 : run test 75176 8 = true := by decide +kernel
/-- Rows 75184 to 75191. -/
theorem rows054 : run test 75184 8 = true := by decide +kernel
/-- Rows 75192 to 75199. -/
theorem rows055 : run test 75192 8 = true := by decide +kernel
/-- Rows 75200 to 75207. -/
theorem rows056 : run test 75200 8 = true := by decide +kernel
/-- Rows 75208 to 75215. -/
theorem rows057 : run test 75208 8 = true := by decide +kernel
/-- Rows 75216 to 75223. -/
theorem rows058 : run test 75216 8 = true := by decide +kernel
/-- Rows 75224 to 75231. -/
theorem rows059 : run test 75224 8 = true := by decide +kernel
/-- Rows 75232 to 75239. -/
theorem rows060 : run test 75232 8 = true := by decide +kernel
/-- Rows 75240 to 75247. -/
theorem rows061 : run test 75240 8 = true := by decide +kernel
/-- Rows 75248 to 75255. -/
theorem rows062 : run test 75248 8 = true := by decide +kernel
/-- Rows 75256 to 75263. -/
theorem rows063 : run test 75256 8 = true := by decide +kernel
/-- Rows 75264 to 75271. -/
theorem rows064 : run test 75264 8 = true := by decide +kernel
/-- Rows 75272 to 75279. -/
theorem rows065 : run test 75272 8 = true := by decide +kernel
/-- Rows 75280 to 75287. -/
theorem rows066 : run test 75280 8 = true := by decide +kernel
/-- Rows 75288 to 75295. -/
theorem rows067 : run test 75288 8 = true := by decide +kernel
/-- Rows 75296 to 75303. -/
theorem rows068 : run test 75296 8 = true := by decide +kernel
/-- Rows 75304 to 75311. -/
theorem rows069 : run test 75304 8 = true := by decide +kernel
/-- Rows 75312 to 75319. -/
theorem rows070 : run test 75312 8 = true := by decide +kernel
/-- Rows 75320 to 75327. -/
theorem rows071 : run test 75320 8 = true := by decide +kernel
/-- Rows 75328 to 75335. -/
theorem rows072 : run test 75328 8 = true := by decide +kernel
/-- Rows 75336 to 75343. -/
theorem rows073 : run test 75336 8 = true := by decide +kernel
/-- Rows 75344 to 75351. -/
theorem rows074 : run test 75344 8 = true := by decide +kernel
/-- Rows 75352 to 75359. -/
theorem rows075 : run test 75352 8 = true := by decide +kernel
/-- Rows 75360 to 75367. -/
theorem rows076 : run test 75360 8 = true := by decide +kernel
/-- Rows 75368 to 75375. -/
theorem rows077 : run test 75368 8 = true := by decide +kernel
/-- Rows 75376 to 75383. -/
theorem rows078 : run test 75376 8 = true := by decide +kernel
/-- Rows 75384 to 75391. -/
theorem rows079 : run test 75384 8 = true := by decide +kernel
/-- Rows 75392 to 75399. -/
theorem rows080 : run test 75392 8 = true := by decide +kernel
/-- Rows 75400 to 75407. -/
theorem rows081 : run test 75400 8 = true := by decide +kernel
/-- Rows 75408 to 75415. -/
theorem rows082 : run test 75408 8 = true := by decide +kernel
/-- Rows 75416 to 75423. -/
theorem rows083 : run test 75416 8 = true := by decide +kernel
/-- Rows 75424 to 75431. -/
theorem rows084 : run test 75424 8 = true := by decide +kernel
/-- Rows 75432 to 75439. -/
theorem rows085 : run test 75432 8 = true := by decide +kernel
/-- Rows 75440 to 75447. -/
theorem rows086 : run test 75440 8 = true := by decide +kernel
/-- Rows 75448 to 75455. -/
theorem rows087 : run test 75448 8 = true := by decide +kernel
/-- Rows 75456 to 75463. -/
theorem rows088 : run test 75456 8 = true := by decide +kernel
/-- Rows 75464 to 75471. -/
theorem rows089 : run test 75464 8 = true := by decide +kernel
/-- Rows 75472 to 75479. -/
theorem rows090 : run test 75472 8 = true := by decide +kernel
/-- Rows 75480 to 75487. -/
theorem rows091 : run test 75480 8 = true := by decide +kernel
/-- Rows 75488 to 75495. -/
theorem rows092 : run test 75488 8 = true := by decide +kernel
/-- Rows 75496 to 75503. -/
theorem rows093 : run test 75496 8 = true := by decide +kernel
/-- Rows 75504 to 75511. -/
theorem rows094 : run test 75504 8 = true := by decide +kernel
/-- Rows 75512 to 75519. -/
theorem rows095 : run test 75512 8 = true := by decide +kernel
/-- Rows 75520 to 75527. -/
theorem rows096 : run test 75520 8 = true := by decide +kernel
/-- Rows 75528 to 75535. -/
theorem rows097 : run test 75528 8 = true := by decide +kernel
/-- Rows 75536 to 75543. -/
theorem rows098 : run test 75536 8 = true := by decide +kernel
/-- Rows 75544 to 75551. -/
theorem rows099 : run test 75544 8 = true := by decide +kernel
/-- Rows 75552 to 75559. -/
theorem rows100 : run test 75552 8 = true := by decide +kernel
/-- Rows 75560 to 75567. -/
theorem rows101 : run test 75560 8 = true := by decide +kernel
/-- Rows 75568 to 75575. -/
theorem rows102 : run test 75568 8 = true := by decide +kernel
/-- Rows 75576 to 75583. -/
theorem rows103 : run test 75576 8 = true := by decide +kernel
/-- Rows 75584 to 75591. -/
theorem rows104 : run test 75584 8 = true := by decide +kernel
/-- Rows 75592 to 75599. -/
theorem rows105 : run test 75592 8 = true := by decide +kernel
/-- Rows 75600 to 75607. -/
theorem rows106 : run test 75600 8 = true := by decide +kernel
/-- Rows 75608 to 75615. -/
theorem rows107 : run test 75608 8 = true := by decide +kernel
/-- Rows 75616 to 75623. -/
theorem rows108 : run test 75616 8 = true := by decide +kernel
/-- Rows 75624 to 75631. -/
theorem rows109 : run test 75624 8 = true := by decide +kernel
/-- Rows 75632 to 75639. -/
theorem rows110 : run test 75632 8 = true := by decide +kernel
/-- Rows 75640 to 75647. -/
theorem rows111 : run test 75640 8 = true := by decide +kernel
/-- Rows 75648 to 75655. -/
theorem rows112 : run test 75648 8 = true := by decide +kernel
/-- Rows 75656 to 75663. -/
theorem rows113 : run test 75656 8 = true := by decide +kernel
/-- Rows 75664 to 75671. -/
theorem rows114 : run test 75664 8 = true := by decide +kernel
/-- Rows 75672 to 75679. -/
theorem rows115 : run test 75672 8 = true := by decide +kernel
/-- Rows 75680 to 75687. -/
theorem rows116 : run test 75680 8 = true := by decide +kernel
/-- Rows 75688 to 75695. -/
theorem rows117 : run test 75688 8 = true := by decide +kernel
/-- Rows 75696 to 75703. -/
theorem rows118 : run test 75696 8 = true := by decide +kernel
/-- Rows 75704 to 75711. -/
theorem rows119 : run test 75704 8 = true := by decide +kernel
/-- Rows 75712 to 75719. -/
theorem rows120 : run test 75712 8 = true := by decide +kernel
/-- Rows 75720 to 75727. -/
theorem rows121 : run test 75720 8 = true := by decide +kernel
/-- Rows 75728 to 75735. -/
theorem rows122 : run test 75728 8 = true := by decide +kernel
/-- Rows 75736 to 75743. -/
theorem rows123 : run test 75736 8 = true := by decide +kernel
/-- Rows 75744 to 75751. -/
theorem rows124 : run test 75744 8 = true := by decide +kernel
/-- Rows 75752 to 75759. -/
theorem rows125 : run test 75752 8 = true := by decide +kernel
/-- Rows 75760 to 75767. -/
theorem rows126 : run test 75760 8 = true := by decide +kernel
/-- Rows 75768 to 75775. -/
theorem rows127 : run test 75768 8 = true := by decide +kernel

/-- Rows 74752 to 74879 pass. -/
theorem upto0016 : Upto test 74752 128 :=
  Upto.nil (p := test) (a := 74752) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 74752 to 75007 pass. -/
theorem upto0032 : Upto test 74752 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 74752 to 75135 pass. -/
theorem upto0048 : Upto test 74752 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 74752 to 75263 pass. -/
theorem upto0064 : Upto test 74752 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 74752 to 75391 pass. -/
theorem upto0080 : Upto test 74752 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 74752 to 75519 pass. -/
theorem upto0096 : Upto test 74752 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 74752 to 75647 pass. -/
theorem upto0112 : Upto test 74752 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 74752 to 75775 pass. -/
theorem rows : Upto test 74752 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part073
