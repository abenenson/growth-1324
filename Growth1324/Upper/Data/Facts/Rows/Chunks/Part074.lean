import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042

/-! Rows 75776 to 76799 of the row test, window 74 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part074` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part074
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,296,297,298,299],[74],[36,37],[3126,3127,3132,3133,3138,
    3139,3140,3141,3142,3143,3144,3145,3146,3175,3176,3177,3178,3179,3180,3182,3183,3184,3185,3186,3187,3188,3189,
    3190,3191,3192,3193,3194,3195,3196,3197,3198,3199,3200,3201,3202,3203,3204,3205,3206,3207,3208,3209,3210,3211,
    3212,3213,3214,3215,3216,3217,3218,3219,3220,3221,3222,3223,3224,3225,3226,3227,3228,3229,3230,3231,3232,3233,
    3234,3235,3236,3237,3238,3239,3240,3241,3242,3243,3244,3245,3246,3247,3248,3249,3250,3251,3252,3253,3254,3255,
    3256,3257,3258,3259,3260,3261,3262,3263,3264,3265,3266,3267,3268,3269,3270,3271,3272,3273,3274,3275,3276,3277,
    3278,3279,3280,3281,3282,3283],[36,37],[249,250,253,254,258,259,260,261,262,272,273,274,275,276,277,278,279,280,
    281,282,283,284,285,286,287,288,289,290,291,292,293,294,297,298,299,302,303],[0,1],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 296 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294 Edges.chunk00294))
    (.fork 295 (.one 295 Edges.chunk00295) (.one 296 Edges.chunk00296))) (.fork 298 (.fork 297 (.one 297
    Edges.chunk00297) (.one 298 Edges.chunk00298)) (.one 299 Edges.chunk00299)))
  gauge := ChunkTree.get (.one 74 Gauges.chunk00074)
  start := ChunkTree.get (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37 OutputStarts.chunk00037))
  out := ChunkTree.get (.fork 3223 (.fork 3193 (.fork 3177 (.fork 3141 (.fork 3133 (.fork 3127 (.fork 3126 (.one 3126
    Outputs.chunk03126) (.one 3127 Outputs.chunk03127)) (.fork 3132 (.one 3132 Outputs.chunk03132) (.one 3133
    Outputs.chunk03133))) (.fork 3139 (.fork 3138 (.one 3138 Outputs.chunk03138) (.one 3139 Outputs.chunk03139))
    (.fork 3140 (.one 3140 Outputs.chunk03140) (.one 3141 Outputs.chunk03141)))) (.fork 3145 (.fork 3143 (.fork 3142
    (.one 3142 Outputs.chunk03142) (.one 3143 Outputs.chunk03143)) (.fork 3144 (.one 3144 Outputs.chunk03144)
    (.one 3145 Outputs.chunk03145))) (.fork 3175 (.fork 3146 (.one 3146 Outputs.chunk03146) (.one 3175
    Outputs.chunk03175)) (.fork 3176 (.one 3176 Outputs.chunk03176) (.one 3177 Outputs.chunk03177))))) (.fork 3186
    (.fork 3182 (.fork 3179 (.fork 3178 (.one 3178 Outputs.chunk03178) (.one 3179 Outputs.chunk03179)) (.fork 3180
    (.one 3180 Outputs.chunk03180) (.one 3182 Outputs.chunk03182))) (.fork 3184 (.fork 3183 (.one 3183
    Outputs.chunk03183) (.one 3184 Outputs.chunk03184)) (.fork 3185 (.one 3185 Outputs.chunk03185) (.one 3186
    Outputs.chunk03186)))) (.fork 3190 (.fork 3188 (.fork 3187 (.one 3187 Outputs.chunk03187) (.one 3188
    Outputs.chunk03188)) (.fork 3189 (.one 3189 Outputs.chunk03189) (.one 3190 Outputs.chunk03190))) (.fork 3192
    (.fork 3191 (.one 3191 Outputs.chunk03191) (.one 3192 Outputs.chunk03192)) (.one 3193 Outputs.chunk03193)))))
    (.fork 3208 (.fork 3201 (.fork 3197 (.fork 3195 (.fork 3194 (.one 3194 Outputs.chunk03194) (.one 3195
    Outputs.chunk03195)) (.fork 3196 (.one 3196 Outputs.chunk03196) (.one 3197 Outputs.chunk03197))) (.fork 3199
    (.fork 3198 (.one 3198 Outputs.chunk03198) (.one 3199 Outputs.chunk03199)) (.fork 3200 (.one 3200
    Outputs.chunk03200) (.one 3201 Outputs.chunk03201)))) (.fork 3205 (.fork 3203 (.fork 3202 (.one 3202
    Outputs.chunk03202) (.one 3203 Outputs.chunk03203)) (.fork 3204 (.one 3204 Outputs.chunk03204) (.one 3205
    Outputs.chunk03205))) (.fork 3207 (.fork 3206 (.one 3206 Outputs.chunk03206) (.one 3207 Outputs.chunk03207))
    (.one 3208 Outputs.chunk03208)))) (.fork 3216 (.fork 3212 (.fork 3210 (.fork 3209 (.one 3209 Outputs.chunk03209)
    (.one 3210 Outputs.chunk03210)) (.fork 3211 (.one 3211 Outputs.chunk03211) (.one 3212 Outputs.chunk03212)))
    (.fork 3214 (.fork 3213 (.one 3213 Outputs.chunk03213) (.one 3214 Outputs.chunk03214)) (.fork 3215 (.one 3215
    Outputs.chunk03215) (.one 3216 Outputs.chunk03216)))) (.fork 3220 (.fork 3218 (.fork 3217 (.one 3217
    Outputs.chunk03217) (.one 3218 Outputs.chunk03218)) (.fork 3219 (.one 3219 Outputs.chunk03219) (.one 3220
    Outputs.chunk03220))) (.fork 3222 (.fork 3221 (.one 3221 Outputs.chunk03221) (.one 3222 Outputs.chunk03222))
    (.one 3223 Outputs.chunk03223)))))) (.fork 3253 (.fork 3238 (.fork 3231 (.fork 3227 (.fork 3225 (.fork 3224
    (.one 3224 Outputs.chunk03224) (.one 3225 Outputs.chunk03225)) (.fork 3226 (.one 3226 Outputs.chunk03226)
    (.one 3227 Outputs.chunk03227))) (.fork 3229 (.fork 3228 (.one 3228 Outputs.chunk03228) (.one 3229
    Outputs.chunk03229)) (.fork 3230 (.one 3230 Outputs.chunk03230) (.one 3231 Outputs.chunk03231)))) (.fork 3235
    (.fork 3233 (.fork 3232 (.one 3232 Outputs.chunk03232) (.one 3233 Outputs.chunk03233)) (.fork 3234 (.one 3234
    Outputs.chunk03234) (.one 3235 Outputs.chunk03235))) (.fork 3237 (.fork 3236 (.one 3236 Outputs.chunk03236)
    (.one 3237 Outputs.chunk03237)) (.one 3238 Outputs.chunk03238)))) (.fork 3246 (.fork 3242 (.fork 3240 (.fork 3239
    (.one 3239 Outputs.chunk03239) (.one 3240 Outputs.chunk03240)) (.fork 3241 (.one 3241 Outputs.chunk03241)
    (.one 3242 Outputs.chunk03242))) (.fork 3244 (.fork 3243 (.one 3243 Outputs.chunk03243) (.one 3244
    Outputs.chunk03244)) (.fork 3245 (.one 3245 Outputs.chunk03245) (.one 3246 Outputs.chunk03246)))) (.fork 3250
    (.fork 3248 (.fork 3247 (.one 3247 Outputs.chunk03247) (.one 3248 Outputs.chunk03248)) (.fork 3249 (.one 3249
    Outputs.chunk03249) (.one 3250 Outputs.chunk03250))) (.fork 3252 (.fork 3251 (.one 3251 Outputs.chunk03251)
    (.one 3252 Outputs.chunk03252)) (.one 3253 Outputs.chunk03253))))) (.fork 3268 (.fork 3261 (.fork 3257
    (.fork 3255 (.fork 3254 (.one 3254 Outputs.chunk03254) (.one 3255 Outputs.chunk03255)) (.fork 3256 (.one 3256
    Outputs.chunk03256) (.one 3257 Outputs.chunk03257))) (.fork 3259 (.fork 3258 (.one 3258 Outputs.chunk03258)
    (.one 3259 Outputs.chunk03259)) (.fork 3260 (.one 3260 Outputs.chunk03260) (.one 3261 Outputs.chunk03261))))
    (.fork 3265 (.fork 3263 (.fork 3262 (.one 3262 Outputs.chunk03262) (.one 3263 Outputs.chunk03263)) (.fork 3264
    (.one 3264 Outputs.chunk03264) (.one 3265 Outputs.chunk03265))) (.fork 3267 (.fork 3266 (.one 3266
    Outputs.chunk03266) (.one 3267 Outputs.chunk03267)) (.one 3268 Outputs.chunk03268)))) (.fork 3276 (.fork 3272
    (.fork 3270 (.fork 3269 (.one 3269 Outputs.chunk03269) (.one 3270 Outputs.chunk03270)) (.fork 3271 (.one 3271
    Outputs.chunk03271) (.one 3272 Outputs.chunk03272))) (.fork 3274 (.fork 3273 (.one 3273 Outputs.chunk03273)
    (.one 3274 Outputs.chunk03274)) (.fork 3275 (.one 3275 Outputs.chunk03275) (.one 3276 Outputs.chunk03276))))
    (.fork 3280 (.fork 3278 (.fork 3277 (.one 3277 Outputs.chunk03277) (.one 3278 Outputs.chunk03278)) (.fork 3279
    (.one 3279 Outputs.chunk03279) (.one 3280 Outputs.chunk03280))) (.fork 3282 (.fork 3281 (.one 3281
    Outputs.chunk03281) (.one 3282 Outputs.chunk03282)) (.one 3283 Outputs.chunk03283)))))))
  cstart := ChunkTree.get (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37 CopyStarts.chunk00037))
  copy := ChunkTree.get (.fork 281 (.fork 272 (.fork 258 (.fork 253 (.fork 250 (.fork 249 (.one 249
    Copies.chunk00249) (.one 250 Copies.chunk00250)) (.one 253 Copies.chunk00253)) (.fork 254 (.one 254
    Copies.chunk00254) (.one 258 Copies.chunk00258))) (.fork 261 (.fork 260 (.fork 259 (.one 259 Copies.chunk00259)
    (.one 260 Copies.chunk00260)) (.one 261 Copies.chunk00261)) (.fork 262 (.one 262 Copies.chunk00262) (.one 272
    Copies.chunk00272)))) (.fork 277 (.fork 275 (.fork 274 (.fork 273 (.one 273 Copies.chunk00273) (.one 274
    Copies.chunk00274)) (.one 275 Copies.chunk00275)) (.fork 276 (.one 276 Copies.chunk00276) (.one 277
    Copies.chunk00277))) (.fork 279 (.fork 278 (.one 278 Copies.chunk00278) (.one 279 Copies.chunk00279)) (.fork 280
    (.one 280 Copies.chunk00280) (.one 281 Copies.chunk00281))))) (.fork 290 (.fork 286 (.fork 284 (.fork 283
    (.fork 282 (.one 282 Copies.chunk00282) (.one 283 Copies.chunk00283)) (.one 284 Copies.chunk00284)) (.fork 285
    (.one 285 Copies.chunk00285) (.one 286 Copies.chunk00286))) (.fork 288 (.fork 287 (.one 287 Copies.chunk00287)
    (.one 288 Copies.chunk00288)) (.fork 289 (.one 289 Copies.chunk00289) (.one 290 Copies.chunk00290)))) (.fork 297
    (.fork 293 (.fork 292 (.fork 291 (.one 291 Copies.chunk00291) (.one 292 Copies.chunk00292)) (.one 293
    Copies.chunk00293)) (.fork 294 (.one 294 Copies.chunk00294) (.one 297 Copies.chunk00297))) (.fork 299 (.fork 298
    (.one 298 Copies.chunk00298) (.one 299 Copies.chunk00299)) (.fork 302 (.one 302 Copies.chunk00302) (.one 303
    Copies.chunk00303))))))
  label := ChunkTree.get (.fork 0 (.one 0 Labels.chunk00000) (.one 1 Labels.chunk00001))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 75776 to 75783. -/
theorem rows000 : run test 75776 8 = true := by decide +kernel
/-- Rows 75784 to 75791. -/
theorem rows001 : run test 75784 8 = true := by decide +kernel
/-- Rows 75792 to 75799. -/
theorem rows002 : run test 75792 8 = true := by decide +kernel
/-- Rows 75800 to 75807. -/
theorem rows003 : run test 75800 8 = true := by decide +kernel
/-- Rows 75808 to 75815. -/
theorem rows004 : run test 75808 8 = true := by decide +kernel
/-- Rows 75816 to 75823. -/
theorem rows005 : run test 75816 8 = true := by decide +kernel
/-- Rows 75824 to 75831. -/
theorem rows006 : run test 75824 8 = true := by decide +kernel
/-- Rows 75832 to 75839. -/
theorem rows007 : run test 75832 8 = true := by decide +kernel
/-- Rows 75840 to 75847. -/
theorem rows008 : run test 75840 8 = true := by decide +kernel
/-- Rows 75848 to 75855. -/
theorem rows009 : run test 75848 8 = true := by decide +kernel
/-- Rows 75856 to 75863. -/
theorem rows010 : run test 75856 8 = true := by decide +kernel
/-- Rows 75864 to 75871. -/
theorem rows011 : run test 75864 8 = true := by decide +kernel
/-- Rows 75872 to 75879. -/
theorem rows012 : run test 75872 8 = true := by decide +kernel
/-- Rows 75880 to 75887. -/
theorem rows013 : run test 75880 8 = true := by decide +kernel
/-- Rows 75888 to 75895. -/
theorem rows014 : run test 75888 8 = true := by decide +kernel
/-- Rows 75896 to 75903. -/
theorem rows015 : run test 75896 8 = true := by decide +kernel
/-- Rows 75904 to 75911. -/
theorem rows016 : run test 75904 8 = true := by decide +kernel
/-- Rows 75912 to 75919. -/
theorem rows017 : run test 75912 8 = true := by decide +kernel
/-- Rows 75920 to 75927. -/
theorem rows018 : run test 75920 8 = true := by decide +kernel
/-- Rows 75928 to 75935. -/
theorem rows019 : run test 75928 8 = true := by decide +kernel
/-- Rows 75936 to 75943. -/
theorem rows020 : run test 75936 8 = true := by decide +kernel
/-- Rows 75944 to 75951. -/
theorem rows021 : run test 75944 8 = true := by decide +kernel
/-- Rows 75952 to 75959. -/
theorem rows022 : run test 75952 8 = true := by decide +kernel
/-- Rows 75960 to 75967. -/
theorem rows023 : run test 75960 8 = true := by decide +kernel
/-- Rows 75968 to 75975. -/
theorem rows024 : run test 75968 8 = true := by decide +kernel
/-- Rows 75976 to 75983. -/
theorem rows025 : run test 75976 8 = true := by decide +kernel
/-- Rows 75984 to 75991. -/
theorem rows026 : run test 75984 8 = true := by decide +kernel
/-- Rows 75992 to 75999. -/
theorem rows027 : run test 75992 8 = true := by decide +kernel
/-- Rows 76000 to 76007. -/
theorem rows028 : run test 76000 8 = true := by decide +kernel
/-- Rows 76008 to 76015. -/
theorem rows029 : run test 76008 8 = true := by decide +kernel
/-- Rows 76016 to 76023. -/
theorem rows030 : run test 76016 8 = true := by decide +kernel
/-- Rows 76024 to 76031. -/
theorem rows031 : run test 76024 8 = true := by decide +kernel
/-- Rows 76032 to 76039. -/
theorem rows032 : run test 76032 8 = true := by decide +kernel
/-- Rows 76040 to 76047. -/
theorem rows033 : run test 76040 8 = true := by decide +kernel
/-- Rows 76048 to 76055. -/
theorem rows034 : run test 76048 8 = true := by decide +kernel
/-- Rows 76056 to 76063. -/
theorem rows035 : run test 76056 8 = true := by decide +kernel
/-- Rows 76064 to 76071. -/
theorem rows036 : run test 76064 8 = true := by decide +kernel
/-- Rows 76072 to 76079. -/
theorem rows037 : run test 76072 8 = true := by decide +kernel
/-- Rows 76080 to 76087. -/
theorem rows038 : run test 76080 8 = true := by decide +kernel
/-- Rows 76088 to 76095. -/
theorem rows039 : run test 76088 8 = true := by decide +kernel
/-- Rows 76096 to 76103. -/
theorem rows040 : run test 76096 8 = true := by decide +kernel
/-- Rows 76104 to 76111. -/
theorem rows041 : run test 76104 8 = true := by decide +kernel
/-- Rows 76112 to 76119. -/
theorem rows042 : run test 76112 8 = true := by decide +kernel
/-- Rows 76120 to 76127. -/
theorem rows043 : run test 76120 8 = true := by decide +kernel
/-- Rows 76128 to 76135. -/
theorem rows044 : run test 76128 8 = true := by decide +kernel
/-- Rows 76136 to 76143. -/
theorem rows045 : run test 76136 8 = true := by decide +kernel
/-- Rows 76144 to 76151. -/
theorem rows046 : run test 76144 8 = true := by decide +kernel
/-- Rows 76152 to 76159. -/
theorem rows047 : run test 76152 8 = true := by decide +kernel
/-- Rows 76160 to 76167. -/
theorem rows048 : run test 76160 8 = true := by decide +kernel
/-- Rows 76168 to 76175. -/
theorem rows049 : run test 76168 8 = true := by decide +kernel
/-- Rows 76176 to 76183. -/
theorem rows050 : run test 76176 8 = true := by decide +kernel
/-- Rows 76184 to 76191. -/
theorem rows051 : run test 76184 8 = true := by decide +kernel
/-- Rows 76192 to 76199. -/
theorem rows052 : run test 76192 8 = true := by decide +kernel
/-- Rows 76200 to 76207. -/
theorem rows053 : run test 76200 8 = true := by decide +kernel
/-- Rows 76208 to 76215. -/
theorem rows054 : run test 76208 8 = true := by decide +kernel
/-- Rows 76216 to 76223. -/
theorem rows055 : run test 76216 8 = true := by decide +kernel
/-- Rows 76224 to 76231. -/
theorem rows056 : run test 76224 8 = true := by decide +kernel
/-- Rows 76232 to 76239. -/
theorem rows057 : run test 76232 8 = true := by decide +kernel
/-- Rows 76240 to 76247. -/
theorem rows058 : run test 76240 8 = true := by decide +kernel
/-- Rows 76248 to 76255. -/
theorem rows059 : run test 76248 8 = true := by decide +kernel
/-- Rows 76256 to 76263. -/
theorem rows060 : run test 76256 8 = true := by decide +kernel
/-- Rows 76264 to 76271. -/
theorem rows061 : run test 76264 8 = true := by decide +kernel
/-- Rows 76272 to 76279. -/
theorem rows062 : run test 76272 8 = true := by decide +kernel
/-- Rows 76280 to 76287. -/
theorem rows063 : run test 76280 8 = true := by decide +kernel
/-- Rows 76288 to 76295. -/
theorem rows064 : run test 76288 8 = true := by decide +kernel
/-- Rows 76296 to 76303. -/
theorem rows065 : run test 76296 8 = true := by decide +kernel
/-- Rows 76304 to 76311. -/
theorem rows066 : run test 76304 8 = true := by decide +kernel
/-- Rows 76312 to 76319. -/
theorem rows067 : run test 76312 8 = true := by decide +kernel
/-- Rows 76320 to 76327. -/
theorem rows068 : run test 76320 8 = true := by decide +kernel
/-- Rows 76328 to 76335. -/
theorem rows069 : run test 76328 8 = true := by decide +kernel
/-- Rows 76336 to 76343. -/
theorem rows070 : run test 76336 8 = true := by decide +kernel
/-- Rows 76344 to 76351. -/
theorem rows071 : run test 76344 8 = true := by decide +kernel
/-- Rows 76352 to 76359. -/
theorem rows072 : run test 76352 8 = true := by decide +kernel
/-- Rows 76360 to 76367. -/
theorem rows073 : run test 76360 8 = true := by decide +kernel
/-- Rows 76368 to 76375. -/
theorem rows074 : run test 76368 8 = true := by decide +kernel
/-- Rows 76376 to 76383. -/
theorem rows075 : run test 76376 8 = true := by decide +kernel
/-- Rows 76384 to 76391. -/
theorem rows076 : run test 76384 8 = true := by decide +kernel
/-- Rows 76392 to 76399. -/
theorem rows077 : run test 76392 8 = true := by decide +kernel
/-- Rows 76400 to 76407. -/
theorem rows078 : run test 76400 8 = true := by decide +kernel
/-- Rows 76408 to 76415. -/
theorem rows079 : run test 76408 8 = true := by decide +kernel
/-- Rows 76416 to 76423. -/
theorem rows080 : run test 76416 8 = true := by decide +kernel
/-- Rows 76424 to 76431. -/
theorem rows081 : run test 76424 8 = true := by decide +kernel
/-- Rows 76432 to 76439. -/
theorem rows082 : run test 76432 8 = true := by decide +kernel
/-- Rows 76440 to 76447. -/
theorem rows083 : run test 76440 8 = true := by decide +kernel
/-- Rows 76448 to 76455. -/
theorem rows084 : run test 76448 8 = true := by decide +kernel
/-- Rows 76456 to 76463. -/
theorem rows085 : run test 76456 8 = true := by decide +kernel
/-- Rows 76464 to 76471. -/
theorem rows086 : run test 76464 8 = true := by decide +kernel
/-- Rows 76472 to 76479. -/
theorem rows087 : run test 76472 8 = true := by decide +kernel
/-- Rows 76480 to 76487. -/
theorem rows088 : run test 76480 8 = true := by decide +kernel
/-- Rows 76488 to 76495. -/
theorem rows089 : run test 76488 8 = true := by decide +kernel
/-- Rows 76496 to 76503. -/
theorem rows090 : run test 76496 8 = true := by decide +kernel
/-- Rows 76504 to 76511. -/
theorem rows091 : run test 76504 8 = true := by decide +kernel
/-- Rows 76512 to 76519. -/
theorem rows092 : run test 76512 8 = true := by decide +kernel
/-- Rows 76520 to 76527. -/
theorem rows093 : run test 76520 8 = true := by decide +kernel
/-- Rows 76528 to 76535. -/
theorem rows094 : run test 76528 8 = true := by decide +kernel
/-- Rows 76536 to 76543. -/
theorem rows095 : run test 76536 8 = true := by decide +kernel
/-- Rows 76544 to 76551. -/
theorem rows096 : run test 76544 8 = true := by decide +kernel
/-- Rows 76552 to 76559. -/
theorem rows097 : run test 76552 8 = true := by decide +kernel
/-- Rows 76560 to 76567. -/
theorem rows098 : run test 76560 8 = true := by decide +kernel
/-- Rows 76568 to 76575. -/
theorem rows099 : run test 76568 8 = true := by decide +kernel
/-- Rows 76576 to 76583. -/
theorem rows100 : run test 76576 8 = true := by decide +kernel
/-- Rows 76584 to 76591. -/
theorem rows101 : run test 76584 8 = true := by decide +kernel
/-- Rows 76592 to 76599. -/
theorem rows102 : run test 76592 8 = true := by decide +kernel
/-- Rows 76600 to 76607. -/
theorem rows103 : run test 76600 8 = true := by decide +kernel
/-- Rows 76608 to 76615. -/
theorem rows104 : run test 76608 8 = true := by decide +kernel
/-- Rows 76616 to 76623. -/
theorem rows105 : run test 76616 8 = true := by decide +kernel
/-- Rows 76624 to 76631. -/
theorem rows106 : run test 76624 8 = true := by decide +kernel
/-- Rows 76632 to 76639. -/
theorem rows107 : run test 76632 8 = true := by decide +kernel
/-- Rows 76640 to 76647. -/
theorem rows108 : run test 76640 8 = true := by decide +kernel
/-- Rows 76648 to 76655. -/
theorem rows109 : run test 76648 8 = true := by decide +kernel
/-- Rows 76656 to 76663. -/
theorem rows110 : run test 76656 8 = true := by decide +kernel
/-- Rows 76664 to 76671. -/
theorem rows111 : run test 76664 8 = true := by decide +kernel
/-- Rows 76672 to 76679. -/
theorem rows112 : run test 76672 8 = true := by decide +kernel
/-- Rows 76680 to 76687. -/
theorem rows113 : run test 76680 8 = true := by decide +kernel
/-- Rows 76688 to 76695. -/
theorem rows114 : run test 76688 8 = true := by decide +kernel
/-- Rows 76696 to 76703. -/
theorem rows115 : run test 76696 8 = true := by decide +kernel
/-- Rows 76704 to 76711. -/
theorem rows116 : run test 76704 8 = true := by decide +kernel
/-- Rows 76712 to 76719. -/
theorem rows117 : run test 76712 8 = true := by decide +kernel
/-- Rows 76720 to 76727. -/
theorem rows118 : run test 76720 8 = true := by decide +kernel
/-- Rows 76728 to 76735. -/
theorem rows119 : run test 76728 8 = true := by decide +kernel
/-- Rows 76736 to 76743. -/
theorem rows120 : run test 76736 8 = true := by decide +kernel
/-- Rows 76744 to 76751. -/
theorem rows121 : run test 76744 8 = true := by decide +kernel
/-- Rows 76752 to 76759. -/
theorem rows122 : run test 76752 8 = true := by decide +kernel
/-- Rows 76760 to 76767. -/
theorem rows123 : run test 76760 8 = true := by decide +kernel
/-- Rows 76768 to 76775. -/
theorem rows124 : run test 76768 8 = true := by decide +kernel
/-- Rows 76776 to 76783. -/
theorem rows125 : run test 76776 8 = true := by decide +kernel
/-- Rows 76784 to 76791. -/
theorem rows126 : run test 76784 8 = true := by decide +kernel
/-- Rows 76792 to 76799. -/
theorem rows127 : run test 76792 8 = true := by decide +kernel

/-- Rows 75776 to 75903 pass. -/
theorem upto0016 : Upto test 75776 128 :=
  Upto.nil (p := test) (a := 75776) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 75776 to 76031 pass. -/
theorem upto0032 : Upto test 75776 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 75776 to 76159 pass. -/
theorem upto0048 : Upto test 75776 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 75776 to 76287 pass. -/
theorem upto0064 : Upto test 75776 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 75776 to 76415 pass. -/
theorem upto0080 : Upto test 75776 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 75776 to 76543 pass. -/
theorem upto0096 : Upto test 75776 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 75776 to 76671 pass. -/
theorem upto0112 : Upto test 75776 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 75776 to 76799 pass. -/
theorem rows : Upto test 75776 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part074
