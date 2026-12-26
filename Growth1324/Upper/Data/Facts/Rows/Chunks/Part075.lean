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
import Growth1324.Upper.Data.Rows.Outputs.Part043

/-! Rows 76800 to 77823 of the row test, window 75 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part075` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part075
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,296,297,298,299,300,301,302,303],[75],[36,37,38],[3139,3140,3141,
    3142,3143,3144,3145,3146,3192,3193,3210,3211,3212,3213,3214,3215,3216,3217,3250,3251,3256,3257,3258,3259,3260,
    3261,3262,3263,3264,3267,3268,3269,3270,3271,3272,3273,3274,3275,3279,3280,3281,3282,3283,3284,3285,3286,3287,
    3288,3289,3290,3291,3292,3293,3294,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308,3309,
    3310,3311,3312,3313,3314,3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,3328,3329,3330,3331,
    3332,3333,3334,3335,3336,3337,3338,3339,3340,3341,3342,3343,3344,3345,3346,3347,3348,3349,3350,3351,3352,3353,
    3354,3355,3356,3357,3358,3359,3360,3361,3362,3363,3364,3365,3366,3367,3368,3369,3370,3371,3372,3373,3374,3375,
    3376,3377,3378,3379,3380,3381,3382,3383,3384,3385,3386,3387,3388,3389,3390,3391,3392,3393,3394,3395,3396],[36,37,
    38],[258,259,260,261,262,273,274,284,285,292,295,296,297,300,301,302,304,305,306,307,308,309,313,314,315,316,318],
    [1,2],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 299 (.fork 297 (.fork 296 (.fork 294 (.one 294 Edges.chunk00294) (.one 296
    Edges.chunk00296)) (.one 297 Edges.chunk00297)) (.fork 298 (.one 298 Edges.chunk00298) (.one 299
    Edges.chunk00299))) (.fork 301 (.fork 300 (.one 300 Edges.chunk00300) (.one 301 Edges.chunk00301)) (.fork 302
    (.one 302 Edges.chunk00302) (.one 303 Edges.chunk00303))))
  gauge := ChunkTree.get (.one 75 Gauges.chunk00075)
  start := ChunkTree.get (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37 OutputStarts.chunk00037))
    (.one 38 OutputStarts.chunk00038))
  out := ChunkTree.get (.fork 3318 (.fork 3279 (.fork 3251 (.fork 3193 (.fork 3143 (.fork 3141 (.fork 3140
    (.fork 3139 (.one 3139 Outputs.chunk03139) (.one 3140 Outputs.chunk03140)) (.one 3141 Outputs.chunk03141))
    (.fork 3142 (.one 3142 Outputs.chunk03142) (.one 3143 Outputs.chunk03143))) (.fork 3146 (.fork 3145 (.fork 3144
    (.one 3144 Outputs.chunk03144) (.one 3145 Outputs.chunk03145)) (.one 3146 Outputs.chunk03146)) (.fork 3192
    (.one 3192 Outputs.chunk03192) (.one 3193 Outputs.chunk03193)))) (.fork 3214 (.fork 3212 (.fork 3211 (.fork 3210
    (.one 3210 Outputs.chunk03210) (.one 3211 Outputs.chunk03211)) (.one 3212 Outputs.chunk03212)) (.fork 3213
    (.one 3213 Outputs.chunk03213) (.one 3214 Outputs.chunk03214))) (.fork 3217 (.fork 3216 (.fork 3215 (.one 3215
    Outputs.chunk03215) (.one 3216 Outputs.chunk03216)) (.one 3217 Outputs.chunk03217)) (.fork 3250 (.one 3250
    Outputs.chunk03250) (.one 3251 Outputs.chunk03251))))) (.fork 3267 (.fork 3260 (.fork 3258 (.fork 3257
    (.fork 3256 (.one 3256 Outputs.chunk03256) (.one 3257 Outputs.chunk03257)) (.one 3258 Outputs.chunk03258))
    (.fork 3259 (.one 3259 Outputs.chunk03259) (.one 3260 Outputs.chunk03260))) (.fork 3263 (.fork 3262 (.fork 3261
    (.one 3261 Outputs.chunk03261) (.one 3262 Outputs.chunk03262)) (.one 3263 Outputs.chunk03263)) (.fork 3264
    (.one 3264 Outputs.chunk03264) (.one 3267 Outputs.chunk03267)))) (.fork 3272 (.fork 3270 (.fork 3269 (.fork 3268
    (.one 3268 Outputs.chunk03268) (.one 3269 Outputs.chunk03269)) (.one 3270 Outputs.chunk03270)) (.fork 3271
    (.one 3271 Outputs.chunk03271) (.one 3272 Outputs.chunk03272))) (.fork 3274 (.fork 3273 (.one 3273
    Outputs.chunk03273) (.one 3274 Outputs.chunk03274)) (.fork 3275 (.one 3275 Outputs.chunk03275) (.one 3279
    Outputs.chunk03279)))))) (.fork 3299 (.fork 3289 (.fork 3284 (.fork 3282 (.fork 3281 (.fork 3280 (.one 3280
    Outputs.chunk03280) (.one 3281 Outputs.chunk03281)) (.one 3282 Outputs.chunk03282)) (.fork 3283 (.one 3283
    Outputs.chunk03283) (.one 3284 Outputs.chunk03284))) (.fork 3287 (.fork 3286 (.fork 3285 (.one 3285
    Outputs.chunk03285) (.one 3286 Outputs.chunk03286)) (.one 3287 Outputs.chunk03287)) (.fork 3288 (.one 3288
    Outputs.chunk03288) (.one 3289 Outputs.chunk03289)))) (.fork 3294 (.fork 3292 (.fork 3291 (.fork 3290 (.one 3290
    Outputs.chunk03290) (.one 3291 Outputs.chunk03291)) (.one 3292 Outputs.chunk03292)) (.fork 3293 (.one 3293
    Outputs.chunk03293) (.one 3294 Outputs.chunk03294))) (.fork 3297 (.fork 3296 (.fork 3295 (.one 3295
    Outputs.chunk03295) (.one 3296 Outputs.chunk03296)) (.one 3297 Outputs.chunk03297)) (.fork 3298 (.one 3298
    Outputs.chunk03298) (.one 3299 Outputs.chunk03299))))) (.fork 3309 (.fork 3304 (.fork 3302 (.fork 3301
    (.fork 3300 (.one 3300 Outputs.chunk03300) (.one 3301 Outputs.chunk03301)) (.one 3302 Outputs.chunk03302))
    (.fork 3303 (.one 3303 Outputs.chunk03303) (.one 3304 Outputs.chunk03304))) (.fork 3307 (.fork 3306 (.fork 3305
    (.one 3305 Outputs.chunk03305) (.one 3306 Outputs.chunk03306)) (.one 3307 Outputs.chunk03307)) (.fork 3308
    (.one 3308 Outputs.chunk03308) (.one 3309 Outputs.chunk03309)))) (.fork 3314 (.fork 3312 (.fork 3311 (.fork 3310
    (.one 3310 Outputs.chunk03310) (.one 3311 Outputs.chunk03311)) (.one 3312 Outputs.chunk03312)) (.fork 3313
    (.one 3313 Outputs.chunk03313) (.one 3314 Outputs.chunk03314))) (.fork 3316 (.fork 3315 (.one 3315
    Outputs.chunk03315) (.one 3316 Outputs.chunk03316)) (.fork 3317 (.one 3317 Outputs.chunk03317) (.one 3318
    Outputs.chunk03318))))))) (.fork 3357 (.fork 3338 (.fork 3328 (.fork 3323 (.fork 3321 (.fork 3320 (.fork 3319
    (.one 3319 Outputs.chunk03319) (.one 3320 Outputs.chunk03320)) (.one 3321 Outputs.chunk03321)) (.fork 3322
    (.one 3322 Outputs.chunk03322) (.one 3323 Outputs.chunk03323))) (.fork 3326 (.fork 3325 (.fork 3324 (.one 3324
    Outputs.chunk03324) (.one 3325 Outputs.chunk03325)) (.one 3326 Outputs.chunk03326)) (.fork 3327 (.one 3327
    Outputs.chunk03327) (.one 3328 Outputs.chunk03328)))) (.fork 3333 (.fork 3331 (.fork 3330 (.fork 3329 (.one 3329
    Outputs.chunk03329) (.one 3330 Outputs.chunk03330)) (.one 3331 Outputs.chunk03331)) (.fork 3332 (.one 3332
    Outputs.chunk03332) (.one 3333 Outputs.chunk03333))) (.fork 3336 (.fork 3335 (.fork 3334 (.one 3334
    Outputs.chunk03334) (.one 3335 Outputs.chunk03335)) (.one 3336 Outputs.chunk03336)) (.fork 3337 (.one 3337
    Outputs.chunk03337) (.one 3338 Outputs.chunk03338))))) (.fork 3348 (.fork 3343 (.fork 3341 (.fork 3340
    (.fork 3339 (.one 3339 Outputs.chunk03339) (.one 3340 Outputs.chunk03340)) (.one 3341 Outputs.chunk03341))
    (.fork 3342 (.one 3342 Outputs.chunk03342) (.one 3343 Outputs.chunk03343))) (.fork 3346 (.fork 3345 (.fork 3344
    (.one 3344 Outputs.chunk03344) (.one 3345 Outputs.chunk03345)) (.one 3346 Outputs.chunk03346)) (.fork 3347
    (.one 3347 Outputs.chunk03347) (.one 3348 Outputs.chunk03348)))) (.fork 3353 (.fork 3351 (.fork 3350 (.fork 3349
    (.one 3349 Outputs.chunk03349) (.one 3350 Outputs.chunk03350)) (.one 3351 Outputs.chunk03351)) (.fork 3352
    (.one 3352 Outputs.chunk03352) (.one 3353 Outputs.chunk03353))) (.fork 3355 (.fork 3354 (.one 3354
    Outputs.chunk03354) (.one 3355 Outputs.chunk03355)) (.fork 3356 (.one 3356 Outputs.chunk03356) (.one 3357
    Outputs.chunk03357)))))) (.fork 3377 (.fork 3367 (.fork 3362 (.fork 3360 (.fork 3359 (.fork 3358 (.one 3358
    Outputs.chunk03358) (.one 3359 Outputs.chunk03359)) (.one 3360 Outputs.chunk03360)) (.fork 3361 (.one 3361
    Outputs.chunk03361) (.one 3362 Outputs.chunk03362))) (.fork 3365 (.fork 3364 (.fork 3363 (.one 3363
    Outputs.chunk03363) (.one 3364 Outputs.chunk03364)) (.one 3365 Outputs.chunk03365)) (.fork 3366 (.one 3366
    Outputs.chunk03366) (.one 3367 Outputs.chunk03367)))) (.fork 3372 (.fork 3370 (.fork 3369 (.fork 3368 (.one 3368
    Outputs.chunk03368) (.one 3369 Outputs.chunk03369)) (.one 3370 Outputs.chunk03370)) (.fork 3371 (.one 3371
    Outputs.chunk03371) (.one 3372 Outputs.chunk03372))) (.fork 3375 (.fork 3374 (.fork 3373 (.one 3373
    Outputs.chunk03373) (.one 3374 Outputs.chunk03374)) (.one 3375 Outputs.chunk03375)) (.fork 3376 (.one 3376
    Outputs.chunk03376) (.one 3377 Outputs.chunk03377))))) (.fork 3387 (.fork 3382 (.fork 3380 (.fork 3379
    (.fork 3378 (.one 3378 Outputs.chunk03378) (.one 3379 Outputs.chunk03379)) (.one 3380 Outputs.chunk03380))
    (.fork 3381 (.one 3381 Outputs.chunk03381) (.one 3382 Outputs.chunk03382))) (.fork 3385 (.fork 3384 (.fork 3383
    (.one 3383 Outputs.chunk03383) (.one 3384 Outputs.chunk03384)) (.one 3385 Outputs.chunk03385)) (.fork 3386
    (.one 3386 Outputs.chunk03386) (.one 3387 Outputs.chunk03387)))) (.fork 3392 (.fork 3390 (.fork 3389 (.fork 3388
    (.one 3388 Outputs.chunk03388) (.one 3389 Outputs.chunk03389)) (.one 3390 Outputs.chunk03390)) (.fork 3391
    (.one 3391 Outputs.chunk03391) (.one 3392 Outputs.chunk03392))) (.fork 3394 (.fork 3393 (.one 3393
    Outputs.chunk03393) (.one 3394 Outputs.chunk03394)) (.fork 3395 (.one 3395 Outputs.chunk03395) (.one 3396
    Outputs.chunk03396))))))))
  cstart := ChunkTree.get (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37 CopyStarts.chunk00037))
    (.one 38 CopyStarts.chunk00038))
  copy := ChunkTree.get (.fork 300 (.fork 274 (.fork 261 (.fork 259 (.fork 258 (.one 258 Copies.chunk00258) (.one 259
    Copies.chunk00259)) (.fork 260 (.one 260 Copies.chunk00260) (.one 261 Copies.chunk00261))) (.fork 273 (.fork 262
    (.one 262 Copies.chunk00262) (.one 273 Copies.chunk00273)) (.one 274 Copies.chunk00274))) (.fork 295 (.fork 285
    (.fork 284 (.one 284 Copies.chunk00284) (.one 285 Copies.chunk00285)) (.fork 292 (.one 292 Copies.chunk00292)
    (.one 295 Copies.chunk00295))) (.fork 297 (.fork 296 (.one 296 Copies.chunk00296) (.one 297 Copies.chunk00297))
    (.one 300 Copies.chunk00300)))) (.fork 308 (.fork 305 (.fork 302 (.fork 301 (.one 301 Copies.chunk00301)
    (.one 302 Copies.chunk00302)) (.fork 304 (.one 304 Copies.chunk00304) (.one 305 Copies.chunk00305))) (.fork 307
    (.fork 306 (.one 306 Copies.chunk00306) (.one 307 Copies.chunk00307)) (.one 308 Copies.chunk00308))) (.fork 314
    (.fork 313 (.fork 309 (.one 309 Copies.chunk00309) (.one 313 Copies.chunk00313)) (.one 314 Copies.chunk00314))
    (.fork 316 (.fork 315 (.one 315 Copies.chunk00315) (.one 316 Copies.chunk00316)) (.one 318 Copies.chunk00318)))))
  label := ChunkTree.get (.fork 1 (.one 1 Labels.chunk00001) (.one 2 Labels.chunk00002))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 76800 to 76807. -/
theorem rows000 : run test 76800 8 = true := by decide +kernel
/-- Rows 76808 to 76815. -/
theorem rows001 : run test 76808 8 = true := by decide +kernel
/-- Rows 76816 to 76823. -/
theorem rows002 : run test 76816 8 = true := by decide +kernel
/-- Rows 76824 to 76831. -/
theorem rows003 : run test 76824 8 = true := by decide +kernel
/-- Rows 76832 to 76839. -/
theorem rows004 : run test 76832 8 = true := by decide +kernel
/-- Rows 76840 to 76847. -/
theorem rows005 : run test 76840 8 = true := by decide +kernel
/-- Rows 76848 to 76855. -/
theorem rows006 : run test 76848 8 = true := by decide +kernel
/-- Rows 76856 to 76863. -/
theorem rows007 : run test 76856 8 = true := by decide +kernel
/-- Rows 76864 to 76871. -/
theorem rows008 : run test 76864 8 = true := by decide +kernel
/-- Rows 76872 to 76879. -/
theorem rows009 : run test 76872 8 = true := by decide +kernel
/-- Rows 76880 to 76887. -/
theorem rows010 : run test 76880 8 = true := by decide +kernel
/-- Rows 76888 to 76895. -/
theorem rows011 : run test 76888 8 = true := by decide +kernel
/-- Rows 76896 to 76903. -/
theorem rows012 : run test 76896 8 = true := by decide +kernel
/-- Rows 76904 to 76911. -/
theorem rows013 : run test 76904 8 = true := by decide +kernel
/-- Rows 76912 to 76919. -/
theorem rows014 : run test 76912 8 = true := by decide +kernel
/-- Rows 76920 to 76927. -/
theorem rows015 : run test 76920 8 = true := by decide +kernel
/-- Rows 76928 to 76935. -/
theorem rows016 : run test 76928 8 = true := by decide +kernel
/-- Rows 76936 to 76943. -/
theorem rows017 : run test 76936 8 = true := by decide +kernel
/-- Rows 76944 to 76951. -/
theorem rows018 : run test 76944 8 = true := by decide +kernel
/-- Rows 76952 to 76959. -/
theorem rows019 : run test 76952 8 = true := by decide +kernel
/-- Rows 76960 to 76967. -/
theorem rows020 : run test 76960 8 = true := by decide +kernel
/-- Rows 76968 to 76975. -/
theorem rows021 : run test 76968 8 = true := by decide +kernel
/-- Rows 76976 to 76983. -/
theorem rows022 : run test 76976 8 = true := by decide +kernel
/-- Rows 76984 to 76991. -/
theorem rows023 : run test 76984 8 = true := by decide +kernel
/-- Rows 76992 to 76999. -/
theorem rows024 : run test 76992 8 = true := by decide +kernel
/-- Rows 77000 to 77007. -/
theorem rows025 : run test 77000 8 = true := by decide +kernel
/-- Rows 77008 to 77015. -/
theorem rows026 : run test 77008 8 = true := by decide +kernel
/-- Rows 77016 to 77023. -/
theorem rows027 : run test 77016 8 = true := by decide +kernel
/-- Rows 77024 to 77031. -/
theorem rows028 : run test 77024 8 = true := by decide +kernel
/-- Rows 77032 to 77039. -/
theorem rows029 : run test 77032 8 = true := by decide +kernel
/-- Rows 77040 to 77047. -/
theorem rows030 : run test 77040 8 = true := by decide +kernel
/-- Rows 77048 to 77055. -/
theorem rows031 : run test 77048 8 = true := by decide +kernel
/-- Rows 77056 to 77063. -/
theorem rows032 : run test 77056 8 = true := by decide +kernel
/-- Rows 77064 to 77071. -/
theorem rows033 : run test 77064 8 = true := by decide +kernel
/-- Rows 77072 to 77079. -/
theorem rows034 : run test 77072 8 = true := by decide +kernel
/-- Rows 77080 to 77087. -/
theorem rows035 : run test 77080 8 = true := by decide +kernel
/-- Rows 77088 to 77095. -/
theorem rows036 : run test 77088 8 = true := by decide +kernel
/-- Rows 77096 to 77103. -/
theorem rows037 : run test 77096 8 = true := by decide +kernel
/-- Rows 77104 to 77111. -/
theorem rows038 : run test 77104 8 = true := by decide +kernel
/-- Rows 77112 to 77119. -/
theorem rows039 : run test 77112 8 = true := by decide +kernel
/-- Rows 77120 to 77127. -/
theorem rows040 : run test 77120 8 = true := by decide +kernel
/-- Rows 77128 to 77135. -/
theorem rows041 : run test 77128 8 = true := by decide +kernel
/-- Rows 77136 to 77143. -/
theorem rows042 : run test 77136 8 = true := by decide +kernel
/-- Rows 77144 to 77151. -/
theorem rows043 : run test 77144 8 = true := by decide +kernel
/-- Rows 77152 to 77159. -/
theorem rows044 : run test 77152 8 = true := by decide +kernel
/-- Rows 77160 to 77167. -/
theorem rows045 : run test 77160 8 = true := by decide +kernel
/-- Rows 77168 to 77175. -/
theorem rows046 : run test 77168 8 = true := by decide +kernel
/-- Rows 77176 to 77183. -/
theorem rows047 : run test 77176 8 = true := by decide +kernel
/-- Rows 77184 to 77191. -/
theorem rows048 : run test 77184 8 = true := by decide +kernel
/-- Rows 77192 to 77199. -/
theorem rows049 : run test 77192 8 = true := by decide +kernel
/-- Rows 77200 to 77207. -/
theorem rows050 : run test 77200 8 = true := by decide +kernel
/-- Rows 77208 to 77215. -/
theorem rows051 : run test 77208 8 = true := by decide +kernel
/-- Rows 77216 to 77223. -/
theorem rows052 : run test 77216 8 = true := by decide +kernel
/-- Rows 77224 to 77231. -/
theorem rows053 : run test 77224 8 = true := by decide +kernel
/-- Rows 77232 to 77239. -/
theorem rows054 : run test 77232 8 = true := by decide +kernel
/-- Rows 77240 to 77247. -/
theorem rows055 : run test 77240 8 = true := by decide +kernel
/-- Rows 77248 to 77255. -/
theorem rows056 : run test 77248 8 = true := by decide +kernel
/-- Rows 77256 to 77263. -/
theorem rows057 : run test 77256 8 = true := by decide +kernel
/-- Rows 77264 to 77271. -/
theorem rows058 : run test 77264 8 = true := by decide +kernel
/-- Rows 77272 to 77279. -/
theorem rows059 : run test 77272 8 = true := by decide +kernel
/-- Rows 77280 to 77287. -/
theorem rows060 : run test 77280 8 = true := by decide +kernel
/-- Rows 77288 to 77295. -/
theorem rows061 : run test 77288 8 = true := by decide +kernel
/-- Rows 77296 to 77303. -/
theorem rows062 : run test 77296 8 = true := by decide +kernel
/-- Rows 77304 to 77311. -/
theorem rows063 : run test 77304 8 = true := by decide +kernel
/-- Rows 77312 to 77319. -/
theorem rows064 : run test 77312 8 = true := by decide +kernel
/-- Rows 77320 to 77327. -/
theorem rows065 : run test 77320 8 = true := by decide +kernel
/-- Rows 77328 to 77335. -/
theorem rows066 : run test 77328 8 = true := by decide +kernel
/-- Rows 77336 to 77343. -/
theorem rows067 : run test 77336 8 = true := by decide +kernel
/-- Rows 77344 to 77351. -/
theorem rows068 : run test 77344 8 = true := by decide +kernel
/-- Rows 77352 to 77359. -/
theorem rows069 : run test 77352 8 = true := by decide +kernel
/-- Rows 77360 to 77367. -/
theorem rows070 : run test 77360 8 = true := by decide +kernel
/-- Rows 77368 to 77375. -/
theorem rows071 : run test 77368 8 = true := by decide +kernel
/-- Rows 77376 to 77383. -/
theorem rows072 : run test 77376 8 = true := by decide +kernel
/-- Rows 77384 to 77391. -/
theorem rows073 : run test 77384 8 = true := by decide +kernel
/-- Rows 77392 to 77399. -/
theorem rows074 : run test 77392 8 = true := by decide +kernel
/-- Rows 77400 to 77407. -/
theorem rows075 : run test 77400 8 = true := by decide +kernel
/-- Rows 77408 to 77415. -/
theorem rows076 : run test 77408 8 = true := by decide +kernel
/-- Rows 77416 to 77423. -/
theorem rows077 : run test 77416 8 = true := by decide +kernel
/-- Rows 77424 to 77431. -/
theorem rows078 : run test 77424 8 = true := by decide +kernel
/-- Rows 77432 to 77439. -/
theorem rows079 : run test 77432 8 = true := by decide +kernel
/-- Rows 77440 to 77447. -/
theorem rows080 : run test 77440 8 = true := by decide +kernel
/-- Rows 77448 to 77455. -/
theorem rows081 : run test 77448 8 = true := by decide +kernel
/-- Rows 77456 to 77463. -/
theorem rows082 : run test 77456 8 = true := by decide +kernel
/-- Rows 77464 to 77471. -/
theorem rows083 : run test 77464 8 = true := by decide +kernel
/-- Rows 77472 to 77479. -/
theorem rows084 : run test 77472 8 = true := by decide +kernel
/-- Rows 77480 to 77487. -/
theorem rows085 : run test 77480 8 = true := by decide +kernel
/-- Rows 77488 to 77495. -/
theorem rows086 : run test 77488 8 = true := by decide +kernel
/-- Rows 77496 to 77503. -/
theorem rows087 : run test 77496 8 = true := by decide +kernel
/-- Rows 77504 to 77511. -/
theorem rows088 : run test 77504 8 = true := by decide +kernel
/-- Rows 77512 to 77519. -/
theorem rows089 : run test 77512 8 = true := by decide +kernel
/-- Rows 77520 to 77527. -/
theorem rows090 : run test 77520 8 = true := by decide +kernel
/-- Rows 77528 to 77535. -/
theorem rows091 : run test 77528 8 = true := by decide +kernel
/-- Rows 77536 to 77543. -/
theorem rows092 : run test 77536 8 = true := by decide +kernel
/-- Rows 77544 to 77551. -/
theorem rows093 : run test 77544 8 = true := by decide +kernel
/-- Rows 77552 to 77559. -/
theorem rows094 : run test 77552 8 = true := by decide +kernel
/-- Rows 77560 to 77567. -/
theorem rows095 : run test 77560 8 = true := by decide +kernel
/-- Rows 77568 to 77575. -/
theorem rows096 : run test 77568 8 = true := by decide +kernel
/-- Rows 77576 to 77583. -/
theorem rows097 : run test 77576 8 = true := by decide +kernel
/-- Rows 77584 to 77591. -/
theorem rows098 : run test 77584 8 = true := by decide +kernel
/-- Rows 77592 to 77599. -/
theorem rows099 : run test 77592 8 = true := by decide +kernel
/-- Rows 77600 to 77607. -/
theorem rows100 : run test 77600 8 = true := by decide +kernel
/-- Rows 77608 to 77615. -/
theorem rows101 : run test 77608 8 = true := by decide +kernel
/-- Rows 77616 to 77623. -/
theorem rows102 : run test 77616 8 = true := by decide +kernel
/-- Rows 77624 to 77631. -/
theorem rows103 : run test 77624 8 = true := by decide +kernel
/-- Rows 77632 to 77639. -/
theorem rows104 : run test 77632 8 = true := by decide +kernel
/-- Rows 77640 to 77647. -/
theorem rows105 : run test 77640 8 = true := by decide +kernel
/-- Rows 77648 to 77655. -/
theorem rows106 : run test 77648 8 = true := by decide +kernel
/-- Rows 77656 to 77663. -/
theorem rows107 : run test 77656 8 = true := by decide +kernel
/-- Rows 77664 to 77671. -/
theorem rows108 : run test 77664 8 = true := by decide +kernel
/-- Rows 77672 to 77679. -/
theorem rows109 : run test 77672 8 = true := by decide +kernel
/-- Rows 77680 to 77687. -/
theorem rows110 : run test 77680 8 = true := by decide +kernel
/-- Rows 77688 to 77695. -/
theorem rows111 : run test 77688 8 = true := by decide +kernel
/-- Rows 77696 to 77703. -/
theorem rows112 : run test 77696 8 = true := by decide +kernel
/-- Rows 77704 to 77711. -/
theorem rows113 : run test 77704 8 = true := by decide +kernel
/-- Rows 77712 to 77719. -/
theorem rows114 : run test 77712 8 = true := by decide +kernel
/-- Rows 77720 to 77727. -/
theorem rows115 : run test 77720 8 = true := by decide +kernel
/-- Rows 77728 to 77735. -/
theorem rows116 : run test 77728 8 = true := by decide +kernel
/-- Rows 77736 to 77743. -/
theorem rows117 : run test 77736 8 = true := by decide +kernel
/-- Rows 77744 to 77751. -/
theorem rows118 : run test 77744 8 = true := by decide +kernel
/-- Rows 77752 to 77759. -/
theorem rows119 : run test 77752 8 = true := by decide +kernel
/-- Rows 77760 to 77767. -/
theorem rows120 : run test 77760 8 = true := by decide +kernel
/-- Rows 77768 to 77775. -/
theorem rows121 : run test 77768 8 = true := by decide +kernel
/-- Rows 77776 to 77783. -/
theorem rows122 : run test 77776 8 = true := by decide +kernel
/-- Rows 77784 to 77791. -/
theorem rows123 : run test 77784 8 = true := by decide +kernel
/-- Rows 77792 to 77799. -/
theorem rows124 : run test 77792 8 = true := by decide +kernel
/-- Rows 77800 to 77807. -/
theorem rows125 : run test 77800 8 = true := by decide +kernel
/-- Rows 77808 to 77815. -/
theorem rows126 : run test 77808 8 = true := by decide +kernel
/-- Rows 77816 to 77823. -/
theorem rows127 : run test 77816 8 = true := by decide +kernel

/-- Rows 76800 to 76927 pass. -/
theorem upto0016 : Upto test 76800 128 :=
  Upto.nil (p := test) (a := 76800) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 76800 to 77055 pass. -/
theorem upto0032 : Upto test 76800 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 76800 to 77183 pass. -/
theorem upto0048 : Upto test 76800 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 76800 to 77311 pass. -/
theorem upto0064 : Upto test 76800 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 76800 to 77439 pass. -/
theorem upto0080 : Upto test 76800 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 76800 to 77567 pass. -/
theorem upto0096 : Upto test 76800 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 76800 to 77695 pass. -/
theorem upto0112 : Upto test 76800 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 76800 to 77823 pass. -/
theorem rows : Upto test 76800 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part075
