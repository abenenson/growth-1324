import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045

/-! Rows 77824 to 78847 of the row test, window 76 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part076` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part076
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[300,301,302,303,304,305,306,307],[76],[37,38],[3285,3286,3287,3288,
    3289,3290,3291,3292,3293,3294,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308,3309,3310,
    3311,3312,3313,3314,3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,3328,3329,3330,3331,3332,
    3333,3334,3335,3357,3358,3359,3360,3361,3362,3363,3364,3365,3369,3370,3371,3372,3373,3374,3375,3376,3377,3379,
    3380,3381,3382,3383,3384,3385,3386,3387,3389,3390,3391,3392,3393,3394,3395,3396,3397,3398,3399,3400,3401,3402,
    3403,3404,3405,3406,3407,3408,3409,3410,3411,3412,3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424,
    3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,3435,3436,3437,3438,3439,3440,3441,3442,3443,3444,3445,3446,
    3447,3448,3449,3450,3451,3452,3453,3454,3455,3456,3457,3458,3459,3460,3461,3462,3463,3464,3465,3466,3467,3468,
    3469,3470,3471,3472,3473,3474,3475,3476,3477,3478,3479,3480,3481,3482,3483,3484,3485,3486,3487,3488,3489,3490,
    3491,3492,3493,3494,3495,3496,3497,3498,3499,3500,3501,3502,3503,3504,3505,3506,3507,3508,3509,3510],[37,38],[306,
    307,310,311,312,313,315,316,317,318,319,320,321,322,323,324,325],[2],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 303 (.fork 301 (.fork 300 (.one 300 Edges.chunk00300) (.one 301 Edges.chunk00301))
    (.fork 302 (.one 302 Edges.chunk00302) (.one 303 Edges.chunk00303))) (.fork 305 (.fork 304 (.one 304
    Edges.chunk00304) (.one 305 Edges.chunk00305)) (.fork 306 (.one 306 Edges.chunk00306) (.one 307
    Edges.chunk00307))))
  gauge := ChunkTree.get (.one 76 Gauges.chunk00076)
  start := ChunkTree.get (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38 OutputStarts.chunk00038))
  out := ChunkTree.get (.fork 3410 (.fork 3334 (.fork 3309 (.fork 3297 (.fork 3291 (.fork 3288 (.fork 3286
    (.fork 3285 (.one 3285 Outputs.chunk03285) (.one 3286 Outputs.chunk03286)) (.fork 3287 (.one 3287
    Outputs.chunk03287) (.one 3288 Outputs.chunk03288))) (.fork 3290 (.fork 3289 (.one 3289 Outputs.chunk03289)
    (.one 3290 Outputs.chunk03290)) (.one 3291 Outputs.chunk03291))) (.fork 3294 (.fork 3293 (.fork 3292 (.one 3292
    Outputs.chunk03292) (.one 3293 Outputs.chunk03293)) (.one 3294 Outputs.chunk03294)) (.fork 3296 (.fork 3295
    (.one 3295 Outputs.chunk03295) (.one 3296 Outputs.chunk03296)) (.one 3297 Outputs.chunk03297)))) (.fork 3303
    (.fork 3300 (.fork 3299 (.fork 3298 (.one 3298 Outputs.chunk03298) (.one 3299 Outputs.chunk03299)) (.one 3300
    Outputs.chunk03300)) (.fork 3302 (.fork 3301 (.one 3301 Outputs.chunk03301) (.one 3302 Outputs.chunk03302))
    (.one 3303 Outputs.chunk03303))) (.fork 3306 (.fork 3305 (.fork 3304 (.one 3304 Outputs.chunk03304) (.one 3305
    Outputs.chunk03305)) (.one 3306 Outputs.chunk03306)) (.fork 3308 (.fork 3307 (.one 3307 Outputs.chunk03307)
    (.one 3308 Outputs.chunk03308)) (.one 3309 Outputs.chunk03309))))) (.fork 3322 (.fork 3316 (.fork 3313
    (.fork 3311 (.fork 3310 (.one 3310 Outputs.chunk03310) (.one 3311 Outputs.chunk03311)) (.fork 3312 (.one 3312
    Outputs.chunk03312) (.one 3313 Outputs.chunk03313))) (.fork 3315 (.fork 3314 (.one 3314 Outputs.chunk03314)
    (.one 3315 Outputs.chunk03315)) (.one 3316 Outputs.chunk03316))) (.fork 3319 (.fork 3318 (.fork 3317 (.one 3317
    Outputs.chunk03317) (.one 3318 Outputs.chunk03318)) (.one 3319 Outputs.chunk03319)) (.fork 3321 (.fork 3320
    (.one 3320 Outputs.chunk03320) (.one 3321 Outputs.chunk03321)) (.one 3322 Outputs.chunk03322)))) (.fork 3328
    (.fork 3325 (.fork 3324 (.fork 3323 (.one 3323 Outputs.chunk03323) (.one 3324 Outputs.chunk03324)) (.one 3325
    Outputs.chunk03325)) (.fork 3327 (.fork 3326 (.one 3326 Outputs.chunk03326) (.one 3327 Outputs.chunk03327))
    (.one 3328 Outputs.chunk03328))) (.fork 3331 (.fork 3330 (.fork 3329 (.one 3329 Outputs.chunk03329) (.one 3330
    Outputs.chunk03330)) (.one 3331 Outputs.chunk03331)) (.fork 3333 (.fork 3332 (.one 3332 Outputs.chunk03332)
    (.one 3333 Outputs.chunk03333)) (.one 3334 Outputs.chunk03334)))))) (.fork 3384 (.fork 3371 (.fork 3362
    (.fork 3359 (.fork 3357 (.fork 3335 (.one 3335 Outputs.chunk03335) (.one 3357 Outputs.chunk03357)) (.fork 3358
    (.one 3358 Outputs.chunk03358) (.one 3359 Outputs.chunk03359))) (.fork 3361 (.fork 3360 (.one 3360
    Outputs.chunk03360) (.one 3361 Outputs.chunk03361)) (.one 3362 Outputs.chunk03362))) (.fork 3365 (.fork 3364
    (.fork 3363 (.one 3363 Outputs.chunk03363) (.one 3364 Outputs.chunk03364)) (.one 3365 Outputs.chunk03365))
    (.fork 3370 (.fork 3369 (.one 3369 Outputs.chunk03369) (.one 3370 Outputs.chunk03370)) (.one 3371
    Outputs.chunk03371)))) (.fork 3377 (.fork 3374 (.fork 3373 (.fork 3372 (.one 3372 Outputs.chunk03372) (.one 3373
    Outputs.chunk03373)) (.one 3374 Outputs.chunk03374)) (.fork 3376 (.fork 3375 (.one 3375 Outputs.chunk03375)
    (.one 3376 Outputs.chunk03376)) (.one 3377 Outputs.chunk03377))) (.fork 3381 (.fork 3380 (.fork 3379 (.one 3379
    Outputs.chunk03379) (.one 3380 Outputs.chunk03380)) (.one 3381 Outputs.chunk03381)) (.fork 3383 (.fork 3382
    (.one 3382 Outputs.chunk03382) (.one 3383 Outputs.chunk03383)) (.one 3384 Outputs.chunk03384))))) (.fork 3398
    (.fork 3392 (.fork 3389 (.fork 3386 (.fork 3385 (.one 3385 Outputs.chunk03385) (.one 3386 Outputs.chunk03386))
    (.fork 3387 (.one 3387 Outputs.chunk03387) (.one 3389 Outputs.chunk03389))) (.fork 3391 (.fork 3390 (.one 3390
    Outputs.chunk03390) (.one 3391 Outputs.chunk03391)) (.one 3392 Outputs.chunk03392))) (.fork 3395 (.fork 3394
    (.fork 3393 (.one 3393 Outputs.chunk03393) (.one 3394 Outputs.chunk03394)) (.one 3395 Outputs.chunk03395))
    (.fork 3397 (.fork 3396 (.one 3396 Outputs.chunk03396) (.one 3397 Outputs.chunk03397)) (.one 3398
    Outputs.chunk03398)))) (.fork 3404 (.fork 3401 (.fork 3400 (.fork 3399 (.one 3399 Outputs.chunk03399) (.one 3400
    Outputs.chunk03400)) (.one 3401 Outputs.chunk03401)) (.fork 3403 (.fork 3402 (.one 3402 Outputs.chunk03402)
    (.one 3403 Outputs.chunk03403)) (.one 3404 Outputs.chunk03404))) (.fork 3407 (.fork 3406 (.fork 3405 (.one 3405
    Outputs.chunk03405) (.one 3406 Outputs.chunk03406)) (.one 3407 Outputs.chunk03407)) (.fork 3409 (.fork 3408
    (.one 3408 Outputs.chunk03408) (.one 3409 Outputs.chunk03409)) (.one 3410 Outputs.chunk03410))))))) (.fork 3460
    (.fork 3435 (.fork 3423 (.fork 3417 (.fork 3414 (.fork 3412 (.fork 3411 (.one 3411 Outputs.chunk03411) (.one 3412
    Outputs.chunk03412)) (.fork 3413 (.one 3413 Outputs.chunk03413) (.one 3414 Outputs.chunk03414))) (.fork 3416
    (.fork 3415 (.one 3415 Outputs.chunk03415) (.one 3416 Outputs.chunk03416)) (.one 3417 Outputs.chunk03417)))
    (.fork 3420 (.fork 3419 (.fork 3418 (.one 3418 Outputs.chunk03418) (.one 3419 Outputs.chunk03419)) (.one 3420
    Outputs.chunk03420)) (.fork 3422 (.fork 3421 (.one 3421 Outputs.chunk03421) (.one 3422 Outputs.chunk03422))
    (.one 3423 Outputs.chunk03423)))) (.fork 3429 (.fork 3426 (.fork 3425 (.fork 3424 (.one 3424 Outputs.chunk03424)
    (.one 3425 Outputs.chunk03425)) (.one 3426 Outputs.chunk03426)) (.fork 3428 (.fork 3427 (.one 3427
    Outputs.chunk03427) (.one 3428 Outputs.chunk03428)) (.one 3429 Outputs.chunk03429))) (.fork 3432 (.fork 3431
    (.fork 3430 (.one 3430 Outputs.chunk03430) (.one 3431 Outputs.chunk03431)) (.one 3432 Outputs.chunk03432))
    (.fork 3434 (.fork 3433 (.one 3433 Outputs.chunk03433) (.one 3434 Outputs.chunk03434)) (.one 3435
    Outputs.chunk03435))))) (.fork 3448 (.fork 3442 (.fork 3439 (.fork 3437 (.fork 3436 (.one 3436
    Outputs.chunk03436) (.one 3437 Outputs.chunk03437)) (.fork 3438 (.one 3438 Outputs.chunk03438) (.one 3439
    Outputs.chunk03439))) (.fork 3441 (.fork 3440 (.one 3440 Outputs.chunk03440) (.one 3441 Outputs.chunk03441))
    (.one 3442 Outputs.chunk03442))) (.fork 3445 (.fork 3444 (.fork 3443 (.one 3443 Outputs.chunk03443) (.one 3444
    Outputs.chunk03444)) (.one 3445 Outputs.chunk03445)) (.fork 3447 (.fork 3446 (.one 3446 Outputs.chunk03446)
    (.one 3447 Outputs.chunk03447)) (.one 3448 Outputs.chunk03448)))) (.fork 3454 (.fork 3451 (.fork 3450 (.fork 3449
    (.one 3449 Outputs.chunk03449) (.one 3450 Outputs.chunk03450)) (.one 3451 Outputs.chunk03451)) (.fork 3453
    (.fork 3452 (.one 3452 Outputs.chunk03452) (.one 3453 Outputs.chunk03453)) (.one 3454 Outputs.chunk03454)))
    (.fork 3457 (.fork 3456 (.fork 3455 (.one 3455 Outputs.chunk03455) (.one 3456 Outputs.chunk03456)) (.one 3457
    Outputs.chunk03457)) (.fork 3459 (.fork 3458 (.one 3458 Outputs.chunk03458) (.one 3459 Outputs.chunk03459))
    (.one 3460 Outputs.chunk03460)))))) (.fork 3485 (.fork 3473 (.fork 3467 (.fork 3464 (.fork 3462 (.fork 3461
    (.one 3461 Outputs.chunk03461) (.one 3462 Outputs.chunk03462)) (.fork 3463 (.one 3463 Outputs.chunk03463)
    (.one 3464 Outputs.chunk03464))) (.fork 3466 (.fork 3465 (.one 3465 Outputs.chunk03465) (.one 3466
    Outputs.chunk03466)) (.one 3467 Outputs.chunk03467))) (.fork 3470 (.fork 3469 (.fork 3468 (.one 3468
    Outputs.chunk03468) (.one 3469 Outputs.chunk03469)) (.one 3470 Outputs.chunk03470)) (.fork 3472 (.fork 3471
    (.one 3471 Outputs.chunk03471) (.one 3472 Outputs.chunk03472)) (.one 3473 Outputs.chunk03473)))) (.fork 3479
    (.fork 3476 (.fork 3475 (.fork 3474 (.one 3474 Outputs.chunk03474) (.one 3475 Outputs.chunk03475)) (.one 3476
    Outputs.chunk03476)) (.fork 3478 (.fork 3477 (.one 3477 Outputs.chunk03477) (.one 3478 Outputs.chunk03478))
    (.one 3479 Outputs.chunk03479))) (.fork 3482 (.fork 3481 (.fork 3480 (.one 3480 Outputs.chunk03480) (.one 3481
    Outputs.chunk03481)) (.one 3482 Outputs.chunk03482)) (.fork 3484 (.fork 3483 (.one 3483 Outputs.chunk03483)
    (.one 3484 Outputs.chunk03484)) (.one 3485 Outputs.chunk03485))))) (.fork 3498 (.fork 3492 (.fork 3489
    (.fork 3487 (.fork 3486 (.one 3486 Outputs.chunk03486) (.one 3487 Outputs.chunk03487)) (.fork 3488 (.one 3488
    Outputs.chunk03488) (.one 3489 Outputs.chunk03489))) (.fork 3491 (.fork 3490 (.one 3490 Outputs.chunk03490)
    (.one 3491 Outputs.chunk03491)) (.one 3492 Outputs.chunk03492))) (.fork 3495 (.fork 3494 (.fork 3493 (.one 3493
    Outputs.chunk03493) (.one 3494 Outputs.chunk03494)) (.one 3495 Outputs.chunk03495)) (.fork 3497 (.fork 3496
    (.one 3496 Outputs.chunk03496) (.one 3497 Outputs.chunk03497)) (.one 3498 Outputs.chunk03498)))) (.fork 3504
    (.fork 3501 (.fork 3500 (.fork 3499 (.one 3499 Outputs.chunk03499) (.one 3500 Outputs.chunk03500)) (.one 3501
    Outputs.chunk03501)) (.fork 3503 (.fork 3502 (.one 3502 Outputs.chunk03502) (.one 3503 Outputs.chunk03503))
    (.one 3504 Outputs.chunk03504))) (.fork 3507 (.fork 3506 (.fork 3505 (.one 3505 Outputs.chunk03505) (.one 3506
    Outputs.chunk03506)) (.one 3507 Outputs.chunk03507)) (.fork 3509 (.fork 3508 (.one 3508 Outputs.chunk03508)
    (.one 3509 Outputs.chunk03509)) (.one 3510 Outputs.chunk03510))))))))
  cstart := ChunkTree.get (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 38 CopyStarts.chunk00038))
  copy := ChunkTree.get (.fork 317 (.fork 312 (.fork 310 (.fork 307 (.fork 306 (.one 306 Copies.chunk00306) (.one 307
    Copies.chunk00307)) (.one 310 Copies.chunk00310)) (.fork 311 (.one 311 Copies.chunk00311) (.one 312
    Copies.chunk00312))) (.fork 315 (.fork 313 (.one 313 Copies.chunk00313) (.one 315 Copies.chunk00315)) (.fork 316
    (.one 316 Copies.chunk00316) (.one 317 Copies.chunk00317)))) (.fork 321 (.fork 319 (.fork 318 (.one 318
    Copies.chunk00318) (.one 319 Copies.chunk00319)) (.fork 320 (.one 320 Copies.chunk00320) (.one 321
    Copies.chunk00321))) (.fork 323 (.fork 322 (.one 322 Copies.chunk00322) (.one 323 Copies.chunk00323)) (.fork 324
    (.one 324 Copies.chunk00324) (.one 325 Copies.chunk00325)))))
  label := ChunkTree.get (.one 2 Labels.chunk00002)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 77824 to 77831. -/
theorem rows000 : run test 77824 8 = true := by decide +kernel
/-- Rows 77832 to 77839. -/
theorem rows001 : run test 77832 8 = true := by decide +kernel
/-- Rows 77840 to 77847. -/
theorem rows002 : run test 77840 8 = true := by decide +kernel
/-- Rows 77848 to 77855. -/
theorem rows003 : run test 77848 8 = true := by decide +kernel
/-- Rows 77856 to 77863. -/
theorem rows004 : run test 77856 8 = true := by decide +kernel
/-- Rows 77864 to 77871. -/
theorem rows005 : run test 77864 8 = true := by decide +kernel
/-- Rows 77872 to 77879. -/
theorem rows006 : run test 77872 8 = true := by decide +kernel
/-- Rows 77880 to 77887. -/
theorem rows007 : run test 77880 8 = true := by decide +kernel
/-- Rows 77888 to 77895. -/
theorem rows008 : run test 77888 8 = true := by decide +kernel
/-- Rows 77896 to 77903. -/
theorem rows009 : run test 77896 8 = true := by decide +kernel
/-- Rows 77904 to 77911. -/
theorem rows010 : run test 77904 8 = true := by decide +kernel
/-- Rows 77912 to 77919. -/
theorem rows011 : run test 77912 8 = true := by decide +kernel
/-- Rows 77920 to 77927. -/
theorem rows012 : run test 77920 8 = true := by decide +kernel
/-- Rows 77928 to 77935. -/
theorem rows013 : run test 77928 8 = true := by decide +kernel
/-- Rows 77936 to 77943. -/
theorem rows014 : run test 77936 8 = true := by decide +kernel
/-- Rows 77944 to 77951. -/
theorem rows015 : run test 77944 8 = true := by decide +kernel
/-- Rows 77952 to 77959. -/
theorem rows016 : run test 77952 8 = true := by decide +kernel
/-- Rows 77960 to 77967. -/
theorem rows017 : run test 77960 8 = true := by decide +kernel
/-- Rows 77968 to 77975. -/
theorem rows018 : run test 77968 8 = true := by decide +kernel
/-- Rows 77976 to 77983. -/
theorem rows019 : run test 77976 8 = true := by decide +kernel
/-- Rows 77984 to 77991. -/
theorem rows020 : run test 77984 8 = true := by decide +kernel
/-- Rows 77992 to 77999. -/
theorem rows021 : run test 77992 8 = true := by decide +kernel
/-- Rows 78000 to 78007. -/
theorem rows022 : run test 78000 8 = true := by decide +kernel
/-- Rows 78008 to 78015. -/
theorem rows023 : run test 78008 8 = true := by decide +kernel
/-- Rows 78016 to 78023. -/
theorem rows024 : run test 78016 8 = true := by decide +kernel
/-- Rows 78024 to 78031. -/
theorem rows025 : run test 78024 8 = true := by decide +kernel
/-- Rows 78032 to 78039. -/
theorem rows026 : run test 78032 8 = true := by decide +kernel
/-- Rows 78040 to 78047. -/
theorem rows027 : run test 78040 8 = true := by decide +kernel
/-- Rows 78048 to 78055. -/
theorem rows028 : run test 78048 8 = true := by decide +kernel
/-- Rows 78056 to 78063. -/
theorem rows029 : run test 78056 8 = true := by decide +kernel
/-- Rows 78064 to 78071. -/
theorem rows030 : run test 78064 8 = true := by decide +kernel
/-- Rows 78072 to 78079. -/
theorem rows031 : run test 78072 8 = true := by decide +kernel
/-- Rows 78080 to 78087. -/
theorem rows032 : run test 78080 8 = true := by decide +kernel
/-- Rows 78088 to 78095. -/
theorem rows033 : run test 78088 8 = true := by decide +kernel
/-- Rows 78096 to 78103. -/
theorem rows034 : run test 78096 8 = true := by decide +kernel
/-- Rows 78104 to 78111. -/
theorem rows035 : run test 78104 8 = true := by decide +kernel
/-- Rows 78112 to 78119. -/
theorem rows036 : run test 78112 8 = true := by decide +kernel
/-- Rows 78120 to 78127. -/
theorem rows037 : run test 78120 8 = true := by decide +kernel
/-- Rows 78128 to 78135. -/
theorem rows038 : run test 78128 8 = true := by decide +kernel
/-- Rows 78136 to 78143. -/
theorem rows039 : run test 78136 8 = true := by decide +kernel
/-- Rows 78144 to 78151. -/
theorem rows040 : run test 78144 8 = true := by decide +kernel
/-- Rows 78152 to 78159. -/
theorem rows041 : run test 78152 8 = true := by decide +kernel
/-- Rows 78160 to 78167. -/
theorem rows042 : run test 78160 8 = true := by decide +kernel
/-- Rows 78168 to 78175. -/
theorem rows043 : run test 78168 8 = true := by decide +kernel
/-- Rows 78176 to 78183. -/
theorem rows044 : run test 78176 8 = true := by decide +kernel
/-- Rows 78184 to 78191. -/
theorem rows045 : run test 78184 8 = true := by decide +kernel
/-- Rows 78192 to 78199. -/
theorem rows046 : run test 78192 8 = true := by decide +kernel
/-- Rows 78200 to 78207. -/
theorem rows047 : run test 78200 8 = true := by decide +kernel
/-- Rows 78208 to 78215. -/
theorem rows048 : run test 78208 8 = true := by decide +kernel
/-- Rows 78216 to 78223. -/
theorem rows049 : run test 78216 8 = true := by decide +kernel
/-- Rows 78224 to 78231. -/
theorem rows050 : run test 78224 8 = true := by decide +kernel
/-- Rows 78232 to 78239. -/
theorem rows051 : run test 78232 8 = true := by decide +kernel
/-- Rows 78240 to 78247. -/
theorem rows052 : run test 78240 8 = true := by decide +kernel
/-- Rows 78248 to 78255. -/
theorem rows053 : run test 78248 8 = true := by decide +kernel
/-- Rows 78256 to 78263. -/
theorem rows054 : run test 78256 8 = true := by decide +kernel
/-- Rows 78264 to 78271. -/
theorem rows055 : run test 78264 8 = true := by decide +kernel
/-- Rows 78272 to 78279. -/
theorem rows056 : run test 78272 8 = true := by decide +kernel
/-- Rows 78280 to 78287. -/
theorem rows057 : run test 78280 8 = true := by decide +kernel
/-- Rows 78288 to 78295. -/
theorem rows058 : run test 78288 8 = true := by decide +kernel
/-- Rows 78296 to 78303. -/
theorem rows059 : run test 78296 8 = true := by decide +kernel
/-- Rows 78304 to 78311. -/
theorem rows060 : run test 78304 8 = true := by decide +kernel
/-- Rows 78312 to 78319. -/
theorem rows061 : run test 78312 8 = true := by decide +kernel
/-- Rows 78320 to 78327. -/
theorem rows062 : run test 78320 8 = true := by decide +kernel
/-- Rows 78328 to 78335. -/
theorem rows063 : run test 78328 8 = true := by decide +kernel
/-- Rows 78336 to 78343. -/
theorem rows064 : run test 78336 8 = true := by decide +kernel
/-- Rows 78344 to 78351. -/
theorem rows065 : run test 78344 8 = true := by decide +kernel
/-- Rows 78352 to 78359. -/
theorem rows066 : run test 78352 8 = true := by decide +kernel
/-- Rows 78360 to 78367. -/
theorem rows067 : run test 78360 8 = true := by decide +kernel
/-- Rows 78368 to 78375. -/
theorem rows068 : run test 78368 8 = true := by decide +kernel
/-- Rows 78376 to 78383. -/
theorem rows069 : run test 78376 8 = true := by decide +kernel
/-- Rows 78384 to 78391. -/
theorem rows070 : run test 78384 8 = true := by decide +kernel
/-- Rows 78392 to 78399. -/
theorem rows071 : run test 78392 8 = true := by decide +kernel
/-- Rows 78400 to 78407. -/
theorem rows072 : run test 78400 8 = true := by decide +kernel
/-- Rows 78408 to 78415. -/
theorem rows073 : run test 78408 8 = true := by decide +kernel
/-- Rows 78416 to 78423. -/
theorem rows074 : run test 78416 8 = true := by decide +kernel
/-- Rows 78424 to 78431. -/
theorem rows075 : run test 78424 8 = true := by decide +kernel
/-- Rows 78432 to 78439. -/
theorem rows076 : run test 78432 8 = true := by decide +kernel
/-- Rows 78440 to 78447. -/
theorem rows077 : run test 78440 8 = true := by decide +kernel
/-- Rows 78448 to 78455. -/
theorem rows078 : run test 78448 8 = true := by decide +kernel
/-- Rows 78456 to 78463. -/
theorem rows079 : run test 78456 8 = true := by decide +kernel
/-- Rows 78464 to 78471. -/
theorem rows080 : run test 78464 8 = true := by decide +kernel
/-- Rows 78472 to 78479. -/
theorem rows081 : run test 78472 8 = true := by decide +kernel
/-- Rows 78480 to 78487. -/
theorem rows082 : run test 78480 8 = true := by decide +kernel
/-- Rows 78488 to 78495. -/
theorem rows083 : run test 78488 8 = true := by decide +kernel
/-- Rows 78496 to 78503. -/
theorem rows084 : run test 78496 8 = true := by decide +kernel
/-- Rows 78504 to 78511. -/
theorem rows085 : run test 78504 8 = true := by decide +kernel
/-- Rows 78512 to 78519. -/
theorem rows086 : run test 78512 8 = true := by decide +kernel
/-- Rows 78520 to 78527. -/
theorem rows087 : run test 78520 8 = true := by decide +kernel
/-- Rows 78528 to 78535. -/
theorem rows088 : run test 78528 8 = true := by decide +kernel
/-- Rows 78536 to 78543. -/
theorem rows089 : run test 78536 8 = true := by decide +kernel
/-- Rows 78544 to 78551. -/
theorem rows090 : run test 78544 8 = true := by decide +kernel
/-- Rows 78552 to 78559. -/
theorem rows091 : run test 78552 8 = true := by decide +kernel
/-- Rows 78560 to 78567. -/
theorem rows092 : run test 78560 8 = true := by decide +kernel
/-- Rows 78568 to 78575. -/
theorem rows093 : run test 78568 8 = true := by decide +kernel
/-- Rows 78576 to 78583. -/
theorem rows094 : run test 78576 8 = true := by decide +kernel
/-- Rows 78584 to 78591. -/
theorem rows095 : run test 78584 8 = true := by decide +kernel
/-- Rows 78592 to 78599. -/
theorem rows096 : run test 78592 8 = true := by decide +kernel
/-- Rows 78600 to 78607. -/
theorem rows097 : run test 78600 8 = true := by decide +kernel
/-- Rows 78608 to 78615. -/
theorem rows098 : run test 78608 8 = true := by decide +kernel
/-- Rows 78616 to 78623. -/
theorem rows099 : run test 78616 8 = true := by decide +kernel
/-- Rows 78624 to 78631. -/
theorem rows100 : run test 78624 8 = true := by decide +kernel
/-- Rows 78632 to 78639. -/
theorem rows101 : run test 78632 8 = true := by decide +kernel
/-- Rows 78640 to 78647. -/
theorem rows102 : run test 78640 8 = true := by decide +kernel
/-- Rows 78648 to 78655. -/
theorem rows103 : run test 78648 8 = true := by decide +kernel
/-- Rows 78656 to 78663. -/
theorem rows104 : run test 78656 8 = true := by decide +kernel
/-- Rows 78664 to 78671. -/
theorem rows105 : run test 78664 8 = true := by decide +kernel
/-- Rows 78672 to 78679. -/
theorem rows106 : run test 78672 8 = true := by decide +kernel
/-- Rows 78680 to 78687. -/
theorem rows107 : run test 78680 8 = true := by decide +kernel
/-- Rows 78688 to 78695. -/
theorem rows108 : run test 78688 8 = true := by decide +kernel
/-- Rows 78696 to 78703. -/
theorem rows109 : run test 78696 8 = true := by decide +kernel
/-- Rows 78704 to 78711. -/
theorem rows110 : run test 78704 8 = true := by decide +kernel
/-- Rows 78712 to 78719. -/
theorem rows111 : run test 78712 8 = true := by decide +kernel
/-- Rows 78720 to 78727. -/
theorem rows112 : run test 78720 8 = true := by decide +kernel
/-- Rows 78728 to 78735. -/
theorem rows113 : run test 78728 8 = true := by decide +kernel
/-- Rows 78736 to 78743. -/
theorem rows114 : run test 78736 8 = true := by decide +kernel
/-- Rows 78744 to 78751. -/
theorem rows115 : run test 78744 8 = true := by decide +kernel
/-- Rows 78752 to 78759. -/
theorem rows116 : run test 78752 8 = true := by decide +kernel
/-- Rows 78760 to 78767. -/
theorem rows117 : run test 78760 8 = true := by decide +kernel
/-- Rows 78768 to 78775. -/
theorem rows118 : run test 78768 8 = true := by decide +kernel
/-- Rows 78776 to 78783. -/
theorem rows119 : run test 78776 8 = true := by decide +kernel
/-- Rows 78784 to 78791. -/
theorem rows120 : run test 78784 8 = true := by decide +kernel
/-- Rows 78792 to 78799. -/
theorem rows121 : run test 78792 8 = true := by decide +kernel
/-- Rows 78800 to 78807. -/
theorem rows122 : run test 78800 8 = true := by decide +kernel
/-- Rows 78808 to 78815. -/
theorem rows123 : run test 78808 8 = true := by decide +kernel
/-- Rows 78816 to 78823. -/
theorem rows124 : run test 78816 8 = true := by decide +kernel
/-- Rows 78824 to 78831. -/
theorem rows125 : run test 78824 8 = true := by decide +kernel
/-- Rows 78832 to 78839. -/
theorem rows126 : run test 78832 8 = true := by decide +kernel
/-- Rows 78840 to 78847. -/
theorem rows127 : run test 78840 8 = true := by decide +kernel

/-- Rows 77824 to 77951 pass. -/
theorem upto0016 : Upto test 77824 128 :=
  Upto.nil (p := test) (a := 77824) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 77824 to 78079 pass. -/
theorem upto0032 : Upto test 77824 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 77824 to 78207 pass. -/
theorem upto0048 : Upto test 77824 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 77824 to 78335 pass. -/
theorem upto0064 : Upto test 77824 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 77824 to 78463 pass. -/
theorem upto0080 : Upto test 77824 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 77824 to 78591 pass. -/
theorem upto0096 : Upto test 77824 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 77824 to 78719 pass. -/
theorem upto0112 : Upto test 77824 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 77824 to 78847 pass. -/
theorem rows : Upto test 77824 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part076
