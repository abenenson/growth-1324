import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071

/-! Rows 103424 to 104447 of the row test, window 101 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part101` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part101
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[296,297,298,299,300,301,302,303,403,404,405,406,407],[101],[37,50,
    51],[3194,3195,3200,3201,3205,3206,3210,3211,3212,3213,3214,3216,3217,3221,3222,3223,3224,3225,3226,3227,3228,
    3251,3252,3257,3258,3259,3260,3261,3263,3264,3268,3269,3270,3271,3272,3273,3274,3275,3279,3280,3281,3282,3283,
    3284,3285,3286,3289,3290,3291,3292,3293,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308,
    3309,3310,3311,3312,3313,3314,3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,3328,3329,3330,
    3331,3332,3333,3334,3335,3358,3359,3360,3361,3362,3363,3364,3365,3369,3370,3371,3372,3373,3374,3375,3376,3377,
    3379,3380,3381,3382,5477,5478,5479,5480,5481,5482,5483,5484,5485,5486,5487,5488,5489,5490,5491,5492,5493,5494,
    5495,5496,5497,5498,5499,5500,5501,5502,5503,5504,5505,5506,5507,5508,5509,5510,5511,5512,5513,5514,5515,5516,
    5517,5518,5519,5520,5521,5522,5523,5524,5525,5526,5527,5528,5529,5530,5531,5532,5533,5534,5535,5536,5537,5538,
    5539,5540,5541,5542,5543,5544,5545,5546,5547,5548,5549,5550,5551,5552,5553,5554,5555,5556,5557,5558,5559,5560,
    5561,5562,5563,5564,5565,5566,5567,5568,5569,5570,5571,5572,5573,5574],[37,50,51],[277,278,281,285,287,288,297,
    306,307,315,317,318,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475],[9,10],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 302 (.fork 299 (.fork 297 (.fork 296 (.one 296 Edges.chunk00296) (.one 297
    Edges.chunk00297)) (.fork 298 (.one 298 Edges.chunk00298) (.one 299 Edges.chunk00299))) (.fork 301 (.fork 300
    (.one 300 Edges.chunk00300) (.one 301 Edges.chunk00301)) (.one 302 Edges.chunk00302))) (.fork 404 (.fork 403
    (.fork 303 (.one 303 Edges.chunk00303) (.one 403 Edges.chunk00403)) (.one 404 Edges.chunk00404)) (.fork 406
    (.fork 405 (.one 405 Edges.chunk00405) (.one 406 Edges.chunk00406)) (.one 407 Edges.chunk00407))))
  gauge := ChunkTree.get (.one 101 Gauges.chunk00101)
  start := ChunkTree.get (.fork 50 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 50 OutputStarts.chunk00050))
    (.one 51 OutputStarts.chunk00051))
  out := ChunkTree.get (.fork 3374 (.fork 3296 (.fork 3260 (.fork 3221 (.fork 3210 (.fork 3201 (.fork 3195
    (.fork 3194 (.one 3194 Outputs.chunk03194) (.one 3195 Outputs.chunk03195)) (.fork 3200 (.one 3200
    Outputs.chunk03200) (.one 3201 Outputs.chunk03201))) (.fork 3206 (.fork 3205 (.one 3205 Outputs.chunk03205)
    (.one 3206 Outputs.chunk03206)) (.one 3210 Outputs.chunk03210))) (.fork 3214 (.fork 3212 (.fork 3211 (.one 3211
    Outputs.chunk03211) (.one 3212 Outputs.chunk03212)) (.fork 3213 (.one 3213 Outputs.chunk03213) (.one 3214
    Outputs.chunk03214))) (.fork 3217 (.fork 3216 (.one 3216 Outputs.chunk03216) (.one 3217 Outputs.chunk03217))
    (.one 3221 Outputs.chunk03221)))) (.fork 3228 (.fork 3225 (.fork 3223 (.fork 3222 (.one 3222 Outputs.chunk03222)
    (.one 3223 Outputs.chunk03223)) (.fork 3224 (.one 3224 Outputs.chunk03224) (.one 3225 Outputs.chunk03225)))
    (.fork 3227 (.fork 3226 (.one 3226 Outputs.chunk03226) (.one 3227 Outputs.chunk03227)) (.one 3228
    Outputs.chunk03228))) (.fork 3257 (.fork 3252 (.fork 3251 (.one 3251 Outputs.chunk03251) (.one 3252
    Outputs.chunk03252)) (.one 3257 Outputs.chunk03257)) (.fork 3259 (.fork 3258 (.one 3258 Outputs.chunk03258)
    (.one 3259 Outputs.chunk03259)) (.one 3260 Outputs.chunk03260))))) (.fork 3280 (.fork 3271 (.fork 3268
    (.fork 3263 (.fork 3261 (.one 3261 Outputs.chunk03261) (.one 3263 Outputs.chunk03263)) (.fork 3264 (.one 3264
    Outputs.chunk03264) (.one 3268 Outputs.chunk03268))) (.fork 3270 (.fork 3269 (.one 3269 Outputs.chunk03269)
    (.one 3270 Outputs.chunk03270)) (.one 3271 Outputs.chunk03271))) (.fork 3274 (.fork 3273 (.fork 3272 (.one 3272
    Outputs.chunk03272) (.one 3273 Outputs.chunk03273)) (.one 3274 Outputs.chunk03274)) (.fork 3279 (.fork 3275
    (.one 3275 Outputs.chunk03275) (.one 3279 Outputs.chunk03279)) (.one 3280 Outputs.chunk03280)))) (.fork 3289
    (.fork 3284 (.fork 3282 (.fork 3281 (.one 3281 Outputs.chunk03281) (.one 3282 Outputs.chunk03282)) (.fork 3283
    (.one 3283 Outputs.chunk03283) (.one 3284 Outputs.chunk03284))) (.fork 3286 (.fork 3285 (.one 3285
    Outputs.chunk03285) (.one 3286 Outputs.chunk03286)) (.one 3289 Outputs.chunk03289))) (.fork 3292 (.fork 3291
    (.fork 3290 (.one 3290 Outputs.chunk03290) (.one 3291 Outputs.chunk03291)) (.one 3292 Outputs.chunk03292))
    (.fork 3295 (.fork 3293 (.one 3293 Outputs.chunk03293) (.one 3295 Outputs.chunk03295)) (.one 3296
    Outputs.chunk03296)))))) (.fork 3323 (.fork 3310 (.fork 3303 (.fork 3300 (.fork 3298 (.fork 3297 (.one 3297
    Outputs.chunk03297) (.one 3298 Outputs.chunk03298)) (.fork 3299 (.one 3299 Outputs.chunk03299) (.one 3300
    Outputs.chunk03300))) (.fork 3302 (.fork 3301 (.one 3301 Outputs.chunk03301) (.one 3302 Outputs.chunk03302))
    (.one 3303 Outputs.chunk03303))) (.fork 3307 (.fork 3305 (.fork 3304 (.one 3304 Outputs.chunk03304) (.one 3305
    Outputs.chunk03305)) (.fork 3306 (.one 3306 Outputs.chunk03306) (.one 3307 Outputs.chunk03307))) (.fork 3309
    (.fork 3308 (.one 3308 Outputs.chunk03308) (.one 3309 Outputs.chunk03309)) (.one 3310 Outputs.chunk03310))))
    (.fork 3317 (.fork 3314 (.fork 3312 (.fork 3311 (.one 3311 Outputs.chunk03311) (.one 3312 Outputs.chunk03312))
    (.fork 3313 (.one 3313 Outputs.chunk03313) (.one 3314 Outputs.chunk03314))) (.fork 3316 (.fork 3315 (.one 3315
    Outputs.chunk03315) (.one 3316 Outputs.chunk03316)) (.one 3317 Outputs.chunk03317))) (.fork 3320 (.fork 3319
    (.fork 3318 (.one 3318 Outputs.chunk03318) (.one 3319 Outputs.chunk03319)) (.one 3320 Outputs.chunk03320))
    (.fork 3322 (.fork 3321 (.one 3321 Outputs.chunk03321) (.one 3322 Outputs.chunk03322)) (.one 3323
    Outputs.chunk03323))))) (.fork 3358 (.fork 3330 (.fork 3327 (.fork 3325 (.fork 3324 (.one 3324
    Outputs.chunk03324) (.one 3325 Outputs.chunk03325)) (.fork 3326 (.one 3326 Outputs.chunk03326) (.one 3327
    Outputs.chunk03327))) (.fork 3329 (.fork 3328 (.one 3328 Outputs.chunk03328) (.one 3329 Outputs.chunk03329))
    (.one 3330 Outputs.chunk03330))) (.fork 3333 (.fork 3332 (.fork 3331 (.one 3331 Outputs.chunk03331) (.one 3332
    Outputs.chunk03332)) (.one 3333 Outputs.chunk03333)) (.fork 3335 (.fork 3334 (.one 3334 Outputs.chunk03334)
    (.one 3335 Outputs.chunk03335)) (.one 3358 Outputs.chunk03358)))) (.fork 3365 (.fork 3362 (.fork 3360 (.fork 3359
    (.one 3359 Outputs.chunk03359) (.one 3360 Outputs.chunk03360)) (.fork 3361 (.one 3361 Outputs.chunk03361)
    (.one 3362 Outputs.chunk03362))) (.fork 3364 (.fork 3363 (.one 3363 Outputs.chunk03363) (.one 3364
    Outputs.chunk03364)) (.one 3365 Outputs.chunk03365))) (.fork 3371 (.fork 3370 (.fork 3369 (.one 3369
    Outputs.chunk03369) (.one 3370 Outputs.chunk03370)) (.one 3371 Outputs.chunk03371)) (.fork 3373 (.fork 3372
    (.one 3372 Outputs.chunk03372) (.one 3373 Outputs.chunk03373)) (.one 3374 Outputs.chunk03374))))))) (.fork 5522
    (.fork 5496 (.fork 5483 (.fork 3382 (.fork 3379 (.fork 3376 (.fork 3375 (.one 3375 Outputs.chunk03375) (.one 3376
    Outputs.chunk03376)) (.fork 3377 (.one 3377 Outputs.chunk03377) (.one 3379 Outputs.chunk03379))) (.fork 3381
    (.fork 3380 (.one 3380 Outputs.chunk03380) (.one 3381 Outputs.chunk03381)) (.one 3382 Outputs.chunk03382)))
    (.fork 5480 (.fork 5478 (.fork 5477 (.one 5477 Outputs.chunk05477) (.one 5478 Outputs.chunk05478)) (.fork 5479
    (.one 5479 Outputs.chunk05479) (.one 5480 Outputs.chunk05480))) (.fork 5482 (.fork 5481 (.one 5481
    Outputs.chunk05481) (.one 5482 Outputs.chunk05482)) (.one 5483 Outputs.chunk05483)))) (.fork 5490 (.fork 5487
    (.fork 5485 (.fork 5484 (.one 5484 Outputs.chunk05484) (.one 5485 Outputs.chunk05485)) (.fork 5486 (.one 5486
    Outputs.chunk05486) (.one 5487 Outputs.chunk05487))) (.fork 5489 (.fork 5488 (.one 5488 Outputs.chunk05488)
    (.one 5489 Outputs.chunk05489)) (.one 5490 Outputs.chunk05490))) (.fork 5493 (.fork 5492 (.fork 5491 (.one 5491
    Outputs.chunk05491) (.one 5492 Outputs.chunk05492)) (.one 5493 Outputs.chunk05493)) (.fork 5495 (.fork 5494
    (.one 5494 Outputs.chunk05494) (.one 5495 Outputs.chunk05495)) (.one 5496 Outputs.chunk05496))))) (.fork 5509
    (.fork 5503 (.fork 5500 (.fork 5498 (.fork 5497 (.one 5497 Outputs.chunk05497) (.one 5498 Outputs.chunk05498))
    (.fork 5499 (.one 5499 Outputs.chunk05499) (.one 5500 Outputs.chunk05500))) (.fork 5502 (.fork 5501 (.one 5501
    Outputs.chunk05501) (.one 5502 Outputs.chunk05502)) (.one 5503 Outputs.chunk05503))) (.fork 5506 (.fork 5505
    (.fork 5504 (.one 5504 Outputs.chunk05504) (.one 5505 Outputs.chunk05505)) (.one 5506 Outputs.chunk05506))
    (.fork 5508 (.fork 5507 (.one 5507 Outputs.chunk05507) (.one 5508 Outputs.chunk05508)) (.one 5509
    Outputs.chunk05509)))) (.fork 5516 (.fork 5513 (.fork 5511 (.fork 5510 (.one 5510 Outputs.chunk05510) (.one 5511
    Outputs.chunk05511)) (.fork 5512 (.one 5512 Outputs.chunk05512) (.one 5513 Outputs.chunk05513))) (.fork 5515
    (.fork 5514 (.one 5514 Outputs.chunk05514) (.one 5515 Outputs.chunk05515)) (.one 5516 Outputs.chunk05516)))
    (.fork 5519 (.fork 5518 (.fork 5517 (.one 5517 Outputs.chunk05517) (.one 5518 Outputs.chunk05518)) (.one 5519
    Outputs.chunk05519)) (.fork 5521 (.fork 5520 (.one 5520 Outputs.chunk05520) (.one 5521 Outputs.chunk05521))
    (.one 5522 Outputs.chunk05522)))))) (.fork 5548 (.fork 5535 (.fork 5529 (.fork 5526 (.fork 5524 (.fork 5523
    (.one 5523 Outputs.chunk05523) (.one 5524 Outputs.chunk05524)) (.fork 5525 (.one 5525 Outputs.chunk05525)
    (.one 5526 Outputs.chunk05526))) (.fork 5528 (.fork 5527 (.one 5527 Outputs.chunk05527) (.one 5528
    Outputs.chunk05528)) (.one 5529 Outputs.chunk05529))) (.fork 5532 (.fork 5531 (.fork 5530 (.one 5530
    Outputs.chunk05530) (.one 5531 Outputs.chunk05531)) (.one 5532 Outputs.chunk05532)) (.fork 5534 (.fork 5533
    (.one 5533 Outputs.chunk05533) (.one 5534 Outputs.chunk05534)) (.one 5535 Outputs.chunk05535)))) (.fork 5542
    (.fork 5539 (.fork 5537 (.fork 5536 (.one 5536 Outputs.chunk05536) (.one 5537 Outputs.chunk05537)) (.fork 5538
    (.one 5538 Outputs.chunk05538) (.one 5539 Outputs.chunk05539))) (.fork 5541 (.fork 5540 (.one 5540
    Outputs.chunk05540) (.one 5541 Outputs.chunk05541)) (.one 5542 Outputs.chunk05542))) (.fork 5545 (.fork 5544
    (.fork 5543 (.one 5543 Outputs.chunk05543) (.one 5544 Outputs.chunk05544)) (.one 5545 Outputs.chunk05545))
    (.fork 5547 (.fork 5546 (.one 5546 Outputs.chunk05546) (.one 5547 Outputs.chunk05547)) (.one 5548
    Outputs.chunk05548))))) (.fork 5561 (.fork 5555 (.fork 5552 (.fork 5550 (.fork 5549 (.one 5549
    Outputs.chunk05549) (.one 5550 Outputs.chunk05550)) (.fork 5551 (.one 5551 Outputs.chunk05551) (.one 5552
    Outputs.chunk05552))) (.fork 5554 (.fork 5553 (.one 5553 Outputs.chunk05553) (.one 5554 Outputs.chunk05554))
    (.one 5555 Outputs.chunk05555))) (.fork 5558 (.fork 5557 (.fork 5556 (.one 5556 Outputs.chunk05556) (.one 5557
    Outputs.chunk05557)) (.one 5558 Outputs.chunk05558)) (.fork 5560 (.fork 5559 (.one 5559 Outputs.chunk05559)
    (.one 5560 Outputs.chunk05560)) (.one 5561 Outputs.chunk05561)))) (.fork 5568 (.fork 5565 (.fork 5563 (.fork 5562
    (.one 5562 Outputs.chunk05562) (.one 5563 Outputs.chunk05563)) (.fork 5564 (.one 5564 Outputs.chunk05564)
    (.one 5565 Outputs.chunk05565))) (.fork 5567 (.fork 5566 (.one 5566 Outputs.chunk05566) (.one 5567
    Outputs.chunk05567)) (.one 5568 Outputs.chunk05568))) (.fork 5571 (.fork 5570 (.fork 5569 (.one 5569
    Outputs.chunk05569) (.one 5570 Outputs.chunk05570)) (.one 5571 Outputs.chunk05571)) (.fork 5573 (.fork 5572
    (.one 5572 Outputs.chunk05572) (.one 5573 Outputs.chunk05573)) (.one 5574 Outputs.chunk05574))))))))
  cstart := ChunkTree.get (.fork 50 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 50 CopyStarts.chunk00050))
    (.one 51 CopyStarts.chunk00051))
  copy := ChunkTree.get (.fork 461 (.fork 297 (.fork 285 (.fork 278 (.fork 277 (.one 277 Copies.chunk00277) (.one 278
    Copies.chunk00278)) (.fork 281 (.one 281 Copies.chunk00281) (.one 285 Copies.chunk00285))) (.fork 288 (.fork 287
    (.one 287 Copies.chunk00287) (.one 288 Copies.chunk00288)) (.one 297 Copies.chunk00297))) (.fork 317 (.fork 307
    (.fork 306 (.one 306 Copies.chunk00306) (.one 307 Copies.chunk00307)) (.fork 315 (.one 315 Copies.chunk00315)
    (.one 317 Copies.chunk00317))) (.fork 460 (.fork 318 (.one 318 Copies.chunk00318) (.one 460 Copies.chunk00460))
    (.one 461 Copies.chunk00461)))) (.fork 468 (.fork 465 (.fork 463 (.fork 462 (.one 462 Copies.chunk00462)
    (.one 463 Copies.chunk00463)) (.fork 464 (.one 464 Copies.chunk00464) (.one 465 Copies.chunk00465))) (.fork 467
    (.fork 466 (.one 466 Copies.chunk00466) (.one 467 Copies.chunk00467)) (.one 468 Copies.chunk00468))) (.fork 472
    (.fork 470 (.fork 469 (.one 469 Copies.chunk00469) (.one 470 Copies.chunk00470)) (.fork 471 (.one 471
    Copies.chunk00471) (.one 472 Copies.chunk00472))) (.fork 474 (.fork 473 (.one 473 Copies.chunk00473) (.one 474
    Copies.chunk00474)) (.one 475 Copies.chunk00475)))))
  label := ChunkTree.get (.fork 9 (.one 9 Labels.chunk00009) (.one 10 Labels.chunk00010))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 103424 to 103431. -/
theorem rows000 : run test 103424 8 = true := by decide +kernel
/-- Rows 103432 to 103439. -/
theorem rows001 : run test 103432 8 = true := by decide +kernel
/-- Rows 103440 to 103447. -/
theorem rows002 : run test 103440 8 = true := by decide +kernel
/-- Rows 103448 to 103455. -/
theorem rows003 : run test 103448 8 = true := by decide +kernel
/-- Rows 103456 to 103463. -/
theorem rows004 : run test 103456 8 = true := by decide +kernel
/-- Rows 103464 to 103471. -/
theorem rows005 : run test 103464 8 = true := by decide +kernel
/-- Rows 103472 to 103479. -/
theorem rows006 : run test 103472 8 = true := by decide +kernel
/-- Rows 103480 to 103487. -/
theorem rows007 : run test 103480 8 = true := by decide +kernel
/-- Rows 103488 to 103495. -/
theorem rows008 : run test 103488 8 = true := by decide +kernel
/-- Rows 103496 to 103503. -/
theorem rows009 : run test 103496 8 = true := by decide +kernel
/-- Rows 103504 to 103511. -/
theorem rows010 : run test 103504 8 = true := by decide +kernel
/-- Rows 103512 to 103519. -/
theorem rows011 : run test 103512 8 = true := by decide +kernel
/-- Rows 103520 to 103527. -/
theorem rows012 : run test 103520 8 = true := by decide +kernel
/-- Rows 103528 to 103535. -/
theorem rows013 : run test 103528 8 = true := by decide +kernel
/-- Rows 103536 to 103543. -/
theorem rows014 : run test 103536 8 = true := by decide +kernel
/-- Rows 103544 to 103551. -/
theorem rows015 : run test 103544 8 = true := by decide +kernel
/-- Rows 103552 to 103559. -/
theorem rows016 : run test 103552 8 = true := by decide +kernel
/-- Rows 103560 to 103567. -/
theorem rows017 : run test 103560 8 = true := by decide +kernel
/-- Rows 103568 to 103575. -/
theorem rows018 : run test 103568 8 = true := by decide +kernel
/-- Rows 103576 to 103583. -/
theorem rows019 : run test 103576 8 = true := by decide +kernel
/-- Rows 103584 to 103591. -/
theorem rows020 : run test 103584 8 = true := by decide +kernel
/-- Rows 103592 to 103599. -/
theorem rows021 : run test 103592 8 = true := by decide +kernel
/-- Rows 103600 to 103607. -/
theorem rows022 : run test 103600 8 = true := by decide +kernel
/-- Rows 103608 to 103615. -/
theorem rows023 : run test 103608 8 = true := by decide +kernel
/-- Rows 103616 to 103623. -/
theorem rows024 : run test 103616 8 = true := by decide +kernel
/-- Rows 103624 to 103631. -/
theorem rows025 : run test 103624 8 = true := by decide +kernel
/-- Rows 103632 to 103639. -/
theorem rows026 : run test 103632 8 = true := by decide +kernel
/-- Rows 103640 to 103647. -/
theorem rows027 : run test 103640 8 = true := by decide +kernel
/-- Rows 103648 to 103655. -/
theorem rows028 : run test 103648 8 = true := by decide +kernel
/-- Rows 103656 to 103663. -/
theorem rows029 : run test 103656 8 = true := by decide +kernel
/-- Rows 103664 to 103671. -/
theorem rows030 : run test 103664 8 = true := by decide +kernel
/-- Rows 103672 to 103679. -/
theorem rows031 : run test 103672 8 = true := by decide +kernel
/-- Rows 103680 to 103687. -/
theorem rows032 : run test 103680 8 = true := by decide +kernel
/-- Rows 103688 to 103695. -/
theorem rows033 : run test 103688 8 = true := by decide +kernel
/-- Rows 103696 to 103703. -/
theorem rows034 : run test 103696 8 = true := by decide +kernel
/-- Rows 103704 to 103711. -/
theorem rows035 : run test 103704 8 = true := by decide +kernel
/-- Rows 103712 to 103719. -/
theorem rows036 : run test 103712 8 = true := by decide +kernel
/-- Rows 103720 to 103727. -/
theorem rows037 : run test 103720 8 = true := by decide +kernel
/-- Rows 103728 to 103735. -/
theorem rows038 : run test 103728 8 = true := by decide +kernel
/-- Rows 103736 to 103743. -/
theorem rows039 : run test 103736 8 = true := by decide +kernel
/-- Rows 103744 to 103751. -/
theorem rows040 : run test 103744 8 = true := by decide +kernel
/-- Rows 103752 to 103759. -/
theorem rows041 : run test 103752 8 = true := by decide +kernel
/-- Rows 103760 to 103767. -/
theorem rows042 : run test 103760 8 = true := by decide +kernel
/-- Rows 103768 to 103775. -/
theorem rows043 : run test 103768 8 = true := by decide +kernel
/-- Rows 103776 to 103783. -/
theorem rows044 : run test 103776 8 = true := by decide +kernel
/-- Rows 103784 to 103791. -/
theorem rows045 : run test 103784 8 = true := by decide +kernel
/-- Rows 103792 to 103799. -/
theorem rows046 : run test 103792 8 = true := by decide +kernel
/-- Rows 103800 to 103807. -/
theorem rows047 : run test 103800 8 = true := by decide +kernel
/-- Rows 103808 to 103815. -/
theorem rows048 : run test 103808 8 = true := by decide +kernel
/-- Rows 103816 to 103823. -/
theorem rows049 : run test 103816 8 = true := by decide +kernel
/-- Rows 103824 to 103831. -/
theorem rows050 : run test 103824 8 = true := by decide +kernel
/-- Rows 103832 to 103839. -/
theorem rows051 : run test 103832 8 = true := by decide +kernel
/-- Rows 103840 to 103847. -/
theorem rows052 : run test 103840 8 = true := by decide +kernel
/-- Rows 103848 to 103855. -/
theorem rows053 : run test 103848 8 = true := by decide +kernel
/-- Rows 103856 to 103863. -/
theorem rows054 : run test 103856 8 = true := by decide +kernel
/-- Rows 103864 to 103871. -/
theorem rows055 : run test 103864 8 = true := by decide +kernel
/-- Rows 103872 to 103879. -/
theorem rows056 : run test 103872 8 = true := by decide +kernel
/-- Rows 103880 to 103887. -/
theorem rows057 : run test 103880 8 = true := by decide +kernel
/-- Rows 103888 to 103895. -/
theorem rows058 : run test 103888 8 = true := by decide +kernel
/-- Rows 103896 to 103903. -/
theorem rows059 : run test 103896 8 = true := by decide +kernel
/-- Rows 103904 to 103911. -/
theorem rows060 : run test 103904 8 = true := by decide +kernel
/-- Rows 103912 to 103919. -/
theorem rows061 : run test 103912 8 = true := by decide +kernel
/-- Rows 103920 to 103927. -/
theorem rows062 : run test 103920 8 = true := by decide +kernel
/-- Rows 103928 to 103935. -/
theorem rows063 : run test 103928 8 = true := by decide +kernel
/-- Rows 103936 to 103943. -/
theorem rows064 : run test 103936 8 = true := by decide +kernel
/-- Rows 103944 to 103951. -/
theorem rows065 : run test 103944 8 = true := by decide +kernel
/-- Rows 103952 to 103959. -/
theorem rows066 : run test 103952 8 = true := by decide +kernel
/-- Rows 103960 to 103967. -/
theorem rows067 : run test 103960 8 = true := by decide +kernel
/-- Rows 103968 to 103975. -/
theorem rows068 : run test 103968 8 = true := by decide +kernel
/-- Rows 103976 to 103983. -/
theorem rows069 : run test 103976 8 = true := by decide +kernel
/-- Rows 103984 to 103991. -/
theorem rows070 : run test 103984 8 = true := by decide +kernel
/-- Rows 103992 to 103999. -/
theorem rows071 : run test 103992 8 = true := by decide +kernel
/-- Rows 104000 to 104007. -/
theorem rows072 : run test 104000 8 = true := by decide +kernel
/-- Rows 104008 to 104015. -/
theorem rows073 : run test 104008 8 = true := by decide +kernel
/-- Rows 104016 to 104023. -/
theorem rows074 : run test 104016 8 = true := by decide +kernel
/-- Rows 104024 to 104031. -/
theorem rows075 : run test 104024 8 = true := by decide +kernel
/-- Rows 104032 to 104039. -/
theorem rows076 : run test 104032 8 = true := by decide +kernel
/-- Rows 104040 to 104047. -/
theorem rows077 : run test 104040 8 = true := by decide +kernel
/-- Rows 104048 to 104055. -/
theorem rows078 : run test 104048 8 = true := by decide +kernel
/-- Rows 104056 to 104063. -/
theorem rows079 : run test 104056 8 = true := by decide +kernel
/-- Rows 104064 to 104071. -/
theorem rows080 : run test 104064 8 = true := by decide +kernel
/-- Rows 104072 to 104079. -/
theorem rows081 : run test 104072 8 = true := by decide +kernel
/-- Rows 104080 to 104087. -/
theorem rows082 : run test 104080 8 = true := by decide +kernel
/-- Rows 104088 to 104095. -/
theorem rows083 : run test 104088 8 = true := by decide +kernel
/-- Rows 104096 to 104103. -/
theorem rows084 : run test 104096 8 = true := by decide +kernel
/-- Rows 104104 to 104111. -/
theorem rows085 : run test 104104 8 = true := by decide +kernel
/-- Rows 104112 to 104119. -/
theorem rows086 : run test 104112 8 = true := by decide +kernel
/-- Rows 104120 to 104127. -/
theorem rows087 : run test 104120 8 = true := by decide +kernel
/-- Rows 104128 to 104135. -/
theorem rows088 : run test 104128 8 = true := by decide +kernel
/-- Rows 104136 to 104143. -/
theorem rows089 : run test 104136 8 = true := by decide +kernel
/-- Rows 104144 to 104151. -/
theorem rows090 : run test 104144 8 = true := by decide +kernel
/-- Rows 104152 to 104159. -/
theorem rows091 : run test 104152 8 = true := by decide +kernel
/-- Rows 104160 to 104167. -/
theorem rows092 : run test 104160 8 = true := by decide +kernel
/-- Rows 104168 to 104175. -/
theorem rows093 : run test 104168 8 = true := by decide +kernel
/-- Rows 104176 to 104183. -/
theorem rows094 : run test 104176 8 = true := by decide +kernel
/-- Rows 104184 to 104191. -/
theorem rows095 : run test 104184 8 = true := by decide +kernel
/-- Rows 104192 to 104199. -/
theorem rows096 : run test 104192 8 = true := by decide +kernel
/-- Rows 104200 to 104207. -/
theorem rows097 : run test 104200 8 = true := by decide +kernel
/-- Rows 104208 to 104215. -/
theorem rows098 : run test 104208 8 = true := by decide +kernel
/-- Rows 104216 to 104223. -/
theorem rows099 : run test 104216 8 = true := by decide +kernel
/-- Rows 104224 to 104231. -/
theorem rows100 : run test 104224 8 = true := by decide +kernel
/-- Rows 104232 to 104239. -/
theorem rows101 : run test 104232 8 = true := by decide +kernel
/-- Rows 104240 to 104247. -/
theorem rows102 : run test 104240 8 = true := by decide +kernel
/-- Rows 104248 to 104255. -/
theorem rows103 : run test 104248 8 = true := by decide +kernel
/-- Rows 104256 to 104263. -/
theorem rows104 : run test 104256 8 = true := by decide +kernel
/-- Rows 104264 to 104271. -/
theorem rows105 : run test 104264 8 = true := by decide +kernel
/-- Rows 104272 to 104279. -/
theorem rows106 : run test 104272 8 = true := by decide +kernel
/-- Rows 104280 to 104287. -/
theorem rows107 : run test 104280 8 = true := by decide +kernel
/-- Rows 104288 to 104295. -/
theorem rows108 : run test 104288 8 = true := by decide +kernel
/-- Rows 104296 to 104303. -/
theorem rows109 : run test 104296 8 = true := by decide +kernel
/-- Rows 104304 to 104311. -/
theorem rows110 : run test 104304 8 = true := by decide +kernel
/-- Rows 104312 to 104319. -/
theorem rows111 : run test 104312 8 = true := by decide +kernel
/-- Rows 104320 to 104327. -/
theorem rows112 : run test 104320 8 = true := by decide +kernel
/-- Rows 104328 to 104335. -/
theorem rows113 : run test 104328 8 = true := by decide +kernel
/-- Rows 104336 to 104343. -/
theorem rows114 : run test 104336 8 = true := by decide +kernel
/-- Rows 104344 to 104351. -/
theorem rows115 : run test 104344 8 = true := by decide +kernel
/-- Rows 104352 to 104359. -/
theorem rows116 : run test 104352 8 = true := by decide +kernel
/-- Rows 104360 to 104367. -/
theorem rows117 : run test 104360 8 = true := by decide +kernel
/-- Rows 104368 to 104375. -/
theorem rows118 : run test 104368 8 = true := by decide +kernel
/-- Rows 104376 to 104383. -/
theorem rows119 : run test 104376 8 = true := by decide +kernel
/-- Rows 104384 to 104391. -/
theorem rows120 : run test 104384 8 = true := by decide +kernel
/-- Rows 104392 to 104399. -/
theorem rows121 : run test 104392 8 = true := by decide +kernel
/-- Rows 104400 to 104407. -/
theorem rows122 : run test 104400 8 = true := by decide +kernel
/-- Rows 104408 to 104415. -/
theorem rows123 : run test 104408 8 = true := by decide +kernel
/-- Rows 104416 to 104423. -/
theorem rows124 : run test 104416 8 = true := by decide +kernel
/-- Rows 104424 to 104431. -/
theorem rows125 : run test 104424 8 = true := by decide +kernel
/-- Rows 104432 to 104439. -/
theorem rows126 : run test 104432 8 = true := by decide +kernel
/-- Rows 104440 to 104447. -/
theorem rows127 : run test 104440 8 = true := by decide +kernel

/-- Rows 103424 to 103551 pass. -/
theorem upto0016 : Upto test 103424 128 :=
  Upto.nil (p := test) (a := 103424) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 103424 to 103679 pass. -/
theorem upto0032 : Upto test 103424 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 103424 to 103807 pass. -/
theorem upto0048 : Upto test 103424 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 103424 to 103935 pass. -/
theorem upto0064 : Upto test 103424 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 103424 to 104063 pass. -/
theorem upto0080 : Upto test 103424 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 103424 to 104191 pass. -/
theorem upto0096 : Upto test 103424 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 103424 to 104319 pass. -/
theorem upto0112 : Upto test 103424 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 103424 to 104447 pass. -/
theorem rows : Upto test 103424 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part101
