import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part170

/-! Rows 280576 to 281599 of the row test, window 274 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part274` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part274
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[298,299,301,302,303,304,305,306,307,308,309,310,312,313,314,315,1095,
    1096,1097,1098,1099],[274],[37,38,39,136,137],[3240,3241,3242,3243,3244,3245,3246,3247,3248,3253,3254,3265,3266,
    3276,3277,3336,3337,3339,3342,3343,3344,3345,3346,3347,3348,3349,3350,3351,3352,3353,3354,3355,3366,3367,3377,
    3378,3387,3388,3396,3397,3418,3425,3432,3439,3446,3448,3449,3450,3451,3452,3453,3454,3455,3456,3466,3467,3469,
    3471,3472,3473,3474,3475,3476,3479,3482,3483,3484,3485,3486,3488,3491,3492,3493,3494,3495,3496,3497,3498,3499,
    3500,3501,3502,3503,3504,3505,3506,3507,3508,3509,3510,3511,3512,3513,3514,3515,3516,3517,3518,3519,3520,3521,
    3522,3523,3524,3525,3526,3527,3528,3529,3530,3531,3532,3533,3534,3535,3536,3537,3538,3539,3540,3541,3542,3543,
    3544,3547,3548,3550,3551,3552,3553,3554,3556,3557,3558,3559,3560,3561,3562,3563,3564,3565,3566,3567,3568,3569,
    3570,3571,3572,3573,3574,3575,3576,3577,3578,3579,3586,3587,3588,3589,3590,3591,3592,3593,3604,3605,3609,3610,
    3614,3615,3618,3619,3622,3623,3633,3634,3636,3639,3640,3641,3642,3643,3644,3645,3646,3647,3648,13275,13276,13277,
    13278,13279,13280,13281,13282,13283,13284,13285,13286,13287,13288,13289,13290,13291,13292,13293,13294,13295,13296,
    13297,13298,13299,13300,13301,13302,13303,13304,13305,13306,13307,13308,13309,13310,13311,13312,13313,13314,13315,
    13316,13317,13318],[37,38,39,137],[290,291,294,298,303,308,309,314,316,318,320,321,323,324,325,326,327,328,329,
    330,333,334,336,337,338,339,341,343,344,346,347,348,899,900,901,902],[45,46],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 309 (.fork 304 (.fork 301 (.fork 299 (.fork 298 (.one 298 Edges.chunk00298) (.one 299
    Edges.chunk00299)) (.one 301 Edges.chunk00301)) (.fork 303 (.fork 302 (.one 302 Edges.chunk00302) (.one 303
    Edges.chunk00303)) (.one 304 Edges.chunk00304))) (.fork 307 (.fork 306 (.fork 305 (.one 305 Edges.chunk00305)
    (.one 306 Edges.chunk00306)) (.one 307 Edges.chunk00307)) (.fork 308 (.one 308 Edges.chunk00308) (.one 309
    Edges.chunk00309)))) (.fork 315 (.fork 313 (.fork 312 (.fork 310 (.one 310 Edges.chunk00310) (.one 312
    Edges.chunk00312)) (.one 313 Edges.chunk00313)) (.fork 314 (.one 314 Edges.chunk00314) (.one 315
    Edges.chunk00315))) (.fork 1097 (.fork 1096 (.fork 1095 (.one 1095 Edges.chunk01095) (.one 1096
    Edges.chunk01096)) (.one 1097 Edges.chunk01097)) (.fork 1098 (.one 1098 Edges.chunk01098) (.one 1099
    Edges.chunk01099)))))
  gauge := ChunkTree.get (.one 274 Gauges.chunk00274)
  start := ChunkTree.get (.fork 39 (.fork 38 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38
    OutputStarts.chunk00038)) (.one 39 OutputStarts.chunk00039)) (.fork 136 (.one 136 OutputStarts.chunk00136)
    (.one 137 OutputStarts.chunk00137)))
  out := ChunkTree.get (.fork 3535 (.fork 3471 (.fork 3352 (.fork 3277 (.fork 3247 (.fork 3243 (.fork 3241
    (.fork 3240 (.one 3240 Outputs.chunk03240) (.one 3241 Outputs.chunk03241)) (.fork 3242 (.one 3242
    Outputs.chunk03242) (.one 3243 Outputs.chunk03243))) (.fork 3245 (.fork 3244 (.one 3244 Outputs.chunk03244)
    (.one 3245 Outputs.chunk03245)) (.fork 3246 (.one 3246 Outputs.chunk03246) (.one 3247 Outputs.chunk03247))))
    (.fork 3265 (.fork 3253 (.fork 3248 (.one 3248 Outputs.chunk03248) (.one 3253 Outputs.chunk03253)) (.fork 3254
    (.one 3254 Outputs.chunk03254) (.one 3265 Outputs.chunk03265))) (.fork 3276 (.fork 3266 (.one 3266
    Outputs.chunk03266) (.one 3276 Outputs.chunk03276)) (.one 3277 Outputs.chunk03277)))) (.fork 3345 (.fork 3342
    (.fork 3337 (.fork 3336 (.one 3336 Outputs.chunk03336) (.one 3337 Outputs.chunk03337)) (.fork 3339 (.one 3339
    Outputs.chunk03339) (.one 3342 Outputs.chunk03342))) (.fork 3344 (.fork 3343 (.one 3343 Outputs.chunk03343)
    (.one 3344 Outputs.chunk03344)) (.one 3345 Outputs.chunk03345))) (.fork 3349 (.fork 3347 (.fork 3346 (.one 3346
    Outputs.chunk03346) (.one 3347 Outputs.chunk03347)) (.fork 3348 (.one 3348 Outputs.chunk03348) (.one 3349
    Outputs.chunk03349))) (.fork 3351 (.fork 3350 (.one 3350 Outputs.chunk03350) (.one 3351 Outputs.chunk03351))
    (.one 3352 Outputs.chunk03352))))) (.fork 3439 (.fork 3387 (.fork 3366 (.fork 3354 (.fork 3353 (.one 3353
    Outputs.chunk03353) (.one 3354 Outputs.chunk03354)) (.fork 3355 (.one 3355 Outputs.chunk03355) (.one 3366
    Outputs.chunk03366))) (.fork 3377 (.fork 3367 (.one 3367 Outputs.chunk03367) (.one 3377 Outputs.chunk03377))
    (.fork 3378 (.one 3378 Outputs.chunk03378) (.one 3387 Outputs.chunk03387)))) (.fork 3418 (.fork 3396 (.fork 3388
    (.one 3388 Outputs.chunk03388) (.one 3396 Outputs.chunk03396)) (.fork 3397 (.one 3397 Outputs.chunk03397)
    (.one 3418 Outputs.chunk03418))) (.fork 3432 (.fork 3425 (.one 3425 Outputs.chunk03425) (.one 3432
    Outputs.chunk03432)) (.one 3439 Outputs.chunk03439)))) (.fork 3453 (.fork 3450 (.fork 3448 (.fork 3446 (.one 3446
    Outputs.chunk03446) (.one 3448 Outputs.chunk03448)) (.fork 3449 (.one 3449 Outputs.chunk03449) (.one 3450
    Outputs.chunk03450))) (.fork 3452 (.fork 3451 (.one 3451 Outputs.chunk03451) (.one 3452 Outputs.chunk03452))
    (.one 3453 Outputs.chunk03453))) (.fork 3466 (.fork 3455 (.fork 3454 (.one 3454 Outputs.chunk03454) (.one 3455
    Outputs.chunk03455)) (.fork 3456 (.one 3456 Outputs.chunk03456) (.one 3466 Outputs.chunk03466))) (.fork 3469
    (.fork 3467 (.one 3467 Outputs.chunk03467) (.one 3469 Outputs.chunk03469)) (.one 3471 Outputs.chunk03471))))))
    (.fork 3507 (.fork 3493 (.fork 3483 (.fork 3475 (.fork 3473 (.fork 3472 (.one 3472 Outputs.chunk03472) (.one 3473
    Outputs.chunk03473)) (.fork 3474 (.one 3474 Outputs.chunk03474) (.one 3475 Outputs.chunk03475))) (.fork 3479
    (.fork 3476 (.one 3476 Outputs.chunk03476) (.one 3479 Outputs.chunk03479)) (.fork 3482 (.one 3482
    Outputs.chunk03482) (.one 3483 Outputs.chunk03483)))) (.fork 3488 (.fork 3485 (.fork 3484 (.one 3484
    Outputs.chunk03484) (.one 3485 Outputs.chunk03485)) (.fork 3486 (.one 3486 Outputs.chunk03486) (.one 3488
    Outputs.chunk03488))) (.fork 3492 (.fork 3491 (.one 3491 Outputs.chunk03491) (.one 3492 Outputs.chunk03492))
    (.one 3493 Outputs.chunk03493)))) (.fork 3500 (.fork 3497 (.fork 3495 (.fork 3494 (.one 3494 Outputs.chunk03494)
    (.one 3495 Outputs.chunk03495)) (.fork 3496 (.one 3496 Outputs.chunk03496) (.one 3497 Outputs.chunk03497)))
    (.fork 3499 (.fork 3498 (.one 3498 Outputs.chunk03498) (.one 3499 Outputs.chunk03499)) (.one 3500
    Outputs.chunk03500))) (.fork 3504 (.fork 3502 (.fork 3501 (.one 3501 Outputs.chunk03501) (.one 3502
    Outputs.chunk03502)) (.fork 3503 (.one 3503 Outputs.chunk03503) (.one 3504 Outputs.chunk03504))) (.fork 3506
    (.fork 3505 (.one 3505 Outputs.chunk03505) (.one 3506 Outputs.chunk03506)) (.one 3507 Outputs.chunk03507)))))
    (.fork 3521 (.fork 3514 (.fork 3511 (.fork 3509 (.fork 3508 (.one 3508 Outputs.chunk03508) (.one 3509
    Outputs.chunk03509)) (.fork 3510 (.one 3510 Outputs.chunk03510) (.one 3511 Outputs.chunk03511))) (.fork 3513
    (.fork 3512 (.one 3512 Outputs.chunk03512) (.one 3513 Outputs.chunk03513)) (.one 3514 Outputs.chunk03514)))
    (.fork 3518 (.fork 3516 (.fork 3515 (.one 3515 Outputs.chunk03515) (.one 3516 Outputs.chunk03516)) (.fork 3517
    (.one 3517 Outputs.chunk03517) (.one 3518 Outputs.chunk03518))) (.fork 3520 (.fork 3519 (.one 3519
    Outputs.chunk03519) (.one 3520 Outputs.chunk03520)) (.one 3521 Outputs.chunk03521)))) (.fork 3528 (.fork 3525
    (.fork 3523 (.fork 3522 (.one 3522 Outputs.chunk03522) (.one 3523 Outputs.chunk03523)) (.fork 3524 (.one 3524
    Outputs.chunk03524) (.one 3525 Outputs.chunk03525))) (.fork 3527 (.fork 3526 (.one 3526 Outputs.chunk03526)
    (.one 3527 Outputs.chunk03527)) (.one 3528 Outputs.chunk03528))) (.fork 3532 (.fork 3530 (.fork 3529 (.one 3529
    Outputs.chunk03529) (.one 3530 Outputs.chunk03530)) (.fork 3531 (.one 3531 Outputs.chunk03531) (.one 3532
    Outputs.chunk03532))) (.fork 3534 (.fork 3533 (.one 3533 Outputs.chunk03533) (.one 3534 Outputs.chunk03534))
    (.one 3535 Outputs.chunk03535))))))) (.fork 3623 (.fork 3568 (.fork 3553 (.fork 3543 (.fork 3539 (.fork 3537
    (.fork 3536 (.one 3536 Outputs.chunk03536) (.one 3537 Outputs.chunk03537)) (.fork 3538 (.one 3538
    Outputs.chunk03538) (.one 3539 Outputs.chunk03539))) (.fork 3541 (.fork 3540 (.one 3540 Outputs.chunk03540)
    (.one 3541 Outputs.chunk03541)) (.fork 3542 (.one 3542 Outputs.chunk03542) (.one 3543 Outputs.chunk03543))))
    (.fork 3550 (.fork 3547 (.fork 3544 (.one 3544 Outputs.chunk03544) (.one 3547 Outputs.chunk03547)) (.fork 3548
    (.one 3548 Outputs.chunk03548) (.one 3550 Outputs.chunk03550))) (.fork 3552 (.fork 3551 (.one 3551
    Outputs.chunk03551) (.one 3552 Outputs.chunk03552)) (.one 3553 Outputs.chunk03553)))) (.fork 3561 (.fork 3558
    (.fork 3556 (.fork 3554 (.one 3554 Outputs.chunk03554) (.one 3556 Outputs.chunk03556)) (.fork 3557 (.one 3557
    Outputs.chunk03557) (.one 3558 Outputs.chunk03558))) (.fork 3560 (.fork 3559 (.one 3559 Outputs.chunk03559)
    (.one 3560 Outputs.chunk03560)) (.one 3561 Outputs.chunk03561))) (.fork 3565 (.fork 3563 (.fork 3562 (.one 3562
    Outputs.chunk03562) (.one 3563 Outputs.chunk03563)) (.fork 3564 (.one 3564 Outputs.chunk03564) (.one 3565
    Outputs.chunk03565))) (.fork 3567 (.fork 3566 (.one 3566 Outputs.chunk03566) (.one 3567 Outputs.chunk03567))
    (.one 3568 Outputs.chunk03568))))) (.fork 3589 (.fork 3576 (.fork 3572 (.fork 3570 (.fork 3569 (.one 3569
    Outputs.chunk03569) (.one 3570 Outputs.chunk03570)) (.fork 3571 (.one 3571 Outputs.chunk03571) (.one 3572
    Outputs.chunk03572))) (.fork 3574 (.fork 3573 (.one 3573 Outputs.chunk03573) (.one 3574 Outputs.chunk03574))
    (.fork 3575 (.one 3575 Outputs.chunk03575) (.one 3576 Outputs.chunk03576)))) (.fork 3586 (.fork 3578 (.fork 3577
    (.one 3577 Outputs.chunk03577) (.one 3578 Outputs.chunk03578)) (.fork 3579 (.one 3579 Outputs.chunk03579)
    (.one 3586 Outputs.chunk03586))) (.fork 3588 (.fork 3587 (.one 3587 Outputs.chunk03587) (.one 3588
    Outputs.chunk03588)) (.one 3589 Outputs.chunk03589)))) (.fork 3609 (.fork 3593 (.fork 3591 (.fork 3590 (.one 3590
    Outputs.chunk03590) (.one 3591 Outputs.chunk03591)) (.fork 3592 (.one 3592 Outputs.chunk03592) (.one 3593
    Outputs.chunk03593))) (.fork 3605 (.fork 3604 (.one 3604 Outputs.chunk03604) (.one 3605 Outputs.chunk03605))
    (.one 3609 Outputs.chunk03609))) (.fork 3618 (.fork 3614 (.fork 3610 (.one 3610 Outputs.chunk03610) (.one 3614
    Outputs.chunk03614)) (.fork 3615 (.one 3615 Outputs.chunk03615) (.one 3618 Outputs.chunk03618))) (.fork 3622
    (.fork 3619 (.one 3619 Outputs.chunk03619) (.one 3622 Outputs.chunk03622)) (.one 3623 Outputs.chunk03623))))))
    (.fork 13290 (.fork 13276 (.fork 3643 (.fork 3639 (.fork 3634 (.fork 3633 (.one 3633 Outputs.chunk03633)
    (.one 3634 Outputs.chunk03634)) (.fork 3636 (.one 3636 Outputs.chunk03636) (.one 3639 Outputs.chunk03639)))
    (.fork 3641 (.fork 3640 (.one 3640 Outputs.chunk03640) (.one 3641 Outputs.chunk03641)) (.fork 3642 (.one 3642
    Outputs.chunk03642) (.one 3643 Outputs.chunk03643)))) (.fork 3647 (.fork 3645 (.fork 3644 (.one 3644
    Outputs.chunk03644) (.one 3645 Outputs.chunk03645)) (.fork 3646 (.one 3646 Outputs.chunk03646) (.one 3647
    Outputs.chunk03647))) (.fork 13275 (.fork 3648 (.one 3648 Outputs.chunk03648) (.one 13275 Outputs.chunk13275))
    (.one 13276 Outputs.chunk13276)))) (.fork 13283 (.fork 13280 (.fork 13278 (.fork 13277 (.one 13277
    Outputs.chunk13277) (.one 13278 Outputs.chunk13278)) (.fork 13279 (.one 13279 Outputs.chunk13279) (.one 13280
    Outputs.chunk13280))) (.fork 13282 (.fork 13281 (.one 13281 Outputs.chunk13281) (.one 13282 Outputs.chunk13282))
    (.one 13283 Outputs.chunk13283))) (.fork 13287 (.fork 13285 (.fork 13284 (.one 13284 Outputs.chunk13284)
    (.one 13285 Outputs.chunk13285)) (.fork 13286 (.one 13286 Outputs.chunk13286) (.one 13287 Outputs.chunk13287)))
    (.fork 13289 (.fork 13288 (.one 13288 Outputs.chunk13288) (.one 13289 Outputs.chunk13289)) (.one 13290
    Outputs.chunk13290))))) (.fork 13304 (.fork 13297 (.fork 13294 (.fork 13292 (.fork 13291 (.one 13291
    Outputs.chunk13291) (.one 13292 Outputs.chunk13292)) (.fork 13293 (.one 13293 Outputs.chunk13293) (.one 13294
    Outputs.chunk13294))) (.fork 13296 (.fork 13295 (.one 13295 Outputs.chunk13295) (.one 13296 Outputs.chunk13296))
    (.one 13297 Outputs.chunk13297))) (.fork 13301 (.fork 13299 (.fork 13298 (.one 13298 Outputs.chunk13298)
    (.one 13299 Outputs.chunk13299)) (.fork 13300 (.one 13300 Outputs.chunk13300) (.one 13301 Outputs.chunk13301)))
    (.fork 13303 (.fork 13302 (.one 13302 Outputs.chunk13302) (.one 13303 Outputs.chunk13303)) (.one 13304
    Outputs.chunk13304)))) (.fork 13311 (.fork 13308 (.fork 13306 (.fork 13305 (.one 13305 Outputs.chunk13305)
    (.one 13306 Outputs.chunk13306)) (.fork 13307 (.one 13307 Outputs.chunk13307) (.one 13308 Outputs.chunk13308)))
    (.fork 13310 (.fork 13309 (.one 13309 Outputs.chunk13309) (.one 13310 Outputs.chunk13310)) (.one 13311
    Outputs.chunk13311))) (.fork 13315 (.fork 13313 (.fork 13312 (.one 13312 Outputs.chunk13312) (.one 13313
    Outputs.chunk13313)) (.fork 13314 (.one 13314 Outputs.chunk13314) (.one 13315 Outputs.chunk13315))) (.fork 13317
    (.fork 13316 (.one 13316 Outputs.chunk13316) (.one 13317 Outputs.chunk13317)) (.one 13318
    Outputs.chunk13318))))))))
  cstart := ChunkTree.get (.fork 38 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 38 CopyStarts.chunk00038))
    (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 137 CopyStarts.chunk00137)))
  copy := ChunkTree.get (.fork 328 (.fork 316 (.fork 303 (.fork 294 (.fork 291 (.fork 290 (.one 290
    Copies.chunk00290) (.one 291 Copies.chunk00291)) (.one 294 Copies.chunk00294)) (.fork 298 (.one 298
    Copies.chunk00298) (.one 303 Copies.chunk00303))) (.fork 309 (.fork 308 (.one 308 Copies.chunk00308) (.one 309
    Copies.chunk00309)) (.fork 314 (.one 314 Copies.chunk00314) (.one 316 Copies.chunk00316)))) (.fork 324 (.fork 321
    (.fork 320 (.fork 318 (.one 318 Copies.chunk00318) (.one 320 Copies.chunk00320)) (.one 321 Copies.chunk00321))
    (.fork 323 (.one 323 Copies.chunk00323) (.one 324 Copies.chunk00324))) (.fork 326 (.fork 325 (.one 325
    Copies.chunk00325) (.one 326 Copies.chunk00326)) (.fork 327 (.one 327 Copies.chunk00327) (.one 328
    Copies.chunk00328))))) (.fork 341 (.fork 336 (.fork 333 (.fork 330 (.fork 329 (.one 329 Copies.chunk00329)
    (.one 330 Copies.chunk00330)) (.one 333 Copies.chunk00333)) (.fork 334 (.one 334 Copies.chunk00334) (.one 336
    Copies.chunk00336))) (.fork 338 (.fork 337 (.one 337 Copies.chunk00337) (.one 338 Copies.chunk00338)) (.fork 339
    (.one 339 Copies.chunk00339) (.one 341 Copies.chunk00341)))) (.fork 348 (.fork 346 (.fork 344 (.fork 343
    (.one 343 Copies.chunk00343) (.one 344 Copies.chunk00344)) (.one 346 Copies.chunk00346)) (.fork 347 (.one 347
    Copies.chunk00347) (.one 348 Copies.chunk00348))) (.fork 900 (.fork 899 (.one 899 Copies.chunk00899) (.one 900
    Copies.chunk00900)) (.fork 901 (.one 901 Copies.chunk00901) (.one 902 Copies.chunk00902))))))
  label := ChunkTree.get (.fork 45 (.one 45 Labels.chunk00045) (.one 46 Labels.chunk00046))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 280576 to 280583. -/
theorem rows000 : run test 280576 8 = true := by decide +kernel
/-- Rows 280584 to 280591. -/
theorem rows001 : run test 280584 8 = true := by decide +kernel
/-- Rows 280592 to 280599. -/
theorem rows002 : run test 280592 8 = true := by decide +kernel
/-- Rows 280600 to 280607. -/
theorem rows003 : run test 280600 8 = true := by decide +kernel
/-- Rows 280608 to 280615. -/
theorem rows004 : run test 280608 8 = true := by decide +kernel
/-- Rows 280616 to 280623. -/
theorem rows005 : run test 280616 8 = true := by decide +kernel
/-- Rows 280624 to 280631. -/
theorem rows006 : run test 280624 8 = true := by decide +kernel
/-- Rows 280632 to 280639. -/
theorem rows007 : run test 280632 8 = true := by decide +kernel
/-- Rows 280640 to 280647. -/
theorem rows008 : run test 280640 8 = true := by decide +kernel
/-- Rows 280648 to 280655. -/
theorem rows009 : run test 280648 8 = true := by decide +kernel
/-- Rows 280656 to 280663. -/
theorem rows010 : run test 280656 8 = true := by decide +kernel
/-- Rows 280664 to 280671. -/
theorem rows011 : run test 280664 8 = true := by decide +kernel
/-- Rows 280672 to 280679. -/
theorem rows012 : run test 280672 8 = true := by decide +kernel
/-- Rows 280680 to 280687. -/
theorem rows013 : run test 280680 8 = true := by decide +kernel
/-- Rows 280688 to 280695. -/
theorem rows014 : run test 280688 8 = true := by decide +kernel
/-- Rows 280696 to 280703. -/
theorem rows015 : run test 280696 8 = true := by decide +kernel
/-- Rows 280704 to 280711. -/
theorem rows016 : run test 280704 8 = true := by decide +kernel
/-- Rows 280712 to 280719. -/
theorem rows017 : run test 280712 8 = true := by decide +kernel
/-- Rows 280720 to 280727. -/
theorem rows018 : run test 280720 8 = true := by decide +kernel
/-- Rows 280728 to 280735. -/
theorem rows019 : run test 280728 8 = true := by decide +kernel
/-- Rows 280736 to 280743. -/
theorem rows020 : run test 280736 8 = true := by decide +kernel
/-- Rows 280744 to 280751. -/
theorem rows021 : run test 280744 8 = true := by decide +kernel
/-- Rows 280752 to 280759. -/
theorem rows022 : run test 280752 8 = true := by decide +kernel
/-- Rows 280760 to 280767. -/
theorem rows023 : run test 280760 8 = true := by decide +kernel
/-- Rows 280768 to 280775. -/
theorem rows024 : run test 280768 8 = true := by decide +kernel
/-- Rows 280776 to 280783. -/
theorem rows025 : run test 280776 8 = true := by decide +kernel
/-- Rows 280784 to 280791. -/
theorem rows026 : run test 280784 8 = true := by decide +kernel
/-- Rows 280792 to 280799. -/
theorem rows027 : run test 280792 8 = true := by decide +kernel
/-- Rows 280800 to 280807. -/
theorem rows028 : run test 280800 8 = true := by decide +kernel
/-- Rows 280808 to 280815. -/
theorem rows029 : run test 280808 8 = true := by decide +kernel
/-- Rows 280816 to 280823. -/
theorem rows030 : run test 280816 8 = true := by decide +kernel
/-- Rows 280824 to 280831. -/
theorem rows031 : run test 280824 8 = true := by decide +kernel
/-- Rows 280832 to 280839. -/
theorem rows032 : run test 280832 8 = true := by decide +kernel
/-- Rows 280840 to 280847. -/
theorem rows033 : run test 280840 8 = true := by decide +kernel
/-- Rows 280848 to 280855. -/
theorem rows034 : run test 280848 8 = true := by decide +kernel
/-- Rows 280856 to 280863. -/
theorem rows035 : run test 280856 8 = true := by decide +kernel
/-- Rows 280864 to 280871. -/
theorem rows036 : run test 280864 8 = true := by decide +kernel
/-- Rows 280872 to 280879. -/
theorem rows037 : run test 280872 8 = true := by decide +kernel
/-- Rows 280880 to 280887. -/
theorem rows038 : run test 280880 8 = true := by decide +kernel
/-- Rows 280888 to 280895. -/
theorem rows039 : run test 280888 8 = true := by decide +kernel
/-- Rows 280896 to 280903. -/
theorem rows040 : run test 280896 8 = true := by decide +kernel
/-- Rows 280904 to 280911. -/
theorem rows041 : run test 280904 8 = true := by decide +kernel
/-- Rows 280912 to 280919. -/
theorem rows042 : run test 280912 8 = true := by decide +kernel
/-- Rows 280920 to 280927. -/
theorem rows043 : run test 280920 8 = true := by decide +kernel
/-- Rows 280928 to 280935. -/
theorem rows044 : run test 280928 8 = true := by decide +kernel
/-- Rows 280936 to 280943. -/
theorem rows045 : run test 280936 8 = true := by decide +kernel
/-- Rows 280944 to 280951. -/
theorem rows046 : run test 280944 8 = true := by decide +kernel
/-- Rows 280952 to 280959. -/
theorem rows047 : run test 280952 8 = true := by decide +kernel
/-- Rows 280960 to 280967. -/
theorem rows048 : run test 280960 8 = true := by decide +kernel
/-- Rows 280968 to 280975. -/
theorem rows049 : run test 280968 8 = true := by decide +kernel
/-- Rows 280976 to 280983. -/
theorem rows050 : run test 280976 8 = true := by decide +kernel
/-- Rows 280984 to 280991. -/
theorem rows051 : run test 280984 8 = true := by decide +kernel
/-- Rows 280992 to 280999. -/
theorem rows052 : run test 280992 8 = true := by decide +kernel
/-- Rows 281000 to 281007. -/
theorem rows053 : run test 281000 8 = true := by decide +kernel
/-- Rows 281008 to 281015. -/
theorem rows054 : run test 281008 8 = true := by decide +kernel
/-- Rows 281016 to 281023. -/
theorem rows055 : run test 281016 8 = true := by decide +kernel
/-- Rows 281024 to 281031. -/
theorem rows056 : run test 281024 8 = true := by decide +kernel
/-- Rows 281032 to 281039. -/
theorem rows057 : run test 281032 8 = true := by decide +kernel
/-- Rows 281040 to 281047. -/
theorem rows058 : run test 281040 8 = true := by decide +kernel
/-- Rows 281048 to 281055. -/
theorem rows059 : run test 281048 8 = true := by decide +kernel
/-- Rows 281056 to 281063. -/
theorem rows060 : run test 281056 8 = true := by decide +kernel
/-- Rows 281064 to 281071. -/
theorem rows061 : run test 281064 8 = true := by decide +kernel
/-- Rows 281072 to 281079. -/
theorem rows062 : run test 281072 8 = true := by decide +kernel
/-- Rows 281080 to 281087. -/
theorem rows063 : run test 281080 8 = true := by decide +kernel
/-- Rows 281088 to 281095. -/
theorem rows064 : run test 281088 8 = true := by decide +kernel
/-- Rows 281096 to 281103. -/
theorem rows065 : run test 281096 8 = true := by decide +kernel
/-- Rows 281104 to 281111. -/
theorem rows066 : run test 281104 8 = true := by decide +kernel
/-- Rows 281112 to 281119. -/
theorem rows067 : run test 281112 8 = true := by decide +kernel
/-- Rows 281120 to 281127. -/
theorem rows068 : run test 281120 8 = true := by decide +kernel
/-- Rows 281128 to 281135. -/
theorem rows069 : run test 281128 8 = true := by decide +kernel
/-- Rows 281136 to 281143. -/
theorem rows070 : run test 281136 8 = true := by decide +kernel
/-- Rows 281144 to 281151. -/
theorem rows071 : run test 281144 8 = true := by decide +kernel
/-- Rows 281152 to 281159. -/
theorem rows072 : run test 281152 8 = true := by decide +kernel
/-- Rows 281160 to 281167. -/
theorem rows073 : run test 281160 8 = true := by decide +kernel
/-- Rows 281168 to 281175. -/
theorem rows074 : run test 281168 8 = true := by decide +kernel
/-- Rows 281176 to 281183. -/
theorem rows075 : run test 281176 8 = true := by decide +kernel
/-- Rows 281184 to 281191. -/
theorem rows076 : run test 281184 8 = true := by decide +kernel
/-- Rows 281192 to 281199. -/
theorem rows077 : run test 281192 8 = true := by decide +kernel
/-- Rows 281200 to 281207. -/
theorem rows078 : run test 281200 8 = true := by decide +kernel
/-- Rows 281208 to 281215. -/
theorem rows079 : run test 281208 8 = true := by decide +kernel
/-- Rows 281216 to 281223. -/
theorem rows080 : run test 281216 8 = true := by decide +kernel
/-- Rows 281224 to 281231. -/
theorem rows081 : run test 281224 8 = true := by decide +kernel
/-- Rows 281232 to 281239. -/
theorem rows082 : run test 281232 8 = true := by decide +kernel
/-- Rows 281240 to 281247. -/
theorem rows083 : run test 281240 8 = true := by decide +kernel
/-- Rows 281248 to 281255. -/
theorem rows084 : run test 281248 8 = true := by decide +kernel
/-- Rows 281256 to 281263. -/
theorem rows085 : run test 281256 8 = true := by decide +kernel
/-- Rows 281264 to 281271. -/
theorem rows086 : run test 281264 8 = true := by decide +kernel
/-- Rows 281272 to 281279. -/
theorem rows087 : run test 281272 8 = true := by decide +kernel
/-- Rows 281280 to 281287. -/
theorem rows088 : run test 281280 8 = true := by decide +kernel
/-- Rows 281288 to 281295. -/
theorem rows089 : run test 281288 8 = true := by decide +kernel
/-- Rows 281296 to 281303. -/
theorem rows090 : run test 281296 8 = true := by decide +kernel
/-- Rows 281304 to 281311. -/
theorem rows091 : run test 281304 8 = true := by decide +kernel
/-- Rows 281312 to 281319. -/
theorem rows092 : run test 281312 8 = true := by decide +kernel
/-- Rows 281320 to 281327. -/
theorem rows093 : run test 281320 8 = true := by decide +kernel
/-- Rows 281328 to 281335. -/
theorem rows094 : run test 281328 8 = true := by decide +kernel
/-- Rows 281336 to 281343. -/
theorem rows095 : run test 281336 8 = true := by decide +kernel
/-- Rows 281344 to 281351. -/
theorem rows096 : run test 281344 8 = true := by decide +kernel
/-- Rows 281352 to 281359. -/
theorem rows097 : run test 281352 8 = true := by decide +kernel
/-- Rows 281360 to 281367. -/
theorem rows098 : run test 281360 8 = true := by decide +kernel
/-- Rows 281368 to 281375. -/
theorem rows099 : run test 281368 8 = true := by decide +kernel
/-- Rows 281376 to 281383. -/
theorem rows100 : run test 281376 8 = true := by decide +kernel
/-- Rows 281384 to 281391. -/
theorem rows101 : run test 281384 8 = true := by decide +kernel
/-- Rows 281392 to 281399. -/
theorem rows102 : run test 281392 8 = true := by decide +kernel
/-- Rows 281400 to 281407. -/
theorem rows103 : run test 281400 8 = true := by decide +kernel
/-- Rows 281408 to 281415. -/
theorem rows104 : run test 281408 8 = true := by decide +kernel
/-- Rows 281416 to 281423. -/
theorem rows105 : run test 281416 8 = true := by decide +kernel
/-- Rows 281424 to 281431. -/
theorem rows106 : run test 281424 8 = true := by decide +kernel
/-- Rows 281432 to 281439. -/
theorem rows107 : run test 281432 8 = true := by decide +kernel
/-- Rows 281440 to 281447. -/
theorem rows108 : run test 281440 8 = true := by decide +kernel
/-- Rows 281448 to 281455. -/
theorem rows109 : run test 281448 8 = true := by decide +kernel
/-- Rows 281456 to 281463. -/
theorem rows110 : run test 281456 8 = true := by decide +kernel
/-- Rows 281464 to 281471. -/
theorem rows111 : run test 281464 8 = true := by decide +kernel
/-- Rows 281472 to 281479. -/
theorem rows112 : run test 281472 8 = true := by decide +kernel
/-- Rows 281480 to 281487. -/
theorem rows113 : run test 281480 8 = true := by decide +kernel
/-- Rows 281488 to 281495. -/
theorem rows114 : run test 281488 8 = true := by decide +kernel
/-- Rows 281496 to 281503. -/
theorem rows115 : run test 281496 8 = true := by decide +kernel
/-- Rows 281504 to 281511. -/
theorem rows116 : run test 281504 8 = true := by decide +kernel
/-- Rows 281512 to 281519. -/
theorem rows117 : run test 281512 8 = true := by decide +kernel
/-- Rows 281520 to 281527. -/
theorem rows118 : run test 281520 8 = true := by decide +kernel
/-- Rows 281528 to 281535. -/
theorem rows119 : run test 281528 8 = true := by decide +kernel
/-- Rows 281536 to 281543. -/
theorem rows120 : run test 281536 8 = true := by decide +kernel
/-- Rows 281544 to 281551. -/
theorem rows121 : run test 281544 8 = true := by decide +kernel
/-- Rows 281552 to 281559. -/
theorem rows122 : run test 281552 8 = true := by decide +kernel
/-- Rows 281560 to 281567. -/
theorem rows123 : run test 281560 8 = true := by decide +kernel
/-- Rows 281568 to 281575. -/
theorem rows124 : run test 281568 8 = true := by decide +kernel
/-- Rows 281576 to 281583. -/
theorem rows125 : run test 281576 8 = true := by decide +kernel
/-- Rows 281584 to 281591. -/
theorem rows126 : run test 281584 8 = true := by decide +kernel
/-- Rows 281592 to 281599. -/
theorem rows127 : run test 281592 8 = true := by decide +kernel

/-- Rows 280576 to 280703 pass. -/
theorem upto0016 : Upto test 280576 128 :=
  Upto.nil (p := test) (a := 280576) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 280576 to 280831 pass. -/
theorem upto0032 : Upto test 280576 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 280576 to 280959 pass. -/
theorem upto0048 : Upto test 280576 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 280576 to 281087 pass. -/
theorem upto0064 : Upto test 280576 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 280576 to 281215 pass. -/
theorem upto0080 : Upto test 280576 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 280576 to 281343 pass. -/
theorem upto0096 : Upto test 280576 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 280576 to 281471 pass. -/
theorem upto0112 : Upto test 280576 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 280576 to 281599 pass. -/
theorem rows : Upto test 280576 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part274
