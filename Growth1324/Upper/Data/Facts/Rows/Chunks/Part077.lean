import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045

/-! Rows 78848 to 79871 of the row test, window 77 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part077` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part077
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[304,305,306,307,308,309,310,311],[77],[38,39],[3413,3414,3415,3416,
    3417,3418,3419,3420,3421,3422,3423,3424,3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,3435,3436,3437,3438,
    3439,3440,3441,3442,3443,3444,3445,3446,3458,3459,3460,3461,3462,3463,3464,3465,3466,3468,3469,3470,3471,3472,
    3473,3474,3475,3476,3478,3479,3480,3481,3482,3483,3484,3485,3486,3487,3488,3489,3490,3491,3492,3493,3494,3495,
    3496,3497,3498,3499,3500,3501,3502,3503,3504,3505,3506,3507,3508,3509,3510,3511,3512,3513,3514,3515,3516,3517,
    3518,3519,3520,3521,3522,3523,3524,3525,3526,3527,3528,3529,3530,3531,3532,3533,3534,3535,3536,3537,3538,3539,
    3540,3541,3542,3543,3544,3545,3546,3547,3548,3549,3550,3551,3552,3553,3554,3555,3556,3557,3558,3559,3560,3561,
    3562,3563,3564,3565,3566,3567,3568,3569,3570,3571,3572,3573,3574,3575,3576,3577,3578,3579,3580,3581,3582,3583,
    3584,3585],[38,39],[322,323,324,325,326,327,328,329],[2,3],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 307 (.fork 305 (.fork 304 (.one 304 Edges.chunk00304) (.one 305 Edges.chunk00305))
    (.fork 306 (.one 306 Edges.chunk00306) (.one 307 Edges.chunk00307))) (.fork 309 (.fork 308 (.one 308
    Edges.chunk00308) (.one 309 Edges.chunk00309)) (.fork 310 (.one 310 Edges.chunk00310) (.one 311
    Edges.chunk00311))))
  gauge := ChunkTree.get (.one 77 Gauges.chunk00077)
  start := ChunkTree.get (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 39 OutputStarts.chunk00039))
  out := ChunkTree.get (.fork 3505 (.fork 3463 (.fork 3432 (.fork 3422 (.fork 3417 (.fork 3415 (.fork 3414
    (.fork 3413 (.one 3413 Outputs.chunk03413) (.one 3414 Outputs.chunk03414)) (.one 3415 Outputs.chunk03415))
    (.fork 3416 (.one 3416 Outputs.chunk03416) (.one 3417 Outputs.chunk03417))) (.fork 3420 (.fork 3419 (.fork 3418
    (.one 3418 Outputs.chunk03418) (.one 3419 Outputs.chunk03419)) (.one 3420 Outputs.chunk03420)) (.fork 3421
    (.one 3421 Outputs.chunk03421) (.one 3422 Outputs.chunk03422)))) (.fork 3427 (.fork 3425 (.fork 3424 (.fork 3423
    (.one 3423 Outputs.chunk03423) (.one 3424 Outputs.chunk03424)) (.one 3425 Outputs.chunk03425)) (.fork 3426
    (.one 3426 Outputs.chunk03426) (.one 3427 Outputs.chunk03427))) (.fork 3430 (.fork 3429 (.fork 3428 (.one 3428
    Outputs.chunk03428) (.one 3429 Outputs.chunk03429)) (.one 3430 Outputs.chunk03430)) (.fork 3431 (.one 3431
    Outputs.chunk03431) (.one 3432 Outputs.chunk03432))))) (.fork 3442 (.fork 3437 (.fork 3435 (.fork 3434
    (.fork 3433 (.one 3433 Outputs.chunk03433) (.one 3434 Outputs.chunk03434)) (.one 3435 Outputs.chunk03435))
    (.fork 3436 (.one 3436 Outputs.chunk03436) (.one 3437 Outputs.chunk03437))) (.fork 3440 (.fork 3439 (.fork 3438
    (.one 3438 Outputs.chunk03438) (.one 3439 Outputs.chunk03439)) (.one 3440 Outputs.chunk03440)) (.fork 3441
    (.one 3441 Outputs.chunk03441) (.one 3442 Outputs.chunk03442)))) (.fork 3458 (.fork 3445 (.fork 3444 (.fork 3443
    (.one 3443 Outputs.chunk03443) (.one 3444 Outputs.chunk03444)) (.one 3445 Outputs.chunk03445)) (.fork 3446
    (.one 3446 Outputs.chunk03446) (.one 3458 Outputs.chunk03458))) (.fork 3461 (.fork 3460 (.fork 3459 (.one 3459
    Outputs.chunk03459) (.one 3460 Outputs.chunk03460)) (.one 3461 Outputs.chunk03461)) (.fork 3462 (.one 3462
    Outputs.chunk03462) (.one 3463 Outputs.chunk03463)))))) (.fork 3485 (.fork 3474 (.fork 3469 (.fork 3466
    (.fork 3465 (.fork 3464 (.one 3464 Outputs.chunk03464) (.one 3465 Outputs.chunk03465)) (.one 3466
    Outputs.chunk03466)) (.fork 3468 (.one 3468 Outputs.chunk03468) (.one 3469 Outputs.chunk03469))) (.fork 3472
    (.fork 3471 (.fork 3470 (.one 3470 Outputs.chunk03470) (.one 3471 Outputs.chunk03471)) (.one 3472
    Outputs.chunk03472)) (.fork 3473 (.one 3473 Outputs.chunk03473) (.one 3474 Outputs.chunk03474)))) (.fork 3480
    (.fork 3478 (.fork 3476 (.fork 3475 (.one 3475 Outputs.chunk03475) (.one 3476 Outputs.chunk03476)) (.one 3478
    Outputs.chunk03478)) (.fork 3479 (.one 3479 Outputs.chunk03479) (.one 3480 Outputs.chunk03480))) (.fork 3483
    (.fork 3482 (.fork 3481 (.one 3481 Outputs.chunk03481) (.one 3482 Outputs.chunk03482)) (.one 3483
    Outputs.chunk03483)) (.fork 3484 (.one 3484 Outputs.chunk03484) (.one 3485 Outputs.chunk03485))))) (.fork 3495
    (.fork 3490 (.fork 3488 (.fork 3487 (.fork 3486 (.one 3486 Outputs.chunk03486) (.one 3487 Outputs.chunk03487))
    (.one 3488 Outputs.chunk03488)) (.fork 3489 (.one 3489 Outputs.chunk03489) (.one 3490 Outputs.chunk03490)))
    (.fork 3493 (.fork 3492 (.fork 3491 (.one 3491 Outputs.chunk03491) (.one 3492 Outputs.chunk03492)) (.one 3493
    Outputs.chunk03493)) (.fork 3494 (.one 3494 Outputs.chunk03494) (.one 3495 Outputs.chunk03495)))) (.fork 3500
    (.fork 3498 (.fork 3497 (.fork 3496 (.one 3496 Outputs.chunk03496) (.one 3497 Outputs.chunk03497)) (.one 3498
    Outputs.chunk03498)) (.fork 3499 (.one 3499 Outputs.chunk03499) (.one 3500 Outputs.chunk03500))) (.fork 3503
    (.fork 3502 (.fork 3501 (.one 3501 Outputs.chunk03501) (.one 3502 Outputs.chunk03502)) (.one 3503
    Outputs.chunk03503)) (.fork 3504 (.one 3504 Outputs.chunk03504) (.one 3505 Outputs.chunk03505))))))) (.fork 3545
    (.fork 3525 (.fork 3515 (.fork 3510 (.fork 3508 (.fork 3507 (.fork 3506 (.one 3506 Outputs.chunk03506) (.one 3507
    Outputs.chunk03507)) (.one 3508 Outputs.chunk03508)) (.fork 3509 (.one 3509 Outputs.chunk03509) (.one 3510
    Outputs.chunk03510))) (.fork 3513 (.fork 3512 (.fork 3511 (.one 3511 Outputs.chunk03511) (.one 3512
    Outputs.chunk03512)) (.one 3513 Outputs.chunk03513)) (.fork 3514 (.one 3514 Outputs.chunk03514) (.one 3515
    Outputs.chunk03515)))) (.fork 3520 (.fork 3518 (.fork 3517 (.fork 3516 (.one 3516 Outputs.chunk03516) (.one 3517
    Outputs.chunk03517)) (.one 3518 Outputs.chunk03518)) (.fork 3519 (.one 3519 Outputs.chunk03519) (.one 3520
    Outputs.chunk03520))) (.fork 3523 (.fork 3522 (.fork 3521 (.one 3521 Outputs.chunk03521) (.one 3522
    Outputs.chunk03522)) (.one 3523 Outputs.chunk03523)) (.fork 3524 (.one 3524 Outputs.chunk03524) (.one 3525
    Outputs.chunk03525))))) (.fork 3535 (.fork 3530 (.fork 3528 (.fork 3527 (.fork 3526 (.one 3526
    Outputs.chunk03526) (.one 3527 Outputs.chunk03527)) (.one 3528 Outputs.chunk03528)) (.fork 3529 (.one 3529
    Outputs.chunk03529) (.one 3530 Outputs.chunk03530))) (.fork 3533 (.fork 3532 (.fork 3531 (.one 3531
    Outputs.chunk03531) (.one 3532 Outputs.chunk03532)) (.one 3533 Outputs.chunk03533)) (.fork 3534 (.one 3534
    Outputs.chunk03534) (.one 3535 Outputs.chunk03535)))) (.fork 3540 (.fork 3538 (.fork 3537 (.fork 3536 (.one 3536
    Outputs.chunk03536) (.one 3537 Outputs.chunk03537)) (.one 3538 Outputs.chunk03538)) (.fork 3539 (.one 3539
    Outputs.chunk03539) (.one 3540 Outputs.chunk03540))) (.fork 3543 (.fork 3542 (.fork 3541 (.one 3541
    Outputs.chunk03541) (.one 3542 Outputs.chunk03542)) (.one 3543 Outputs.chunk03543)) (.fork 3544 (.one 3544
    Outputs.chunk03544) (.one 3545 Outputs.chunk03545)))))) (.fork 3565 (.fork 3555 (.fork 3550 (.fork 3548
    (.fork 3547 (.fork 3546 (.one 3546 Outputs.chunk03546) (.one 3547 Outputs.chunk03547)) (.one 3548
    Outputs.chunk03548)) (.fork 3549 (.one 3549 Outputs.chunk03549) (.one 3550 Outputs.chunk03550))) (.fork 3553
    (.fork 3552 (.fork 3551 (.one 3551 Outputs.chunk03551) (.one 3552 Outputs.chunk03552)) (.one 3553
    Outputs.chunk03553)) (.fork 3554 (.one 3554 Outputs.chunk03554) (.one 3555 Outputs.chunk03555)))) (.fork 3560
    (.fork 3558 (.fork 3557 (.fork 3556 (.one 3556 Outputs.chunk03556) (.one 3557 Outputs.chunk03557)) (.one 3558
    Outputs.chunk03558)) (.fork 3559 (.one 3559 Outputs.chunk03559) (.one 3560 Outputs.chunk03560))) (.fork 3563
    (.fork 3562 (.fork 3561 (.one 3561 Outputs.chunk03561) (.one 3562 Outputs.chunk03562)) (.one 3563
    Outputs.chunk03563)) (.fork 3564 (.one 3564 Outputs.chunk03564) (.one 3565 Outputs.chunk03565))))) (.fork 3575
    (.fork 3570 (.fork 3568 (.fork 3567 (.fork 3566 (.one 3566 Outputs.chunk03566) (.one 3567 Outputs.chunk03567))
    (.one 3568 Outputs.chunk03568)) (.fork 3569 (.one 3569 Outputs.chunk03569) (.one 3570 Outputs.chunk03570)))
    (.fork 3573 (.fork 3572 (.fork 3571 (.one 3571 Outputs.chunk03571) (.one 3572 Outputs.chunk03572)) (.one 3573
    Outputs.chunk03573)) (.fork 3574 (.one 3574 Outputs.chunk03574) (.one 3575 Outputs.chunk03575)))) (.fork 3580
    (.fork 3578 (.fork 3577 (.fork 3576 (.one 3576 Outputs.chunk03576) (.one 3577 Outputs.chunk03577)) (.one 3578
    Outputs.chunk03578)) (.fork 3579 (.one 3579 Outputs.chunk03579) (.one 3580 Outputs.chunk03580))) (.fork 3583
    (.fork 3582 (.fork 3581 (.one 3581 Outputs.chunk03581) (.one 3582 Outputs.chunk03582)) (.one 3583
    Outputs.chunk03583)) (.fork 3584 (.one 3584 Outputs.chunk03584) (.one 3585 Outputs.chunk03585))))))))
  cstart := ChunkTree.get (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39 CopyStarts.chunk00039))
  copy := ChunkTree.get (.fork 325 (.fork 323 (.fork 322 (.one 322 Copies.chunk00322) (.one 323 Copies.chunk00323))
    (.fork 324 (.one 324 Copies.chunk00324) (.one 325 Copies.chunk00325))) (.fork 327 (.fork 326 (.one 326
    Copies.chunk00326) (.one 327 Copies.chunk00327)) (.fork 328 (.one 328 Copies.chunk00328) (.one 329
    Copies.chunk00329))))
  label := ChunkTree.get (.fork 2 (.one 2 Labels.chunk00002) (.one 3 Labels.chunk00003))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 78848 to 78855. -/
theorem rows000 : run test 78848 8 = true := by decide +kernel
/-- Rows 78856 to 78863. -/
theorem rows001 : run test 78856 8 = true := by decide +kernel
/-- Rows 78864 to 78871. -/
theorem rows002 : run test 78864 8 = true := by decide +kernel
/-- Rows 78872 to 78879. -/
theorem rows003 : run test 78872 8 = true := by decide +kernel
/-- Rows 78880 to 78887. -/
theorem rows004 : run test 78880 8 = true := by decide +kernel
/-- Rows 78888 to 78895. -/
theorem rows005 : run test 78888 8 = true := by decide +kernel
/-- Rows 78896 to 78903. -/
theorem rows006 : run test 78896 8 = true := by decide +kernel
/-- Rows 78904 to 78911. -/
theorem rows007 : run test 78904 8 = true := by decide +kernel
/-- Rows 78912 to 78919. -/
theorem rows008 : run test 78912 8 = true := by decide +kernel
/-- Rows 78920 to 78927. -/
theorem rows009 : run test 78920 8 = true := by decide +kernel
/-- Rows 78928 to 78935. -/
theorem rows010 : run test 78928 8 = true := by decide +kernel
/-- Rows 78936 to 78943. -/
theorem rows011 : run test 78936 8 = true := by decide +kernel
/-- Rows 78944 to 78951. -/
theorem rows012 : run test 78944 8 = true := by decide +kernel
/-- Rows 78952 to 78959. -/
theorem rows013 : run test 78952 8 = true := by decide +kernel
/-- Rows 78960 to 78967. -/
theorem rows014 : run test 78960 8 = true := by decide +kernel
/-- Rows 78968 to 78975. -/
theorem rows015 : run test 78968 8 = true := by decide +kernel
/-- Rows 78976 to 78983. -/
theorem rows016 : run test 78976 8 = true := by decide +kernel
/-- Rows 78984 to 78991. -/
theorem rows017 : run test 78984 8 = true := by decide +kernel
/-- Rows 78992 to 78999. -/
theorem rows018 : run test 78992 8 = true := by decide +kernel
/-- Rows 79000 to 79007. -/
theorem rows019 : run test 79000 8 = true := by decide +kernel
/-- Rows 79008 to 79015. -/
theorem rows020 : run test 79008 8 = true := by decide +kernel
/-- Rows 79016 to 79023. -/
theorem rows021 : run test 79016 8 = true := by decide +kernel
/-- Rows 79024 to 79031. -/
theorem rows022 : run test 79024 8 = true := by decide +kernel
/-- Rows 79032 to 79039. -/
theorem rows023 : run test 79032 8 = true := by decide +kernel
/-- Rows 79040 to 79047. -/
theorem rows024 : run test 79040 8 = true := by decide +kernel
/-- Rows 79048 to 79055. -/
theorem rows025 : run test 79048 8 = true := by decide +kernel
/-- Rows 79056 to 79063. -/
theorem rows026 : run test 79056 8 = true := by decide +kernel
/-- Rows 79064 to 79071. -/
theorem rows027 : run test 79064 8 = true := by decide +kernel
/-- Rows 79072 to 79079. -/
theorem rows028 : run test 79072 8 = true := by decide +kernel
/-- Rows 79080 to 79087. -/
theorem rows029 : run test 79080 8 = true := by decide +kernel
/-- Rows 79088 to 79095. -/
theorem rows030 : run test 79088 8 = true := by decide +kernel
/-- Rows 79096 to 79103. -/
theorem rows031 : run test 79096 8 = true := by decide +kernel
/-- Rows 79104 to 79111. -/
theorem rows032 : run test 79104 8 = true := by decide +kernel
/-- Rows 79112 to 79119. -/
theorem rows033 : run test 79112 8 = true := by decide +kernel
/-- Rows 79120 to 79127. -/
theorem rows034 : run test 79120 8 = true := by decide +kernel
/-- Rows 79128 to 79135. -/
theorem rows035 : run test 79128 8 = true := by decide +kernel
/-- Rows 79136 to 79143. -/
theorem rows036 : run test 79136 8 = true := by decide +kernel
/-- Rows 79144 to 79151. -/
theorem rows037 : run test 79144 8 = true := by decide +kernel
/-- Rows 79152 to 79159. -/
theorem rows038 : run test 79152 8 = true := by decide +kernel
/-- Rows 79160 to 79167. -/
theorem rows039 : run test 79160 8 = true := by decide +kernel
/-- Rows 79168 to 79175. -/
theorem rows040 : run test 79168 8 = true := by decide +kernel
/-- Rows 79176 to 79183. -/
theorem rows041 : run test 79176 8 = true := by decide +kernel
/-- Rows 79184 to 79191. -/
theorem rows042 : run test 79184 8 = true := by decide +kernel
/-- Rows 79192 to 79199. -/
theorem rows043 : run test 79192 8 = true := by decide +kernel
/-- Rows 79200 to 79207. -/
theorem rows044 : run test 79200 8 = true := by decide +kernel
/-- Rows 79208 to 79215. -/
theorem rows045 : run test 79208 8 = true := by decide +kernel
/-- Rows 79216 to 79223. -/
theorem rows046 : run test 79216 8 = true := by decide +kernel
/-- Rows 79224 to 79231. -/
theorem rows047 : run test 79224 8 = true := by decide +kernel
/-- Rows 79232 to 79239. -/
theorem rows048 : run test 79232 8 = true := by decide +kernel
/-- Rows 79240 to 79247. -/
theorem rows049 : run test 79240 8 = true := by decide +kernel
/-- Rows 79248 to 79255. -/
theorem rows050 : run test 79248 8 = true := by decide +kernel
/-- Rows 79256 to 79263. -/
theorem rows051 : run test 79256 8 = true := by decide +kernel
/-- Rows 79264 to 79271. -/
theorem rows052 : run test 79264 8 = true := by decide +kernel
/-- Rows 79272 to 79279. -/
theorem rows053 : run test 79272 8 = true := by decide +kernel
/-- Rows 79280 to 79287. -/
theorem rows054 : run test 79280 8 = true := by decide +kernel
/-- Rows 79288 to 79295. -/
theorem rows055 : run test 79288 8 = true := by decide +kernel
/-- Rows 79296 to 79303. -/
theorem rows056 : run test 79296 8 = true := by decide +kernel
/-- Rows 79304 to 79311. -/
theorem rows057 : run test 79304 8 = true := by decide +kernel
/-- Rows 79312 to 79319. -/
theorem rows058 : run test 79312 8 = true := by decide +kernel
/-- Rows 79320 to 79327. -/
theorem rows059 : run test 79320 8 = true := by decide +kernel
/-- Rows 79328 to 79335. -/
theorem rows060 : run test 79328 8 = true := by decide +kernel
/-- Rows 79336 to 79343. -/
theorem rows061 : run test 79336 8 = true := by decide +kernel
/-- Rows 79344 to 79351. -/
theorem rows062 : run test 79344 8 = true := by decide +kernel
/-- Rows 79352 to 79359. -/
theorem rows063 : run test 79352 8 = true := by decide +kernel
/-- Rows 79360 to 79367. -/
theorem rows064 : run test 79360 8 = true := by decide +kernel
/-- Rows 79368 to 79375. -/
theorem rows065 : run test 79368 8 = true := by decide +kernel
/-- Rows 79376 to 79383. -/
theorem rows066 : run test 79376 8 = true := by decide +kernel
/-- Rows 79384 to 79391. -/
theorem rows067 : run test 79384 8 = true := by decide +kernel
/-- Rows 79392 to 79399. -/
theorem rows068 : run test 79392 8 = true := by decide +kernel
/-- Rows 79400 to 79407. -/
theorem rows069 : run test 79400 8 = true := by decide +kernel
/-- Rows 79408 to 79415. -/
theorem rows070 : run test 79408 8 = true := by decide +kernel
/-- Rows 79416 to 79423. -/
theorem rows071 : run test 79416 8 = true := by decide +kernel
/-- Rows 79424 to 79431. -/
theorem rows072 : run test 79424 8 = true := by decide +kernel
/-- Rows 79432 to 79439. -/
theorem rows073 : run test 79432 8 = true := by decide +kernel
/-- Rows 79440 to 79447. -/
theorem rows074 : run test 79440 8 = true := by decide +kernel
/-- Rows 79448 to 79455. -/
theorem rows075 : run test 79448 8 = true := by decide +kernel
/-- Rows 79456 to 79463. -/
theorem rows076 : run test 79456 8 = true := by decide +kernel
/-- Rows 79464 to 79471. -/
theorem rows077 : run test 79464 8 = true := by decide +kernel
/-- Rows 79472 to 79479. -/
theorem rows078 : run test 79472 8 = true := by decide +kernel
/-- Rows 79480 to 79487. -/
theorem rows079 : run test 79480 8 = true := by decide +kernel
/-- Rows 79488 to 79495. -/
theorem rows080 : run test 79488 8 = true := by decide +kernel
/-- Rows 79496 to 79503. -/
theorem rows081 : run test 79496 8 = true := by decide +kernel
/-- Rows 79504 to 79511. -/
theorem rows082 : run test 79504 8 = true := by decide +kernel
/-- Rows 79512 to 79519. -/
theorem rows083 : run test 79512 8 = true := by decide +kernel
/-- Rows 79520 to 79527. -/
theorem rows084 : run test 79520 8 = true := by decide +kernel
/-- Rows 79528 to 79535. -/
theorem rows085 : run test 79528 8 = true := by decide +kernel
/-- Rows 79536 to 79543. -/
theorem rows086 : run test 79536 8 = true := by decide +kernel
/-- Rows 79544 to 79551. -/
theorem rows087 : run test 79544 8 = true := by decide +kernel
/-- Rows 79552 to 79559. -/
theorem rows088 : run test 79552 8 = true := by decide +kernel
/-- Rows 79560 to 79567. -/
theorem rows089 : run test 79560 8 = true := by decide +kernel
/-- Rows 79568 to 79575. -/
theorem rows090 : run test 79568 8 = true := by decide +kernel
/-- Rows 79576 to 79583. -/
theorem rows091 : run test 79576 8 = true := by decide +kernel
/-- Rows 79584 to 79591. -/
theorem rows092 : run test 79584 8 = true := by decide +kernel
/-- Rows 79592 to 79599. -/
theorem rows093 : run test 79592 8 = true := by decide +kernel
/-- Rows 79600 to 79607. -/
theorem rows094 : run test 79600 8 = true := by decide +kernel
/-- Rows 79608 to 79615. -/
theorem rows095 : run test 79608 8 = true := by decide +kernel
/-- Rows 79616 to 79623. -/
theorem rows096 : run test 79616 8 = true := by decide +kernel
/-- Rows 79624 to 79631. -/
theorem rows097 : run test 79624 8 = true := by decide +kernel
/-- Rows 79632 to 79639. -/
theorem rows098 : run test 79632 8 = true := by decide +kernel
/-- Rows 79640 to 79647. -/
theorem rows099 : run test 79640 8 = true := by decide +kernel
/-- Rows 79648 to 79655. -/
theorem rows100 : run test 79648 8 = true := by decide +kernel
/-- Rows 79656 to 79663. -/
theorem rows101 : run test 79656 8 = true := by decide +kernel
/-- Rows 79664 to 79671. -/
theorem rows102 : run test 79664 8 = true := by decide +kernel
/-- Rows 79672 to 79679. -/
theorem rows103 : run test 79672 8 = true := by decide +kernel
/-- Rows 79680 to 79687. -/
theorem rows104 : run test 79680 8 = true := by decide +kernel
/-- Rows 79688 to 79695. -/
theorem rows105 : run test 79688 8 = true := by decide +kernel
/-- Rows 79696 to 79703. -/
theorem rows106 : run test 79696 8 = true := by decide +kernel
/-- Rows 79704 to 79711. -/
theorem rows107 : run test 79704 8 = true := by decide +kernel
/-- Rows 79712 to 79719. -/
theorem rows108 : run test 79712 8 = true := by decide +kernel
/-- Rows 79720 to 79727. -/
theorem rows109 : run test 79720 8 = true := by decide +kernel
/-- Rows 79728 to 79735. -/
theorem rows110 : run test 79728 8 = true := by decide +kernel
/-- Rows 79736 to 79743. -/
theorem rows111 : run test 79736 8 = true := by decide +kernel
/-- Rows 79744 to 79751. -/
theorem rows112 : run test 79744 8 = true := by decide +kernel
/-- Rows 79752 to 79759. -/
theorem rows113 : run test 79752 8 = true := by decide +kernel
/-- Rows 79760 to 79767. -/
theorem rows114 : run test 79760 8 = true := by decide +kernel
/-- Rows 79768 to 79775. -/
theorem rows115 : run test 79768 8 = true := by decide +kernel
/-- Rows 79776 to 79783. -/
theorem rows116 : run test 79776 8 = true := by decide +kernel
/-- Rows 79784 to 79791. -/
theorem rows117 : run test 79784 8 = true := by decide +kernel
/-- Rows 79792 to 79799. -/
theorem rows118 : run test 79792 8 = true := by decide +kernel
/-- Rows 79800 to 79807. -/
theorem rows119 : run test 79800 8 = true := by decide +kernel
/-- Rows 79808 to 79815. -/
theorem rows120 : run test 79808 8 = true := by decide +kernel
/-- Rows 79816 to 79823. -/
theorem rows121 : run test 79816 8 = true := by decide +kernel
/-- Rows 79824 to 79831. -/
theorem rows122 : run test 79824 8 = true := by decide +kernel
/-- Rows 79832 to 79839. -/
theorem rows123 : run test 79832 8 = true := by decide +kernel
/-- Rows 79840 to 79847. -/
theorem rows124 : run test 79840 8 = true := by decide +kernel
/-- Rows 79848 to 79855. -/
theorem rows125 : run test 79848 8 = true := by decide +kernel
/-- Rows 79856 to 79863. -/
theorem rows126 : run test 79856 8 = true := by decide +kernel
/-- Rows 79864 to 79871. -/
theorem rows127 : run test 79864 8 = true := by decide +kernel

/-- Rows 78848 to 78975 pass. -/
theorem upto0016 : Upto test 78848 128 :=
  Upto.nil (p := test) (a := 78848) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 78848 to 79103 pass. -/
theorem upto0032 : Upto test 78848 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 78848 to 79231 pass. -/
theorem upto0048 : Upto test 78848 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 78848 to 79359 pass. -/
theorem upto0064 : Upto test 78848 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 78848 to 79487 pass. -/
theorem upto0080 : Upto test 78848 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 78848 to 79615 pass. -/
theorem upto0096 : Upto test 78848 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 78848 to 79743 pass. -/
theorem upto0112 : Upto test 78848 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 78848 to 79871 pass. -/
theorem rows : Upto test 78848 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part077
