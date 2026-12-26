import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part122

/-! Rows 178176 to 179199 of the row test, window 174 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part174` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part174
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[307,308,309,313,314,315,694,695,696,697,698,699],[174],[38,39,86,87],
    [3499,3500,3501,3502,3503,3504,3505,3506,3507,3508,3509,3510,3511,3512,3513,3514,3515,3516,3517,3518,3519,3520,
    3521,3522,3523,3524,3525,3526,3527,3528,3529,3530,3531,3532,3533,3534,3535,3536,3537,3538,3539,3540,3541,3542,
    3543,3544,3546,3547,3548,3549,3550,3551,3552,3553,3554,3603,3604,3608,3609,3613,3614,3617,3618,3621,3622,3626,
    3627,3628,3631,3632,3635,3636,3637,3638,3639,3640,3641,3642,3643,9460,9461,9462,9463,9464,9465,9466,9469,9470,
    9471,9472,9473,9474,9475,9476,9477,9478,9479,9480,9481,9482,9483,9484,9485,9486,9487,9488,9489,9490,9491,9492,
    9493,9494,9495,9496,9497,9498,9499,9500,9501,9502,9503,9504,9505,9506,9507,9508,9509,9510,9511,9512,9513,9514,
    9515,9516,9517,9518,9519,9520,9521,9522,9523,9524,9525,9526,9527,9528,9529,9530,9531,9532,9533,9534,9535,9536,
    9537,9538,9539,9540],[38,39,86,87],[327,333,336,338,340,341,343,345,346,347,656,657,658,659,660,661,662,663],[23,
    24],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 315 (.fork 309 (.fork 308 (.fork 307 (.one 307 Edges.chunk00307) (.one 308
    Edges.chunk00308)) (.one 309 Edges.chunk00309)) (.fork 314 (.fork 313 (.one 313 Edges.chunk00313) (.one 314
    Edges.chunk00314)) (.one 315 Edges.chunk00315))) (.fork 696 (.fork 695 (.fork 694 (.one 694 Edges.chunk00694)
    (.one 695 Edges.chunk00695)) (.one 696 Edges.chunk00696)) (.fork 698 (.fork 697 (.one 697 Edges.chunk00697)
    (.one 698 Edges.chunk00698)) (.one 699 Edges.chunk00699))))
  gauge := ChunkTree.get (.one 174 Gauges.chunk00174)
  start := ChunkTree.get (.fork 39 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 39 OutputStarts.chunk00039))
    (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 87 OutputStarts.chunk00087)))
  out := ChunkTree.get (.fork 3643 (.fork 3538 (.fork 3518 (.fork 3508 (.fork 3503 (.fork 3501 (.fork 3500
    (.fork 3499 (.one 3499 Outputs.chunk03499) (.one 3500 Outputs.chunk03500)) (.one 3501 Outputs.chunk03501))
    (.fork 3502 (.one 3502 Outputs.chunk03502) (.one 3503 Outputs.chunk03503))) (.fork 3506 (.fork 3505 (.fork 3504
    (.one 3504 Outputs.chunk03504) (.one 3505 Outputs.chunk03505)) (.one 3506 Outputs.chunk03506)) (.fork 3507
    (.one 3507 Outputs.chunk03507) (.one 3508 Outputs.chunk03508)))) (.fork 3513 (.fork 3511 (.fork 3510 (.fork 3509
    (.one 3509 Outputs.chunk03509) (.one 3510 Outputs.chunk03510)) (.one 3511 Outputs.chunk03511)) (.fork 3512
    (.one 3512 Outputs.chunk03512) (.one 3513 Outputs.chunk03513))) (.fork 3516 (.fork 3515 (.fork 3514 (.one 3514
    Outputs.chunk03514) (.one 3515 Outputs.chunk03515)) (.one 3516 Outputs.chunk03516)) (.fork 3517 (.one 3517
    Outputs.chunk03517) (.one 3518 Outputs.chunk03518))))) (.fork 3528 (.fork 3523 (.fork 3521 (.fork 3520
    (.fork 3519 (.one 3519 Outputs.chunk03519) (.one 3520 Outputs.chunk03520)) (.one 3521 Outputs.chunk03521))
    (.fork 3522 (.one 3522 Outputs.chunk03522) (.one 3523 Outputs.chunk03523))) (.fork 3526 (.fork 3525 (.fork 3524
    (.one 3524 Outputs.chunk03524) (.one 3525 Outputs.chunk03525)) (.one 3526 Outputs.chunk03526)) (.fork 3527
    (.one 3527 Outputs.chunk03527) (.one 3528 Outputs.chunk03528)))) (.fork 3533 (.fork 3531 (.fork 3530 (.fork 3529
    (.one 3529 Outputs.chunk03529) (.one 3530 Outputs.chunk03530)) (.one 3531 Outputs.chunk03531)) (.fork 3532
    (.one 3532 Outputs.chunk03532) (.one 3533 Outputs.chunk03533))) (.fork 3536 (.fork 3535 (.fork 3534 (.one 3534
    Outputs.chunk03534) (.one 3535 Outputs.chunk03535)) (.one 3536 Outputs.chunk03536)) (.fork 3537 (.one 3537
    Outputs.chunk03537) (.one 3538 Outputs.chunk03538)))))) (.fork 3613 (.fork 3549 (.fork 3543 (.fork 3541
    (.fork 3540 (.fork 3539 (.one 3539 Outputs.chunk03539) (.one 3540 Outputs.chunk03540)) (.one 3541
    Outputs.chunk03541)) (.fork 3542 (.one 3542 Outputs.chunk03542) (.one 3543 Outputs.chunk03543))) (.fork 3547
    (.fork 3546 (.fork 3544 (.one 3544 Outputs.chunk03544) (.one 3546 Outputs.chunk03546)) (.one 3547
    Outputs.chunk03547)) (.fork 3548 (.one 3548 Outputs.chunk03548) (.one 3549 Outputs.chunk03549)))) (.fork 3554
    (.fork 3552 (.fork 3551 (.fork 3550 (.one 3550 Outputs.chunk03550) (.one 3551 Outputs.chunk03551)) (.one 3552
    Outputs.chunk03552)) (.fork 3553 (.one 3553 Outputs.chunk03553) (.one 3554 Outputs.chunk03554))) (.fork 3608
    (.fork 3604 (.fork 3603 (.one 3603 Outputs.chunk03603) (.one 3604 Outputs.chunk03604)) (.one 3608
    Outputs.chunk03608)) (.fork 3609 (.one 3609 Outputs.chunk03609) (.one 3613 Outputs.chunk03613))))) (.fork 3632
    (.fork 3622 (.fork 3618 (.fork 3617 (.fork 3614 (.one 3614 Outputs.chunk03614) (.one 3617 Outputs.chunk03617))
    (.one 3618 Outputs.chunk03618)) (.fork 3621 (.one 3621 Outputs.chunk03621) (.one 3622 Outputs.chunk03622)))
    (.fork 3628 (.fork 3627 (.fork 3626 (.one 3626 Outputs.chunk03626) (.one 3627 Outputs.chunk03627)) (.one 3628
    Outputs.chunk03628)) (.fork 3631 (.one 3631 Outputs.chunk03631) (.one 3632 Outputs.chunk03632)))) (.fork 3639
    (.fork 3637 (.fork 3636 (.fork 3635 (.one 3635 Outputs.chunk03635) (.one 3636 Outputs.chunk03636)) (.one 3637
    Outputs.chunk03637)) (.fork 3638 (.one 3638 Outputs.chunk03638) (.one 3639 Outputs.chunk03639))) (.fork 3641
    (.fork 3640 (.one 3640 Outputs.chunk03640) (.one 3641 Outputs.chunk03641)) (.fork 3642 (.one 3642
    Outputs.chunk03642) (.one 3643 Outputs.chunk03643))))))) (.fork 9501 (.fork 9481 (.fork 9471 (.fork 9464
    (.fork 9462 (.fork 9461 (.fork 9460 (.one 9460 Outputs.chunk09460) (.one 9461 Outputs.chunk09461)) (.one 9462
    Outputs.chunk09462)) (.fork 9463 (.one 9463 Outputs.chunk09463) (.one 9464 Outputs.chunk09464))) (.fork 9469
    (.fork 9466 (.fork 9465 (.one 9465 Outputs.chunk09465) (.one 9466 Outputs.chunk09466)) (.one 9469
    Outputs.chunk09469)) (.fork 9470 (.one 9470 Outputs.chunk09470) (.one 9471 Outputs.chunk09471)))) (.fork 9476
    (.fork 9474 (.fork 9473 (.fork 9472 (.one 9472 Outputs.chunk09472) (.one 9473 Outputs.chunk09473)) (.one 9474
    Outputs.chunk09474)) (.fork 9475 (.one 9475 Outputs.chunk09475) (.one 9476 Outputs.chunk09476))) (.fork 9479
    (.fork 9478 (.fork 9477 (.one 9477 Outputs.chunk09477) (.one 9478 Outputs.chunk09478)) (.one 9479
    Outputs.chunk09479)) (.fork 9480 (.one 9480 Outputs.chunk09480) (.one 9481 Outputs.chunk09481))))) (.fork 9491
    (.fork 9486 (.fork 9484 (.fork 9483 (.fork 9482 (.one 9482 Outputs.chunk09482) (.one 9483 Outputs.chunk09483))
    (.one 9484 Outputs.chunk09484)) (.fork 9485 (.one 9485 Outputs.chunk09485) (.one 9486 Outputs.chunk09486)))
    (.fork 9489 (.fork 9488 (.fork 9487 (.one 9487 Outputs.chunk09487) (.one 9488 Outputs.chunk09488)) (.one 9489
    Outputs.chunk09489)) (.fork 9490 (.one 9490 Outputs.chunk09490) (.one 9491 Outputs.chunk09491)))) (.fork 9496
    (.fork 9494 (.fork 9493 (.fork 9492 (.one 9492 Outputs.chunk09492) (.one 9493 Outputs.chunk09493)) (.one 9494
    Outputs.chunk09494)) (.fork 9495 (.one 9495 Outputs.chunk09495) (.one 9496 Outputs.chunk09496))) (.fork 9499
    (.fork 9498 (.fork 9497 (.one 9497 Outputs.chunk09497) (.one 9498 Outputs.chunk09498)) (.one 9499
    Outputs.chunk09499)) (.fork 9500 (.one 9500 Outputs.chunk09500) (.one 9501 Outputs.chunk09501)))))) (.fork 9521
    (.fork 9511 (.fork 9506 (.fork 9504 (.fork 9503 (.fork 9502 (.one 9502 Outputs.chunk09502) (.one 9503
    Outputs.chunk09503)) (.one 9504 Outputs.chunk09504)) (.fork 9505 (.one 9505 Outputs.chunk09505) (.one 9506
    Outputs.chunk09506))) (.fork 9509 (.fork 9508 (.fork 9507 (.one 9507 Outputs.chunk09507) (.one 9508
    Outputs.chunk09508)) (.one 9509 Outputs.chunk09509)) (.fork 9510 (.one 9510 Outputs.chunk09510) (.one 9511
    Outputs.chunk09511)))) (.fork 9516 (.fork 9514 (.fork 9513 (.fork 9512 (.one 9512 Outputs.chunk09512) (.one 9513
    Outputs.chunk09513)) (.one 9514 Outputs.chunk09514)) (.fork 9515 (.one 9515 Outputs.chunk09515) (.one 9516
    Outputs.chunk09516))) (.fork 9519 (.fork 9518 (.fork 9517 (.one 9517 Outputs.chunk09517) (.one 9518
    Outputs.chunk09518)) (.one 9519 Outputs.chunk09519)) (.fork 9520 (.one 9520 Outputs.chunk09520) (.one 9521
    Outputs.chunk09521))))) (.fork 9531 (.fork 9526 (.fork 9524 (.fork 9523 (.fork 9522 (.one 9522
    Outputs.chunk09522) (.one 9523 Outputs.chunk09523)) (.one 9524 Outputs.chunk09524)) (.fork 9525 (.one 9525
    Outputs.chunk09525) (.one 9526 Outputs.chunk09526))) (.fork 9529 (.fork 9528 (.fork 9527 (.one 9527
    Outputs.chunk09527) (.one 9528 Outputs.chunk09528)) (.one 9529 Outputs.chunk09529)) (.fork 9530 (.one 9530
    Outputs.chunk09530) (.one 9531 Outputs.chunk09531)))) (.fork 9536 (.fork 9534 (.fork 9533 (.fork 9532 (.one 9532
    Outputs.chunk09532) (.one 9533 Outputs.chunk09533)) (.one 9534 Outputs.chunk09534)) (.fork 9535 (.one 9535
    Outputs.chunk09535) (.one 9536 Outputs.chunk09536))) (.fork 9538 (.fork 9537 (.one 9537 Outputs.chunk09537)
    (.one 9538 Outputs.chunk09538)) (.fork 9539 (.one 9539 Outputs.chunk09539) (.one 9540 Outputs.chunk09540))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39 CopyStarts.chunk00039))
    (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 87 CopyStarts.chunk00087)))
  copy := ChunkTree.get (.fork 346 (.fork 340 (.fork 336 (.fork 333 (.fork 327 (.one 327 Copies.chunk00327) (.one 333
    Copies.chunk00333)) (.one 336 Copies.chunk00336)) (.fork 338 (.one 338 Copies.chunk00338) (.one 340
    Copies.chunk00340))) (.fork 343 (.fork 341 (.one 341 Copies.chunk00341) (.one 343 Copies.chunk00343)) (.fork 345
    (.one 345 Copies.chunk00345) (.one 346 Copies.chunk00346)))) (.fork 659 (.fork 657 (.fork 656 (.fork 347
    (.one 347 Copies.chunk00347) (.one 656 Copies.chunk00656)) (.one 657 Copies.chunk00657)) (.fork 658 (.one 658
    Copies.chunk00658) (.one 659 Copies.chunk00659))) (.fork 661 (.fork 660 (.one 660 Copies.chunk00660) (.one 661
    Copies.chunk00661)) (.fork 662 (.one 662 Copies.chunk00662) (.one 663 Copies.chunk00663)))))
  label := ChunkTree.get (.fork 23 (.one 23 Labels.chunk00023) (.one 24 Labels.chunk00024))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 178176 to 178183. -/
theorem rows000 : run test 178176 8 = true := by decide +kernel
/-- Rows 178184 to 178191. -/
theorem rows001 : run test 178184 8 = true := by decide +kernel
/-- Rows 178192 to 178199. -/
theorem rows002 : run test 178192 8 = true := by decide +kernel
/-- Rows 178200 to 178207. -/
theorem rows003 : run test 178200 8 = true := by decide +kernel
/-- Rows 178208 to 178215. -/
theorem rows004 : run test 178208 8 = true := by decide +kernel
/-- Rows 178216 to 178223. -/
theorem rows005 : run test 178216 8 = true := by decide +kernel
/-- Rows 178224 to 178231. -/
theorem rows006 : run test 178224 8 = true := by decide +kernel
/-- Rows 178232 to 178239. -/
theorem rows007 : run test 178232 8 = true := by decide +kernel
/-- Rows 178240 to 178247. -/
theorem rows008 : run test 178240 8 = true := by decide +kernel
/-- Rows 178248 to 178255. -/
theorem rows009 : run test 178248 8 = true := by decide +kernel
/-- Rows 178256 to 178263. -/
theorem rows010 : run test 178256 8 = true := by decide +kernel
/-- Rows 178264 to 178271. -/
theorem rows011 : run test 178264 8 = true := by decide +kernel
/-- Rows 178272 to 178279. -/
theorem rows012 : run test 178272 8 = true := by decide +kernel
/-- Rows 178280 to 178287. -/
theorem rows013 : run test 178280 8 = true := by decide +kernel
/-- Rows 178288 to 178295. -/
theorem rows014 : run test 178288 8 = true := by decide +kernel
/-- Rows 178296 to 178303. -/
theorem rows015 : run test 178296 8 = true := by decide +kernel
/-- Rows 178304 to 178311. -/
theorem rows016 : run test 178304 8 = true := by decide +kernel
/-- Rows 178312 to 178319. -/
theorem rows017 : run test 178312 8 = true := by decide +kernel
/-- Rows 178320 to 178327. -/
theorem rows018 : run test 178320 8 = true := by decide +kernel
/-- Rows 178328 to 178335. -/
theorem rows019 : run test 178328 8 = true := by decide +kernel
/-- Rows 178336 to 178343. -/
theorem rows020 : run test 178336 8 = true := by decide +kernel
/-- Rows 178344 to 178351. -/
theorem rows021 : run test 178344 8 = true := by decide +kernel
/-- Rows 178352 to 178359. -/
theorem rows022 : run test 178352 8 = true := by decide +kernel
/-- Rows 178360 to 178367. -/
theorem rows023 : run test 178360 8 = true := by decide +kernel
/-- Rows 178368 to 178375. -/
theorem rows024 : run test 178368 8 = true := by decide +kernel
/-- Rows 178376 to 178383. -/
theorem rows025 : run test 178376 8 = true := by decide +kernel
/-- Rows 178384 to 178391. -/
theorem rows026 : run test 178384 8 = true := by decide +kernel
/-- Rows 178392 to 178399. -/
theorem rows027 : run test 178392 8 = true := by decide +kernel
/-- Rows 178400 to 178407. -/
theorem rows028 : run test 178400 8 = true := by decide +kernel
/-- Rows 178408 to 178415. -/
theorem rows029 : run test 178408 8 = true := by decide +kernel
/-- Rows 178416 to 178423. -/
theorem rows030 : run test 178416 8 = true := by decide +kernel
/-- Rows 178424 to 178431. -/
theorem rows031 : run test 178424 8 = true := by decide +kernel
/-- Rows 178432 to 178439. -/
theorem rows032 : run test 178432 8 = true := by decide +kernel
/-- Rows 178440 to 178447. -/
theorem rows033 : run test 178440 8 = true := by decide +kernel
/-- Rows 178448 to 178455. -/
theorem rows034 : run test 178448 8 = true := by decide +kernel
/-- Rows 178456 to 178463. -/
theorem rows035 : run test 178456 8 = true := by decide +kernel
/-- Rows 178464 to 178471. -/
theorem rows036 : run test 178464 8 = true := by decide +kernel
/-- Rows 178472 to 178479. -/
theorem rows037 : run test 178472 8 = true := by decide +kernel
/-- Rows 178480 to 178487. -/
theorem rows038 : run test 178480 8 = true := by decide +kernel
/-- Rows 178488 to 178495. -/
theorem rows039 : run test 178488 8 = true := by decide +kernel
/-- Rows 178496 to 178503. -/
theorem rows040 : run test 178496 8 = true := by decide +kernel
/-- Rows 178504 to 178511. -/
theorem rows041 : run test 178504 8 = true := by decide +kernel
/-- Rows 178512 to 178519. -/
theorem rows042 : run test 178512 8 = true := by decide +kernel
/-- Rows 178520 to 178527. -/
theorem rows043 : run test 178520 8 = true := by decide +kernel
/-- Rows 178528 to 178535. -/
theorem rows044 : run test 178528 8 = true := by decide +kernel
/-- Rows 178536 to 178543. -/
theorem rows045 : run test 178536 8 = true := by decide +kernel
/-- Rows 178544 to 178551. -/
theorem rows046 : run test 178544 8 = true := by decide +kernel
/-- Rows 178552 to 178559. -/
theorem rows047 : run test 178552 8 = true := by decide +kernel
/-- Rows 178560 to 178567. -/
theorem rows048 : run test 178560 8 = true := by decide +kernel
/-- Rows 178568 to 178575. -/
theorem rows049 : run test 178568 8 = true := by decide +kernel
/-- Rows 178576 to 178583. -/
theorem rows050 : run test 178576 8 = true := by decide +kernel
/-- Rows 178584 to 178591. -/
theorem rows051 : run test 178584 8 = true := by decide +kernel
/-- Rows 178592 to 178599. -/
theorem rows052 : run test 178592 8 = true := by decide +kernel
/-- Rows 178600 to 178607. -/
theorem rows053 : run test 178600 8 = true := by decide +kernel
/-- Rows 178608 to 178615. -/
theorem rows054 : run test 178608 8 = true := by decide +kernel
/-- Rows 178616 to 178623. -/
theorem rows055 : run test 178616 8 = true := by decide +kernel
/-- Rows 178624 to 178631. -/
theorem rows056 : run test 178624 8 = true := by decide +kernel
/-- Rows 178632 to 178639. -/
theorem rows057 : run test 178632 8 = true := by decide +kernel
/-- Rows 178640 to 178647. -/
theorem rows058 : run test 178640 8 = true := by decide +kernel
/-- Rows 178648 to 178655. -/
theorem rows059 : run test 178648 8 = true := by decide +kernel
/-- Rows 178656 to 178663. -/
theorem rows060 : run test 178656 8 = true := by decide +kernel
/-- Rows 178664 to 178671. -/
theorem rows061 : run test 178664 8 = true := by decide +kernel
/-- Rows 178672 to 178679. -/
theorem rows062 : run test 178672 8 = true := by decide +kernel
/-- Rows 178680 to 178687. -/
theorem rows063 : run test 178680 8 = true := by decide +kernel
/-- Rows 178688 to 178695. -/
theorem rows064 : run test 178688 8 = true := by decide +kernel
/-- Rows 178696 to 178703. -/
theorem rows065 : run test 178696 8 = true := by decide +kernel
/-- Rows 178704 to 178711. -/
theorem rows066 : run test 178704 8 = true := by decide +kernel
/-- Rows 178712 to 178719. -/
theorem rows067 : run test 178712 8 = true := by decide +kernel
/-- Rows 178720 to 178727. -/
theorem rows068 : run test 178720 8 = true := by decide +kernel
/-- Rows 178728 to 178735. -/
theorem rows069 : run test 178728 8 = true := by decide +kernel
/-- Rows 178736 to 178743. -/
theorem rows070 : run test 178736 8 = true := by decide +kernel
/-- Rows 178744 to 178751. -/
theorem rows071 : run test 178744 8 = true := by decide +kernel
/-- Rows 178752 to 178759. -/
theorem rows072 : run test 178752 8 = true := by decide +kernel
/-- Rows 178760 to 178767. -/
theorem rows073 : run test 178760 8 = true := by decide +kernel
/-- Rows 178768 to 178775. -/
theorem rows074 : run test 178768 8 = true := by decide +kernel
/-- Rows 178776 to 178783. -/
theorem rows075 : run test 178776 8 = true := by decide +kernel
/-- Rows 178784 to 178791. -/
theorem rows076 : run test 178784 8 = true := by decide +kernel
/-- Rows 178792 to 178799. -/
theorem rows077 : run test 178792 8 = true := by decide +kernel
/-- Rows 178800 to 178807. -/
theorem rows078 : run test 178800 8 = true := by decide +kernel
/-- Rows 178808 to 178815. -/
theorem rows079 : run test 178808 8 = true := by decide +kernel
/-- Rows 178816 to 178823. -/
theorem rows080 : run test 178816 8 = true := by decide +kernel
/-- Rows 178824 to 178831. -/
theorem rows081 : run test 178824 8 = true := by decide +kernel
/-- Rows 178832 to 178839. -/
theorem rows082 : run test 178832 8 = true := by decide +kernel
/-- Rows 178840 to 178847. -/
theorem rows083 : run test 178840 8 = true := by decide +kernel
/-- Rows 178848 to 178855. -/
theorem rows084 : run test 178848 8 = true := by decide +kernel
/-- Rows 178856 to 178863. -/
theorem rows085 : run test 178856 8 = true := by decide +kernel
/-- Rows 178864 to 178871. -/
theorem rows086 : run test 178864 8 = true := by decide +kernel
/-- Rows 178872 to 178879. -/
theorem rows087 : run test 178872 8 = true := by decide +kernel
/-- Rows 178880 to 178887. -/
theorem rows088 : run test 178880 8 = true := by decide +kernel
/-- Rows 178888 to 178895. -/
theorem rows089 : run test 178888 8 = true := by decide +kernel
/-- Rows 178896 to 178903. -/
theorem rows090 : run test 178896 8 = true := by decide +kernel
/-- Rows 178904 to 178911. -/
theorem rows091 : run test 178904 8 = true := by decide +kernel
/-- Rows 178912 to 178919. -/
theorem rows092 : run test 178912 8 = true := by decide +kernel
/-- Rows 178920 to 178927. -/
theorem rows093 : run test 178920 8 = true := by decide +kernel
/-- Rows 178928 to 178935. -/
theorem rows094 : run test 178928 8 = true := by decide +kernel
/-- Rows 178936 to 178943. -/
theorem rows095 : run test 178936 8 = true := by decide +kernel
/-- Rows 178944 to 178951. -/
theorem rows096 : run test 178944 8 = true := by decide +kernel
/-- Rows 178952 to 178959. -/
theorem rows097 : run test 178952 8 = true := by decide +kernel
/-- Rows 178960 to 178967. -/
theorem rows098 : run test 178960 8 = true := by decide +kernel
/-- Rows 178968 to 178975. -/
theorem rows099 : run test 178968 8 = true := by decide +kernel
/-- Rows 178976 to 178983. -/
theorem rows100 : run test 178976 8 = true := by decide +kernel
/-- Rows 178984 to 178991. -/
theorem rows101 : run test 178984 8 = true := by decide +kernel
/-- Rows 178992 to 178999. -/
theorem rows102 : run test 178992 8 = true := by decide +kernel
/-- Rows 179000 to 179007. -/
theorem rows103 : run test 179000 8 = true := by decide +kernel
/-- Rows 179008 to 179015. -/
theorem rows104 : run test 179008 8 = true := by decide +kernel
/-- Rows 179016 to 179023. -/
theorem rows105 : run test 179016 8 = true := by decide +kernel
/-- Rows 179024 to 179031. -/
theorem rows106 : run test 179024 8 = true := by decide +kernel
/-- Rows 179032 to 179039. -/
theorem rows107 : run test 179032 8 = true := by decide +kernel
/-- Rows 179040 to 179047. -/
theorem rows108 : run test 179040 8 = true := by decide +kernel
/-- Rows 179048 to 179055. -/
theorem rows109 : run test 179048 8 = true := by decide +kernel
/-- Rows 179056 to 179063. -/
theorem rows110 : run test 179056 8 = true := by decide +kernel
/-- Rows 179064 to 179071. -/
theorem rows111 : run test 179064 8 = true := by decide +kernel
/-- Rows 179072 to 179079. -/
theorem rows112 : run test 179072 8 = true := by decide +kernel
/-- Rows 179080 to 179087. -/
theorem rows113 : run test 179080 8 = true := by decide +kernel
/-- Rows 179088 to 179095. -/
theorem rows114 : run test 179088 8 = true := by decide +kernel
/-- Rows 179096 to 179103. -/
theorem rows115 : run test 179096 8 = true := by decide +kernel
/-- Rows 179104 to 179111. -/
theorem rows116 : run test 179104 8 = true := by decide +kernel
/-- Rows 179112 to 179119. -/
theorem rows117 : run test 179112 8 = true := by decide +kernel
/-- Rows 179120 to 179127. -/
theorem rows118 : run test 179120 8 = true := by decide +kernel
/-- Rows 179128 to 179135. -/
theorem rows119 : run test 179128 8 = true := by decide +kernel
/-- Rows 179136 to 179143. -/
theorem rows120 : run test 179136 8 = true := by decide +kernel
/-- Rows 179144 to 179151. -/
theorem rows121 : run test 179144 8 = true := by decide +kernel
/-- Rows 179152 to 179159. -/
theorem rows122 : run test 179152 8 = true := by decide +kernel
/-- Rows 179160 to 179167. -/
theorem rows123 : run test 179160 8 = true := by decide +kernel
/-- Rows 179168 to 179175. -/
theorem rows124 : run test 179168 8 = true := by decide +kernel
/-- Rows 179176 to 179183. -/
theorem rows125 : run test 179176 8 = true := by decide +kernel
/-- Rows 179184 to 179191. -/
theorem rows126 : run test 179184 8 = true := by decide +kernel
/-- Rows 179192 to 179199. -/
theorem rows127 : run test 179192 8 = true := by decide +kernel

/-- Rows 178176 to 178303 pass. -/
theorem upto0016 : Upto test 178176 128 :=
  Upto.nil (p := test) (a := 178176) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 178176 to 178431 pass. -/
theorem upto0032 : Upto test 178176 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 178176 to 178559 pass. -/
theorem upto0048 : Upto test 178176 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 178176 to 178687 pass. -/
theorem upto0064 : Upto test 178176 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 178176 to 178815 pass. -/
theorem upto0080 : Upto test 178176 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 178176 to 178943 pass. -/
theorem upto0096 : Upto test 178176 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 178176 to 179071 pass. -/
theorem upto0112 : Upto test 178176 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 178176 to 179199 pass. -/
theorem rows : Upto test 178176 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part174
