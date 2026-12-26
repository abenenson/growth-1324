import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072

/-! Rows 104448 to 105471 of the row test, window 102 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part102` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part102
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[303,304,305,306,406,407,408,409,410,411],[102],[37,38,50,51],[3382,
    3383,3384,3385,3386,3387,3389,3390,3391,3392,3393,3394,3395,3396,3397,3398,3399,3400,3401,3402,3403,3404,3405,
    3406,3407,3408,3409,3410,3411,3412,3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424,3425,3426,3427,
    3428,3429,3430,3431,3432,3433,3434,3435,3436,3437,3438,3439,3440,3441,3442,3443,3444,3445,3446,3458,3459,3460,
    3461,3462,3463,3464,3465,3466,5536,5537,5539,5540,5541,5542,5543,5544,5545,5546,5547,5559,5560,5562,5563,5564,
    5565,5566,5567,5568,5569,5570,5572,5573,5574,5575,5576,5577,5578,5579,5580,5581,5582,5583,5584,5585,5586,5587,
    5588,5589,5590,5591,5592,5593,5594,5595,5596,5597,5598,5599,5600,5601,5602,5603,5604,5605,5606,5607,5608,5609,
    5610,5611,5612,5613,5614,5615,5616,5617,5618,5619,5620,5621,5622,5623,5624,5625,5626,5627,5628,5629,5630,5631,
    5632,5633,5634,5635,5636,5637,5638,5639,5640,5641,5642,5643,5644,5645,5646,5647,5648,5649,5650,5651,5652,5653,
    5654,5655,5656,5657,5658,5659,5660,5661,5662,5663,5664,5665,5666,5667,5668,5669,5670,5671,5672,5673,5674,5675],
    [37,38,50,51],[319,320,322,470,471,473,474,475,476,477,478,479],[10,11],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 406 (.fork 305 (.fork 304 (.fork 303 (.one 303 Edges.chunk00303) (.one 304
    Edges.chunk00304)) (.one 305 Edges.chunk00305)) (.fork 306 (.one 306 Edges.chunk00306) (.one 406
    Edges.chunk00406))) (.fork 409 (.fork 408 (.fork 407 (.one 407 Edges.chunk00407) (.one 408 Edges.chunk00408))
    (.one 409 Edges.chunk00409)) (.fork 410 (.one 410 Edges.chunk00410) (.one 411 Edges.chunk00411))))
  gauge := ChunkTree.get (.one 102 Gauges.chunk00102)
  start := ChunkTree.get (.fork 38 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38 OutputStarts.chunk00038))
    (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 51 OutputStarts.chunk00051)))
  out := ChunkTree.get (.fork 5576 (.fork 3432 (.fork 3407 (.fork 3395 (.fork 3389 (.fork 3385 (.fork 3383
    (.fork 3382 (.one 3382 Outputs.chunk03382) (.one 3383 Outputs.chunk03383)) (.fork 3384 (.one 3384
    Outputs.chunk03384) (.one 3385 Outputs.chunk03385))) (.fork 3387 (.fork 3386 (.one 3386 Outputs.chunk03386)
    (.one 3387 Outputs.chunk03387)) (.one 3389 Outputs.chunk03389))) (.fork 3392 (.fork 3391 (.fork 3390 (.one 3390
    Outputs.chunk03390) (.one 3391 Outputs.chunk03391)) (.one 3392 Outputs.chunk03392)) (.fork 3394 (.fork 3393
    (.one 3393 Outputs.chunk03393) (.one 3394 Outputs.chunk03394)) (.one 3395 Outputs.chunk03395)))) (.fork 3401
    (.fork 3398 (.fork 3397 (.fork 3396 (.one 3396 Outputs.chunk03396) (.one 3397 Outputs.chunk03397)) (.one 3398
    Outputs.chunk03398)) (.fork 3400 (.fork 3399 (.one 3399 Outputs.chunk03399) (.one 3400 Outputs.chunk03400))
    (.one 3401 Outputs.chunk03401))) (.fork 3404 (.fork 3403 (.fork 3402 (.one 3402 Outputs.chunk03402) (.one 3403
    Outputs.chunk03403)) (.one 3404 Outputs.chunk03404)) (.fork 3406 (.fork 3405 (.one 3405 Outputs.chunk03405)
    (.one 3406 Outputs.chunk03406)) (.one 3407 Outputs.chunk03407))))) (.fork 3420 (.fork 3414 (.fork 3411
    (.fork 3409 (.fork 3408 (.one 3408 Outputs.chunk03408) (.one 3409 Outputs.chunk03409)) (.fork 3410 (.one 3410
    Outputs.chunk03410) (.one 3411 Outputs.chunk03411))) (.fork 3413 (.fork 3412 (.one 3412 Outputs.chunk03412)
    (.one 3413 Outputs.chunk03413)) (.one 3414 Outputs.chunk03414))) (.fork 3417 (.fork 3416 (.fork 3415 (.one 3415
    Outputs.chunk03415) (.one 3416 Outputs.chunk03416)) (.one 3417 Outputs.chunk03417)) (.fork 3419 (.fork 3418
    (.one 3418 Outputs.chunk03418) (.one 3419 Outputs.chunk03419)) (.one 3420 Outputs.chunk03420)))) (.fork 3426
    (.fork 3423 (.fork 3422 (.fork 3421 (.one 3421 Outputs.chunk03421) (.one 3422 Outputs.chunk03422)) (.one 3423
    Outputs.chunk03423)) (.fork 3425 (.fork 3424 (.one 3424 Outputs.chunk03424) (.one 3425 Outputs.chunk03425))
    (.one 3426 Outputs.chunk03426))) (.fork 3429 (.fork 3428 (.fork 3427 (.one 3427 Outputs.chunk03427) (.one 3428
    Outputs.chunk03428)) (.one 3429 Outputs.chunk03429)) (.fork 3431 (.fork 3430 (.one 3430 Outputs.chunk03430)
    (.one 3431 Outputs.chunk03431)) (.one 3432 Outputs.chunk03432)))))) (.fork 5537 (.fork 3445 (.fork 3439
    (.fork 3436 (.fork 3434 (.fork 3433 (.one 3433 Outputs.chunk03433) (.one 3434 Outputs.chunk03434)) (.fork 3435
    (.one 3435 Outputs.chunk03435) (.one 3436 Outputs.chunk03436))) (.fork 3438 (.fork 3437 (.one 3437
    Outputs.chunk03437) (.one 3438 Outputs.chunk03438)) (.one 3439 Outputs.chunk03439))) (.fork 3442 (.fork 3441
    (.fork 3440 (.one 3440 Outputs.chunk03440) (.one 3441 Outputs.chunk03441)) (.one 3442 Outputs.chunk03442))
    (.fork 3444 (.fork 3443 (.one 3443 Outputs.chunk03443) (.one 3444 Outputs.chunk03444)) (.one 3445
    Outputs.chunk03445)))) (.fork 3462 (.fork 3459 (.fork 3458 (.fork 3446 (.one 3446 Outputs.chunk03446) (.one 3458
    Outputs.chunk03458)) (.one 3459 Outputs.chunk03459)) (.fork 3461 (.fork 3460 (.one 3460 Outputs.chunk03460)
    (.one 3461 Outputs.chunk03461)) (.one 3462 Outputs.chunk03462))) (.fork 3465 (.fork 3464 (.fork 3463 (.one 3463
    Outputs.chunk03463) (.one 3464 Outputs.chunk03464)) (.one 3465 Outputs.chunk03465)) (.fork 5536 (.fork 3466
    (.one 3466 Outputs.chunk03466) (.one 5536 Outputs.chunk05536)) (.one 5537 Outputs.chunk05537))))) (.fork 5563
    (.fork 5545 (.fork 5542 (.fork 5540 (.fork 5539 (.one 5539 Outputs.chunk05539) (.one 5540 Outputs.chunk05540))
    (.fork 5541 (.one 5541 Outputs.chunk05541) (.one 5542 Outputs.chunk05542))) (.fork 5544 (.fork 5543 (.one 5543
    Outputs.chunk05543) (.one 5544 Outputs.chunk05544)) (.one 5545 Outputs.chunk05545))) (.fork 5559 (.fork 5547
    (.fork 5546 (.one 5546 Outputs.chunk05546) (.one 5547 Outputs.chunk05547)) (.one 5559 Outputs.chunk05559))
    (.fork 5562 (.fork 5560 (.one 5560 Outputs.chunk05560) (.one 5562 Outputs.chunk05562)) (.one 5563
    Outputs.chunk05563)))) (.fork 5569 (.fork 5566 (.fork 5565 (.fork 5564 (.one 5564 Outputs.chunk05564) (.one 5565
    Outputs.chunk05565)) (.one 5566 Outputs.chunk05566)) (.fork 5568 (.fork 5567 (.one 5567 Outputs.chunk05567)
    (.one 5568 Outputs.chunk05568)) (.one 5569 Outputs.chunk05569))) (.fork 5573 (.fork 5572 (.fork 5570 (.one 5570
    Outputs.chunk05570) (.one 5572 Outputs.chunk05572)) (.one 5573 Outputs.chunk05573)) (.fork 5575 (.fork 5574
    (.one 5574 Outputs.chunk05574) (.one 5575 Outputs.chunk05575)) (.one 5576 Outputs.chunk05576))))))) (.fork 5626
    (.fork 5601 (.fork 5589 (.fork 5583 (.fork 5580 (.fork 5578 (.fork 5577 (.one 5577 Outputs.chunk05577) (.one 5578
    Outputs.chunk05578)) (.fork 5579 (.one 5579 Outputs.chunk05579) (.one 5580 Outputs.chunk05580))) (.fork 5582
    (.fork 5581 (.one 5581 Outputs.chunk05581) (.one 5582 Outputs.chunk05582)) (.one 5583 Outputs.chunk05583)))
    (.fork 5586 (.fork 5585 (.fork 5584 (.one 5584 Outputs.chunk05584) (.one 5585 Outputs.chunk05585)) (.one 5586
    Outputs.chunk05586)) (.fork 5588 (.fork 5587 (.one 5587 Outputs.chunk05587) (.one 5588 Outputs.chunk05588))
    (.one 5589 Outputs.chunk05589)))) (.fork 5595 (.fork 5592 (.fork 5591 (.fork 5590 (.one 5590 Outputs.chunk05590)
    (.one 5591 Outputs.chunk05591)) (.one 5592 Outputs.chunk05592)) (.fork 5594 (.fork 5593 (.one 5593
    Outputs.chunk05593) (.one 5594 Outputs.chunk05594)) (.one 5595 Outputs.chunk05595))) (.fork 5598 (.fork 5597
    (.fork 5596 (.one 5596 Outputs.chunk05596) (.one 5597 Outputs.chunk05597)) (.one 5598 Outputs.chunk05598))
    (.fork 5600 (.fork 5599 (.one 5599 Outputs.chunk05599) (.one 5600 Outputs.chunk05600)) (.one 5601
    Outputs.chunk05601))))) (.fork 5614 (.fork 5608 (.fork 5605 (.fork 5603 (.fork 5602 (.one 5602
    Outputs.chunk05602) (.one 5603 Outputs.chunk05603)) (.fork 5604 (.one 5604 Outputs.chunk05604) (.one 5605
    Outputs.chunk05605))) (.fork 5607 (.fork 5606 (.one 5606 Outputs.chunk05606) (.one 5607 Outputs.chunk05607))
    (.one 5608 Outputs.chunk05608))) (.fork 5611 (.fork 5610 (.fork 5609 (.one 5609 Outputs.chunk05609) (.one 5610
    Outputs.chunk05610)) (.one 5611 Outputs.chunk05611)) (.fork 5613 (.fork 5612 (.one 5612 Outputs.chunk05612)
    (.one 5613 Outputs.chunk05613)) (.one 5614 Outputs.chunk05614)))) (.fork 5620 (.fork 5617 (.fork 5616 (.fork 5615
    (.one 5615 Outputs.chunk05615) (.one 5616 Outputs.chunk05616)) (.one 5617 Outputs.chunk05617)) (.fork 5619
    (.fork 5618 (.one 5618 Outputs.chunk05618) (.one 5619 Outputs.chunk05619)) (.one 5620 Outputs.chunk05620)))
    (.fork 5623 (.fork 5622 (.fork 5621 (.one 5621 Outputs.chunk05621) (.one 5622 Outputs.chunk05622)) (.one 5623
    Outputs.chunk05623)) (.fork 5625 (.fork 5624 (.one 5624 Outputs.chunk05624) (.one 5625 Outputs.chunk05625))
    (.one 5626 Outputs.chunk05626)))))) (.fork 5651 (.fork 5639 (.fork 5633 (.fork 5630 (.fork 5628 (.fork 5627
    (.one 5627 Outputs.chunk05627) (.one 5628 Outputs.chunk05628)) (.fork 5629 (.one 5629 Outputs.chunk05629)
    (.one 5630 Outputs.chunk05630))) (.fork 5632 (.fork 5631 (.one 5631 Outputs.chunk05631) (.one 5632
    Outputs.chunk05632)) (.one 5633 Outputs.chunk05633))) (.fork 5636 (.fork 5635 (.fork 5634 (.one 5634
    Outputs.chunk05634) (.one 5635 Outputs.chunk05635)) (.one 5636 Outputs.chunk05636)) (.fork 5638 (.fork 5637
    (.one 5637 Outputs.chunk05637) (.one 5638 Outputs.chunk05638)) (.one 5639 Outputs.chunk05639)))) (.fork 5645
    (.fork 5642 (.fork 5641 (.fork 5640 (.one 5640 Outputs.chunk05640) (.one 5641 Outputs.chunk05641)) (.one 5642
    Outputs.chunk05642)) (.fork 5644 (.fork 5643 (.one 5643 Outputs.chunk05643) (.one 5644 Outputs.chunk05644))
    (.one 5645 Outputs.chunk05645))) (.fork 5648 (.fork 5647 (.fork 5646 (.one 5646 Outputs.chunk05646) (.one 5647
    Outputs.chunk05647)) (.one 5648 Outputs.chunk05648)) (.fork 5650 (.fork 5649 (.one 5649 Outputs.chunk05649)
    (.one 5650 Outputs.chunk05650)) (.one 5651 Outputs.chunk05651))))) (.fork 5663 (.fork 5657 (.fork 5654
    (.fork 5653 (.fork 5652 (.one 5652 Outputs.chunk05652) (.one 5653 Outputs.chunk05653)) (.one 5654
    Outputs.chunk05654)) (.fork 5656 (.fork 5655 (.one 5655 Outputs.chunk05655) (.one 5656 Outputs.chunk05656))
    (.one 5657 Outputs.chunk05657))) (.fork 5660 (.fork 5659 (.fork 5658 (.one 5658 Outputs.chunk05658) (.one 5659
    Outputs.chunk05659)) (.one 5660 Outputs.chunk05660)) (.fork 5662 (.fork 5661 (.one 5661 Outputs.chunk05661)
    (.one 5662 Outputs.chunk05662)) (.one 5663 Outputs.chunk05663)))) (.fork 5669 (.fork 5666 (.fork 5665 (.fork 5664
    (.one 5664 Outputs.chunk05664) (.one 5665 Outputs.chunk05665)) (.one 5666 Outputs.chunk05666)) (.fork 5668
    (.fork 5667 (.one 5667 Outputs.chunk05667) (.one 5668 Outputs.chunk05668)) (.one 5669 Outputs.chunk05669)))
    (.fork 5672 (.fork 5671 (.fork 5670 (.one 5670 Outputs.chunk05670) (.one 5671 Outputs.chunk05671)) (.one 5672
    Outputs.chunk05672)) (.fork 5674 (.fork 5673 (.one 5673 Outputs.chunk05673) (.one 5674 Outputs.chunk05674))
    (.one 5675 Outputs.chunk05675))))))))
  cstart := ChunkTree.get (.fork 38 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 38 CopyStarts.chunk00038))
    (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 51 CopyStarts.chunk00051)))
  copy := ChunkTree.get (.fork 473 (.fork 322 (.fork 320 (.fork 319 (.one 319 Copies.chunk00319) (.one 320
    Copies.chunk00320)) (.one 322 Copies.chunk00322)) (.fork 471 (.fork 470 (.one 470 Copies.chunk00470) (.one 471
    Copies.chunk00471)) (.one 473 Copies.chunk00473))) (.fork 476 (.fork 475 (.fork 474 (.one 474 Copies.chunk00474)
    (.one 475 Copies.chunk00475)) (.one 476 Copies.chunk00476)) (.fork 478 (.fork 477 (.one 477 Copies.chunk00477)
    (.one 478 Copies.chunk00478)) (.one 479 Copies.chunk00479))))
  label := ChunkTree.get (.fork 10 (.one 10 Labels.chunk00010) (.one 11 Labels.chunk00011))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 104448 to 104455. -/
theorem rows000 : run test 104448 8 = true := by decide +kernel
/-- Rows 104456 to 104463. -/
theorem rows001 : run test 104456 8 = true := by decide +kernel
/-- Rows 104464 to 104471. -/
theorem rows002 : run test 104464 8 = true := by decide +kernel
/-- Rows 104472 to 104479. -/
theorem rows003 : run test 104472 8 = true := by decide +kernel
/-- Rows 104480 to 104487. -/
theorem rows004 : run test 104480 8 = true := by decide +kernel
/-- Rows 104488 to 104495. -/
theorem rows005 : run test 104488 8 = true := by decide +kernel
/-- Rows 104496 to 104503. -/
theorem rows006 : run test 104496 8 = true := by decide +kernel
/-- Rows 104504 to 104511. -/
theorem rows007 : run test 104504 8 = true := by decide +kernel
/-- Rows 104512 to 104519. -/
theorem rows008 : run test 104512 8 = true := by decide +kernel
/-- Rows 104520 to 104527. -/
theorem rows009 : run test 104520 8 = true := by decide +kernel
/-- Rows 104528 to 104535. -/
theorem rows010 : run test 104528 8 = true := by decide +kernel
/-- Rows 104536 to 104543. -/
theorem rows011 : run test 104536 8 = true := by decide +kernel
/-- Rows 104544 to 104551. -/
theorem rows012 : run test 104544 8 = true := by decide +kernel
/-- Rows 104552 to 104559. -/
theorem rows013 : run test 104552 8 = true := by decide +kernel
/-- Rows 104560 to 104567. -/
theorem rows014 : run test 104560 8 = true := by decide +kernel
/-- Rows 104568 to 104575. -/
theorem rows015 : run test 104568 8 = true := by decide +kernel
/-- Rows 104576 to 104583. -/
theorem rows016 : run test 104576 8 = true := by decide +kernel
/-- Rows 104584 to 104591. -/
theorem rows017 : run test 104584 8 = true := by decide +kernel
/-- Rows 104592 to 104599. -/
theorem rows018 : run test 104592 8 = true := by decide +kernel
/-- Rows 104600 to 104607. -/
theorem rows019 : run test 104600 8 = true := by decide +kernel
/-- Rows 104608 to 104615. -/
theorem rows020 : run test 104608 8 = true := by decide +kernel
/-- Rows 104616 to 104623. -/
theorem rows021 : run test 104616 8 = true := by decide +kernel
/-- Rows 104624 to 104631. -/
theorem rows022 : run test 104624 8 = true := by decide +kernel
/-- Rows 104632 to 104639. -/
theorem rows023 : run test 104632 8 = true := by decide +kernel
/-- Rows 104640 to 104647. -/
theorem rows024 : run test 104640 8 = true := by decide +kernel
/-- Rows 104648 to 104655. -/
theorem rows025 : run test 104648 8 = true := by decide +kernel
/-- Rows 104656 to 104663. -/
theorem rows026 : run test 104656 8 = true := by decide +kernel
/-- Rows 104664 to 104671. -/
theorem rows027 : run test 104664 8 = true := by decide +kernel
/-- Rows 104672 to 104679. -/
theorem rows028 : run test 104672 8 = true := by decide +kernel
/-- Rows 104680 to 104687. -/
theorem rows029 : run test 104680 8 = true := by decide +kernel
/-- Rows 104688 to 104695. -/
theorem rows030 : run test 104688 8 = true := by decide +kernel
/-- Rows 104696 to 104703. -/
theorem rows031 : run test 104696 8 = true := by decide +kernel
/-- Rows 104704 to 104711. -/
theorem rows032 : run test 104704 8 = true := by decide +kernel
/-- Rows 104712 to 104719. -/
theorem rows033 : run test 104712 8 = true := by decide +kernel
/-- Rows 104720 to 104727. -/
theorem rows034 : run test 104720 8 = true := by decide +kernel
/-- Rows 104728 to 104735. -/
theorem rows035 : run test 104728 8 = true := by decide +kernel
/-- Rows 104736 to 104743. -/
theorem rows036 : run test 104736 8 = true := by decide +kernel
/-- Rows 104744 to 104751. -/
theorem rows037 : run test 104744 8 = true := by decide +kernel
/-- Rows 104752 to 104759. -/
theorem rows038 : run test 104752 8 = true := by decide +kernel
/-- Rows 104760 to 104767. -/
theorem rows039 : run test 104760 8 = true := by decide +kernel
/-- Rows 104768 to 104775. -/
theorem rows040 : run test 104768 8 = true := by decide +kernel
/-- Rows 104776 to 104783. -/
theorem rows041 : run test 104776 8 = true := by decide +kernel
/-- Rows 104784 to 104791. -/
theorem rows042 : run test 104784 8 = true := by decide +kernel
/-- Rows 104792 to 104799. -/
theorem rows043 : run test 104792 8 = true := by decide +kernel
/-- Rows 104800 to 104807. -/
theorem rows044 : run test 104800 8 = true := by decide +kernel
/-- Rows 104808 to 104815. -/
theorem rows045 : run test 104808 8 = true := by decide +kernel
/-- Rows 104816 to 104823. -/
theorem rows046 : run test 104816 8 = true := by decide +kernel
/-- Rows 104824 to 104831. -/
theorem rows047 : run test 104824 8 = true := by decide +kernel
/-- Rows 104832 to 104839. -/
theorem rows048 : run test 104832 8 = true := by decide +kernel
/-- Rows 104840 to 104847. -/
theorem rows049 : run test 104840 8 = true := by decide +kernel
/-- Rows 104848 to 104855. -/
theorem rows050 : run test 104848 8 = true := by decide +kernel
/-- Rows 104856 to 104863. -/
theorem rows051 : run test 104856 8 = true := by decide +kernel
/-- Rows 104864 to 104871. -/
theorem rows052 : run test 104864 8 = true := by decide +kernel
/-- Rows 104872 to 104879. -/
theorem rows053 : run test 104872 8 = true := by decide +kernel
/-- Rows 104880 to 104887. -/
theorem rows054 : run test 104880 8 = true := by decide +kernel
/-- Rows 104888 to 104895. -/
theorem rows055 : run test 104888 8 = true := by decide +kernel
/-- Rows 104896 to 104903. -/
theorem rows056 : run test 104896 8 = true := by decide +kernel
/-- Rows 104904 to 104911. -/
theorem rows057 : run test 104904 8 = true := by decide +kernel
/-- Rows 104912 to 104919. -/
theorem rows058 : run test 104912 8 = true := by decide +kernel
/-- Rows 104920 to 104927. -/
theorem rows059 : run test 104920 8 = true := by decide +kernel
/-- Rows 104928 to 104935. -/
theorem rows060 : run test 104928 8 = true := by decide +kernel
/-- Rows 104936 to 104943. -/
theorem rows061 : run test 104936 8 = true := by decide +kernel
/-- Rows 104944 to 104951. -/
theorem rows062 : run test 104944 8 = true := by decide +kernel
/-- Rows 104952 to 104959. -/
theorem rows063 : run test 104952 8 = true := by decide +kernel
/-- Rows 104960 to 104967. -/
theorem rows064 : run test 104960 8 = true := by decide +kernel
/-- Rows 104968 to 104975. -/
theorem rows065 : run test 104968 8 = true := by decide +kernel
/-- Rows 104976 to 104983. -/
theorem rows066 : run test 104976 8 = true := by decide +kernel
/-- Rows 104984 to 104991. -/
theorem rows067 : run test 104984 8 = true := by decide +kernel
/-- Rows 104992 to 104999. -/
theorem rows068 : run test 104992 8 = true := by decide +kernel
/-- Rows 105000 to 105007. -/
theorem rows069 : run test 105000 8 = true := by decide +kernel
/-- Rows 105008 to 105015. -/
theorem rows070 : run test 105008 8 = true := by decide +kernel
/-- Rows 105016 to 105023. -/
theorem rows071 : run test 105016 8 = true := by decide +kernel
/-- Rows 105024 to 105031. -/
theorem rows072 : run test 105024 8 = true := by decide +kernel
/-- Rows 105032 to 105039. -/
theorem rows073 : run test 105032 8 = true := by decide +kernel
/-- Rows 105040 to 105047. -/
theorem rows074 : run test 105040 8 = true := by decide +kernel
/-- Rows 105048 to 105055. -/
theorem rows075 : run test 105048 8 = true := by decide +kernel
/-- Rows 105056 to 105063. -/
theorem rows076 : run test 105056 8 = true := by decide +kernel
/-- Rows 105064 to 105071. -/
theorem rows077 : run test 105064 8 = true := by decide +kernel
/-- Rows 105072 to 105079. -/
theorem rows078 : run test 105072 8 = true := by decide +kernel
/-- Rows 105080 to 105087. -/
theorem rows079 : run test 105080 8 = true := by decide +kernel
/-- Rows 105088 to 105095. -/
theorem rows080 : run test 105088 8 = true := by decide +kernel
/-- Rows 105096 to 105103. -/
theorem rows081 : run test 105096 8 = true := by decide +kernel
/-- Rows 105104 to 105111. -/
theorem rows082 : run test 105104 8 = true := by decide +kernel
/-- Rows 105112 to 105119. -/
theorem rows083 : run test 105112 8 = true := by decide +kernel
/-- Rows 105120 to 105127. -/
theorem rows084 : run test 105120 8 = true := by decide +kernel
/-- Rows 105128 to 105135. -/
theorem rows085 : run test 105128 8 = true := by decide +kernel
/-- Rows 105136 to 105143. -/
theorem rows086 : run test 105136 8 = true := by decide +kernel
/-- Rows 105144 to 105151. -/
theorem rows087 : run test 105144 8 = true := by decide +kernel
/-- Rows 105152 to 105159. -/
theorem rows088 : run test 105152 8 = true := by decide +kernel
/-- Rows 105160 to 105167. -/
theorem rows089 : run test 105160 8 = true := by decide +kernel
/-- Rows 105168 to 105175. -/
theorem rows090 : run test 105168 8 = true := by decide +kernel
/-- Rows 105176 to 105183. -/
theorem rows091 : run test 105176 8 = true := by decide +kernel
/-- Rows 105184 to 105191. -/
theorem rows092 : run test 105184 8 = true := by decide +kernel
/-- Rows 105192 to 105199. -/
theorem rows093 : run test 105192 8 = true := by decide +kernel
/-- Rows 105200 to 105207. -/
theorem rows094 : run test 105200 8 = true := by decide +kernel
/-- Rows 105208 to 105215. -/
theorem rows095 : run test 105208 8 = true := by decide +kernel
/-- Rows 105216 to 105223. -/
theorem rows096 : run test 105216 8 = true := by decide +kernel
/-- Rows 105224 to 105231. -/
theorem rows097 : run test 105224 8 = true := by decide +kernel
/-- Rows 105232 to 105239. -/
theorem rows098 : run test 105232 8 = true := by decide +kernel
/-- Rows 105240 to 105247. -/
theorem rows099 : run test 105240 8 = true := by decide +kernel
/-- Rows 105248 to 105255. -/
theorem rows100 : run test 105248 8 = true := by decide +kernel
/-- Rows 105256 to 105263. -/
theorem rows101 : run test 105256 8 = true := by decide +kernel
/-- Rows 105264 to 105271. -/
theorem rows102 : run test 105264 8 = true := by decide +kernel
/-- Rows 105272 to 105279. -/
theorem rows103 : run test 105272 8 = true := by decide +kernel
/-- Rows 105280 to 105287. -/
theorem rows104 : run test 105280 8 = true := by decide +kernel
/-- Rows 105288 to 105295. -/
theorem rows105 : run test 105288 8 = true := by decide +kernel
/-- Rows 105296 to 105303. -/
theorem rows106 : run test 105296 8 = true := by decide +kernel
/-- Rows 105304 to 105311. -/
theorem rows107 : run test 105304 8 = true := by decide +kernel
/-- Rows 105312 to 105319. -/
theorem rows108 : run test 105312 8 = true := by decide +kernel
/-- Rows 105320 to 105327. -/
theorem rows109 : run test 105320 8 = true := by decide +kernel
/-- Rows 105328 to 105335. -/
theorem rows110 : run test 105328 8 = true := by decide +kernel
/-- Rows 105336 to 105343. -/
theorem rows111 : run test 105336 8 = true := by decide +kernel
/-- Rows 105344 to 105351. -/
theorem rows112 : run test 105344 8 = true := by decide +kernel
/-- Rows 105352 to 105359. -/
theorem rows113 : run test 105352 8 = true := by decide +kernel
/-- Rows 105360 to 105367. -/
theorem rows114 : run test 105360 8 = true := by decide +kernel
/-- Rows 105368 to 105375. -/
theorem rows115 : run test 105368 8 = true := by decide +kernel
/-- Rows 105376 to 105383. -/
theorem rows116 : run test 105376 8 = true := by decide +kernel
/-- Rows 105384 to 105391. -/
theorem rows117 : run test 105384 8 = true := by decide +kernel
/-- Rows 105392 to 105399. -/
theorem rows118 : run test 105392 8 = true := by decide +kernel
/-- Rows 105400 to 105407. -/
theorem rows119 : run test 105400 8 = true := by decide +kernel
/-- Rows 105408 to 105415. -/
theorem rows120 : run test 105408 8 = true := by decide +kernel
/-- Rows 105416 to 105423. -/
theorem rows121 : run test 105416 8 = true := by decide +kernel
/-- Rows 105424 to 105431. -/
theorem rows122 : run test 105424 8 = true := by decide +kernel
/-- Rows 105432 to 105439. -/
theorem rows123 : run test 105432 8 = true := by decide +kernel
/-- Rows 105440 to 105447. -/
theorem rows124 : run test 105440 8 = true := by decide +kernel
/-- Rows 105448 to 105455. -/
theorem rows125 : run test 105448 8 = true := by decide +kernel
/-- Rows 105456 to 105463. -/
theorem rows126 : run test 105456 8 = true := by decide +kernel
/-- Rows 105464 to 105471. -/
theorem rows127 : run test 105464 8 = true := by decide +kernel

/-- Rows 104448 to 104575 pass. -/
theorem upto0016 : Upto test 104448 128 :=
  Upto.nil (p := test) (a := 104448) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 104448 to 104703 pass. -/
theorem upto0032 : Upto test 104448 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 104448 to 104831 pass. -/
theorem upto0048 : Upto test 104448 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 104448 to 104959 pass. -/
theorem upto0064 : Upto test 104448 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 104448 to 105087 pass. -/
theorem upto0080 : Upto test 104448 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 104448 to 105215 pass. -/
theorem upto0096 : Upto test 104448 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 104448 to 105343 pass. -/
theorem upto0112 : Upto test 104448 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 104448 to 105471 pass. -/
theorem rows : Upto test 104448 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part102
