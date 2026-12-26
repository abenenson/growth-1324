import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part098

/-! Rows 134144 to 135167 of the row test, window 131 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part131` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part131
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[328,329,424,425,498,499,509,510,522,523,524,525,526,527],[131],[41,
    53,62,63,65,66],[3934,3938,3943,3944,3945,3946,3947,3948,3949,3950,3951,3953,3954,3955,3956,3957,3958,5896,5897,
    5900,5903,5904,5905,5906,5907,5908,5909,5910,5911,5913,5914,5915,5916,5917,7148,7151,7152,7153,7154,7155,7157,
    7160,7446,7447,7448,7449,7450,7451,7452,7453,7454,7455,7456,7457,7458,7459,7460,7461,7462,7463,7464,7465,7466,
    7467,7468,7469,7470,7471,7472,7473,7474,7475,7476,7477,7478,7479,7480,7481,7482,7483,7484,7485,7486,7487,7488,
    7489,7490,7491,7492,7493,7494,7495,7553,7554,7555,7556,7557,7558,7559,7560,7561,7562,7563,7564,7565,7566,7567,
    7568,7569,7570,7571,7572,7573,7574,7575,7576,7577,7578,7579,7580,7581,7582,7583,7584,7585,7586,7587,7588,7589,
    7590,7591,7592,7593,7594,7595,7596,7597,7599,7600,7601,7602,7603,7604,7605,7606,7607,7608,7609,7610,7611,7612,
    7613,7614,7615,7616,7617,7618,7619,7620,7621,7622,7623,7624,7625,7626,7627,7628,7629,7630,7631,7632,7633,7634,
    7635,7636,7637,7638,7639,7640,7641,7642,7643,7644,7645,7646,7647,7648,7649,7650,7651,7652,7653,7654,7655,7656,
    7657,7658,7659,7660,7661,7662,7663,7664,7665,7666,7667,7668,7669,7670,7671,7672,7673,7674,7675,7676,7677,7678,
    7679,7680,7681,7682,7683,7684,7685,7686,7687,7688,7689,7690,7691,7692,7693,7694,7695,7696,7697,7698,7699,7700,
    7701,7702,7703,7704,7705,7706,7707,7708,7709,7710,7711],[41,53,62,63,65,66],[376,377,379,381,382,383,384,503,504,
    505,506,507,560,561,562,573,574,575,576,577,578],[17],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 509 (.fork 425 (.fork 329 (.fork 328 (.one 328 Edges.chunk00328) (.one 329
    Edges.chunk00329)) (.fork 424 (.one 424 Edges.chunk00424) (.one 425 Edges.chunk00425))) (.fork 499 (.fork 498
    (.one 498 Edges.chunk00498) (.one 499 Edges.chunk00499)) (.one 509 Edges.chunk00509))) (.fork 524 (.fork 522
    (.fork 510 (.one 510 Edges.chunk00510) (.one 522 Edges.chunk00522)) (.fork 523 (.one 523 Edges.chunk00523)
    (.one 524 Edges.chunk00524))) (.fork 526 (.fork 525 (.one 525 Edges.chunk00525) (.one 526 Edges.chunk00526))
    (.one 527 Edges.chunk00527))))
  gauge := ChunkTree.get (.one 131 Gauges.chunk00131)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 65 (.fork 63 (.one 63
    OutputStarts.chunk00063) (.one 65 OutputStarts.chunk00065)) (.one 66 OutputStarts.chunk00066)))
  out := ChunkTree.get (.fork 7585 (.fork 7466 (.fork 5915 (.fork 3957 (.fork 3948 (.fork 3944 (.fork 3938
    (.fork 3934 (.one 3934 Outputs.chunk03934) (.one 3938 Outputs.chunk03938)) (.fork 3943 (.one 3943
    Outputs.chunk03943) (.one 3944 Outputs.chunk03944))) (.fork 3946 (.fork 3945 (.one 3945 Outputs.chunk03945)
    (.one 3946 Outputs.chunk03946)) (.fork 3947 (.one 3947 Outputs.chunk03947) (.one 3948 Outputs.chunk03948))))
    (.fork 3953 (.fork 3950 (.fork 3949 (.one 3949 Outputs.chunk03949) (.one 3950 Outputs.chunk03950)) (.fork 3951
    (.one 3951 Outputs.chunk03951) (.one 3953 Outputs.chunk03953))) (.fork 3955 (.fork 3954 (.one 3954
    Outputs.chunk03954) (.one 3955 Outputs.chunk03955)) (.fork 3956 (.one 3956 Outputs.chunk03956) (.one 3957
    Outputs.chunk03957))))) (.fork 5906 (.fork 5900 (.fork 5896 (.fork 3958 (.one 3958 Outputs.chunk03958) (.one 5896
    Outputs.chunk05896)) (.fork 5897 (.one 5897 Outputs.chunk05897) (.one 5900 Outputs.chunk05900))) (.fork 5904
    (.fork 5903 (.one 5903 Outputs.chunk05903) (.one 5904 Outputs.chunk05904)) (.fork 5905 (.one 5905
    Outputs.chunk05905) (.one 5906 Outputs.chunk05906)))) (.fork 5910 (.fork 5908 (.fork 5907 (.one 5907
    Outputs.chunk05907) (.one 5908 Outputs.chunk05908)) (.fork 5909 (.one 5909 Outputs.chunk05909) (.one 5910
    Outputs.chunk05910))) (.fork 5913 (.fork 5911 (.one 5911 Outputs.chunk05911) (.one 5913 Outputs.chunk05913))
    (.fork 5914 (.one 5914 Outputs.chunk05914) (.one 5915 Outputs.chunk05915)))))) (.fork 7451 (.fork 7155
    (.fork 7151 (.fork 5917 (.fork 5916 (.one 5916 Outputs.chunk05916) (.one 5917 Outputs.chunk05917)) (.fork 7148
    (.one 7148 Outputs.chunk07148) (.one 7151 Outputs.chunk07151))) (.fork 7153 (.fork 7152 (.one 7152
    Outputs.chunk07152) (.one 7153 Outputs.chunk07153)) (.fork 7154 (.one 7154 Outputs.chunk07154) (.one 7155
    Outputs.chunk07155)))) (.fork 7447 (.fork 7160 (.fork 7157 (.one 7157 Outputs.chunk07157) (.one 7160
    Outputs.chunk07160)) (.fork 7446 (.one 7446 Outputs.chunk07446) (.one 7447 Outputs.chunk07447))) (.fork 7449
    (.fork 7448 (.one 7448 Outputs.chunk07448) (.one 7449 Outputs.chunk07449)) (.fork 7450 (.one 7450
    Outputs.chunk07450) (.one 7451 Outputs.chunk07451))))) (.fork 7459 (.fork 7455 (.fork 7453 (.fork 7452 (.one 7452
    Outputs.chunk07452) (.one 7453 Outputs.chunk07453)) (.fork 7454 (.one 7454 Outputs.chunk07454) (.one 7455
    Outputs.chunk07455))) (.fork 7457 (.fork 7456 (.one 7456 Outputs.chunk07456) (.one 7457 Outputs.chunk07457))
    (.fork 7458 (.one 7458 Outputs.chunk07458) (.one 7459 Outputs.chunk07459)))) (.fork 7463 (.fork 7461 (.fork 7460
    (.one 7460 Outputs.chunk07460) (.one 7461 Outputs.chunk07461)) (.fork 7462 (.one 7462 Outputs.chunk07462)
    (.one 7463 Outputs.chunk07463))) (.fork 7465 (.fork 7464 (.one 7464 Outputs.chunk07464) (.one 7465
    Outputs.chunk07465)) (.one 7466 Outputs.chunk07466)))))) (.fork 7554 (.fork 7482 (.fork 7474 (.fork 7470
    (.fork 7468 (.fork 7467 (.one 7467 Outputs.chunk07467) (.one 7468 Outputs.chunk07468)) (.fork 7469 (.one 7469
    Outputs.chunk07469) (.one 7470 Outputs.chunk07470))) (.fork 7472 (.fork 7471 (.one 7471 Outputs.chunk07471)
    (.one 7472 Outputs.chunk07472)) (.fork 7473 (.one 7473 Outputs.chunk07473) (.one 7474 Outputs.chunk07474))))
    (.fork 7478 (.fork 7476 (.fork 7475 (.one 7475 Outputs.chunk07475) (.one 7476 Outputs.chunk07476)) (.fork 7477
    (.one 7477 Outputs.chunk07477) (.one 7478 Outputs.chunk07478))) (.fork 7480 (.fork 7479 (.one 7479
    Outputs.chunk07479) (.one 7480 Outputs.chunk07480)) (.fork 7481 (.one 7481 Outputs.chunk07481) (.one 7482
    Outputs.chunk07482))))) (.fork 7490 (.fork 7486 (.fork 7484 (.fork 7483 (.one 7483 Outputs.chunk07483) (.one 7484
    Outputs.chunk07484)) (.fork 7485 (.one 7485 Outputs.chunk07485) (.one 7486 Outputs.chunk07486))) (.fork 7488
    (.fork 7487 (.one 7487 Outputs.chunk07487) (.one 7488 Outputs.chunk07488)) (.fork 7489 (.one 7489
    Outputs.chunk07489) (.one 7490 Outputs.chunk07490)))) (.fork 7494 (.fork 7492 (.fork 7491 (.one 7491
    Outputs.chunk07491) (.one 7492 Outputs.chunk07492)) (.fork 7493 (.one 7493 Outputs.chunk07493) (.one 7494
    Outputs.chunk07494))) (.fork 7553 (.fork 7495 (.one 7495 Outputs.chunk07495) (.one 7553 Outputs.chunk07553))
    (.one 7554 Outputs.chunk07554))))) (.fork 7570 (.fork 7562 (.fork 7558 (.fork 7556 (.fork 7555 (.one 7555
    Outputs.chunk07555) (.one 7556 Outputs.chunk07556)) (.fork 7557 (.one 7557 Outputs.chunk07557) (.one 7558
    Outputs.chunk07558))) (.fork 7560 (.fork 7559 (.one 7559 Outputs.chunk07559) (.one 7560 Outputs.chunk07560))
    (.fork 7561 (.one 7561 Outputs.chunk07561) (.one 7562 Outputs.chunk07562)))) (.fork 7566 (.fork 7564 (.fork 7563
    (.one 7563 Outputs.chunk07563) (.one 7564 Outputs.chunk07564)) (.fork 7565 (.one 7565 Outputs.chunk07565)
    (.one 7566 Outputs.chunk07566))) (.fork 7568 (.fork 7567 (.one 7567 Outputs.chunk07567) (.one 7568
    Outputs.chunk07568)) (.fork 7569 (.one 7569 Outputs.chunk07569) (.one 7570 Outputs.chunk07570))))) (.fork 7578
    (.fork 7574 (.fork 7572 (.fork 7571 (.one 7571 Outputs.chunk07571) (.one 7572 Outputs.chunk07572)) (.fork 7573
    (.one 7573 Outputs.chunk07573) (.one 7574 Outputs.chunk07574))) (.fork 7576 (.fork 7575 (.one 7575
    Outputs.chunk07575) (.one 7576 Outputs.chunk07576)) (.fork 7577 (.one 7577 Outputs.chunk07577) (.one 7578
    Outputs.chunk07578)))) (.fork 7582 (.fork 7580 (.fork 7579 (.one 7579 Outputs.chunk07579) (.one 7580
    Outputs.chunk07580)) (.fork 7581 (.one 7581 Outputs.chunk07581) (.one 7582 Outputs.chunk07582))) (.fork 7584
    (.fork 7583 (.one 7583 Outputs.chunk07583) (.one 7584 Outputs.chunk07584)) (.one 7585 Outputs.chunk07585)))))))
    (.fork 7649 (.fork 7618 (.fork 7602 (.fork 7593 (.fork 7589 (.fork 7587 (.fork 7586 (.one 7586
    Outputs.chunk07586) (.one 7587 Outputs.chunk07587)) (.fork 7588 (.one 7588 Outputs.chunk07588) (.one 7589
    Outputs.chunk07589))) (.fork 7591 (.fork 7590 (.one 7590 Outputs.chunk07590) (.one 7591 Outputs.chunk07591))
    (.fork 7592 (.one 7592 Outputs.chunk07592) (.one 7593 Outputs.chunk07593)))) (.fork 7597 (.fork 7595 (.fork 7594
    (.one 7594 Outputs.chunk07594) (.one 7595 Outputs.chunk07595)) (.fork 7596 (.one 7596 Outputs.chunk07596)
    (.one 7597 Outputs.chunk07597))) (.fork 7600 (.fork 7599 (.one 7599 Outputs.chunk07599) (.one 7600
    Outputs.chunk07600)) (.fork 7601 (.one 7601 Outputs.chunk07601) (.one 7602 Outputs.chunk07602))))) (.fork 7610
    (.fork 7606 (.fork 7604 (.fork 7603 (.one 7603 Outputs.chunk07603) (.one 7604 Outputs.chunk07604)) (.fork 7605
    (.one 7605 Outputs.chunk07605) (.one 7606 Outputs.chunk07606))) (.fork 7608 (.fork 7607 (.one 7607
    Outputs.chunk07607) (.one 7608 Outputs.chunk07608)) (.fork 7609 (.one 7609 Outputs.chunk07609) (.one 7610
    Outputs.chunk07610)))) (.fork 7614 (.fork 7612 (.fork 7611 (.one 7611 Outputs.chunk07611) (.one 7612
    Outputs.chunk07612)) (.fork 7613 (.one 7613 Outputs.chunk07613) (.one 7614 Outputs.chunk07614))) (.fork 7616
    (.fork 7615 (.one 7615 Outputs.chunk07615) (.one 7616 Outputs.chunk07616)) (.fork 7617 (.one 7617
    Outputs.chunk07617) (.one 7618 Outputs.chunk07618)))))) (.fork 7634 (.fork 7626 (.fork 7622 (.fork 7620
    (.fork 7619 (.one 7619 Outputs.chunk07619) (.one 7620 Outputs.chunk07620)) (.fork 7621 (.one 7621
    Outputs.chunk07621) (.one 7622 Outputs.chunk07622))) (.fork 7624 (.fork 7623 (.one 7623 Outputs.chunk07623)
    (.one 7624 Outputs.chunk07624)) (.fork 7625 (.one 7625 Outputs.chunk07625) (.one 7626 Outputs.chunk07626))))
    (.fork 7630 (.fork 7628 (.fork 7627 (.one 7627 Outputs.chunk07627) (.one 7628 Outputs.chunk07628)) (.fork 7629
    (.one 7629 Outputs.chunk07629) (.one 7630 Outputs.chunk07630))) (.fork 7632 (.fork 7631 (.one 7631
    Outputs.chunk07631) (.one 7632 Outputs.chunk07632)) (.fork 7633 (.one 7633 Outputs.chunk07633) (.one 7634
    Outputs.chunk07634))))) (.fork 7642 (.fork 7638 (.fork 7636 (.fork 7635 (.one 7635 Outputs.chunk07635) (.one 7636
    Outputs.chunk07636)) (.fork 7637 (.one 7637 Outputs.chunk07637) (.one 7638 Outputs.chunk07638))) (.fork 7640
    (.fork 7639 (.one 7639 Outputs.chunk07639) (.one 7640 Outputs.chunk07640)) (.fork 7641 (.one 7641
    Outputs.chunk07641) (.one 7642 Outputs.chunk07642)))) (.fork 7646 (.fork 7644 (.fork 7643 (.one 7643
    Outputs.chunk07643) (.one 7644 Outputs.chunk07644)) (.fork 7645 (.one 7645 Outputs.chunk07645) (.one 7646
    Outputs.chunk07646))) (.fork 7648 (.fork 7647 (.one 7647 Outputs.chunk07647) (.one 7648 Outputs.chunk07648))
    (.one 7649 Outputs.chunk07649)))))) (.fork 7680 (.fork 7665 (.fork 7657 (.fork 7653 (.fork 7651 (.fork 7650
    (.one 7650 Outputs.chunk07650) (.one 7651 Outputs.chunk07651)) (.fork 7652 (.one 7652 Outputs.chunk07652)
    (.one 7653 Outputs.chunk07653))) (.fork 7655 (.fork 7654 (.one 7654 Outputs.chunk07654) (.one 7655
    Outputs.chunk07655)) (.fork 7656 (.one 7656 Outputs.chunk07656) (.one 7657 Outputs.chunk07657)))) (.fork 7661
    (.fork 7659 (.fork 7658 (.one 7658 Outputs.chunk07658) (.one 7659 Outputs.chunk07659)) (.fork 7660 (.one 7660
    Outputs.chunk07660) (.one 7661 Outputs.chunk07661))) (.fork 7663 (.fork 7662 (.one 7662 Outputs.chunk07662)
    (.one 7663 Outputs.chunk07663)) (.fork 7664 (.one 7664 Outputs.chunk07664) (.one 7665 Outputs.chunk07665)))))
    (.fork 7673 (.fork 7669 (.fork 7667 (.fork 7666 (.one 7666 Outputs.chunk07666) (.one 7667 Outputs.chunk07667))
    (.fork 7668 (.one 7668 Outputs.chunk07668) (.one 7669 Outputs.chunk07669))) (.fork 7671 (.fork 7670 (.one 7670
    Outputs.chunk07670) (.one 7671 Outputs.chunk07671)) (.fork 7672 (.one 7672 Outputs.chunk07672) (.one 7673
    Outputs.chunk07673)))) (.fork 7677 (.fork 7675 (.fork 7674 (.one 7674 Outputs.chunk07674) (.one 7675
    Outputs.chunk07675)) (.fork 7676 (.one 7676 Outputs.chunk07676) (.one 7677 Outputs.chunk07677))) (.fork 7679
    (.fork 7678 (.one 7678 Outputs.chunk07678) (.one 7679 Outputs.chunk07679)) (.one 7680 Outputs.chunk07680)))))
    (.fork 7696 (.fork 7688 (.fork 7684 (.fork 7682 (.fork 7681 (.one 7681 Outputs.chunk07681) (.one 7682
    Outputs.chunk07682)) (.fork 7683 (.one 7683 Outputs.chunk07683) (.one 7684 Outputs.chunk07684))) (.fork 7686
    (.fork 7685 (.one 7685 Outputs.chunk07685) (.one 7686 Outputs.chunk07686)) (.fork 7687 (.one 7687
    Outputs.chunk07687) (.one 7688 Outputs.chunk07688)))) (.fork 7692 (.fork 7690 (.fork 7689 (.one 7689
    Outputs.chunk07689) (.one 7690 Outputs.chunk07690)) (.fork 7691 (.one 7691 Outputs.chunk07691) (.one 7692
    Outputs.chunk07692))) (.fork 7694 (.fork 7693 (.one 7693 Outputs.chunk07693) (.one 7694 Outputs.chunk07694))
    (.fork 7695 (.one 7695 Outputs.chunk07695) (.one 7696 Outputs.chunk07696))))) (.fork 7704 (.fork 7700 (.fork 7698
    (.fork 7697 (.one 7697 Outputs.chunk07697) (.one 7698 Outputs.chunk07698)) (.fork 7699 (.one 7699
    Outputs.chunk07699) (.one 7700 Outputs.chunk07700))) (.fork 7702 (.fork 7701 (.one 7701 Outputs.chunk07701)
    (.one 7702 Outputs.chunk07702)) (.fork 7703 (.one 7703 Outputs.chunk07703) (.one 7704 Outputs.chunk07704))))
    (.fork 7708 (.fork 7706 (.fork 7705 (.one 7705 Outputs.chunk07705) (.one 7706 Outputs.chunk07706)) (.fork 7707
    (.one 7707 Outputs.chunk07707) (.one 7708 Outputs.chunk07708))) (.fork 7710 (.fork 7709 (.one 7709
    Outputs.chunk07709) (.one 7710 Outputs.chunk07710)) (.one 7711 Outputs.chunk07711))))))))
  cstart := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 53
    CopyStarts.chunk00053)) (.one 62 CopyStarts.chunk00062)) (.fork 65 (.fork 63 (.one 63 CopyStarts.chunk00063)
    (.one 65 CopyStarts.chunk00065)) (.one 66 CopyStarts.chunk00066)))
  copy := ChunkTree.get (.fork 506 (.fork 383 (.fork 379 (.fork 377 (.fork 376 (.one 376 Copies.chunk00376) (.one 377
    Copies.chunk00377)) (.one 379 Copies.chunk00379)) (.fork 382 (.fork 381 (.one 381 Copies.chunk00381) (.one 382
    Copies.chunk00382)) (.one 383 Copies.chunk00383))) (.fork 504 (.fork 503 (.fork 384 (.one 384 Copies.chunk00384)
    (.one 503 Copies.chunk00503)) (.one 504 Copies.chunk00504)) (.fork 505 (.one 505 Copies.chunk00505) (.one 506
    Copies.chunk00506)))) (.fork 573 (.fork 561 (.fork 560 (.fork 507 (.one 507 Copies.chunk00507) (.one 560
    Copies.chunk00560)) (.one 561 Copies.chunk00561)) (.fork 562 (.one 562 Copies.chunk00562) (.one 573
    Copies.chunk00573))) (.fork 576 (.fork 575 (.fork 574 (.one 574 Copies.chunk00574) (.one 575 Copies.chunk00575))
    (.one 576 Copies.chunk00576)) (.fork 577 (.one 577 Copies.chunk00577) (.one 578 Copies.chunk00578)))))
  label := ChunkTree.get (.one 17 Labels.chunk00017)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 134144 to 134151. -/
theorem rows000 : run test 134144 8 = true := by decide +kernel
/-- Rows 134152 to 134159. -/
theorem rows001 : run test 134152 8 = true := by decide +kernel
/-- Rows 134160 to 134167. -/
theorem rows002 : run test 134160 8 = true := by decide +kernel
/-- Rows 134168 to 134175. -/
theorem rows003 : run test 134168 8 = true := by decide +kernel
/-- Rows 134176 to 134183. -/
theorem rows004 : run test 134176 8 = true := by decide +kernel
/-- Rows 134184 to 134191. -/
theorem rows005 : run test 134184 8 = true := by decide +kernel
/-- Rows 134192 to 134199. -/
theorem rows006 : run test 134192 8 = true := by decide +kernel
/-- Rows 134200 to 134207. -/
theorem rows007 : run test 134200 8 = true := by decide +kernel
/-- Rows 134208 to 134215. -/
theorem rows008 : run test 134208 8 = true := by decide +kernel
/-- Rows 134216 to 134223. -/
theorem rows009 : run test 134216 8 = true := by decide +kernel
/-- Rows 134224 to 134231. -/
theorem rows010 : run test 134224 8 = true := by decide +kernel
/-- Rows 134232 to 134239. -/
theorem rows011 : run test 134232 8 = true := by decide +kernel
/-- Rows 134240 to 134247. -/
theorem rows012 : run test 134240 8 = true := by decide +kernel
/-- Rows 134248 to 134255. -/
theorem rows013 : run test 134248 8 = true := by decide +kernel
/-- Rows 134256 to 134263. -/
theorem rows014 : run test 134256 8 = true := by decide +kernel
/-- Rows 134264 to 134271. -/
theorem rows015 : run test 134264 8 = true := by decide +kernel
/-- Rows 134272 to 134279. -/
theorem rows016 : run test 134272 8 = true := by decide +kernel
/-- Rows 134280 to 134287. -/
theorem rows017 : run test 134280 8 = true := by decide +kernel
/-- Rows 134288 to 134295. -/
theorem rows018 : run test 134288 8 = true := by decide +kernel
/-- Rows 134296 to 134303. -/
theorem rows019 : run test 134296 8 = true := by decide +kernel
/-- Rows 134304 to 134311. -/
theorem rows020 : run test 134304 8 = true := by decide +kernel
/-- Rows 134312 to 134319. -/
theorem rows021 : run test 134312 8 = true := by decide +kernel
/-- Rows 134320 to 134327. -/
theorem rows022 : run test 134320 8 = true := by decide +kernel
/-- Rows 134328 to 134335. -/
theorem rows023 : run test 134328 8 = true := by decide +kernel
/-- Rows 134336 to 134343. -/
theorem rows024 : run test 134336 8 = true := by decide +kernel
/-- Rows 134344 to 134351. -/
theorem rows025 : run test 134344 8 = true := by decide +kernel
/-- Rows 134352 to 134359. -/
theorem rows026 : run test 134352 8 = true := by decide +kernel
/-- Rows 134360 to 134367. -/
theorem rows027 : run test 134360 8 = true := by decide +kernel
/-- Rows 134368 to 134375. -/
theorem rows028 : run test 134368 8 = true := by decide +kernel
/-- Rows 134376 to 134383. -/
theorem rows029 : run test 134376 8 = true := by decide +kernel
/-- Rows 134384 to 134391. -/
theorem rows030 : run test 134384 8 = true := by decide +kernel
/-- Rows 134392 to 134399. -/
theorem rows031 : run test 134392 8 = true := by decide +kernel
/-- Rows 134400 to 134407. -/
theorem rows032 : run test 134400 8 = true := by decide +kernel
/-- Rows 134408 to 134415. -/
theorem rows033 : run test 134408 8 = true := by decide +kernel
/-- Rows 134416 to 134423. -/
theorem rows034 : run test 134416 8 = true := by decide +kernel
/-- Rows 134424 to 134431. -/
theorem rows035 : run test 134424 8 = true := by decide +kernel
/-- Rows 134432 to 134439. -/
theorem rows036 : run test 134432 8 = true := by decide +kernel
/-- Rows 134440 to 134447. -/
theorem rows037 : run test 134440 8 = true := by decide +kernel
/-- Rows 134448 to 134455. -/
theorem rows038 : run test 134448 8 = true := by decide +kernel
/-- Rows 134456 to 134463. -/
theorem rows039 : run test 134456 8 = true := by decide +kernel
/-- Rows 134464 to 134471. -/
theorem rows040 : run test 134464 8 = true := by decide +kernel
/-- Rows 134472 to 134479. -/
theorem rows041 : run test 134472 8 = true := by decide +kernel
/-- Rows 134480 to 134487. -/
theorem rows042 : run test 134480 8 = true := by decide +kernel
/-- Rows 134488 to 134495. -/
theorem rows043 : run test 134488 8 = true := by decide +kernel
/-- Rows 134496 to 134503. -/
theorem rows044 : run test 134496 8 = true := by decide +kernel
/-- Rows 134504 to 134511. -/
theorem rows045 : run test 134504 8 = true := by decide +kernel
/-- Rows 134512 to 134519. -/
theorem rows046 : run test 134512 8 = true := by decide +kernel
/-- Rows 134520 to 134527. -/
theorem rows047 : run test 134520 8 = true := by decide +kernel
/-- Rows 134528 to 134535. -/
theorem rows048 : run test 134528 8 = true := by decide +kernel
/-- Rows 134536 to 134543. -/
theorem rows049 : run test 134536 8 = true := by decide +kernel
/-- Rows 134544 to 134551. -/
theorem rows050 : run test 134544 8 = true := by decide +kernel
/-- Rows 134552 to 134559. -/
theorem rows051 : run test 134552 8 = true := by decide +kernel
/-- Rows 134560 to 134567. -/
theorem rows052 : run test 134560 8 = true := by decide +kernel
/-- Rows 134568 to 134575. -/
theorem rows053 : run test 134568 8 = true := by decide +kernel
/-- Rows 134576 to 134583. -/
theorem rows054 : run test 134576 8 = true := by decide +kernel
/-- Rows 134584 to 134591. -/
theorem rows055 : run test 134584 8 = true := by decide +kernel
/-- Rows 134592 to 134599. -/
theorem rows056 : run test 134592 8 = true := by decide +kernel
/-- Rows 134600 to 134607. -/
theorem rows057 : run test 134600 8 = true := by decide +kernel
/-- Rows 134608 to 134615. -/
theorem rows058 : run test 134608 8 = true := by decide +kernel
/-- Rows 134616 to 134623. -/
theorem rows059 : run test 134616 8 = true := by decide +kernel
/-- Rows 134624 to 134631. -/
theorem rows060 : run test 134624 8 = true := by decide +kernel
/-- Rows 134632 to 134639. -/
theorem rows061 : run test 134632 8 = true := by decide +kernel
/-- Rows 134640 to 134647. -/
theorem rows062 : run test 134640 8 = true := by decide +kernel
/-- Rows 134648 to 134655. -/
theorem rows063 : run test 134648 8 = true := by decide +kernel
/-- Rows 134656 to 134663. -/
theorem rows064 : run test 134656 8 = true := by decide +kernel
/-- Rows 134664 to 134671. -/
theorem rows065 : run test 134664 8 = true := by decide +kernel
/-- Rows 134672 to 134679. -/
theorem rows066 : run test 134672 8 = true := by decide +kernel
/-- Rows 134680 to 134687. -/
theorem rows067 : run test 134680 8 = true := by decide +kernel
/-- Rows 134688 to 134695. -/
theorem rows068 : run test 134688 8 = true := by decide +kernel
/-- Rows 134696 to 134703. -/
theorem rows069 : run test 134696 8 = true := by decide +kernel
/-- Rows 134704 to 134711. -/
theorem rows070 : run test 134704 8 = true := by decide +kernel
/-- Rows 134712 to 134719. -/
theorem rows071 : run test 134712 8 = true := by decide +kernel
/-- Rows 134720 to 134727. -/
theorem rows072 : run test 134720 8 = true := by decide +kernel
/-- Rows 134728 to 134735. -/
theorem rows073 : run test 134728 8 = true := by decide +kernel
/-- Rows 134736 to 134743. -/
theorem rows074 : run test 134736 8 = true := by decide +kernel
/-- Rows 134744 to 134751. -/
theorem rows075 : run test 134744 8 = true := by decide +kernel
/-- Rows 134752 to 134759. -/
theorem rows076 : run test 134752 8 = true := by decide +kernel
/-- Rows 134760 to 134767. -/
theorem rows077 : run test 134760 8 = true := by decide +kernel
/-- Rows 134768 to 134775. -/
theorem rows078 : run test 134768 8 = true := by decide +kernel
/-- Rows 134776 to 134783. -/
theorem rows079 : run test 134776 8 = true := by decide +kernel
/-- Rows 134784 to 134791. -/
theorem rows080 : run test 134784 8 = true := by decide +kernel
/-- Rows 134792 to 134799. -/
theorem rows081 : run test 134792 8 = true := by decide +kernel
/-- Rows 134800 to 134807. -/
theorem rows082 : run test 134800 8 = true := by decide +kernel
/-- Rows 134808 to 134815. -/
theorem rows083 : run test 134808 8 = true := by decide +kernel
/-- Rows 134816 to 134823. -/
theorem rows084 : run test 134816 8 = true := by decide +kernel
/-- Rows 134824 to 134831. -/
theorem rows085 : run test 134824 8 = true := by decide +kernel
/-- Rows 134832 to 134839. -/
theorem rows086 : run test 134832 8 = true := by decide +kernel
/-- Rows 134840 to 134847. -/
theorem rows087 : run test 134840 8 = true := by decide +kernel
/-- Rows 134848 to 134855. -/
theorem rows088 : run test 134848 8 = true := by decide +kernel
/-- Rows 134856 to 134863. -/
theorem rows089 : run test 134856 8 = true := by decide +kernel
/-- Rows 134864 to 134871. -/
theorem rows090 : run test 134864 8 = true := by decide +kernel
/-- Rows 134872 to 134879. -/
theorem rows091 : run test 134872 8 = true := by decide +kernel
/-- Rows 134880 to 134887. -/
theorem rows092 : run test 134880 8 = true := by decide +kernel
/-- Rows 134888 to 134895. -/
theorem rows093 : run test 134888 8 = true := by decide +kernel
/-- Rows 134896 to 134903. -/
theorem rows094 : run test 134896 8 = true := by decide +kernel
/-- Rows 134904 to 134911. -/
theorem rows095 : run test 134904 8 = true := by decide +kernel
/-- Rows 134912 to 134919. -/
theorem rows096 : run test 134912 8 = true := by decide +kernel
/-- Rows 134920 to 134927. -/
theorem rows097 : run test 134920 8 = true := by decide +kernel
/-- Rows 134928 to 134935. -/
theorem rows098 : run test 134928 8 = true := by decide +kernel
/-- Rows 134936 to 134943. -/
theorem rows099 : run test 134936 8 = true := by decide +kernel
/-- Rows 134944 to 134951. -/
theorem rows100 : run test 134944 8 = true := by decide +kernel
/-- Rows 134952 to 134959. -/
theorem rows101 : run test 134952 8 = true := by decide +kernel
/-- Rows 134960 to 134967. -/
theorem rows102 : run test 134960 8 = true := by decide +kernel
/-- Rows 134968 to 134975. -/
theorem rows103 : run test 134968 8 = true := by decide +kernel
/-- Rows 134976 to 134983. -/
theorem rows104 : run test 134976 8 = true := by decide +kernel
/-- Rows 134984 to 134991. -/
theorem rows105 : run test 134984 8 = true := by decide +kernel
/-- Rows 134992 to 134999. -/
theorem rows106 : run test 134992 8 = true := by decide +kernel
/-- Rows 135000 to 135007. -/
theorem rows107 : run test 135000 8 = true := by decide +kernel
/-- Rows 135008 to 135015. -/
theorem rows108 : run test 135008 8 = true := by decide +kernel
/-- Rows 135016 to 135023. -/
theorem rows109 : run test 135016 8 = true := by decide +kernel
/-- Rows 135024 to 135031. -/
theorem rows110 : run test 135024 8 = true := by decide +kernel
/-- Rows 135032 to 135039. -/
theorem rows111 : run test 135032 8 = true := by decide +kernel
/-- Rows 135040 to 135047. -/
theorem rows112 : run test 135040 8 = true := by decide +kernel
/-- Rows 135048 to 135055. -/
theorem rows113 : run test 135048 8 = true := by decide +kernel
/-- Rows 135056 to 135063. -/
theorem rows114 : run test 135056 8 = true := by decide +kernel
/-- Rows 135064 to 135071. -/
theorem rows115 : run test 135064 8 = true := by decide +kernel
/-- Rows 135072 to 135079. -/
theorem rows116 : run test 135072 8 = true := by decide +kernel
/-- Rows 135080 to 135087. -/
theorem rows117 : run test 135080 8 = true := by decide +kernel
/-- Rows 135088 to 135095. -/
theorem rows118 : run test 135088 8 = true := by decide +kernel
/-- Rows 135096 to 135103. -/
theorem rows119 : run test 135096 8 = true := by decide +kernel
/-- Rows 135104 to 135111. -/
theorem rows120 : run test 135104 8 = true := by decide +kernel
/-- Rows 135112 to 135119. -/
theorem rows121 : run test 135112 8 = true := by decide +kernel
/-- Rows 135120 to 135127. -/
theorem rows122 : run test 135120 8 = true := by decide +kernel
/-- Rows 135128 to 135135. -/
theorem rows123 : run test 135128 8 = true := by decide +kernel
/-- Rows 135136 to 135143. -/
theorem rows124 : run test 135136 8 = true := by decide +kernel
/-- Rows 135144 to 135151. -/
theorem rows125 : run test 135144 8 = true := by decide +kernel
/-- Rows 135152 to 135159. -/
theorem rows126 : run test 135152 8 = true := by decide +kernel
/-- Rows 135160 to 135167. -/
theorem rows127 : run test 135160 8 = true := by decide +kernel

/-- Rows 134144 to 134271 pass. -/
theorem upto0016 : Upto test 134144 128 :=
  Upto.nil (p := test) (a := 134144) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 134144 to 134399 pass. -/
theorem upto0032 : Upto test 134144 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 134144 to 134527 pass. -/
theorem upto0048 : Upto test 134144 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 134144 to 134655 pass. -/
theorem upto0064 : Upto test 134144 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 134144 to 134783 pass. -/
theorem upto0080 : Upto test 134144 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 134144 to 134911 pass. -/
theorem upto0096 : Upto test 134144 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 134144 to 135039 pass. -/
theorem upto0112 : Upto test 134144 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 134144 to 135167 pass. -/
theorem rows : Upto test 134144 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part131
