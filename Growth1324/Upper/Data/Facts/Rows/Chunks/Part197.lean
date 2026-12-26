import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part098
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136

/-! Rows 201728 to 202751 of the row test, window 197 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part197` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part197
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[509,510,524,525,526,739,742,776,777,780,782,784,786,787,788,789,790,
    791],[197],[63,65,92,97,98,99],[7445,7446,7447,7448,7449,7450,7451,7452,7453,7454,7455,7456,7457,7458,7459,7460,
    7461,7462,7463,7464,7465,7466,7467,7468,7469,7470,7471,7472,7473,7474,7475,7476,7477,7478,7479,7480,7481,7482,
    7483,7484,7485,7486,7487,7488,7489,7490,7491,7492,7493,7494,7495,7603,7604,7605,7606,7607,7608,7609,7610,7611,
    7612,7613,7614,7615,7616,7617,7618,7619,7620,7622,7623,7624,7625,7626,7627,7628,7629,7630,7631,7632,7633,7634,
    7635,7636,7637,7638,7639,7640,7641,7642,7643,7644,7645,7646,7647,7648,7649,7650,7651,7652,7653,7654,7655,7656,
    7657,7658,7659,7660,7661,7662,7663,7664,7665,7666,7667,7668,7669,7670,7671,7672,7673,7674,7675,7676,7677,7678,
    10061,10062,10063,10064,10065,10066,10067,10068,10090,10092,10093,10094,10095,10096,10097,10098,10099,10100,10101,
    10102,10481,10482,10483,10484,10485,10486,10487,10547,10548,10549,10550,10551,10567,10568,10569,10570,10571,10572,
    10573,10583,10584,10585,10586,10595,10596,10597,10598,10599,10606,10607,10608,10609,10610,10611,10612,10613,10614,
    10615,10616,10617,10618,10619,10620,10621,10622,10623,10624,10625,10626,10627,10628,10629,10630,10631,10632,10633,
    10634,10635,10636,10637,10638,10639,10640,10641,10642],[65,92,97,98,99],[576,577,578,715,716,717,745,746,747,748],
    [32],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 777 (.fork 526 (.fork 524 (.fork 510 (.fork 509 (.one 509 Edges.chunk00509) (.one 510
    Edges.chunk00510)) (.one 524 Edges.chunk00524)) (.fork 525 (.one 525 Edges.chunk00525) (.one 526
    Edges.chunk00526))) (.fork 742 (.fork 739 (.one 739 Edges.chunk00739) (.one 742 Edges.chunk00742)) (.fork 776
    (.one 776 Edges.chunk00776) (.one 777 Edges.chunk00777)))) (.fork 787 (.fork 784 (.fork 782 (.fork 780 (.one 780
    Edges.chunk00780) (.one 782 Edges.chunk00782)) (.one 784 Edges.chunk00784)) (.fork 786 (.one 786
    Edges.chunk00786) (.one 787 Edges.chunk00787))) (.fork 789 (.fork 788 (.one 788 Edges.chunk00788) (.one 789
    Edges.chunk00789)) (.fork 790 (.one 790 Edges.chunk00790) (.one 791 Edges.chunk00791)))))
  gauge := ChunkTree.get (.one 197 Gauges.chunk00197)
  start := ChunkTree.get (.fork 92 (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65
    OutputStarts.chunk00065)) (.one 92 OutputStarts.chunk00092)) (.fork 98 (.fork 97 (.one 97
    OutputStarts.chunk00097) (.one 98 OutputStarts.chunk00098)) (.one 99 OutputStarts.chunk00099)))
  out := ChunkTree.get (.fork 7658 (.fork 7604 (.fork 7471 (.fork 7458 (.fork 7451 (.fork 7448 (.fork 7446
    (.fork 7445 (.one 7445 Outputs.chunk07445) (.one 7446 Outputs.chunk07446)) (.fork 7447 (.one 7447
    Outputs.chunk07447) (.one 7448 Outputs.chunk07448))) (.fork 7450 (.fork 7449 (.one 7449 Outputs.chunk07449)
    (.one 7450 Outputs.chunk07450)) (.one 7451 Outputs.chunk07451))) (.fork 7455 (.fork 7453 (.fork 7452 (.one 7452
    Outputs.chunk07452) (.one 7453 Outputs.chunk07453)) (.fork 7454 (.one 7454 Outputs.chunk07454) (.one 7455
    Outputs.chunk07455))) (.fork 7457 (.fork 7456 (.one 7456 Outputs.chunk07456) (.one 7457 Outputs.chunk07457))
    (.one 7458 Outputs.chunk07458)))) (.fork 7465 (.fork 7462 (.fork 7460 (.fork 7459 (.one 7459 Outputs.chunk07459)
    (.one 7460 Outputs.chunk07460)) (.fork 7461 (.one 7461 Outputs.chunk07461) (.one 7462 Outputs.chunk07462)))
    (.fork 7464 (.fork 7463 (.one 7463 Outputs.chunk07463) (.one 7464 Outputs.chunk07464)) (.one 7465
    Outputs.chunk07465))) (.fork 7468 (.fork 7467 (.fork 7466 (.one 7466 Outputs.chunk07466) (.one 7467
    Outputs.chunk07467)) (.one 7468 Outputs.chunk07468)) (.fork 7470 (.fork 7469 (.one 7469 Outputs.chunk07469)
    (.one 7470 Outputs.chunk07470)) (.one 7471 Outputs.chunk07471))))) (.fork 7484 (.fork 7478 (.fork 7475
    (.fork 7473 (.fork 7472 (.one 7472 Outputs.chunk07472) (.one 7473 Outputs.chunk07473)) (.fork 7474 (.one 7474
    Outputs.chunk07474) (.one 7475 Outputs.chunk07475))) (.fork 7477 (.fork 7476 (.one 7476 Outputs.chunk07476)
    (.one 7477 Outputs.chunk07477)) (.one 7478 Outputs.chunk07478))) (.fork 7481 (.fork 7480 (.fork 7479 (.one 7479
    Outputs.chunk07479) (.one 7480 Outputs.chunk07480)) (.one 7481 Outputs.chunk07481)) (.fork 7483 (.fork 7482
    (.one 7482 Outputs.chunk07482) (.one 7483 Outputs.chunk07483)) (.one 7484 Outputs.chunk07484)))) (.fork 7491
    (.fork 7488 (.fork 7486 (.fork 7485 (.one 7485 Outputs.chunk07485) (.one 7486 Outputs.chunk07486)) (.fork 7487
    (.one 7487 Outputs.chunk07487) (.one 7488 Outputs.chunk07488))) (.fork 7490 (.fork 7489 (.one 7489
    Outputs.chunk07489) (.one 7490 Outputs.chunk07490)) (.one 7491 Outputs.chunk07491))) (.fork 7494 (.fork 7493
    (.fork 7492 (.one 7492 Outputs.chunk07492) (.one 7493 Outputs.chunk07493)) (.one 7494 Outputs.chunk07494))
    (.fork 7603 (.fork 7495 (.one 7495 Outputs.chunk07495) (.one 7603 Outputs.chunk07603)) (.one 7604
    Outputs.chunk07604)))))) (.fork 7632 (.fork 7618 (.fork 7611 (.fork 7608 (.fork 7606 (.fork 7605 (.one 7605
    Outputs.chunk07605) (.one 7606 Outputs.chunk07606)) (.fork 7607 (.one 7607 Outputs.chunk07607) (.one 7608
    Outputs.chunk07608))) (.fork 7610 (.fork 7609 (.one 7609 Outputs.chunk07609) (.one 7610 Outputs.chunk07610))
    (.one 7611 Outputs.chunk07611))) (.fork 7615 (.fork 7613 (.fork 7612 (.one 7612 Outputs.chunk07612) (.one 7613
    Outputs.chunk07613)) (.fork 7614 (.one 7614 Outputs.chunk07614) (.one 7615 Outputs.chunk07615))) (.fork 7617
    (.fork 7616 (.one 7616 Outputs.chunk07616) (.one 7617 Outputs.chunk07617)) (.one 7618 Outputs.chunk07618))))
    (.fork 7626 (.fork 7623 (.fork 7620 (.fork 7619 (.one 7619 Outputs.chunk07619) (.one 7620 Outputs.chunk07620))
    (.fork 7622 (.one 7622 Outputs.chunk07622) (.one 7623 Outputs.chunk07623))) (.fork 7625 (.fork 7624 (.one 7624
    Outputs.chunk07624) (.one 7625 Outputs.chunk07625)) (.one 7626 Outputs.chunk07626))) (.fork 7629 (.fork 7628
    (.fork 7627 (.one 7627 Outputs.chunk07627) (.one 7628 Outputs.chunk07628)) (.one 7629 Outputs.chunk07629))
    (.fork 7631 (.fork 7630 (.one 7630 Outputs.chunk07630) (.one 7631 Outputs.chunk07631)) (.one 7632
    Outputs.chunk07632))))) (.fork 7645 (.fork 7639 (.fork 7636 (.fork 7634 (.fork 7633 (.one 7633
    Outputs.chunk07633) (.one 7634 Outputs.chunk07634)) (.fork 7635 (.one 7635 Outputs.chunk07635) (.one 7636
    Outputs.chunk07636))) (.fork 7638 (.fork 7637 (.one 7637 Outputs.chunk07637) (.one 7638 Outputs.chunk07638))
    (.one 7639 Outputs.chunk07639))) (.fork 7642 (.fork 7641 (.fork 7640 (.one 7640 Outputs.chunk07640) (.one 7641
    Outputs.chunk07641)) (.one 7642 Outputs.chunk07642)) (.fork 7644 (.fork 7643 (.one 7643 Outputs.chunk07643)
    (.one 7644 Outputs.chunk07644)) (.one 7645 Outputs.chunk07645)))) (.fork 7652 (.fork 7649 (.fork 7647 (.fork 7646
    (.one 7646 Outputs.chunk07646) (.one 7647 Outputs.chunk07647)) (.fork 7648 (.one 7648 Outputs.chunk07648)
    (.one 7649 Outputs.chunk07649))) (.fork 7651 (.fork 7650 (.one 7650 Outputs.chunk07650) (.one 7651
    Outputs.chunk07651)) (.one 7652 Outputs.chunk07652))) (.fork 7655 (.fork 7654 (.fork 7653 (.one 7653
    Outputs.chunk07653) (.one 7654 Outputs.chunk07654)) (.one 7655 Outputs.chunk07655)) (.fork 7657 (.fork 7656
    (.one 7656 Outputs.chunk07656) (.one 7657 Outputs.chunk07657)) (.one 7658 Outputs.chunk07658))))))) (.fork 10567
    (.fork 10067 (.fork 7672 (.fork 7665 (.fork 7662 (.fork 7660 (.fork 7659 (.one 7659 Outputs.chunk07659)
    (.one 7660 Outputs.chunk07660)) (.fork 7661 (.one 7661 Outputs.chunk07661) (.one 7662 Outputs.chunk07662)))
    (.fork 7664 (.fork 7663 (.one 7663 Outputs.chunk07663) (.one 7664 Outputs.chunk07664)) (.one 7665
    Outputs.chunk07665))) (.fork 7669 (.fork 7667 (.fork 7666 (.one 7666 Outputs.chunk07666) (.one 7667
    Outputs.chunk07667)) (.fork 7668 (.one 7668 Outputs.chunk07668) (.one 7669 Outputs.chunk07669))) (.fork 7671
    (.fork 7670 (.one 7670 Outputs.chunk07670) (.one 7671 Outputs.chunk07671)) (.one 7672 Outputs.chunk07672))))
    (.fork 10061 (.fork 7676 (.fork 7674 (.fork 7673 (.one 7673 Outputs.chunk07673) (.one 7674 Outputs.chunk07674))
    (.fork 7675 (.one 7675 Outputs.chunk07675) (.one 7676 Outputs.chunk07676))) (.fork 7678 (.fork 7677 (.one 7677
    Outputs.chunk07677) (.one 7678 Outputs.chunk07678)) (.one 10061 Outputs.chunk10061))) (.fork 10064 (.fork 10063
    (.fork 10062 (.one 10062 Outputs.chunk10062) (.one 10063 Outputs.chunk10063)) (.one 10064 Outputs.chunk10064))
    (.fork 10066 (.fork 10065 (.one 10065 Outputs.chunk10065) (.one 10066 Outputs.chunk10066)) (.one 10067
    Outputs.chunk10067))))) (.fork 10102 (.fork 10096 (.fork 10093 (.fork 10090 (.fork 10068 (.one 10068
    Outputs.chunk10068) (.one 10090 Outputs.chunk10090)) (.fork 10092 (.one 10092 Outputs.chunk10092) (.one 10093
    Outputs.chunk10093))) (.fork 10095 (.fork 10094 (.one 10094 Outputs.chunk10094) (.one 10095 Outputs.chunk10095))
    (.one 10096 Outputs.chunk10096))) (.fork 10099 (.fork 10098 (.fork 10097 (.one 10097 Outputs.chunk10097)
    (.one 10098 Outputs.chunk10098)) (.one 10099 Outputs.chunk10099)) (.fork 10101 (.fork 10100 (.one 10100
    Outputs.chunk10100) (.one 10101 Outputs.chunk10101)) (.one 10102 Outputs.chunk10102)))) (.fork 10487 (.fork 10484
    (.fork 10482 (.fork 10481 (.one 10481 Outputs.chunk10481) (.one 10482 Outputs.chunk10482)) (.fork 10483
    (.one 10483 Outputs.chunk10483) (.one 10484 Outputs.chunk10484))) (.fork 10486 (.fork 10485 (.one 10485
    Outputs.chunk10485) (.one 10486 Outputs.chunk10486)) (.one 10487 Outputs.chunk10487))) (.fork 10549 (.fork 10548
    (.fork 10547 (.one 10547 Outputs.chunk10547) (.one 10548 Outputs.chunk10548)) (.one 10549 Outputs.chunk10549))
    (.fork 10551 (.fork 10550 (.one 10550 Outputs.chunk10550) (.one 10551 Outputs.chunk10551)) (.one 10567
    Outputs.chunk10567)))))) (.fork 10616 (.fork 10597 (.fork 10583 (.fork 10571 (.fork 10569 (.fork 10568
    (.one 10568 Outputs.chunk10568) (.one 10569 Outputs.chunk10569)) (.fork 10570 (.one 10570 Outputs.chunk10570)
    (.one 10571 Outputs.chunk10571))) (.fork 10573 (.fork 10572 (.one 10572 Outputs.chunk10572) (.one 10573
    Outputs.chunk10573)) (.one 10583 Outputs.chunk10583))) (.fork 10586 (.fork 10585 (.fork 10584 (.one 10584
    Outputs.chunk10584) (.one 10585 Outputs.chunk10585)) (.one 10586 Outputs.chunk10586)) (.fork 10596 (.fork 10595
    (.one 10595 Outputs.chunk10595) (.one 10596 Outputs.chunk10596)) (.one 10597 Outputs.chunk10597)))) (.fork 10610
    (.fork 10607 (.fork 10599 (.fork 10598 (.one 10598 Outputs.chunk10598) (.one 10599 Outputs.chunk10599))
    (.fork 10606 (.one 10606 Outputs.chunk10606) (.one 10607 Outputs.chunk10607))) (.fork 10609 (.fork 10608
    (.one 10608 Outputs.chunk10608) (.one 10609 Outputs.chunk10609)) (.one 10610 Outputs.chunk10610))) (.fork 10613
    (.fork 10612 (.fork 10611 (.one 10611 Outputs.chunk10611) (.one 10612 Outputs.chunk10612)) (.one 10613
    Outputs.chunk10613)) (.fork 10615 (.fork 10614 (.one 10614 Outputs.chunk10614) (.one 10615 Outputs.chunk10615))
    (.one 10616 Outputs.chunk10616))))) (.fork 10629 (.fork 10623 (.fork 10620 (.fork 10618 (.fork 10617 (.one 10617
    Outputs.chunk10617) (.one 10618 Outputs.chunk10618)) (.fork 10619 (.one 10619 Outputs.chunk10619) (.one 10620
    Outputs.chunk10620))) (.fork 10622 (.fork 10621 (.one 10621 Outputs.chunk10621) (.one 10622 Outputs.chunk10622))
    (.one 10623 Outputs.chunk10623))) (.fork 10626 (.fork 10625 (.fork 10624 (.one 10624 Outputs.chunk10624)
    (.one 10625 Outputs.chunk10625)) (.one 10626 Outputs.chunk10626)) (.fork 10628 (.fork 10627 (.one 10627
    Outputs.chunk10627) (.one 10628 Outputs.chunk10628)) (.one 10629 Outputs.chunk10629)))) (.fork 10636 (.fork 10633
    (.fork 10631 (.fork 10630 (.one 10630 Outputs.chunk10630) (.one 10631 Outputs.chunk10631)) (.fork 10632
    (.one 10632 Outputs.chunk10632) (.one 10633 Outputs.chunk10633))) (.fork 10635 (.fork 10634 (.one 10634
    Outputs.chunk10634) (.one 10635 Outputs.chunk10635)) (.one 10636 Outputs.chunk10636))) (.fork 10639 (.fork 10638
    (.fork 10637 (.one 10637 Outputs.chunk10637) (.one 10638 Outputs.chunk10638)) (.one 10639 Outputs.chunk10639))
    (.fork 10641 (.fork 10640 (.one 10640 Outputs.chunk10640) (.one 10641 Outputs.chunk10641)) (.one 10642
    Outputs.chunk10642))))))))
  cstart := ChunkTree.get (.fork 97 (.fork 92 (.fork 65 (.one 65 CopyStarts.chunk00065) (.one 92
    CopyStarts.chunk00092)) (.one 97 CopyStarts.chunk00097)) (.fork 98 (.one 98 CopyStarts.chunk00098) (.one 99
    CopyStarts.chunk00099)))
  copy := ChunkTree.get (.fork 716 (.fork 578 (.fork 577 (.fork 576 (.one 576 Copies.chunk00576) (.one 577
    Copies.chunk00577)) (.one 578 Copies.chunk00578)) (.fork 715 (.one 715 Copies.chunk00715) (.one 716
    Copies.chunk00716))) (.fork 746 (.fork 745 (.fork 717 (.one 717 Copies.chunk00717) (.one 745 Copies.chunk00745))
    (.one 746 Copies.chunk00746)) (.fork 747 (.one 747 Copies.chunk00747) (.one 748 Copies.chunk00748))))
  label := ChunkTree.get (.one 32 Labels.chunk00032)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 201728 to 201735. -/
theorem rows000 : run test 201728 8 = true := by decide +kernel
/-- Rows 201736 to 201743. -/
theorem rows001 : run test 201736 8 = true := by decide +kernel
/-- Rows 201744 to 201751. -/
theorem rows002 : run test 201744 8 = true := by decide +kernel
/-- Rows 201752 to 201759. -/
theorem rows003 : run test 201752 8 = true := by decide +kernel
/-- Rows 201760 to 201767. -/
theorem rows004 : run test 201760 8 = true := by decide +kernel
/-- Rows 201768 to 201775. -/
theorem rows005 : run test 201768 8 = true := by decide +kernel
/-- Rows 201776 to 201783. -/
theorem rows006 : run test 201776 8 = true := by decide +kernel
/-- Rows 201784 to 201791. -/
theorem rows007 : run test 201784 8 = true := by decide +kernel
/-- Rows 201792 to 201799. -/
theorem rows008 : run test 201792 8 = true := by decide +kernel
/-- Rows 201800 to 201807. -/
theorem rows009 : run test 201800 8 = true := by decide +kernel
/-- Rows 201808 to 201815. -/
theorem rows010 : run test 201808 8 = true := by decide +kernel
/-- Rows 201816 to 201823. -/
theorem rows011 : run test 201816 8 = true := by decide +kernel
/-- Rows 201824 to 201831. -/
theorem rows012 : run test 201824 8 = true := by decide +kernel
/-- Rows 201832 to 201839. -/
theorem rows013 : run test 201832 8 = true := by decide +kernel
/-- Rows 201840 to 201847. -/
theorem rows014 : run test 201840 8 = true := by decide +kernel
/-- Rows 201848 to 201855. -/
theorem rows015 : run test 201848 8 = true := by decide +kernel
/-- Rows 201856 to 201863. -/
theorem rows016 : run test 201856 8 = true := by decide +kernel
/-- Rows 201864 to 201871. -/
theorem rows017 : run test 201864 8 = true := by decide +kernel
/-- Rows 201872 to 201879. -/
theorem rows018 : run test 201872 8 = true := by decide +kernel
/-- Rows 201880 to 201887. -/
theorem rows019 : run test 201880 8 = true := by decide +kernel
/-- Rows 201888 to 201895. -/
theorem rows020 : run test 201888 8 = true := by decide +kernel
/-- Rows 201896 to 201903. -/
theorem rows021 : run test 201896 8 = true := by decide +kernel
/-- Rows 201904 to 201911. -/
theorem rows022 : run test 201904 8 = true := by decide +kernel
/-- Rows 201912 to 201919. -/
theorem rows023 : run test 201912 8 = true := by decide +kernel
/-- Rows 201920 to 201927. -/
theorem rows024 : run test 201920 8 = true := by decide +kernel
/-- Rows 201928 to 201935. -/
theorem rows025 : run test 201928 8 = true := by decide +kernel
/-- Rows 201936 to 201943. -/
theorem rows026 : run test 201936 8 = true := by decide +kernel
/-- Rows 201944 to 201951. -/
theorem rows027 : run test 201944 8 = true := by decide +kernel
/-- Rows 201952 to 201959. -/
theorem rows028 : run test 201952 8 = true := by decide +kernel
/-- Rows 201960 to 201967. -/
theorem rows029 : run test 201960 8 = true := by decide +kernel
/-- Rows 201968 to 201975. -/
theorem rows030 : run test 201968 8 = true := by decide +kernel
/-- Rows 201976 to 201983. -/
theorem rows031 : run test 201976 8 = true := by decide +kernel
/-- Rows 201984 to 201991. -/
theorem rows032 : run test 201984 8 = true := by decide +kernel
/-- Rows 201992 to 201999. -/
theorem rows033 : run test 201992 8 = true := by decide +kernel
/-- Rows 202000 to 202007. -/
theorem rows034 : run test 202000 8 = true := by decide +kernel
/-- Rows 202008 to 202015. -/
theorem rows035 : run test 202008 8 = true := by decide +kernel
/-- Rows 202016 to 202023. -/
theorem rows036 : run test 202016 8 = true := by decide +kernel
/-- Rows 202024 to 202031. -/
theorem rows037 : run test 202024 8 = true := by decide +kernel
/-- Rows 202032 to 202039. -/
theorem rows038 : run test 202032 8 = true := by decide +kernel
/-- Rows 202040 to 202047. -/
theorem rows039 : run test 202040 8 = true := by decide +kernel
/-- Rows 202048 to 202055. -/
theorem rows040 : run test 202048 8 = true := by decide +kernel
/-- Rows 202056 to 202063. -/
theorem rows041 : run test 202056 8 = true := by decide +kernel
/-- Rows 202064 to 202071. -/
theorem rows042 : run test 202064 8 = true := by decide +kernel
/-- Rows 202072 to 202079. -/
theorem rows043 : run test 202072 8 = true := by decide +kernel
/-- Rows 202080 to 202087. -/
theorem rows044 : run test 202080 8 = true := by decide +kernel
/-- Rows 202088 to 202095. -/
theorem rows045 : run test 202088 8 = true := by decide +kernel
/-- Rows 202096 to 202103. -/
theorem rows046 : run test 202096 8 = true := by decide +kernel
/-- Rows 202104 to 202111. -/
theorem rows047 : run test 202104 8 = true := by decide +kernel
/-- Rows 202112 to 202119. -/
theorem rows048 : run test 202112 8 = true := by decide +kernel
/-- Rows 202120 to 202127. -/
theorem rows049 : run test 202120 8 = true := by decide +kernel
/-- Rows 202128 to 202135. -/
theorem rows050 : run test 202128 8 = true := by decide +kernel
/-- Rows 202136 to 202143. -/
theorem rows051 : run test 202136 8 = true := by decide +kernel
/-- Rows 202144 to 202151. -/
theorem rows052 : run test 202144 8 = true := by decide +kernel
/-- Rows 202152 to 202159. -/
theorem rows053 : run test 202152 8 = true := by decide +kernel
/-- Rows 202160 to 202167. -/
theorem rows054 : run test 202160 8 = true := by decide +kernel
/-- Rows 202168 to 202175. -/
theorem rows055 : run test 202168 8 = true := by decide +kernel
/-- Rows 202176 to 202183. -/
theorem rows056 : run test 202176 8 = true := by decide +kernel
/-- Rows 202184 to 202191. -/
theorem rows057 : run test 202184 8 = true := by decide +kernel
/-- Rows 202192 to 202199. -/
theorem rows058 : run test 202192 8 = true := by decide +kernel
/-- Rows 202200 to 202207. -/
theorem rows059 : run test 202200 8 = true := by decide +kernel
/-- Rows 202208 to 202215. -/
theorem rows060 : run test 202208 8 = true := by decide +kernel
/-- Rows 202216 to 202223. -/
theorem rows061 : run test 202216 8 = true := by decide +kernel
/-- Rows 202224 to 202231. -/
theorem rows062 : run test 202224 8 = true := by decide +kernel
/-- Rows 202232 to 202239. -/
theorem rows063 : run test 202232 8 = true := by decide +kernel
/-- Rows 202240 to 202247. -/
theorem rows064 : run test 202240 8 = true := by decide +kernel
/-- Rows 202248 to 202255. -/
theorem rows065 : run test 202248 8 = true := by decide +kernel
/-- Rows 202256 to 202263. -/
theorem rows066 : run test 202256 8 = true := by decide +kernel
/-- Rows 202264 to 202271. -/
theorem rows067 : run test 202264 8 = true := by decide +kernel
/-- Rows 202272 to 202279. -/
theorem rows068 : run test 202272 8 = true := by decide +kernel
/-- Rows 202280 to 202287. -/
theorem rows069 : run test 202280 8 = true := by decide +kernel
/-- Rows 202288 to 202295. -/
theorem rows070 : run test 202288 8 = true := by decide +kernel
/-- Rows 202296 to 202303. -/
theorem rows071 : run test 202296 8 = true := by decide +kernel
/-- Rows 202304 to 202311. -/
theorem rows072 : run test 202304 8 = true := by decide +kernel
/-- Rows 202312 to 202319. -/
theorem rows073 : run test 202312 8 = true := by decide +kernel
/-- Rows 202320 to 202327. -/
theorem rows074 : run test 202320 8 = true := by decide +kernel
/-- Rows 202328 to 202335. -/
theorem rows075 : run test 202328 8 = true := by decide +kernel
/-- Rows 202336 to 202343. -/
theorem rows076 : run test 202336 8 = true := by decide +kernel
/-- Rows 202344 to 202351. -/
theorem rows077 : run test 202344 8 = true := by decide +kernel
/-- Rows 202352 to 202359. -/
theorem rows078 : run test 202352 8 = true := by decide +kernel
/-- Rows 202360 to 202367. -/
theorem rows079 : run test 202360 8 = true := by decide +kernel
/-- Rows 202368 to 202375. -/
theorem rows080 : run test 202368 8 = true := by decide +kernel
/-- Rows 202376 to 202383. -/
theorem rows081 : run test 202376 8 = true := by decide +kernel
/-- Rows 202384 to 202391. -/
theorem rows082 : run test 202384 8 = true := by decide +kernel
/-- Rows 202392 to 202399. -/
theorem rows083 : run test 202392 8 = true := by decide +kernel
/-- Rows 202400 to 202407. -/
theorem rows084 : run test 202400 8 = true := by decide +kernel
/-- Rows 202408 to 202415. -/
theorem rows085 : run test 202408 8 = true := by decide +kernel
/-- Rows 202416 to 202423. -/
theorem rows086 : run test 202416 8 = true := by decide +kernel
/-- Rows 202424 to 202431. -/
theorem rows087 : run test 202424 8 = true := by decide +kernel
/-- Rows 202432 to 202439. -/
theorem rows088 : run test 202432 8 = true := by decide +kernel
/-- Rows 202440 to 202447. -/
theorem rows089 : run test 202440 8 = true := by decide +kernel
/-- Rows 202448 to 202455. -/
theorem rows090 : run test 202448 8 = true := by decide +kernel
/-- Rows 202456 to 202463. -/
theorem rows091 : run test 202456 8 = true := by decide +kernel
/-- Rows 202464 to 202471. -/
theorem rows092 : run test 202464 8 = true := by decide +kernel
/-- Rows 202472 to 202479. -/
theorem rows093 : run test 202472 8 = true := by decide +kernel
/-- Rows 202480 to 202487. -/
theorem rows094 : run test 202480 8 = true := by decide +kernel
/-- Rows 202488 to 202495. -/
theorem rows095 : run test 202488 8 = true := by decide +kernel
/-- Rows 202496 to 202503. -/
theorem rows096 : run test 202496 8 = true := by decide +kernel
/-- Rows 202504 to 202511. -/
theorem rows097 : run test 202504 8 = true := by decide +kernel
/-- Rows 202512 to 202519. -/
theorem rows098 : run test 202512 8 = true := by decide +kernel
/-- Rows 202520 to 202527. -/
theorem rows099 : run test 202520 8 = true := by decide +kernel
/-- Rows 202528 to 202535. -/
theorem rows100 : run test 202528 8 = true := by decide +kernel
/-- Rows 202536 to 202543. -/
theorem rows101 : run test 202536 8 = true := by decide +kernel
/-- Rows 202544 to 202551. -/
theorem rows102 : run test 202544 8 = true := by decide +kernel
/-- Rows 202552 to 202559. -/
theorem rows103 : run test 202552 8 = true := by decide +kernel
/-- Rows 202560 to 202567. -/
theorem rows104 : run test 202560 8 = true := by decide +kernel
/-- Rows 202568 to 202575. -/
theorem rows105 : run test 202568 8 = true := by decide +kernel
/-- Rows 202576 to 202583. -/
theorem rows106 : run test 202576 8 = true := by decide +kernel
/-- Rows 202584 to 202591. -/
theorem rows107 : run test 202584 8 = true := by decide +kernel
/-- Rows 202592 to 202599. -/
theorem rows108 : run test 202592 8 = true := by decide +kernel
/-- Rows 202600 to 202607. -/
theorem rows109 : run test 202600 8 = true := by decide +kernel
/-- Rows 202608 to 202615. -/
theorem rows110 : run test 202608 8 = true := by decide +kernel
/-- Rows 202616 to 202623. -/
theorem rows111 : run test 202616 8 = true := by decide +kernel
/-- Rows 202624 to 202631. -/
theorem rows112 : run test 202624 8 = true := by decide +kernel
/-- Rows 202632 to 202639. -/
theorem rows113 : run test 202632 8 = true := by decide +kernel
/-- Rows 202640 to 202647. -/
theorem rows114 : run test 202640 8 = true := by decide +kernel
/-- Rows 202648 to 202655. -/
theorem rows115 : run test 202648 8 = true := by decide +kernel
/-- Rows 202656 to 202663. -/
theorem rows116 : run test 202656 8 = true := by decide +kernel
/-- Rows 202664 to 202671. -/
theorem rows117 : run test 202664 8 = true := by decide +kernel
/-- Rows 202672 to 202679. -/
theorem rows118 : run test 202672 8 = true := by decide +kernel
/-- Rows 202680 to 202687. -/
theorem rows119 : run test 202680 8 = true := by decide +kernel
/-- Rows 202688 to 202695. -/
theorem rows120 : run test 202688 8 = true := by decide +kernel
/-- Rows 202696 to 202703. -/
theorem rows121 : run test 202696 8 = true := by decide +kernel
/-- Rows 202704 to 202711. -/
theorem rows122 : run test 202704 8 = true := by decide +kernel
/-- Rows 202712 to 202719. -/
theorem rows123 : run test 202712 8 = true := by decide +kernel
/-- Rows 202720 to 202727. -/
theorem rows124 : run test 202720 8 = true := by decide +kernel
/-- Rows 202728 to 202735. -/
theorem rows125 : run test 202728 8 = true := by decide +kernel
/-- Rows 202736 to 202743. -/
theorem rows126 : run test 202736 8 = true := by decide +kernel
/-- Rows 202744 to 202751. -/
theorem rows127 : run test 202744 8 = true := by decide +kernel

/-- Rows 201728 to 201855 pass. -/
theorem upto0016 : Upto test 201728 128 :=
  Upto.nil (p := test) (a := 201728) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 201728 to 201983 pass. -/
theorem upto0032 : Upto test 201728 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 201728 to 202111 pass. -/
theorem upto0048 : Upto test 201728 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 201728 to 202239 pass. -/
theorem upto0064 : Upto test 201728 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 201728 to 202367 pass. -/
theorem upto0080 : Upto test 201728 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 201728 to 202495 pass. -/
theorem upto0096 : Upto test 201728 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 201728 to 202623 pass. -/
theorem upto0112 : Upto test 201728 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 201728 to 202751 pass. -/
theorem rows : Upto test 201728 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part197
