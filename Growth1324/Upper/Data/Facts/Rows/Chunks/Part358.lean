import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part200

/-! Rows 366592 to 367615 of the row test, window 358 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part358` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part358
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,
    1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1147,1148,1149,1431,1432,1433,1434,1435],[358],
    [140,141,142,143,178,179],[13520,13521,13522,13523,13524,13525,13527,13528,13529,13530,13532,13534,13535,13536,
    13538,13539,13540,13541,13542,13543,13545,13546,13547,13548,13551,13552,13553,13554,13555,13556,13557,13559,13560,
    13561,13562,13563,13564,13565,13566,13567,13568,13569,13570,13571,13572,13573,13574,13575,13576,13577,13578,13579,
    13580,13581,13583,13584,13585,13587,13588,13589,13590,13591,13592,13593,13594,13595,13596,13597,13598,13599,13600,
    13601,13602,13603,13604,13605,13606,13607,13608,13610,13611,13612,13613,13615,13617,13619,13621,13622,13623,13624,
    13625,13626,13628,13629,13630,13634,13635,13636,13637,13638,13639,13640,13642,13644,13646,13648,13649,13650,13652,
    13653,13654,13655,13656,13657,13658,13659,13661,13662,13663,13664,13665,13667,13668,13669,13670,13674,13675,13676,
    13677,13678,13679,13680,13683,13684,13685,13687,13689,13690,13691,13692,13696,13698,13699,13700,13702,13703,13704,
    13705,13713,13714,13715,13716,13717,13718,13719,13720,13721,13722,13723,13724,13725,13726,13727,13728,13729,13730,
    13731,13734,13735,13736,13737,13738,13739,13740,15617,15618,15619,15620,15621,15622,15623,15624,15625,15626,15627,
    15628,15629,15630,15631,15632,15633,15634,15635,15636,15637,15638,15639,15640,15641],[140,141,142,143,179],[924,
    925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947],[104,105],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1136 (.fork 1128 (.fork 1124 (.fork 1122 (.fork 1121 (.fork 1120 (.one 1120
    Edges.chunk01120) (.one 1121 Edges.chunk01121)) (.one 1122 Edges.chunk01122)) (.fork 1123 (.one 1123
    Edges.chunk01123) (.one 1124 Edges.chunk01124))) (.fork 1126 (.fork 1125 (.one 1125 Edges.chunk01125) (.one 1126
    Edges.chunk01126)) (.fork 1127 (.one 1127 Edges.chunk01127) (.one 1128 Edges.chunk01128)))) (.fork 1132
    (.fork 1130 (.fork 1129 (.one 1129 Edges.chunk01129) (.one 1130 Edges.chunk01130)) (.fork 1131 (.one 1131
    Edges.chunk01131) (.one 1132 Edges.chunk01132))) (.fork 1134 (.fork 1133 (.one 1133 Edges.chunk01133) (.one 1134
    Edges.chunk01134)) (.fork 1135 (.one 1135 Edges.chunk01135) (.one 1136 Edges.chunk01136))))) (.fork 1145
    (.fork 1141 (.fork 1139 (.fork 1138 (.fork 1137 (.one 1137 Edges.chunk01137) (.one 1138 Edges.chunk01138))
    (.one 1139 Edges.chunk01139)) (.fork 1140 (.one 1140 Edges.chunk01140) (.one 1141 Edges.chunk01141))) (.fork 1143
    (.fork 1142 (.one 1142 Edges.chunk01142) (.one 1143 Edges.chunk01143)) (.fork 1144 (.one 1144 Edges.chunk01144)
    (.one 1145 Edges.chunk01145)))) (.fork 1431 (.fork 1148 (.fork 1147 (.one 1147 Edges.chunk01147) (.one 1148
    Edges.chunk01148)) (.fork 1149 (.one 1149 Edges.chunk01149) (.one 1431 Edges.chunk01431))) (.fork 1433
    (.fork 1432 (.one 1432 Edges.chunk01432) (.one 1433 Edges.chunk01433)) (.fork 1434 (.one 1434 Edges.chunk01434)
    (.one 1435 Edges.chunk01435))))))
  gauge := ChunkTree.get (.one 358 Gauges.chunk00358)
  start := ChunkTree.get (.fork 142 (.fork 141 (.fork 140 (.one 140 OutputStarts.chunk00140) (.one 141
    OutputStarts.chunk00141)) (.one 142 OutputStarts.chunk00142)) (.fork 178 (.fork 143 (.one 143
    OutputStarts.chunk00143) (.one 178 OutputStarts.chunk00178)) (.one 179 OutputStarts.chunk00179)))
  out := ChunkTree.get (.fork 13638 (.fork 13577 (.fork 13551 (.fork 13535 (.fork 13527 (.fork 13523 (.fork 13521
    (.fork 13520 (.one 13520 Outputs.chunk13520) (.one 13521 Outputs.chunk13521)) (.fork 13522 (.one 13522
    Outputs.chunk13522) (.one 13523 Outputs.chunk13523))) (.fork 13525 (.fork 13524 (.one 13524 Outputs.chunk13524)
    (.one 13525 Outputs.chunk13525)) (.one 13527 Outputs.chunk13527))) (.fork 13530 (.fork 13529 (.fork 13528
    (.one 13528 Outputs.chunk13528) (.one 13529 Outputs.chunk13529)) (.one 13530 Outputs.chunk13530)) (.fork 13534
    (.fork 13532 (.one 13532 Outputs.chunk13532) (.one 13534 Outputs.chunk13534)) (.one 13535 Outputs.chunk13535))))
    (.fork 13542 (.fork 13539 (.fork 13538 (.fork 13536 (.one 13536 Outputs.chunk13536) (.one 13538
    Outputs.chunk13538)) (.one 13539 Outputs.chunk13539)) (.fork 13541 (.fork 13540 (.one 13540 Outputs.chunk13540)
    (.one 13541 Outputs.chunk13541)) (.one 13542 Outputs.chunk13542))) (.fork 13546 (.fork 13545 (.fork 13543
    (.one 13543 Outputs.chunk13543) (.one 13545 Outputs.chunk13545)) (.one 13546 Outputs.chunk13546)) (.fork 13548
    (.fork 13547 (.one 13547 Outputs.chunk13547) (.one 13548 Outputs.chunk13548)) (.one 13551 Outputs.chunk13551)))))
    (.fork 13565 (.fork 13559 (.fork 13555 (.fork 13553 (.fork 13552 (.one 13552 Outputs.chunk13552) (.one 13553
    Outputs.chunk13553)) (.fork 13554 (.one 13554 Outputs.chunk13554) (.one 13555 Outputs.chunk13555))) (.fork 13557
    (.fork 13556 (.one 13556 Outputs.chunk13556) (.one 13557 Outputs.chunk13557)) (.one 13559 Outputs.chunk13559)))
    (.fork 13562 (.fork 13561 (.fork 13560 (.one 13560 Outputs.chunk13560) (.one 13561 Outputs.chunk13561))
    (.one 13562 Outputs.chunk13562)) (.fork 13564 (.fork 13563 (.one 13563 Outputs.chunk13563) (.one 13564
    Outputs.chunk13564)) (.one 13565 Outputs.chunk13565)))) (.fork 13571 (.fork 13568 (.fork 13567 (.fork 13566
    (.one 13566 Outputs.chunk13566) (.one 13567 Outputs.chunk13567)) (.one 13568 Outputs.chunk13568)) (.fork 13570
    (.fork 13569 (.one 13569 Outputs.chunk13569) (.one 13570 Outputs.chunk13570)) (.one 13571 Outputs.chunk13571)))
    (.fork 13574 (.fork 13573 (.fork 13572 (.one 13572 Outputs.chunk13572) (.one 13573 Outputs.chunk13573))
    (.one 13574 Outputs.chunk13574)) (.fork 13576 (.fork 13575 (.one 13575 Outputs.chunk13575) (.one 13576
    Outputs.chunk13576)) (.one 13577 Outputs.chunk13577)))))) (.fork 13604 (.fork 13592 (.fork 13585 (.fork 13581
    (.fork 13579 (.fork 13578 (.one 13578 Outputs.chunk13578) (.one 13579 Outputs.chunk13579)) (.fork 13580
    (.one 13580 Outputs.chunk13580) (.one 13581 Outputs.chunk13581))) (.fork 13584 (.fork 13583 (.one 13583
    Outputs.chunk13583) (.one 13584 Outputs.chunk13584)) (.one 13585 Outputs.chunk13585))) (.fork 13589 (.fork 13588
    (.fork 13587 (.one 13587 Outputs.chunk13587) (.one 13588 Outputs.chunk13588)) (.one 13589 Outputs.chunk13589))
    (.fork 13591 (.fork 13590 (.one 13590 Outputs.chunk13590) (.one 13591 Outputs.chunk13591)) (.one 13592
    Outputs.chunk13592)))) (.fork 13598 (.fork 13595 (.fork 13594 (.fork 13593 (.one 13593 Outputs.chunk13593)
    (.one 13594 Outputs.chunk13594)) (.one 13595 Outputs.chunk13595)) (.fork 13597 (.fork 13596 (.one 13596
    Outputs.chunk13596) (.one 13597 Outputs.chunk13597)) (.one 13598 Outputs.chunk13598))) (.fork 13601 (.fork 13600
    (.fork 13599 (.one 13599 Outputs.chunk13599) (.one 13600 Outputs.chunk13600)) (.one 13601 Outputs.chunk13601))
    (.fork 13603 (.fork 13602 (.one 13602 Outputs.chunk13602) (.one 13603 Outputs.chunk13603)) (.one 13604
    Outputs.chunk13604))))) (.fork 13622 (.fork 13612 (.fork 13608 (.fork 13606 (.fork 13605 (.one 13605
    Outputs.chunk13605) (.one 13606 Outputs.chunk13606)) (.fork 13607 (.one 13607 Outputs.chunk13607) (.one 13608
    Outputs.chunk13608))) (.fork 13611 (.fork 13610 (.one 13610 Outputs.chunk13610) (.one 13611 Outputs.chunk13611))
    (.one 13612 Outputs.chunk13612))) (.fork 13617 (.fork 13615 (.fork 13613 (.one 13613 Outputs.chunk13613)
    (.one 13615 Outputs.chunk13615)) (.one 13617 Outputs.chunk13617)) (.fork 13621 (.fork 13619 (.one 13619
    Outputs.chunk13619) (.one 13621 Outputs.chunk13621)) (.one 13622 Outputs.chunk13622)))) (.fork 13629 (.fork 13625
    (.fork 13624 (.fork 13623 (.one 13623 Outputs.chunk13623) (.one 13624 Outputs.chunk13624)) (.one 13625
    Outputs.chunk13625)) (.fork 13628 (.fork 13626 (.one 13626 Outputs.chunk13626) (.one 13628 Outputs.chunk13628))
    (.one 13629 Outputs.chunk13629))) (.fork 13635 (.fork 13634 (.fork 13630 (.one 13630 Outputs.chunk13630)
    (.one 13634 Outputs.chunk13634)) (.one 13635 Outputs.chunk13635)) (.fork 13637 (.fork 13636 (.one 13636
    Outputs.chunk13636) (.one 13637 Outputs.chunk13637)) (.one 13638 Outputs.chunk13638))))))) (.fork 13714
    (.fork 13670 (.fork 13656 (.fork 13649 (.fork 13644 (.fork 13640 (.fork 13639 (.one 13639 Outputs.chunk13639)
    (.one 13640 Outputs.chunk13640)) (.fork 13642 (.one 13642 Outputs.chunk13642) (.one 13644 Outputs.chunk13644)))
    (.fork 13648 (.fork 13646 (.one 13646 Outputs.chunk13646) (.one 13648 Outputs.chunk13648)) (.one 13649
    Outputs.chunk13649))) (.fork 13653 (.fork 13652 (.fork 13650 (.one 13650 Outputs.chunk13650) (.one 13652
    Outputs.chunk13652)) (.one 13653 Outputs.chunk13653)) (.fork 13655 (.fork 13654 (.one 13654 Outputs.chunk13654)
    (.one 13655 Outputs.chunk13655)) (.one 13656 Outputs.chunk13656)))) (.fork 13663 (.fork 13659 (.fork 13658
    (.fork 13657 (.one 13657 Outputs.chunk13657) (.one 13658 Outputs.chunk13658)) (.one 13659 Outputs.chunk13659))
    (.fork 13662 (.fork 13661 (.one 13661 Outputs.chunk13661) (.one 13662 Outputs.chunk13662)) (.one 13663
    Outputs.chunk13663))) (.fork 13667 (.fork 13665 (.fork 13664 (.one 13664 Outputs.chunk13664) (.one 13665
    Outputs.chunk13665)) (.one 13667 Outputs.chunk13667)) (.fork 13669 (.fork 13668 (.one 13668 Outputs.chunk13668)
    (.one 13669 Outputs.chunk13669)) (.one 13670 Outputs.chunk13670))))) (.fork 13690 (.fork 13680 (.fork 13677
    (.fork 13675 (.fork 13674 (.one 13674 Outputs.chunk13674) (.one 13675 Outputs.chunk13675)) (.fork 13676
    (.one 13676 Outputs.chunk13676) (.one 13677 Outputs.chunk13677))) (.fork 13679 (.fork 13678 (.one 13678
    Outputs.chunk13678) (.one 13679 Outputs.chunk13679)) (.one 13680 Outputs.chunk13680))) (.fork 13685 (.fork 13684
    (.fork 13683 (.one 13683 Outputs.chunk13683) (.one 13684 Outputs.chunk13684)) (.one 13685 Outputs.chunk13685))
    (.fork 13689 (.fork 13687 (.one 13687 Outputs.chunk13687) (.one 13689 Outputs.chunk13689)) (.one 13690
    Outputs.chunk13690)))) (.fork 13700 (.fork 13696 (.fork 13692 (.fork 13691 (.one 13691 Outputs.chunk13691)
    (.one 13692 Outputs.chunk13692)) (.one 13696 Outputs.chunk13696)) (.fork 13699 (.fork 13698 (.one 13698
    Outputs.chunk13698) (.one 13699 Outputs.chunk13699)) (.one 13700 Outputs.chunk13700))) (.fork 13704 (.fork 13703
    (.fork 13702 (.one 13702 Outputs.chunk13702) (.one 13703 Outputs.chunk13703)) (.one 13704 Outputs.chunk13704))
    (.fork 13713 (.fork 13705 (.one 13705 Outputs.chunk13705) (.one 13713 Outputs.chunk13713)) (.one 13714
    Outputs.chunk13714)))))) (.fork 15617 (.fork 13727 (.fork 13721 (.fork 13718 (.fork 13716 (.fork 13715
    (.one 13715 Outputs.chunk13715) (.one 13716 Outputs.chunk13716)) (.fork 13717 (.one 13717 Outputs.chunk13717)
    (.one 13718 Outputs.chunk13718))) (.fork 13720 (.fork 13719 (.one 13719 Outputs.chunk13719) (.one 13720
    Outputs.chunk13720)) (.one 13721 Outputs.chunk13721))) (.fork 13724 (.fork 13723 (.fork 13722 (.one 13722
    Outputs.chunk13722) (.one 13723 Outputs.chunk13723)) (.one 13724 Outputs.chunk13724)) (.fork 13726 (.fork 13725
    (.one 13725 Outputs.chunk13725) (.one 13726 Outputs.chunk13726)) (.one 13727 Outputs.chunk13727)))) (.fork 13735
    (.fork 13730 (.fork 13729 (.fork 13728 (.one 13728 Outputs.chunk13728) (.one 13729 Outputs.chunk13729))
    (.one 13730 Outputs.chunk13730)) (.fork 13734 (.fork 13731 (.one 13731 Outputs.chunk13731) (.one 13734
    Outputs.chunk13734)) (.one 13735 Outputs.chunk13735))) (.fork 13738 (.fork 13737 (.fork 13736 (.one 13736
    Outputs.chunk13736) (.one 13737 Outputs.chunk13737)) (.one 13738 Outputs.chunk13738)) (.fork 13740 (.fork 13739
    (.one 13739 Outputs.chunk13739) (.one 13740 Outputs.chunk13740)) (.one 15617 Outputs.chunk15617))))) (.fork 15629
    (.fork 15623 (.fork 15620 (.fork 15619 (.fork 15618 (.one 15618 Outputs.chunk15618) (.one 15619
    Outputs.chunk15619)) (.one 15620 Outputs.chunk15620)) (.fork 15622 (.fork 15621 (.one 15621 Outputs.chunk15621)
    (.one 15622 Outputs.chunk15622)) (.one 15623 Outputs.chunk15623))) (.fork 15626 (.fork 15625 (.fork 15624
    (.one 15624 Outputs.chunk15624) (.one 15625 Outputs.chunk15625)) (.one 15626 Outputs.chunk15626)) (.fork 15628
    (.fork 15627 (.one 15627 Outputs.chunk15627) (.one 15628 Outputs.chunk15628)) (.one 15629 Outputs.chunk15629))))
    (.fork 15635 (.fork 15632 (.fork 15631 (.fork 15630 (.one 15630 Outputs.chunk15630) (.one 15631
    Outputs.chunk15631)) (.one 15632 Outputs.chunk15632)) (.fork 15634 (.fork 15633 (.one 15633 Outputs.chunk15633)
    (.one 15634 Outputs.chunk15634)) (.one 15635 Outputs.chunk15635))) (.fork 15638 (.fork 15637 (.fork 15636
    (.one 15636 Outputs.chunk15636) (.one 15637 Outputs.chunk15637)) (.one 15638 Outputs.chunk15638)) (.fork 15640
    (.fork 15639 (.one 15639 Outputs.chunk15639) (.one 15640 Outputs.chunk15640)) (.one 15641
    Outputs.chunk15641))))))))
  cstart := ChunkTree.get (.fork 142 (.fork 141 (.fork 140 (.one 140 CopyStarts.chunk00140) (.one 141
    CopyStarts.chunk00141)) (.one 142 CopyStarts.chunk00142)) (.fork 143 (.one 143 CopyStarts.chunk00143) (.one 179
    CopyStarts.chunk00179)))
  copy := ChunkTree.get (.fork 935 (.fork 929 (.fork 926 (.fork 925 (.fork 924 (.one 924 Copies.chunk00924) (.one 925
    Copies.chunk00925)) (.one 926 Copies.chunk00926)) (.fork 928 (.fork 927 (.one 927 Copies.chunk00927) (.one 928
    Copies.chunk00928)) (.one 929 Copies.chunk00929))) (.fork 932 (.fork 931 (.fork 930 (.one 930 Copies.chunk00930)
    (.one 931 Copies.chunk00931)) (.one 932 Copies.chunk00932)) (.fork 934 (.fork 933 (.one 933 Copies.chunk00933)
    (.one 934 Copies.chunk00934)) (.one 935 Copies.chunk00935)))) (.fork 941 (.fork 938 (.fork 937 (.fork 936
    (.one 936 Copies.chunk00936) (.one 937 Copies.chunk00937)) (.one 938 Copies.chunk00938)) (.fork 940 (.fork 939
    (.one 939 Copies.chunk00939) (.one 940 Copies.chunk00940)) (.one 941 Copies.chunk00941))) (.fork 944 (.fork 943
    (.fork 942 (.one 942 Copies.chunk00942) (.one 943 Copies.chunk00943)) (.one 944 Copies.chunk00944)) (.fork 946
    (.fork 945 (.one 945 Copies.chunk00945) (.one 946 Copies.chunk00946)) (.one 947 Copies.chunk00947)))))
  label := ChunkTree.get (.fork 104 (.one 104 Labels.chunk00104) (.one 105 Labels.chunk00105))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 366592 to 366599. -/
theorem rows000 : run test 366592 8 = true := by decide +kernel
/-- Rows 366600 to 366607. -/
theorem rows001 : run test 366600 8 = true := by decide +kernel
/-- Rows 366608 to 366615. -/
theorem rows002 : run test 366608 8 = true := by decide +kernel
/-- Rows 366616 to 366623. -/
theorem rows003 : run test 366616 8 = true := by decide +kernel
/-- Rows 366624 to 366631. -/
theorem rows004 : run test 366624 8 = true := by decide +kernel
/-- Rows 366632 to 366639. -/
theorem rows005 : run test 366632 8 = true := by decide +kernel
/-- Rows 366640 to 366647. -/
theorem rows006 : run test 366640 8 = true := by decide +kernel
/-- Rows 366648 to 366655. -/
theorem rows007 : run test 366648 8 = true := by decide +kernel
/-- Rows 366656 to 366663. -/
theorem rows008 : run test 366656 8 = true := by decide +kernel
/-- Rows 366664 to 366671. -/
theorem rows009 : run test 366664 8 = true := by decide +kernel
/-- Rows 366672 to 366679. -/
theorem rows010 : run test 366672 8 = true := by decide +kernel
/-- Rows 366680 to 366687. -/
theorem rows011 : run test 366680 8 = true := by decide +kernel
/-- Rows 366688 to 366695. -/
theorem rows012 : run test 366688 8 = true := by decide +kernel
/-- Rows 366696 to 366703. -/
theorem rows013 : run test 366696 8 = true := by decide +kernel
/-- Rows 366704 to 366711. -/
theorem rows014 : run test 366704 8 = true := by decide +kernel
/-- Rows 366712 to 366719. -/
theorem rows015 : run test 366712 8 = true := by decide +kernel
/-- Rows 366720 to 366727. -/
theorem rows016 : run test 366720 8 = true := by decide +kernel
/-- Rows 366728 to 366735. -/
theorem rows017 : run test 366728 8 = true := by decide +kernel
/-- Rows 366736 to 366743. -/
theorem rows018 : run test 366736 8 = true := by decide +kernel
/-- Rows 366744 to 366751. -/
theorem rows019 : run test 366744 8 = true := by decide +kernel
/-- Rows 366752 to 366759. -/
theorem rows020 : run test 366752 8 = true := by decide +kernel
/-- Rows 366760 to 366767. -/
theorem rows021 : run test 366760 8 = true := by decide +kernel
/-- Rows 366768 to 366775. -/
theorem rows022 : run test 366768 8 = true := by decide +kernel
/-- Rows 366776 to 366783. -/
theorem rows023 : run test 366776 8 = true := by decide +kernel
/-- Rows 366784 to 366791. -/
theorem rows024 : run test 366784 8 = true := by decide +kernel
/-- Rows 366792 to 366799. -/
theorem rows025 : run test 366792 8 = true := by decide +kernel
/-- Rows 366800 to 366807. -/
theorem rows026 : run test 366800 8 = true := by decide +kernel
/-- Rows 366808 to 366815. -/
theorem rows027 : run test 366808 8 = true := by decide +kernel
/-- Rows 366816 to 366823. -/
theorem rows028 : run test 366816 8 = true := by decide +kernel
/-- Rows 366824 to 366831. -/
theorem rows029 : run test 366824 8 = true := by decide +kernel
/-- Rows 366832 to 366839. -/
theorem rows030 : run test 366832 8 = true := by decide +kernel
/-- Rows 366840 to 366847. -/
theorem rows031 : run test 366840 8 = true := by decide +kernel
/-- Rows 366848 to 366855. -/
theorem rows032 : run test 366848 8 = true := by decide +kernel
/-- Rows 366856 to 366863. -/
theorem rows033 : run test 366856 8 = true := by decide +kernel
/-- Rows 366864 to 366871. -/
theorem rows034 : run test 366864 8 = true := by decide +kernel
/-- Rows 366872 to 366879. -/
theorem rows035 : run test 366872 8 = true := by decide +kernel
/-- Rows 366880 to 366887. -/
theorem rows036 : run test 366880 8 = true := by decide +kernel
/-- Rows 366888 to 366895. -/
theorem rows037 : run test 366888 8 = true := by decide +kernel
/-- Rows 366896 to 366903. -/
theorem rows038 : run test 366896 8 = true := by decide +kernel
/-- Rows 366904 to 366911. -/
theorem rows039 : run test 366904 8 = true := by decide +kernel
/-- Rows 366912 to 366919. -/
theorem rows040 : run test 366912 8 = true := by decide +kernel
/-- Rows 366920 to 366927. -/
theorem rows041 : run test 366920 8 = true := by decide +kernel
/-- Rows 366928 to 366935. -/
theorem rows042 : run test 366928 8 = true := by decide +kernel
/-- Rows 366936 to 366943. -/
theorem rows043 : run test 366936 8 = true := by decide +kernel
/-- Rows 366944 to 366951. -/
theorem rows044 : run test 366944 8 = true := by decide +kernel
/-- Rows 366952 to 366959. -/
theorem rows045 : run test 366952 8 = true := by decide +kernel
/-- Rows 366960 to 366967. -/
theorem rows046 : run test 366960 8 = true := by decide +kernel
/-- Rows 366968 to 366975. -/
theorem rows047 : run test 366968 8 = true := by decide +kernel
/-- Rows 366976 to 366983. -/
theorem rows048 : run test 366976 8 = true := by decide +kernel
/-- Rows 366984 to 366991. -/
theorem rows049 : run test 366984 8 = true := by decide +kernel
/-- Rows 366992 to 366999. -/
theorem rows050 : run test 366992 8 = true := by decide +kernel
/-- Rows 367000 to 367007. -/
theorem rows051 : run test 367000 8 = true := by decide +kernel
/-- Rows 367008 to 367015. -/
theorem rows052 : run test 367008 8 = true := by decide +kernel
/-- Rows 367016 to 367023. -/
theorem rows053 : run test 367016 8 = true := by decide +kernel
/-- Rows 367024 to 367031. -/
theorem rows054 : run test 367024 8 = true := by decide +kernel
/-- Rows 367032 to 367039. -/
theorem rows055 : run test 367032 8 = true := by decide +kernel
/-- Rows 367040 to 367047. -/
theorem rows056 : run test 367040 8 = true := by decide +kernel
/-- Rows 367048 to 367055. -/
theorem rows057 : run test 367048 8 = true := by decide +kernel
/-- Rows 367056 to 367063. -/
theorem rows058 : run test 367056 8 = true := by decide +kernel
/-- Rows 367064 to 367071. -/
theorem rows059 : run test 367064 8 = true := by decide +kernel
/-- Rows 367072 to 367079. -/
theorem rows060 : run test 367072 8 = true := by decide +kernel
/-- Rows 367080 to 367087. -/
theorem rows061 : run test 367080 8 = true := by decide +kernel
/-- Rows 367088 to 367095. -/
theorem rows062 : run test 367088 8 = true := by decide +kernel
/-- Rows 367096 to 367103. -/
theorem rows063 : run test 367096 8 = true := by decide +kernel
/-- Rows 367104 to 367111. -/
theorem rows064 : run test 367104 8 = true := by decide +kernel
/-- Rows 367112 to 367119. -/
theorem rows065 : run test 367112 8 = true := by decide +kernel
/-- Rows 367120 to 367127. -/
theorem rows066 : run test 367120 8 = true := by decide +kernel
/-- Rows 367128 to 367135. -/
theorem rows067 : run test 367128 8 = true := by decide +kernel
/-- Rows 367136 to 367143. -/
theorem rows068 : run test 367136 8 = true := by decide +kernel
/-- Rows 367144 to 367151. -/
theorem rows069 : run test 367144 8 = true := by decide +kernel
/-- Rows 367152 to 367159. -/
theorem rows070 : run test 367152 8 = true := by decide +kernel
/-- Rows 367160 to 367167. -/
theorem rows071 : run test 367160 8 = true := by decide +kernel
/-- Rows 367168 to 367175. -/
theorem rows072 : run test 367168 8 = true := by decide +kernel
/-- Rows 367176 to 367183. -/
theorem rows073 : run test 367176 8 = true := by decide +kernel
/-- Rows 367184 to 367191. -/
theorem rows074 : run test 367184 8 = true := by decide +kernel
/-- Rows 367192 to 367199. -/
theorem rows075 : run test 367192 8 = true := by decide +kernel
/-- Rows 367200 to 367207. -/
theorem rows076 : run test 367200 8 = true := by decide +kernel
/-- Rows 367208 to 367215. -/
theorem rows077 : run test 367208 8 = true := by decide +kernel
/-- Rows 367216 to 367223. -/
theorem rows078 : run test 367216 8 = true := by decide +kernel
/-- Rows 367224 to 367231. -/
theorem rows079 : run test 367224 8 = true := by decide +kernel
/-- Rows 367232 to 367239. -/
theorem rows080 : run test 367232 8 = true := by decide +kernel
/-- Rows 367240 to 367247. -/
theorem rows081 : run test 367240 8 = true := by decide +kernel
/-- Rows 367248 to 367255. -/
theorem rows082 : run test 367248 8 = true := by decide +kernel
/-- Rows 367256 to 367263. -/
theorem rows083 : run test 367256 8 = true := by decide +kernel
/-- Rows 367264 to 367271. -/
theorem rows084 : run test 367264 8 = true := by decide +kernel
/-- Rows 367272 to 367279. -/
theorem rows085 : run test 367272 8 = true := by decide +kernel
/-- Rows 367280 to 367287. -/
theorem rows086 : run test 367280 8 = true := by decide +kernel
/-- Rows 367288 to 367295. -/
theorem rows087 : run test 367288 8 = true := by decide +kernel
/-- Rows 367296 to 367303. -/
theorem rows088 : run test 367296 8 = true := by decide +kernel
/-- Rows 367304 to 367311. -/
theorem rows089 : run test 367304 8 = true := by decide +kernel
/-- Rows 367312 to 367319. -/
theorem rows090 : run test 367312 8 = true := by decide +kernel
/-- Rows 367320 to 367327. -/
theorem rows091 : run test 367320 8 = true := by decide +kernel
/-- Rows 367328 to 367335. -/
theorem rows092 : run test 367328 8 = true := by decide +kernel
/-- Rows 367336 to 367343. -/
theorem rows093 : run test 367336 8 = true := by decide +kernel
/-- Rows 367344 to 367351. -/
theorem rows094 : run test 367344 8 = true := by decide +kernel
/-- Rows 367352 to 367359. -/
theorem rows095 : run test 367352 8 = true := by decide +kernel
/-- Rows 367360 to 367367. -/
theorem rows096 : run test 367360 8 = true := by decide +kernel
/-- Rows 367368 to 367375. -/
theorem rows097 : run test 367368 8 = true := by decide +kernel
/-- Rows 367376 to 367383. -/
theorem rows098 : run test 367376 8 = true := by decide +kernel
/-- Rows 367384 to 367391. -/
theorem rows099 : run test 367384 8 = true := by decide +kernel
/-- Rows 367392 to 367399. -/
theorem rows100 : run test 367392 8 = true := by decide +kernel
/-- Rows 367400 to 367407. -/
theorem rows101 : run test 367400 8 = true := by decide +kernel
/-- Rows 367408 to 367415. -/
theorem rows102 : run test 367408 8 = true := by decide +kernel
/-- Rows 367416 to 367423. -/
theorem rows103 : run test 367416 8 = true := by decide +kernel
/-- Rows 367424 to 367431. -/
theorem rows104 : run test 367424 8 = true := by decide +kernel
/-- Rows 367432 to 367439. -/
theorem rows105 : run test 367432 8 = true := by decide +kernel
/-- Rows 367440 to 367447. -/
theorem rows106 : run test 367440 8 = true := by decide +kernel
/-- Rows 367448 to 367455. -/
theorem rows107 : run test 367448 8 = true := by decide +kernel
/-- Rows 367456 to 367463. -/
theorem rows108 : run test 367456 8 = true := by decide +kernel
/-- Rows 367464 to 367471. -/
theorem rows109 : run test 367464 8 = true := by decide +kernel
/-- Rows 367472 to 367479. -/
theorem rows110 : run test 367472 8 = true := by decide +kernel
/-- Rows 367480 to 367487. -/
theorem rows111 : run test 367480 8 = true := by decide +kernel
/-- Rows 367488 to 367495. -/
theorem rows112 : run test 367488 8 = true := by decide +kernel
/-- Rows 367496 to 367503. -/
theorem rows113 : run test 367496 8 = true := by decide +kernel
/-- Rows 367504 to 367511. -/
theorem rows114 : run test 367504 8 = true := by decide +kernel
/-- Rows 367512 to 367519. -/
theorem rows115 : run test 367512 8 = true := by decide +kernel
/-- Rows 367520 to 367527. -/
theorem rows116 : run test 367520 8 = true := by decide +kernel
/-- Rows 367528 to 367535. -/
theorem rows117 : run test 367528 8 = true := by decide +kernel
/-- Rows 367536 to 367543. -/
theorem rows118 : run test 367536 8 = true := by decide +kernel
/-- Rows 367544 to 367551. -/
theorem rows119 : run test 367544 8 = true := by decide +kernel
/-- Rows 367552 to 367559. -/
theorem rows120 : run test 367552 8 = true := by decide +kernel
/-- Rows 367560 to 367567. -/
theorem rows121 : run test 367560 8 = true := by decide +kernel
/-- Rows 367568 to 367575. -/
theorem rows122 : run test 367568 8 = true := by decide +kernel
/-- Rows 367576 to 367583. -/
theorem rows123 : run test 367576 8 = true := by decide +kernel
/-- Rows 367584 to 367591. -/
theorem rows124 : run test 367584 8 = true := by decide +kernel
/-- Rows 367592 to 367599. -/
theorem rows125 : run test 367592 8 = true := by decide +kernel
/-- Rows 367600 to 367607. -/
theorem rows126 : run test 367600 8 = true := by decide +kernel
/-- Rows 367608 to 367615. -/
theorem rows127 : run test 367608 8 = true := by decide +kernel

/-- Rows 366592 to 366719 pass. -/
theorem upto0016 : Upto test 366592 128 :=
  Upto.nil (p := test) (a := 366592) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 366592 to 366847 pass. -/
theorem upto0032 : Upto test 366592 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 366592 to 366975 pass. -/
theorem upto0048 : Upto test 366592 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 366592 to 367103 pass. -/
theorem upto0064 : Upto test 366592 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 366592 to 367231 pass. -/
theorem upto0080 : Upto test 366592 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 366592 to 367359 pass. -/
theorem upto0096 : Upto test 366592 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 366592 to 367487 pass. -/
theorem upto0112 : Upto test 366592 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 366592 to 367615 pass. -/
theorem rows : Upto test 366592 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part358
