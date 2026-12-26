import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part167
import Growth1324.Upper.Data.Rows.Outputs.Part168

/-! Rows 277504 to 278527 of the row test, window 271 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part271` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part271
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[980,982,984,995,996,997,999,1001,1004,1006,1008,1011,1013,1019,1021,
    1023,1026,1028,1068,1069,1071,1072,1073,1074,1075,1083,1084,1085,1086,1087],[271],[122,123,124,125,126,127,128,
    133,134,135,136],[12427,12428,12429,12435,12436,12437,12438,12439,12440,12441,12442,12449,12450,12451,12452,12453,
    12454,12455,12456,12514,12515,12516,12517,12518,12519,12520,12521,12527,12528,12529,12530,12531,12532,12533,12534,
    12541,12542,12543,12544,12545,12546,12547,12548,12554,12555,12556,12557,12558,12559,12560,12561,12574,12575,12576,
    12577,12578,12579,12580,12581,12587,12588,12589,12590,12591,12592,12593,12594,12601,12602,12603,12604,12605,12606,
    12607,12620,12621,12622,12623,12624,12625,12626,12627,12634,12635,12636,12637,12638,12639,12640,12666,12667,12668,
    12669,12670,12671,12672,12673,12679,12680,12681,12682,12683,12684,12685,12686,12692,12693,12694,12695,12696,12697,
    12698,12699,12712,12713,12714,12715,12716,12717,12718,12719,12725,12726,12727,12728,12729,12730,12731,12732,13044,
    13046,13048,13057,13059,13061,13063,13066,13068,13070,13072,13074,13079,13081,13083,13085,13087,13132,13133,13134,
    13135,13136,13137,13138,13139,13140,13141,13142,13143,13144,13145,13146,13147,13148,13149,13150,13151,13152,13153,
    13154,13155,13156],[122,123,124,125,126,127,128,135,136],[835,836,837,838,839,840,868,869,870,871],[0,9,14,18],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1021 (.fork 1001 (.fork 995 (.fork 982 (.fork 980 (.one 980 Edges.chunk00980)
    (.one 982 Edges.chunk00982)) (.fork 984 (.one 984 Edges.chunk00984) (.one 995 Edges.chunk00995))) (.fork 997
    (.fork 996 (.one 996 Edges.chunk00996) (.one 997 Edges.chunk00997)) (.fork 999 (.one 999 Edges.chunk00999)
    (.one 1001 Edges.chunk01001)))) (.fork 1011 (.fork 1006 (.fork 1004 (.one 1004 Edges.chunk01004) (.one 1006
    Edges.chunk01006)) (.fork 1008 (.one 1008 Edges.chunk01008) (.one 1011 Edges.chunk01011))) (.fork 1019
    (.fork 1013 (.one 1013 Edges.chunk01013) (.one 1019 Edges.chunk01019)) (.one 1021 Edges.chunk01021))))
    (.fork 1073 (.fork 1068 (.fork 1026 (.fork 1023 (.one 1023 Edges.chunk01023) (.one 1026 Edges.chunk01026))
    (.fork 1028 (.one 1028 Edges.chunk01028) (.one 1068 Edges.chunk01068))) (.fork 1071 (.fork 1069 (.one 1069
    Edges.chunk01069) (.one 1071 Edges.chunk01071)) (.fork 1072 (.one 1072 Edges.chunk01072) (.one 1073
    Edges.chunk01073)))) (.fork 1084 (.fork 1075 (.fork 1074 (.one 1074 Edges.chunk01074) (.one 1075
    Edges.chunk01075)) (.fork 1083 (.one 1083 Edges.chunk01083) (.one 1084 Edges.chunk01084))) (.fork 1086
    (.fork 1085 (.one 1085 Edges.chunk01085) (.one 1086 Edges.chunk01086)) (.one 1087 Edges.chunk01087)))))
  gauge := ChunkTree.get (.one 271 Gauges.chunk00271)
  start := ChunkTree.get (.fork 127 (.fork 124 (.fork 123 (.fork 122 (.one 122 OutputStarts.chunk00122) (.one 123
    OutputStarts.chunk00123)) (.one 124 OutputStarts.chunk00124)) (.fork 126 (.fork 125 (.one 125
    OutputStarts.chunk00125) (.one 126 OutputStarts.chunk00126)) (.one 127 OutputStarts.chunk00127))) (.fork 134
    (.fork 133 (.fork 128 (.one 128 OutputStarts.chunk00128) (.one 133 OutputStarts.chunk00133)) (.one 134
    OutputStarts.chunk00134)) (.fork 135 (.one 135 OutputStarts.chunk00135) (.one 136 OutputStarts.chunk00136))))
  out := ChunkTree.get (.fork 12637 (.fork 12548 (.fork 12516 (.fork 12442 (.fork 12437 (.fork 12429 (.fork 12428
    (.fork 12427 (.one 12427 Outputs.chunk12427) (.one 12428 Outputs.chunk12428)) (.one 12429 Outputs.chunk12429))
    (.fork 12436 (.fork 12435 (.one 12435 Outputs.chunk12435) (.one 12436 Outputs.chunk12436)) (.one 12437
    Outputs.chunk12437))) (.fork 12440 (.fork 12439 (.fork 12438 (.one 12438 Outputs.chunk12438) (.one 12439
    Outputs.chunk12439)) (.one 12440 Outputs.chunk12440)) (.fork 12441 (.one 12441 Outputs.chunk12441) (.one 12442
    Outputs.chunk12442)))) (.fork 12454 (.fork 12451 (.fork 12450 (.fork 12449 (.one 12449 Outputs.chunk12449)
    (.one 12450 Outputs.chunk12450)) (.one 12451 Outputs.chunk12451)) (.fork 12453 (.fork 12452 (.one 12452
    Outputs.chunk12452) (.one 12453 Outputs.chunk12453)) (.one 12454 Outputs.chunk12454))) (.fork 12514 (.fork 12456
    (.fork 12455 (.one 12455 Outputs.chunk12455) (.one 12456 Outputs.chunk12456)) (.one 12514 Outputs.chunk12514))
    (.fork 12515 (.one 12515 Outputs.chunk12515) (.one 12516 Outputs.chunk12516))))) (.fork 12532 (.fork 12527
    (.fork 12519 (.fork 12518 (.fork 12517 (.one 12517 Outputs.chunk12517) (.one 12518 Outputs.chunk12518))
    (.one 12519 Outputs.chunk12519)) (.fork 12521 (.fork 12520 (.one 12520 Outputs.chunk12520) (.one 12521
    Outputs.chunk12521)) (.one 12527 Outputs.chunk12527))) (.fork 12530 (.fork 12529 (.fork 12528 (.one 12528
    Outputs.chunk12528) (.one 12529 Outputs.chunk12529)) (.one 12530 Outputs.chunk12530)) (.fork 12531 (.one 12531
    Outputs.chunk12531) (.one 12532 Outputs.chunk12532)))) (.fork 12543 (.fork 12541 (.fork 12534 (.fork 12533
    (.one 12533 Outputs.chunk12533) (.one 12534 Outputs.chunk12534)) (.one 12541 Outputs.chunk12541)) (.fork 12542
    (.one 12542 Outputs.chunk12542) (.one 12543 Outputs.chunk12543))) (.fork 12546 (.fork 12545 (.fork 12544
    (.one 12544 Outputs.chunk12544) (.one 12545 Outputs.chunk12545)) (.one 12546 Outputs.chunk12546)) (.fork 12547
    (.one 12547 Outputs.chunk12547) (.one 12548 Outputs.chunk12548)))))) (.fork 12592 (.fork 12576 (.fork 12559
    (.fork 12556 (.fork 12555 (.fork 12554 (.one 12554 Outputs.chunk12554) (.one 12555 Outputs.chunk12555))
    (.one 12556 Outputs.chunk12556)) (.fork 12558 (.fork 12557 (.one 12557 Outputs.chunk12557) (.one 12558
    Outputs.chunk12558)) (.one 12559 Outputs.chunk12559))) (.fork 12574 (.fork 12561 (.fork 12560 (.one 12560
    Outputs.chunk12560) (.one 12561 Outputs.chunk12561)) (.one 12574 Outputs.chunk12574)) (.fork 12575 (.one 12575
    Outputs.chunk12575) (.one 12576 Outputs.chunk12576)))) (.fork 12587 (.fork 12579 (.fork 12578 (.fork 12577
    (.one 12577 Outputs.chunk12577) (.one 12578 Outputs.chunk12578)) (.one 12579 Outputs.chunk12579)) (.fork 12581
    (.fork 12580 (.one 12580 Outputs.chunk12580) (.one 12581 Outputs.chunk12581)) (.one 12587 Outputs.chunk12587)))
    (.fork 12590 (.fork 12589 (.fork 12588 (.one 12588 Outputs.chunk12588) (.one 12589 Outputs.chunk12589))
    (.one 12590 Outputs.chunk12590)) (.fork 12591 (.one 12591 Outputs.chunk12591) (.one 12592 Outputs.chunk12592)))))
    (.fork 12621 (.fork 12604 (.fork 12601 (.fork 12594 (.fork 12593 (.one 12593 Outputs.chunk12593) (.one 12594
    Outputs.chunk12594)) (.one 12601 Outputs.chunk12601)) (.fork 12603 (.fork 12602 (.one 12602 Outputs.chunk12602)
    (.one 12603 Outputs.chunk12603)) (.one 12604 Outputs.chunk12604))) (.fork 12607 (.fork 12606 (.fork 12605
    (.one 12605 Outputs.chunk12605) (.one 12606 Outputs.chunk12606)) (.one 12607 Outputs.chunk12607)) (.fork 12620
    (.one 12620 Outputs.chunk12620) (.one 12621 Outputs.chunk12621)))) (.fork 12626 (.fork 12624 (.fork 12623
    (.fork 12622 (.one 12622 Outputs.chunk12622) (.one 12623 Outputs.chunk12623)) (.one 12624 Outputs.chunk12624))
    (.fork 12625 (.one 12625 Outputs.chunk12625) (.one 12626 Outputs.chunk12626))) (.fork 12635 (.fork 12634
    (.fork 12627 (.one 12627 Outputs.chunk12627) (.one 12634 Outputs.chunk12634)) (.one 12635 Outputs.chunk12635))
    (.fork 12636 (.one 12636 Outputs.chunk12636) (.one 12637 Outputs.chunk12637))))))) (.fork 12732 (.fork 12694
    (.fork 12673 (.fork 12668 (.fork 12640 (.fork 12639 (.fork 12638 (.one 12638 Outputs.chunk12638) (.one 12639
    Outputs.chunk12639)) (.one 12640 Outputs.chunk12640)) (.fork 12667 (.fork 12666 (.one 12666 Outputs.chunk12666)
    (.one 12667 Outputs.chunk12667)) (.one 12668 Outputs.chunk12668))) (.fork 12671 (.fork 12670 (.fork 12669
    (.one 12669 Outputs.chunk12669) (.one 12670 Outputs.chunk12670)) (.one 12671 Outputs.chunk12671)) (.fork 12672
    (.one 12672 Outputs.chunk12672) (.one 12673 Outputs.chunk12673)))) (.fork 12684 (.fork 12681 (.fork 12680
    (.fork 12679 (.one 12679 Outputs.chunk12679) (.one 12680 Outputs.chunk12680)) (.one 12681 Outputs.chunk12681))
    (.fork 12683 (.fork 12682 (.one 12682 Outputs.chunk12682) (.one 12683 Outputs.chunk12683)) (.one 12684
    Outputs.chunk12684))) (.fork 12692 (.fork 12686 (.fork 12685 (.one 12685 Outputs.chunk12685) (.one 12686
    Outputs.chunk12686)) (.one 12692 Outputs.chunk12692)) (.fork 12693 (.one 12693 Outputs.chunk12693) (.one 12694
    Outputs.chunk12694))))) (.fork 12717 (.fork 12712 (.fork 12697 (.fork 12696 (.fork 12695 (.one 12695
    Outputs.chunk12695) (.one 12696 Outputs.chunk12696)) (.one 12697 Outputs.chunk12697)) (.fork 12699 (.fork 12698
    (.one 12698 Outputs.chunk12698) (.one 12699 Outputs.chunk12699)) (.one 12712 Outputs.chunk12712))) (.fork 12715
    (.fork 12714 (.fork 12713 (.one 12713 Outputs.chunk12713) (.one 12714 Outputs.chunk12714)) (.one 12715
    Outputs.chunk12715)) (.fork 12716 (.one 12716 Outputs.chunk12716) (.one 12717 Outputs.chunk12717)))) (.fork 12727
    (.fork 12725 (.fork 12719 (.fork 12718 (.one 12718 Outputs.chunk12718) (.one 12719 Outputs.chunk12719))
    (.one 12725 Outputs.chunk12725)) (.fork 12726 (.one 12726 Outputs.chunk12726) (.one 12727 Outputs.chunk12727)))
    (.fork 12730 (.fork 12729 (.fork 12728 (.one 12728 Outputs.chunk12728) (.one 12729 Outputs.chunk12729))
    (.one 12730 Outputs.chunk12730)) (.fork 12731 (.one 12731 Outputs.chunk12731) (.one 12732
    Outputs.chunk12732)))))) (.fork 13135 (.fork 13072 (.fork 13061 (.fork 13048 (.fork 13046 (.fork 13044
    (.one 13044 Outputs.chunk13044) (.one 13046 Outputs.chunk13046)) (.one 13048 Outputs.chunk13048)) (.fork 13059
    (.fork 13057 (.one 13057 Outputs.chunk13057) (.one 13059 Outputs.chunk13059)) (.one 13061 Outputs.chunk13061)))
    (.fork 13068 (.fork 13066 (.fork 13063 (.one 13063 Outputs.chunk13063) (.one 13066 Outputs.chunk13066))
    (.one 13068 Outputs.chunk13068)) (.fork 13070 (.one 13070 Outputs.chunk13070) (.one 13072 Outputs.chunk13072))))
    (.fork 13085 (.fork 13081 (.fork 13079 (.fork 13074 (.one 13074 Outputs.chunk13074) (.one 13079
    Outputs.chunk13079)) (.one 13081 Outputs.chunk13081)) (.fork 13083 (.one 13083 Outputs.chunk13083) (.one 13085
    Outputs.chunk13085))) (.fork 13133 (.fork 13132 (.fork 13087 (.one 13087 Outputs.chunk13087) (.one 13132
    Outputs.chunk13132)) (.one 13133 Outputs.chunk13133)) (.fork 13134 (.one 13134 Outputs.chunk13134) (.one 13135
    Outputs.chunk13135))))) (.fork 13146 (.fork 13141 (.fork 13138 (.fork 13137 (.fork 13136 (.one 13136
    Outputs.chunk13136) (.one 13137 Outputs.chunk13137)) (.one 13138 Outputs.chunk13138)) (.fork 13140 (.fork 13139
    (.one 13139 Outputs.chunk13139) (.one 13140 Outputs.chunk13140)) (.one 13141 Outputs.chunk13141))) (.fork 13144
    (.fork 13143 (.fork 13142 (.one 13142 Outputs.chunk13142) (.one 13143 Outputs.chunk13143)) (.one 13144
    Outputs.chunk13144)) (.fork 13145 (.one 13145 Outputs.chunk13145) (.one 13146 Outputs.chunk13146)))) (.fork 13151
    (.fork 13149 (.fork 13148 (.fork 13147 (.one 13147 Outputs.chunk13147) (.one 13148 Outputs.chunk13148))
    (.one 13149 Outputs.chunk13149)) (.fork 13150 (.one 13150 Outputs.chunk13150) (.one 13151 Outputs.chunk13151)))
    (.fork 13154 (.fork 13153 (.fork 13152 (.one 13152 Outputs.chunk13152) (.one 13153 Outputs.chunk13153))
    (.one 13154 Outputs.chunk13154)) (.fork 13155 (.one 13155 Outputs.chunk13155) (.one 13156
    Outputs.chunk13156))))))))
  cstart := ChunkTree.get (.fork 126 (.fork 124 (.fork 123 (.fork 122 (.one 122 CopyStarts.chunk00122) (.one 123
    CopyStarts.chunk00123)) (.one 124 CopyStarts.chunk00124)) (.fork 125 (.one 125 CopyStarts.chunk00125) (.one 126
    CopyStarts.chunk00126))) (.fork 128 (.fork 127 (.one 127 CopyStarts.chunk00127) (.one 128 CopyStarts.chunk00128))
    (.fork 135 (.one 135 CopyStarts.chunk00135) (.one 136 CopyStarts.chunk00136))))
  copy := ChunkTree.get (.fork 839 (.fork 837 (.fork 836 (.fork 835 (.one 835 Copies.chunk00835) (.one 836
    Copies.chunk00836)) (.one 837 Copies.chunk00837)) (.fork 838 (.one 838 Copies.chunk00838) (.one 839
    Copies.chunk00839))) (.fork 869 (.fork 868 (.fork 840 (.one 840 Copies.chunk00840) (.one 868 Copies.chunk00868))
    (.one 869 Copies.chunk00869)) (.fork 870 (.one 870 Copies.chunk00870) (.one 871 Copies.chunk00871))))
  label := ChunkTree.get (.fork 9 (.fork 0 (.one 0 Labels.chunk00000) (.one 9 Labels.chunk00009)) (.fork 14 (.one 14
    Labels.chunk00014) (.one 18 Labels.chunk00018)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 277504 to 277511. -/
theorem rows000 : run test 277504 8 = true := by decide +kernel
/-- Rows 277512 to 277519. -/
theorem rows001 : run test 277512 8 = true := by decide +kernel
/-- Rows 277520 to 277527. -/
theorem rows002 : run test 277520 8 = true := by decide +kernel
/-- Rows 277528 to 277535. -/
theorem rows003 : run test 277528 8 = true := by decide +kernel
/-- Rows 277536 to 277543. -/
theorem rows004 : run test 277536 8 = true := by decide +kernel
/-- Rows 277544 to 277551. -/
theorem rows005 : run test 277544 8 = true := by decide +kernel
/-- Rows 277552 to 277559. -/
theorem rows006 : run test 277552 8 = true := by decide +kernel
/-- Rows 277560 to 277567. -/
theorem rows007 : run test 277560 8 = true := by decide +kernel
/-- Rows 277568 to 277575. -/
theorem rows008 : run test 277568 8 = true := by decide +kernel
/-- Rows 277576 to 277583. -/
theorem rows009 : run test 277576 8 = true := by decide +kernel
/-- Rows 277584 to 277591. -/
theorem rows010 : run test 277584 8 = true := by decide +kernel
/-- Rows 277592 to 277599. -/
theorem rows011 : run test 277592 8 = true := by decide +kernel
/-- Rows 277600 to 277607. -/
theorem rows012 : run test 277600 8 = true := by decide +kernel
/-- Rows 277608 to 277615. -/
theorem rows013 : run test 277608 8 = true := by decide +kernel
/-- Rows 277616 to 277623. -/
theorem rows014 : run test 277616 8 = true := by decide +kernel
/-- Rows 277624 to 277631. -/
theorem rows015 : run test 277624 8 = true := by decide +kernel
/-- Rows 277632 to 277639. -/
theorem rows016 : run test 277632 8 = true := by decide +kernel
/-- Rows 277640 to 277647. -/
theorem rows017 : run test 277640 8 = true := by decide +kernel
/-- Rows 277648 to 277655. -/
theorem rows018 : run test 277648 8 = true := by decide +kernel
/-- Rows 277656 to 277663. -/
theorem rows019 : run test 277656 8 = true := by decide +kernel
/-- Rows 277664 to 277671. -/
theorem rows020 : run test 277664 8 = true := by decide +kernel
/-- Rows 277672 to 277679. -/
theorem rows021 : run test 277672 8 = true := by decide +kernel
/-- Rows 277680 to 277687. -/
theorem rows022 : run test 277680 8 = true := by decide +kernel
/-- Rows 277688 to 277695. -/
theorem rows023 : run test 277688 8 = true := by decide +kernel
/-- Rows 277696 to 277703. -/
theorem rows024 : run test 277696 8 = true := by decide +kernel
/-- Rows 277704 to 277711. -/
theorem rows025 : run test 277704 8 = true := by decide +kernel
/-- Rows 277712 to 277719. -/
theorem rows026 : run test 277712 8 = true := by decide +kernel
/-- Rows 277720 to 277727. -/
theorem rows027 : run test 277720 8 = true := by decide +kernel
/-- Rows 277728 to 277735. -/
theorem rows028 : run test 277728 8 = true := by decide +kernel
/-- Rows 277736 to 277743. -/
theorem rows029 : run test 277736 8 = true := by decide +kernel
/-- Rows 277744 to 277751. -/
theorem rows030 : run test 277744 8 = true := by decide +kernel
/-- Rows 277752 to 277759. -/
theorem rows031 : run test 277752 8 = true := by decide +kernel
/-- Rows 277760 to 277767. -/
theorem rows032 : run test 277760 8 = true := by decide +kernel
/-- Rows 277768 to 277775. -/
theorem rows033 : run test 277768 8 = true := by decide +kernel
/-- Rows 277776 to 277783. -/
theorem rows034 : run test 277776 8 = true := by decide +kernel
/-- Rows 277784 to 277791. -/
theorem rows035 : run test 277784 8 = true := by decide +kernel
/-- Rows 277792 to 277799. -/
theorem rows036 : run test 277792 8 = true := by decide +kernel
/-- Rows 277800 to 277807. -/
theorem rows037 : run test 277800 8 = true := by decide +kernel
/-- Rows 277808 to 277815. -/
theorem rows038 : run test 277808 8 = true := by decide +kernel
/-- Rows 277816 to 277823. -/
theorem rows039 : run test 277816 8 = true := by decide +kernel
/-- Rows 277824 to 277831. -/
theorem rows040 : run test 277824 8 = true := by decide +kernel
/-- Rows 277832 to 277839. -/
theorem rows041 : run test 277832 8 = true := by decide +kernel
/-- Rows 277840 to 277847. -/
theorem rows042 : run test 277840 8 = true := by decide +kernel
/-- Rows 277848 to 277855. -/
theorem rows043 : run test 277848 8 = true := by decide +kernel
/-- Rows 277856 to 277863. -/
theorem rows044 : run test 277856 8 = true := by decide +kernel
/-- Rows 277864 to 277871. -/
theorem rows045 : run test 277864 8 = true := by decide +kernel
/-- Rows 277872 to 277879. -/
theorem rows046 : run test 277872 8 = true := by decide +kernel
/-- Rows 277880 to 277887. -/
theorem rows047 : run test 277880 8 = true := by decide +kernel
/-- Rows 277888 to 277895. -/
theorem rows048 : run test 277888 8 = true := by decide +kernel
/-- Rows 277896 to 277903. -/
theorem rows049 : run test 277896 8 = true := by decide +kernel
/-- Rows 277904 to 277911. -/
theorem rows050 : run test 277904 8 = true := by decide +kernel
/-- Rows 277912 to 277919. -/
theorem rows051 : run test 277912 8 = true := by decide +kernel
/-- Rows 277920 to 277927. -/
theorem rows052 : run test 277920 8 = true := by decide +kernel
/-- Rows 277928 to 277935. -/
theorem rows053 : run test 277928 8 = true := by decide +kernel
/-- Rows 277936 to 277943. -/
theorem rows054 : run test 277936 8 = true := by decide +kernel
/-- Rows 277944 to 277951. -/
theorem rows055 : run test 277944 8 = true := by decide +kernel
/-- Rows 277952 to 277959. -/
theorem rows056 : run test 277952 8 = true := by decide +kernel
/-- Rows 277960 to 277967. -/
theorem rows057 : run test 277960 8 = true := by decide +kernel
/-- Rows 277968 to 277975. -/
theorem rows058 : run test 277968 8 = true := by decide +kernel
/-- Rows 277976 to 277983. -/
theorem rows059 : run test 277976 8 = true := by decide +kernel
/-- Rows 277984 to 277991. -/
theorem rows060 : run test 277984 8 = true := by decide +kernel
/-- Rows 277992 to 277999. -/
theorem rows061 : run test 277992 8 = true := by decide +kernel
/-- Rows 278000 to 278007. -/
theorem rows062 : run test 278000 8 = true := by decide +kernel
/-- Rows 278008 to 278015. -/
theorem rows063 : run test 278008 8 = true := by decide +kernel
/-- Rows 278016 to 278023. -/
theorem rows064 : run test 278016 8 = true := by decide +kernel
/-- Rows 278024 to 278031. -/
theorem rows065 : run test 278024 8 = true := by decide +kernel
/-- Rows 278032 to 278039. -/
theorem rows066 : run test 278032 8 = true := by decide +kernel
/-- Rows 278040 to 278047. -/
theorem rows067 : run test 278040 8 = true := by decide +kernel
/-- Rows 278048 to 278055. -/
theorem rows068 : run test 278048 8 = true := by decide +kernel
/-- Rows 278056 to 278063. -/
theorem rows069 : run test 278056 8 = true := by decide +kernel
/-- Rows 278064 to 278071. -/
theorem rows070 : run test 278064 8 = true := by decide +kernel
/-- Rows 278072 to 278079. -/
theorem rows071 : run test 278072 8 = true := by decide +kernel
/-- Rows 278080 to 278087. -/
theorem rows072 : run test 278080 8 = true := by decide +kernel
/-- Rows 278088 to 278095. -/
theorem rows073 : run test 278088 8 = true := by decide +kernel
/-- Rows 278096 to 278103. -/
theorem rows074 : run test 278096 8 = true := by decide +kernel
/-- Rows 278104 to 278111. -/
theorem rows075 : run test 278104 8 = true := by decide +kernel
/-- Rows 278112 to 278119. -/
theorem rows076 : run test 278112 8 = true := by decide +kernel
/-- Rows 278120 to 278127. -/
theorem rows077 : run test 278120 8 = true := by decide +kernel
/-- Rows 278128 to 278135. -/
theorem rows078 : run test 278128 8 = true := by decide +kernel
/-- Rows 278136 to 278143. -/
theorem rows079 : run test 278136 8 = true := by decide +kernel
/-- Rows 278144 to 278151. -/
theorem rows080 : run test 278144 8 = true := by decide +kernel
/-- Rows 278152 to 278159. -/
theorem rows081 : run test 278152 8 = true := by decide +kernel
/-- Rows 278160 to 278167. -/
theorem rows082 : run test 278160 8 = true := by decide +kernel
/-- Rows 278168 to 278175. -/
theorem rows083 : run test 278168 8 = true := by decide +kernel
/-- Rows 278176 to 278183. -/
theorem rows084 : run test 278176 8 = true := by decide +kernel
/-- Rows 278184 to 278191. -/
theorem rows085 : run test 278184 8 = true := by decide +kernel
/-- Rows 278192 to 278199. -/
theorem rows086 : run test 278192 8 = true := by decide +kernel
/-- Rows 278200 to 278207. -/
theorem rows087 : run test 278200 8 = true := by decide +kernel
/-- Rows 278208 to 278215. -/
theorem rows088 : run test 278208 8 = true := by decide +kernel
/-- Rows 278216 to 278223. -/
theorem rows089 : run test 278216 8 = true := by decide +kernel
/-- Rows 278224 to 278231. -/
theorem rows090 : run test 278224 8 = true := by decide +kernel
/-- Rows 278232 to 278239. -/
theorem rows091 : run test 278232 8 = true := by decide +kernel
/-- Rows 278240 to 278247. -/
theorem rows092 : run test 278240 8 = true := by decide +kernel
/-- Rows 278248 to 278255. -/
theorem rows093 : run test 278248 8 = true := by decide +kernel
/-- Rows 278256 to 278263. -/
theorem rows094 : run test 278256 8 = true := by decide +kernel
/-- Rows 278264 to 278271. -/
theorem rows095 : run test 278264 8 = true := by decide +kernel
/-- Rows 278272 to 278279. -/
theorem rows096 : run test 278272 8 = true := by decide +kernel
/-- Rows 278280 to 278287. -/
theorem rows097 : run test 278280 8 = true := by decide +kernel
/-- Rows 278288 to 278295. -/
theorem rows098 : run test 278288 8 = true := by decide +kernel
/-- Rows 278296 to 278303. -/
theorem rows099 : run test 278296 8 = true := by decide +kernel
/-- Rows 278304 to 278311. -/
theorem rows100 : run test 278304 8 = true := by decide +kernel
/-- Rows 278312 to 278319. -/
theorem rows101 : run test 278312 8 = true := by decide +kernel
/-- Rows 278320 to 278327. -/
theorem rows102 : run test 278320 8 = true := by decide +kernel
/-- Rows 278328 to 278335. -/
theorem rows103 : run test 278328 8 = true := by decide +kernel
/-- Rows 278336 to 278343. -/
theorem rows104 : run test 278336 8 = true := by decide +kernel
/-- Rows 278344 to 278351. -/
theorem rows105 : run test 278344 8 = true := by decide +kernel
/-- Rows 278352 to 278359. -/
theorem rows106 : run test 278352 8 = true := by decide +kernel
/-- Rows 278360 to 278367. -/
theorem rows107 : run test 278360 8 = true := by decide +kernel
/-- Rows 278368 to 278375. -/
theorem rows108 : run test 278368 8 = true := by decide +kernel
/-- Rows 278376 to 278383. -/
theorem rows109 : run test 278376 8 = true := by decide +kernel
/-- Rows 278384 to 278391. -/
theorem rows110 : run test 278384 8 = true := by decide +kernel
/-- Rows 278392 to 278399. -/
theorem rows111 : run test 278392 8 = true := by decide +kernel
/-- Rows 278400 to 278407. -/
theorem rows112 : run test 278400 8 = true := by decide +kernel
/-- Rows 278408 to 278415. -/
theorem rows113 : run test 278408 8 = true := by decide +kernel
/-- Rows 278416 to 278423. -/
theorem rows114 : run test 278416 8 = true := by decide +kernel
/-- Rows 278424 to 278431. -/
theorem rows115 : run test 278424 8 = true := by decide +kernel
/-- Rows 278432 to 278439. -/
theorem rows116 : run test 278432 8 = true := by decide +kernel
/-- Rows 278440 to 278447. -/
theorem rows117 : run test 278440 8 = true := by decide +kernel
/-- Rows 278448 to 278455. -/
theorem rows118 : run test 278448 8 = true := by decide +kernel
/-- Rows 278456 to 278463. -/
theorem rows119 : run test 278456 8 = true := by decide +kernel
/-- Rows 278464 to 278471. -/
theorem rows120 : run test 278464 8 = true := by decide +kernel
/-- Rows 278472 to 278479. -/
theorem rows121 : run test 278472 8 = true := by decide +kernel
/-- Rows 278480 to 278487. -/
theorem rows122 : run test 278480 8 = true := by decide +kernel
/-- Rows 278488 to 278495. -/
theorem rows123 : run test 278488 8 = true := by decide +kernel
/-- Rows 278496 to 278503. -/
theorem rows124 : run test 278496 8 = true := by decide +kernel
/-- Rows 278504 to 278511. -/
theorem rows125 : run test 278504 8 = true := by decide +kernel
/-- Rows 278512 to 278519. -/
theorem rows126 : run test 278512 8 = true := by decide +kernel
/-- Rows 278520 to 278527. -/
theorem rows127 : run test 278520 8 = true := by decide +kernel

/-- Rows 277504 to 277631 pass. -/
theorem upto0016 : Upto test 277504 128 :=
  Upto.nil (p := test) (a := 277504) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 277504 to 277759 pass. -/
theorem upto0032 : Upto test 277504 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 277504 to 277887 pass. -/
theorem upto0048 : Upto test 277504 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 277504 to 278015 pass. -/
theorem upto0064 : Upto test 277504 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 277504 to 278143 pass. -/
theorem upto0080 : Upto test 277504 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 277504 to 278271 pass. -/
theorem upto0096 : Upto test 277504 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 277504 to 278399 pass. -/
theorem upto0112 : Upto test 277504 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 277504 to 278527 pass. -/
theorem rows : Upto test 277504 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part271
