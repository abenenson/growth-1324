import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part106
import Growth1324.Upper.Data.Rows.Outputs.Part107
import Growth1324.Upper.Data.Rows.Outputs.Part108
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part138

/-! Rows 207872 to 208895 of the row test, window 203 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part203` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part203
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[575,576,577,589,618,619,620,750,752,759,760,784,786,790,792,793,794,
    795,798,799,800,802,805,806,807,811,812,813,814,815],[203],[71,72,73,77,93,94,95,98,99,100,101,102],[8305,8306,
    8307,8308,8309,8310,8311,8312,8313,8314,8315,8316,8317,8318,8319,8320,8321,8322,8323,8324,8325,8326,8327,8328,
    8329,8330,8331,8332,8333,8334,8335,8336,8337,8338,8339,8340,8341,8342,8343,8344,8345,8346,8347,8348,8349,8350,
    8351,8352,8353,8354,8430,8431,8432,8433,8434,8435,8436,8437,8438,8439,8440,8441,8442,8443,8444,8445,8446,8447,
    8448,8672,8673,8674,8675,8676,8677,8678,8679,8680,8682,8683,8684,8685,8686,8687,8688,8689,8690,8691,8692,8693,
    8694,8695,8696,8697,8698,8699,8700,8701,8702,8703,8704,8705,8706,8707,8708,8710,8711,8712,8713,8714,8715,8716,
    8717,10193,10194,10195,10196,10197,10198,10199,10200,10211,10212,10213,10265,10267,10268,10269,10270,10271,10272,
    10274,10275,10277,10278,10279,10280,10281,10583,10584,10585,10586,10597,10598,10599,10631,10632,10633,10634,10635,
    10636,10644,10645,10646,10647,10648,10649,10659,10660,10661,10662,10663,10671,10672,10673,10674,10675,10676,10692,
    10693,10694,10695,10696,10703,10704,10705,10706,10707,10708,10709,10719,10720,10721,10722,10723,10738,10739,10740,
    10741,10742,10751,10752,10753,10754,10755,10756,10769,10770,10771,10772,10773,10774,10775,10776,10777,10778,10779,
    10780,10781,10782,10783,10784,10785,10786,10787,10788,10789,10790,10791,10792,10793,10794,10795,10796,10797,10798,
    10799,10800,10801,10802,10803,10804,10805,10806,10807,10808,10809,10810,10811,10812,10813,10814,10815,10816,10817,
    10818,10819,10820,10821,10822,10823,10824],[77,94,95,98,99,100,101,102],[591,592,593,594,595,596,597,726,727,728,
    729,730,746,749,750,751,752,754],[33],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 792 (.fork 750 (.fork 589 (.fork 576 (.fork 575 (.one 575 Edges.chunk00575) (.one 576
    Edges.chunk00576)) (.fork 577 (.one 577 Edges.chunk00577) (.one 589 Edges.chunk00589))) (.fork 619 (.fork 618
    (.one 618 Edges.chunk00618) (.one 619 Edges.chunk00619)) (.fork 620 (.one 620 Edges.chunk00620) (.one 750
    Edges.chunk00750)))) (.fork 784 (.fork 759 (.fork 752 (.one 752 Edges.chunk00752) (.one 759 Edges.chunk00759))
    (.fork 760 (.one 760 Edges.chunk00760) (.one 784 Edges.chunk00784))) (.fork 790 (.fork 786 (.one 786
    Edges.chunk00786) (.one 790 Edges.chunk00790)) (.one 792 Edges.chunk00792)))) (.fork 805 (.fork 798 (.fork 794
    (.fork 793 (.one 793 Edges.chunk00793) (.one 794 Edges.chunk00794)) (.fork 795 (.one 795 Edges.chunk00795)
    (.one 798 Edges.chunk00798))) (.fork 800 (.fork 799 (.one 799 Edges.chunk00799) (.one 800 Edges.chunk00800))
    (.fork 802 (.one 802 Edges.chunk00802) (.one 805 Edges.chunk00805)))) (.fork 812 (.fork 807 (.fork 806 (.one 806
    Edges.chunk00806) (.one 807 Edges.chunk00807)) (.fork 811 (.one 811 Edges.chunk00811) (.one 812
    Edges.chunk00812))) (.fork 814 (.fork 813 (.one 813 Edges.chunk00813) (.one 814 Edges.chunk00814)) (.one 815
    Edges.chunk00815)))))
  gauge := ChunkTree.get (.one 203 Gauges.chunk00203)
  start := ChunkTree.get (.fork 94 (.fork 73 (.fork 72 (.fork 71 (.one 71 OutputStarts.chunk00071) (.one 72
    OutputStarts.chunk00072)) (.one 73 OutputStarts.chunk00073)) (.fork 93 (.fork 77 (.one 77
    OutputStarts.chunk00077) (.one 93 OutputStarts.chunk00093)) (.one 94 OutputStarts.chunk00094))) (.fork 99
    (.fork 98 (.fork 95 (.one 95 OutputStarts.chunk00095) (.one 98 OutputStarts.chunk00098)) (.one 99
    OutputStarts.chunk00099)) (.fork 101 (.fork 100 (.one 100 OutputStarts.chunk00100) (.one 101
    OutputStarts.chunk00101)) (.one 102 OutputStarts.chunk00102))))
  out := ChunkTree.get (.fork 10267 (.fork 8442 (.fork 8336 (.fork 8320 (.fork 8312 (.fork 8308 (.fork 8306
    (.fork 8305 (.one 8305 Outputs.chunk08305) (.one 8306 Outputs.chunk08306)) (.fork 8307 (.one 8307
    Outputs.chunk08307) (.one 8308 Outputs.chunk08308))) (.fork 8310 (.fork 8309 (.one 8309 Outputs.chunk08309)
    (.one 8310 Outputs.chunk08310)) (.fork 8311 (.one 8311 Outputs.chunk08311) (.one 8312 Outputs.chunk08312))))
    (.fork 8316 (.fork 8314 (.fork 8313 (.one 8313 Outputs.chunk08313) (.one 8314 Outputs.chunk08314)) (.fork 8315
    (.one 8315 Outputs.chunk08315) (.one 8316 Outputs.chunk08316))) (.fork 8318 (.fork 8317 (.one 8317
    Outputs.chunk08317) (.one 8318 Outputs.chunk08318)) (.fork 8319 (.one 8319 Outputs.chunk08319) (.one 8320
    Outputs.chunk08320))))) (.fork 8328 (.fork 8324 (.fork 8322 (.fork 8321 (.one 8321 Outputs.chunk08321) (.one 8322
    Outputs.chunk08322)) (.fork 8323 (.one 8323 Outputs.chunk08323) (.one 8324 Outputs.chunk08324))) (.fork 8326
    (.fork 8325 (.one 8325 Outputs.chunk08325) (.one 8326 Outputs.chunk08326)) (.fork 8327 (.one 8327
    Outputs.chunk08327) (.one 8328 Outputs.chunk08328)))) (.fork 8332 (.fork 8330 (.fork 8329 (.one 8329
    Outputs.chunk08329) (.one 8330 Outputs.chunk08330)) (.fork 8331 (.one 8331 Outputs.chunk08331) (.one 8332
    Outputs.chunk08332))) (.fork 8334 (.fork 8333 (.one 8333 Outputs.chunk08333) (.one 8334 Outputs.chunk08334))
    (.fork 8335 (.one 8335 Outputs.chunk08335) (.one 8336 Outputs.chunk08336)))))) (.fork 8352 (.fork 8344
    (.fork 8340 (.fork 8338 (.fork 8337 (.one 8337 Outputs.chunk08337) (.one 8338 Outputs.chunk08338)) (.fork 8339
    (.one 8339 Outputs.chunk08339) (.one 8340 Outputs.chunk08340))) (.fork 8342 (.fork 8341 (.one 8341
    Outputs.chunk08341) (.one 8342 Outputs.chunk08342)) (.fork 8343 (.one 8343 Outputs.chunk08343) (.one 8344
    Outputs.chunk08344)))) (.fork 8348 (.fork 8346 (.fork 8345 (.one 8345 Outputs.chunk08345) (.one 8346
    Outputs.chunk08346)) (.fork 8347 (.one 8347 Outputs.chunk08347) (.one 8348 Outputs.chunk08348))) (.fork 8350
    (.fork 8349 (.one 8349 Outputs.chunk08349) (.one 8350 Outputs.chunk08350)) (.fork 8351 (.one 8351
    Outputs.chunk08351) (.one 8352 Outputs.chunk08352))))) (.fork 8435 (.fork 8431 (.fork 8354 (.fork 8353 (.one 8353
    Outputs.chunk08353) (.one 8354 Outputs.chunk08354)) (.fork 8430 (.one 8430 Outputs.chunk08430) (.one 8431
    Outputs.chunk08431))) (.fork 8433 (.fork 8432 (.one 8432 Outputs.chunk08432) (.one 8433 Outputs.chunk08433))
    (.fork 8434 (.one 8434 Outputs.chunk08434) (.one 8435 Outputs.chunk08435)))) (.fork 8439 (.fork 8437 (.fork 8436
    (.one 8436 Outputs.chunk08436) (.one 8437 Outputs.chunk08437)) (.fork 8438 (.one 8438 Outputs.chunk08438)
    (.one 8439 Outputs.chunk08439))) (.fork 8441 (.fork 8440 (.one 8440 Outputs.chunk08440) (.one 8441
    Outputs.chunk08441)) (.one 8442 Outputs.chunk08442)))))) (.fork 8698 (.fork 8682 (.fork 8673 (.fork 8446
    (.fork 8444 (.fork 8443 (.one 8443 Outputs.chunk08443) (.one 8444 Outputs.chunk08444)) (.fork 8445 (.one 8445
    Outputs.chunk08445) (.one 8446 Outputs.chunk08446))) (.fork 8448 (.fork 8447 (.one 8447 Outputs.chunk08447)
    (.one 8448 Outputs.chunk08448)) (.fork 8672 (.one 8672 Outputs.chunk08672) (.one 8673 Outputs.chunk08673))))
    (.fork 8677 (.fork 8675 (.fork 8674 (.one 8674 Outputs.chunk08674) (.one 8675 Outputs.chunk08675)) (.fork 8676
    (.one 8676 Outputs.chunk08676) (.one 8677 Outputs.chunk08677))) (.fork 8679 (.fork 8678 (.one 8678
    Outputs.chunk08678) (.one 8679 Outputs.chunk08679)) (.fork 8680 (.one 8680 Outputs.chunk08680) (.one 8682
    Outputs.chunk08682))))) (.fork 8690 (.fork 8686 (.fork 8684 (.fork 8683 (.one 8683 Outputs.chunk08683) (.one 8684
    Outputs.chunk08684)) (.fork 8685 (.one 8685 Outputs.chunk08685) (.one 8686 Outputs.chunk08686))) (.fork 8688
    (.fork 8687 (.one 8687 Outputs.chunk08687) (.one 8688 Outputs.chunk08688)) (.fork 8689 (.one 8689
    Outputs.chunk08689) (.one 8690 Outputs.chunk08690)))) (.fork 8694 (.fork 8692 (.fork 8691 (.one 8691
    Outputs.chunk08691) (.one 8692 Outputs.chunk08692)) (.fork 8693 (.one 8693 Outputs.chunk08693) (.one 8694
    Outputs.chunk08694))) (.fork 8696 (.fork 8695 (.one 8695 Outputs.chunk08695) (.one 8696 Outputs.chunk08696))
    (.fork 8697 (.one 8697 Outputs.chunk08697) (.one 8698 Outputs.chunk08698)))))) (.fork 8715 (.fork 8706
    (.fork 8702 (.fork 8700 (.fork 8699 (.one 8699 Outputs.chunk08699) (.one 8700 Outputs.chunk08700)) (.fork 8701
    (.one 8701 Outputs.chunk08701) (.one 8702 Outputs.chunk08702))) (.fork 8704 (.fork 8703 (.one 8703
    Outputs.chunk08703) (.one 8704 Outputs.chunk08704)) (.fork 8705 (.one 8705 Outputs.chunk08705) (.one 8706
    Outputs.chunk08706)))) (.fork 8711 (.fork 8708 (.fork 8707 (.one 8707 Outputs.chunk08707) (.one 8708
    Outputs.chunk08708)) (.fork 8710 (.one 8710 Outputs.chunk08710) (.one 8711 Outputs.chunk08711))) (.fork 8713
    (.fork 8712 (.one 8712 Outputs.chunk08712) (.one 8713 Outputs.chunk08713)) (.fork 8714 (.one 8714
    Outputs.chunk08714) (.one 8715 Outputs.chunk08715))))) (.fork 10198 (.fork 10194 (.fork 8717 (.fork 8716
    (.one 8716 Outputs.chunk08716) (.one 8717 Outputs.chunk08717)) (.fork 10193 (.one 10193 Outputs.chunk10193)
    (.one 10194 Outputs.chunk10194))) (.fork 10196 (.fork 10195 (.one 10195 Outputs.chunk10195) (.one 10196
    Outputs.chunk10196)) (.fork 10197 (.one 10197 Outputs.chunk10197) (.one 10198 Outputs.chunk10198)))) (.fork 10212
    (.fork 10200 (.fork 10199 (.one 10199 Outputs.chunk10199) (.one 10200 Outputs.chunk10200)) (.fork 10211
    (.one 10211 Outputs.chunk10211) (.one 10212 Outputs.chunk10212))) (.fork 10265 (.fork 10213 (.one 10213
    Outputs.chunk10213) (.one 10265 Outputs.chunk10265)) (.one 10267 Outputs.chunk10267))))))) (.fork 10741
    (.fork 10659 (.fork 10586 (.fork 10277 (.fork 10271 (.fork 10269 (.fork 10268 (.one 10268 Outputs.chunk10268)
    (.one 10269 Outputs.chunk10269)) (.fork 10270 (.one 10270 Outputs.chunk10270) (.one 10271 Outputs.chunk10271)))
    (.fork 10274 (.fork 10272 (.one 10272 Outputs.chunk10272) (.one 10274 Outputs.chunk10274)) (.fork 10275
    (.one 10275 Outputs.chunk10275) (.one 10277 Outputs.chunk10277)))) (.fork 10281 (.fork 10279 (.fork 10278
    (.one 10278 Outputs.chunk10278) (.one 10279 Outputs.chunk10279)) (.fork 10280 (.one 10280 Outputs.chunk10280)
    (.one 10281 Outputs.chunk10281))) (.fork 10584 (.fork 10583 (.one 10583 Outputs.chunk10583) (.one 10584
    Outputs.chunk10584)) (.fork 10585 (.one 10585 Outputs.chunk10585) (.one 10586 Outputs.chunk10586)))))
    (.fork 10635 (.fork 10631 (.fork 10598 (.fork 10597 (.one 10597 Outputs.chunk10597) (.one 10598
    Outputs.chunk10598)) (.fork 10599 (.one 10599 Outputs.chunk10599) (.one 10631 Outputs.chunk10631))) (.fork 10633
    (.fork 10632 (.one 10632 Outputs.chunk10632) (.one 10633 Outputs.chunk10633)) (.fork 10634 (.one 10634
    Outputs.chunk10634) (.one 10635 Outputs.chunk10635)))) (.fork 10646 (.fork 10644 (.fork 10636 (.one 10636
    Outputs.chunk10636) (.one 10644 Outputs.chunk10644)) (.fork 10645 (.one 10645 Outputs.chunk10645) (.one 10646
    Outputs.chunk10646))) (.fork 10648 (.fork 10647 (.one 10647 Outputs.chunk10647) (.one 10648 Outputs.chunk10648))
    (.fork 10649 (.one 10649 Outputs.chunk10649) (.one 10659 Outputs.chunk10659)))))) (.fork 10703 (.fork 10674
    (.fork 10663 (.fork 10661 (.fork 10660 (.one 10660 Outputs.chunk10660) (.one 10661 Outputs.chunk10661))
    (.fork 10662 (.one 10662 Outputs.chunk10662) (.one 10663 Outputs.chunk10663))) (.fork 10672 (.fork 10671
    (.one 10671 Outputs.chunk10671) (.one 10672 Outputs.chunk10672)) (.fork 10673 (.one 10673 Outputs.chunk10673)
    (.one 10674 Outputs.chunk10674)))) (.fork 10693 (.fork 10676 (.fork 10675 (.one 10675 Outputs.chunk10675)
    (.one 10676 Outputs.chunk10676)) (.fork 10692 (.one 10692 Outputs.chunk10692) (.one 10693 Outputs.chunk10693)))
    (.fork 10695 (.fork 10694 (.one 10694 Outputs.chunk10694) (.one 10695 Outputs.chunk10695)) (.fork 10696
    (.one 10696 Outputs.chunk10696) (.one 10703 Outputs.chunk10703))))) (.fork 10720 (.fork 10707 (.fork 10705
    (.fork 10704 (.one 10704 Outputs.chunk10704) (.one 10705 Outputs.chunk10705)) (.fork 10706 (.one 10706
    Outputs.chunk10706) (.one 10707 Outputs.chunk10707))) (.fork 10709 (.fork 10708 (.one 10708 Outputs.chunk10708)
    (.one 10709 Outputs.chunk10709)) (.fork 10719 (.one 10719 Outputs.chunk10719) (.one 10720 Outputs.chunk10720))))
    (.fork 10738 (.fork 10722 (.fork 10721 (.one 10721 Outputs.chunk10721) (.one 10722 Outputs.chunk10722))
    (.fork 10723 (.one 10723 Outputs.chunk10723) (.one 10738 Outputs.chunk10738))) (.fork 10740 (.fork 10739
    (.one 10739 Outputs.chunk10739) (.one 10740 Outputs.chunk10740)) (.one 10741 Outputs.chunk10741))))))
    (.fork 10793 (.fork 10777 (.fork 10769 (.fork 10753 (.fork 10751 (.fork 10742 (.one 10742 Outputs.chunk10742)
    (.one 10751 Outputs.chunk10751)) (.fork 10752 (.one 10752 Outputs.chunk10752) (.one 10753 Outputs.chunk10753)))
    (.fork 10755 (.fork 10754 (.one 10754 Outputs.chunk10754) (.one 10755 Outputs.chunk10755)) (.fork 10756
    (.one 10756 Outputs.chunk10756) (.one 10769 Outputs.chunk10769)))) (.fork 10773 (.fork 10771 (.fork 10770
    (.one 10770 Outputs.chunk10770) (.one 10771 Outputs.chunk10771)) (.fork 10772 (.one 10772 Outputs.chunk10772)
    (.one 10773 Outputs.chunk10773))) (.fork 10775 (.fork 10774 (.one 10774 Outputs.chunk10774) (.one 10775
    Outputs.chunk10775)) (.fork 10776 (.one 10776 Outputs.chunk10776) (.one 10777 Outputs.chunk10777)))))
    (.fork 10785 (.fork 10781 (.fork 10779 (.fork 10778 (.one 10778 Outputs.chunk10778) (.one 10779
    Outputs.chunk10779)) (.fork 10780 (.one 10780 Outputs.chunk10780) (.one 10781 Outputs.chunk10781))) (.fork 10783
    (.fork 10782 (.one 10782 Outputs.chunk10782) (.one 10783 Outputs.chunk10783)) (.fork 10784 (.one 10784
    Outputs.chunk10784) (.one 10785 Outputs.chunk10785)))) (.fork 10789 (.fork 10787 (.fork 10786 (.one 10786
    Outputs.chunk10786) (.one 10787 Outputs.chunk10787)) (.fork 10788 (.one 10788 Outputs.chunk10788) (.one 10789
    Outputs.chunk10789))) (.fork 10791 (.fork 10790 (.one 10790 Outputs.chunk10790) (.one 10791 Outputs.chunk10791))
    (.fork 10792 (.one 10792 Outputs.chunk10792) (.one 10793 Outputs.chunk10793)))))) (.fork 10809 (.fork 10801
    (.fork 10797 (.fork 10795 (.fork 10794 (.one 10794 Outputs.chunk10794) (.one 10795 Outputs.chunk10795))
    (.fork 10796 (.one 10796 Outputs.chunk10796) (.one 10797 Outputs.chunk10797))) (.fork 10799 (.fork 10798
    (.one 10798 Outputs.chunk10798) (.one 10799 Outputs.chunk10799)) (.fork 10800 (.one 10800 Outputs.chunk10800)
    (.one 10801 Outputs.chunk10801)))) (.fork 10805 (.fork 10803 (.fork 10802 (.one 10802 Outputs.chunk10802)
    (.one 10803 Outputs.chunk10803)) (.fork 10804 (.one 10804 Outputs.chunk10804) (.one 10805 Outputs.chunk10805)))
    (.fork 10807 (.fork 10806 (.one 10806 Outputs.chunk10806) (.one 10807 Outputs.chunk10807)) (.fork 10808
    (.one 10808 Outputs.chunk10808) (.one 10809 Outputs.chunk10809))))) (.fork 10817 (.fork 10813 (.fork 10811
    (.fork 10810 (.one 10810 Outputs.chunk10810) (.one 10811 Outputs.chunk10811)) (.fork 10812 (.one 10812
    Outputs.chunk10812) (.one 10813 Outputs.chunk10813))) (.fork 10815 (.fork 10814 (.one 10814 Outputs.chunk10814)
    (.one 10815 Outputs.chunk10815)) (.fork 10816 (.one 10816 Outputs.chunk10816) (.one 10817 Outputs.chunk10817))))
    (.fork 10821 (.fork 10819 (.fork 10818 (.one 10818 Outputs.chunk10818) (.one 10819 Outputs.chunk10819))
    (.fork 10820 (.one 10820 Outputs.chunk10820) (.one 10821 Outputs.chunk10821))) (.fork 10823 (.fork 10822
    (.one 10822 Outputs.chunk10822) (.one 10823 Outputs.chunk10823)) (.one 10824 Outputs.chunk10824))))))))
  cstart := ChunkTree.get (.fork 98 (.fork 94 (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 94
    CopyStarts.chunk00094)) (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 98 CopyStarts.chunk00098))) (.fork 100
    (.fork 99 (.one 99 CopyStarts.chunk00099) (.one 100 CopyStarts.chunk00100)) (.fork 101 (.one 101
    CopyStarts.chunk00101) (.one 102 CopyStarts.chunk00102))))
  copy := ChunkTree.get (.fork 727 (.fork 595 (.fork 593 (.fork 592 (.fork 591 (.one 591 Copies.chunk00591) (.one 592
    Copies.chunk00592)) (.one 593 Copies.chunk00593)) (.fork 594 (.one 594 Copies.chunk00594) (.one 595
    Copies.chunk00595))) (.fork 597 (.fork 596 (.one 596 Copies.chunk00596) (.one 597 Copies.chunk00597)) (.fork 726
    (.one 726 Copies.chunk00726) (.one 727 Copies.chunk00727)))) (.fork 749 (.fork 730 (.fork 729 (.fork 728
    (.one 728 Copies.chunk00728) (.one 729 Copies.chunk00729)) (.one 730 Copies.chunk00730)) (.fork 746 (.one 746
    Copies.chunk00746) (.one 749 Copies.chunk00749))) (.fork 751 (.fork 750 (.one 750 Copies.chunk00750) (.one 751
    Copies.chunk00751)) (.fork 752 (.one 752 Copies.chunk00752) (.one 754 Copies.chunk00754)))))
  label := ChunkTree.get (.one 33 Labels.chunk00033)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 207872 to 207879. -/
theorem rows000 : run test 207872 8 = true := by decide +kernel
/-- Rows 207880 to 207887. -/
theorem rows001 : run test 207880 8 = true := by decide +kernel
/-- Rows 207888 to 207895. -/
theorem rows002 : run test 207888 8 = true := by decide +kernel
/-- Rows 207896 to 207903. -/
theorem rows003 : run test 207896 8 = true := by decide +kernel
/-- Rows 207904 to 207911. -/
theorem rows004 : run test 207904 8 = true := by decide +kernel
/-- Rows 207912 to 207919. -/
theorem rows005 : run test 207912 8 = true := by decide +kernel
/-- Rows 207920 to 207927. -/
theorem rows006 : run test 207920 8 = true := by decide +kernel
/-- Rows 207928 to 207935. -/
theorem rows007 : run test 207928 8 = true := by decide +kernel
/-- Rows 207936 to 207943. -/
theorem rows008 : run test 207936 8 = true := by decide +kernel
/-- Rows 207944 to 207951. -/
theorem rows009 : run test 207944 8 = true := by decide +kernel
/-- Rows 207952 to 207959. -/
theorem rows010 : run test 207952 8 = true := by decide +kernel
/-- Rows 207960 to 207967. -/
theorem rows011 : run test 207960 8 = true := by decide +kernel
/-- Rows 207968 to 207975. -/
theorem rows012 : run test 207968 8 = true := by decide +kernel
/-- Rows 207976 to 207983. -/
theorem rows013 : run test 207976 8 = true := by decide +kernel
/-- Rows 207984 to 207991. -/
theorem rows014 : run test 207984 8 = true := by decide +kernel
/-- Rows 207992 to 207999. -/
theorem rows015 : run test 207992 8 = true := by decide +kernel
/-- Rows 208000 to 208007. -/
theorem rows016 : run test 208000 8 = true := by decide +kernel
/-- Rows 208008 to 208015. -/
theorem rows017 : run test 208008 8 = true := by decide +kernel
/-- Rows 208016 to 208023. -/
theorem rows018 : run test 208016 8 = true := by decide +kernel
/-- Rows 208024 to 208031. -/
theorem rows019 : run test 208024 8 = true := by decide +kernel
/-- Rows 208032 to 208039. -/
theorem rows020 : run test 208032 8 = true := by decide +kernel
/-- Rows 208040 to 208047. -/
theorem rows021 : run test 208040 8 = true := by decide +kernel
/-- Rows 208048 to 208055. -/
theorem rows022 : run test 208048 8 = true := by decide +kernel
/-- Rows 208056 to 208063. -/
theorem rows023 : run test 208056 8 = true := by decide +kernel
/-- Rows 208064 to 208071. -/
theorem rows024 : run test 208064 8 = true := by decide +kernel
/-- Rows 208072 to 208079. -/
theorem rows025 : run test 208072 8 = true := by decide +kernel
/-- Rows 208080 to 208087. -/
theorem rows026 : run test 208080 8 = true := by decide +kernel
/-- Rows 208088 to 208095. -/
theorem rows027 : run test 208088 8 = true := by decide +kernel
/-- Rows 208096 to 208103. -/
theorem rows028 : run test 208096 8 = true := by decide +kernel
/-- Rows 208104 to 208111. -/
theorem rows029 : run test 208104 8 = true := by decide +kernel
/-- Rows 208112 to 208119. -/
theorem rows030 : run test 208112 8 = true := by decide +kernel
/-- Rows 208120 to 208127. -/
theorem rows031 : run test 208120 8 = true := by decide +kernel
/-- Rows 208128 to 208135. -/
theorem rows032 : run test 208128 8 = true := by decide +kernel
/-- Rows 208136 to 208143. -/
theorem rows033 : run test 208136 8 = true := by decide +kernel
/-- Rows 208144 to 208151. -/
theorem rows034 : run test 208144 8 = true := by decide +kernel
/-- Rows 208152 to 208159. -/
theorem rows035 : run test 208152 8 = true := by decide +kernel
/-- Rows 208160 to 208167. -/
theorem rows036 : run test 208160 8 = true := by decide +kernel
/-- Rows 208168 to 208175. -/
theorem rows037 : run test 208168 8 = true := by decide +kernel
/-- Rows 208176 to 208183. -/
theorem rows038 : run test 208176 8 = true := by decide +kernel
/-- Rows 208184 to 208191. -/
theorem rows039 : run test 208184 8 = true := by decide +kernel
/-- Rows 208192 to 208199. -/
theorem rows040 : run test 208192 8 = true := by decide +kernel
/-- Rows 208200 to 208207. -/
theorem rows041 : run test 208200 8 = true := by decide +kernel
/-- Rows 208208 to 208215. -/
theorem rows042 : run test 208208 8 = true := by decide +kernel
/-- Rows 208216 to 208223. -/
theorem rows043 : run test 208216 8 = true := by decide +kernel
/-- Rows 208224 to 208231. -/
theorem rows044 : run test 208224 8 = true := by decide +kernel
/-- Rows 208232 to 208239. -/
theorem rows045 : run test 208232 8 = true := by decide +kernel
/-- Rows 208240 to 208247. -/
theorem rows046 : run test 208240 8 = true := by decide +kernel
/-- Rows 208248 to 208255. -/
theorem rows047 : run test 208248 8 = true := by decide +kernel
/-- Rows 208256 to 208263. -/
theorem rows048 : run test 208256 8 = true := by decide +kernel
/-- Rows 208264 to 208271. -/
theorem rows049 : run test 208264 8 = true := by decide +kernel
/-- Rows 208272 to 208279. -/
theorem rows050 : run test 208272 8 = true := by decide +kernel
/-- Rows 208280 to 208287. -/
theorem rows051 : run test 208280 8 = true := by decide +kernel
/-- Rows 208288 to 208295. -/
theorem rows052 : run test 208288 8 = true := by decide +kernel
/-- Rows 208296 to 208303. -/
theorem rows053 : run test 208296 8 = true := by decide +kernel
/-- Rows 208304 to 208311. -/
theorem rows054 : run test 208304 8 = true := by decide +kernel
/-- Rows 208312 to 208319. -/
theorem rows055 : run test 208312 8 = true := by decide +kernel
/-- Rows 208320 to 208327. -/
theorem rows056 : run test 208320 8 = true := by decide +kernel
/-- Rows 208328 to 208335. -/
theorem rows057 : run test 208328 8 = true := by decide +kernel
/-- Rows 208336 to 208343. -/
theorem rows058 : run test 208336 8 = true := by decide +kernel
/-- Rows 208344 to 208351. -/
theorem rows059 : run test 208344 8 = true := by decide +kernel
/-- Rows 208352 to 208359. -/
theorem rows060 : run test 208352 8 = true := by decide +kernel
/-- Rows 208360 to 208367. -/
theorem rows061 : run test 208360 8 = true := by decide +kernel
/-- Rows 208368 to 208375. -/
theorem rows062 : run test 208368 8 = true := by decide +kernel
/-- Rows 208376 to 208383. -/
theorem rows063 : run test 208376 8 = true := by decide +kernel
/-- Rows 208384 to 208391. -/
theorem rows064 : run test 208384 8 = true := by decide +kernel
/-- Rows 208392 to 208399. -/
theorem rows065 : run test 208392 8 = true := by decide +kernel
/-- Rows 208400 to 208407. -/
theorem rows066 : run test 208400 8 = true := by decide +kernel
/-- Rows 208408 to 208415. -/
theorem rows067 : run test 208408 8 = true := by decide +kernel
/-- Rows 208416 to 208423. -/
theorem rows068 : run test 208416 8 = true := by decide +kernel
/-- Rows 208424 to 208431. -/
theorem rows069 : run test 208424 8 = true := by decide +kernel
/-- Rows 208432 to 208439. -/
theorem rows070 : run test 208432 8 = true := by decide +kernel
/-- Rows 208440 to 208447. -/
theorem rows071 : run test 208440 8 = true := by decide +kernel
/-- Rows 208448 to 208455. -/
theorem rows072 : run test 208448 8 = true := by decide +kernel
/-- Rows 208456 to 208463. -/
theorem rows073 : run test 208456 8 = true := by decide +kernel
/-- Rows 208464 to 208471. -/
theorem rows074 : run test 208464 8 = true := by decide +kernel
/-- Rows 208472 to 208479. -/
theorem rows075 : run test 208472 8 = true := by decide +kernel
/-- Rows 208480 to 208487. -/
theorem rows076 : run test 208480 8 = true := by decide +kernel
/-- Rows 208488 to 208495. -/
theorem rows077 : run test 208488 8 = true := by decide +kernel
/-- Rows 208496 to 208503. -/
theorem rows078 : run test 208496 8 = true := by decide +kernel
/-- Rows 208504 to 208511. -/
theorem rows079 : run test 208504 8 = true := by decide +kernel
/-- Rows 208512 to 208519. -/
theorem rows080 : run test 208512 8 = true := by decide +kernel
/-- Rows 208520 to 208527. -/
theorem rows081 : run test 208520 8 = true := by decide +kernel
/-- Rows 208528 to 208535. -/
theorem rows082 : run test 208528 8 = true := by decide +kernel
/-- Rows 208536 to 208543. -/
theorem rows083 : run test 208536 8 = true := by decide +kernel
/-- Rows 208544 to 208551. -/
theorem rows084 : run test 208544 8 = true := by decide +kernel
/-- Rows 208552 to 208559. -/
theorem rows085 : run test 208552 8 = true := by decide +kernel
/-- Rows 208560 to 208567. -/
theorem rows086 : run test 208560 8 = true := by decide +kernel
/-- Rows 208568 to 208575. -/
theorem rows087 : run test 208568 8 = true := by decide +kernel
/-- Rows 208576 to 208583. -/
theorem rows088 : run test 208576 8 = true := by decide +kernel
/-- Rows 208584 to 208591. -/
theorem rows089 : run test 208584 8 = true := by decide +kernel
/-- Rows 208592 to 208599. -/
theorem rows090 : run test 208592 8 = true := by decide +kernel
/-- Rows 208600 to 208607. -/
theorem rows091 : run test 208600 8 = true := by decide +kernel
/-- Rows 208608 to 208615. -/
theorem rows092 : run test 208608 8 = true := by decide +kernel
/-- Rows 208616 to 208623. -/
theorem rows093 : run test 208616 8 = true := by decide +kernel
/-- Rows 208624 to 208631. -/
theorem rows094 : run test 208624 8 = true := by decide +kernel
/-- Rows 208632 to 208639. -/
theorem rows095 : run test 208632 8 = true := by decide +kernel
/-- Rows 208640 to 208647. -/
theorem rows096 : run test 208640 8 = true := by decide +kernel
/-- Rows 208648 to 208655. -/
theorem rows097 : run test 208648 8 = true := by decide +kernel
/-- Rows 208656 to 208663. -/
theorem rows098 : run test 208656 8 = true := by decide +kernel
/-- Rows 208664 to 208671. -/
theorem rows099 : run test 208664 8 = true := by decide +kernel
/-- Rows 208672 to 208679. -/
theorem rows100 : run test 208672 8 = true := by decide +kernel
/-- Rows 208680 to 208687. -/
theorem rows101 : run test 208680 8 = true := by decide +kernel
/-- Rows 208688 to 208695. -/
theorem rows102 : run test 208688 8 = true := by decide +kernel
/-- Rows 208696 to 208703. -/
theorem rows103 : run test 208696 8 = true := by decide +kernel
/-- Rows 208704 to 208711. -/
theorem rows104 : run test 208704 8 = true := by decide +kernel
/-- Rows 208712 to 208719. -/
theorem rows105 : run test 208712 8 = true := by decide +kernel
/-- Rows 208720 to 208727. -/
theorem rows106 : run test 208720 8 = true := by decide +kernel
/-- Rows 208728 to 208735. -/
theorem rows107 : run test 208728 8 = true := by decide +kernel
/-- Rows 208736 to 208743. -/
theorem rows108 : run test 208736 8 = true := by decide +kernel
/-- Rows 208744 to 208751. -/
theorem rows109 : run test 208744 8 = true := by decide +kernel
/-- Rows 208752 to 208759. -/
theorem rows110 : run test 208752 8 = true := by decide +kernel
/-- Rows 208760 to 208767. -/
theorem rows111 : run test 208760 8 = true := by decide +kernel
/-- Rows 208768 to 208775. -/
theorem rows112 : run test 208768 8 = true := by decide +kernel
/-- Rows 208776 to 208783. -/
theorem rows113 : run test 208776 8 = true := by decide +kernel
/-- Rows 208784 to 208791. -/
theorem rows114 : run test 208784 8 = true := by decide +kernel
/-- Rows 208792 to 208799. -/
theorem rows115 : run test 208792 8 = true := by decide +kernel
/-- Rows 208800 to 208807. -/
theorem rows116 : run test 208800 8 = true := by decide +kernel
/-- Rows 208808 to 208815. -/
theorem rows117 : run test 208808 8 = true := by decide +kernel
/-- Rows 208816 to 208823. -/
theorem rows118 : run test 208816 8 = true := by decide +kernel
/-- Rows 208824 to 208831. -/
theorem rows119 : run test 208824 8 = true := by decide +kernel
/-- Rows 208832 to 208839. -/
theorem rows120 : run test 208832 8 = true := by decide +kernel
/-- Rows 208840 to 208847. -/
theorem rows121 : run test 208840 8 = true := by decide +kernel
/-- Rows 208848 to 208855. -/
theorem rows122 : run test 208848 8 = true := by decide +kernel
/-- Rows 208856 to 208863. -/
theorem rows123 : run test 208856 8 = true := by decide +kernel
/-- Rows 208864 to 208871. -/
theorem rows124 : run test 208864 8 = true := by decide +kernel
/-- Rows 208872 to 208879. -/
theorem rows125 : run test 208872 8 = true := by decide +kernel
/-- Rows 208880 to 208887. -/
theorem rows126 : run test 208880 8 = true := by decide +kernel
/-- Rows 208888 to 208895. -/
theorem rows127 : run test 208888 8 = true := by decide +kernel

/-- Rows 207872 to 207999 pass. -/
theorem upto0016 : Upto test 207872 128 :=
  Upto.nil (p := test) (a := 207872) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 207872 to 208127 pass. -/
theorem upto0032 : Upto test 207872 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 207872 to 208255 pass. -/
theorem upto0048 : Upto test 207872 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 207872 to 208383 pass. -/
theorem upto0064 : Upto test 207872 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 207872 to 208511 pass. -/
theorem upto0080 : Upto test 207872 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 207872 to 208639 pass. -/
theorem upto0096 : Upto test 207872 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 207872 to 208767 pass. -/
theorem upto0112 : Upto test 207872 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 207872 to 208895 pass. -/
theorem rows : Upto test 207872 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part203
