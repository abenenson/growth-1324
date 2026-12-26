import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part139

/-! Rows 210944 to 211967 of the row test, window 206 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part206` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part206
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[687,688,784,786,790,792,793,794,795,798,799,800,802,805,806,807,814,
    815,820,821,822,823,824,825,826,827],[206],[85,86,98,99,100,101,102,103],[9338,9339,9341,9342,9344,9345,9348,9349,
    10579,10580,10581,10582,10583,10584,10585,10586,10597,10598,10599,10629,10630,10631,10632,10633,10634,10635,10636,
    10642,10643,10644,10645,10646,10647,10648,10649,10656,10657,10658,10659,10660,10661,10662,10663,10669,10670,10671,
    10672,10673,10674,10675,10676,10689,10690,10691,10692,10693,10694,10695,10696,10702,10703,10704,10705,10706,10707,
    10708,10709,10716,10717,10718,10719,10720,10721,10722,10735,10736,10737,10738,10739,10740,10741,10742,10749,10750,
    10751,10752,10753,10754,10755,10781,10782,10783,10784,10785,10786,10787,10788,10789,10790,10791,10792,10793,10794,
    10795,10796,10797,10798,10799,10800,10801,10802,10803,10804,10805,10806,10807,10808,10809,10810,10811,10812,10813,
    10814,10815,10816,10817,10818,10819,10820,10821,10822,10823,10824,10856,10858,10860,10862,10865,10867,10869,10871,
    10873,10875,10876,10877,10878,10879,10880,10881,10882,10883,10884,10885,10886,10887,10888,10889,10890,10891,10892,
    10893,10894,10895,10896,10897,10898,10899,10900,10901,10902,10903,10904],[85,86,98,99,100,101,103],[626,628,629,
    630,631,746,749,750,751,752,753,754,755,760,761,762],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 802 (.fork 793 (.fork 786 (.fork 688 (.fork 687 (.one 687 Edges.chunk00687) (.one 688
    Edges.chunk00688)) (.fork 784 (.one 784 Edges.chunk00784) (.one 786 Edges.chunk00786))) (.fork 792 (.fork 790
    (.one 790 Edges.chunk00790) (.one 792 Edges.chunk00792)) (.one 793 Edges.chunk00793))) (.fork 798 (.fork 795
    (.fork 794 (.one 794 Edges.chunk00794) (.one 795 Edges.chunk00795)) (.one 798 Edges.chunk00798)) (.fork 800
    (.fork 799 (.one 799 Edges.chunk00799) (.one 800 Edges.chunk00800)) (.one 802 Edges.chunk00802)))) (.fork 821
    (.fork 814 (.fork 806 (.fork 805 (.one 805 Edges.chunk00805) (.one 806 Edges.chunk00806)) (.fork 807 (.one 807
    Edges.chunk00807) (.one 814 Edges.chunk00814))) (.fork 820 (.fork 815 (.one 815 Edges.chunk00815) (.one 820
    Edges.chunk00820)) (.one 821 Edges.chunk00821))) (.fork 824 (.fork 823 (.fork 822 (.one 822 Edges.chunk00822)
    (.one 823 Edges.chunk00823)) (.one 824 Edges.chunk00824)) (.fork 826 (.fork 825 (.one 825 Edges.chunk00825)
    (.one 826 Edges.chunk00826)) (.one 827 Edges.chunk00827)))))
  gauge := ChunkTree.get (.one 206 Gauges.chunk00206)
  start := ChunkTree.get (.fork 99 (.fork 86 (.fork 85 (.one 85 OutputStarts.chunk00085) (.one 86
    OutputStarts.chunk00086)) (.fork 98 (.one 98 OutputStarts.chunk00098) (.one 99 OutputStarts.chunk00099)))
    (.fork 101 (.fork 100 (.one 100 OutputStarts.chunk00100) (.one 101 OutputStarts.chunk00101)) (.fork 102 (.one 102
    OutputStarts.chunk00102) (.one 103 OutputStarts.chunk00103))))
  out := ChunkTree.get (.fork 10752 (.fork 10663 (.fork 10631 (.fork 10581 (.fork 9345 (.fork 9341 (.fork 9339
    (.fork 9338 (.one 9338 Outputs.chunk09338) (.one 9339 Outputs.chunk09339)) (.one 9341 Outputs.chunk09341))
    (.fork 9344 (.fork 9342 (.one 9342 Outputs.chunk09342) (.one 9344 Outputs.chunk09344)) (.one 9345
    Outputs.chunk09345))) (.fork 10579 (.fork 9349 (.fork 9348 (.one 9348 Outputs.chunk09348) (.one 9349
    Outputs.chunk09349)) (.one 10579 Outputs.chunk10579)) (.fork 10580 (.one 10580 Outputs.chunk10580) (.one 10581
    Outputs.chunk10581)))) (.fork 10597 (.fork 10584 (.fork 10583 (.fork 10582 (.one 10582 Outputs.chunk10582)
    (.one 10583 Outputs.chunk10583)) (.one 10584 Outputs.chunk10584)) (.fork 10586 (.fork 10585 (.one 10585
    Outputs.chunk10585) (.one 10586 Outputs.chunk10586)) (.one 10597 Outputs.chunk10597))) (.fork 10629 (.fork 10599
    (.fork 10598 (.one 10598 Outputs.chunk10598) (.one 10599 Outputs.chunk10599)) (.one 10629 Outputs.chunk10629))
    (.fork 10630 (.one 10630 Outputs.chunk10630) (.one 10631 Outputs.chunk10631))))) (.fork 10647 (.fork 10642
    (.fork 10634 (.fork 10633 (.fork 10632 (.one 10632 Outputs.chunk10632) (.one 10633 Outputs.chunk10633))
    (.one 10634 Outputs.chunk10634)) (.fork 10636 (.fork 10635 (.one 10635 Outputs.chunk10635) (.one 10636
    Outputs.chunk10636)) (.one 10642 Outputs.chunk10642))) (.fork 10645 (.fork 10644 (.fork 10643 (.one 10643
    Outputs.chunk10643) (.one 10644 Outputs.chunk10644)) (.one 10645 Outputs.chunk10645)) (.fork 10646 (.one 10646
    Outputs.chunk10646) (.one 10647 Outputs.chunk10647)))) (.fork 10658 (.fork 10656 (.fork 10649 (.fork 10648
    (.one 10648 Outputs.chunk10648) (.one 10649 Outputs.chunk10649)) (.one 10656 Outputs.chunk10656)) (.fork 10657
    (.one 10657 Outputs.chunk10657) (.one 10658 Outputs.chunk10658))) (.fork 10661 (.fork 10660 (.fork 10659
    (.one 10659 Outputs.chunk10659) (.one 10660 Outputs.chunk10660)) (.one 10661 Outputs.chunk10661)) (.fork 10662
    (.one 10662 Outputs.chunk10662) (.one 10663 Outputs.chunk10663)))))) (.fork 10707 (.fork 10691 (.fork 10674
    (.fork 10671 (.fork 10670 (.fork 10669 (.one 10669 Outputs.chunk10669) (.one 10670 Outputs.chunk10670))
    (.one 10671 Outputs.chunk10671)) (.fork 10673 (.fork 10672 (.one 10672 Outputs.chunk10672) (.one 10673
    Outputs.chunk10673)) (.one 10674 Outputs.chunk10674))) (.fork 10689 (.fork 10676 (.fork 10675 (.one 10675
    Outputs.chunk10675) (.one 10676 Outputs.chunk10676)) (.one 10689 Outputs.chunk10689)) (.fork 10690 (.one 10690
    Outputs.chunk10690) (.one 10691 Outputs.chunk10691)))) (.fork 10702 (.fork 10694 (.fork 10693 (.fork 10692
    (.one 10692 Outputs.chunk10692) (.one 10693 Outputs.chunk10693)) (.one 10694 Outputs.chunk10694)) (.fork 10696
    (.fork 10695 (.one 10695 Outputs.chunk10695) (.one 10696 Outputs.chunk10696)) (.one 10702 Outputs.chunk10702)))
    (.fork 10705 (.fork 10704 (.fork 10703 (.one 10703 Outputs.chunk10703) (.one 10704 Outputs.chunk10704))
    (.one 10705 Outputs.chunk10705)) (.fork 10706 (.one 10706 Outputs.chunk10706) (.one 10707 Outputs.chunk10707)))))
    (.fork 10736 (.fork 10719 (.fork 10716 (.fork 10709 (.fork 10708 (.one 10708 Outputs.chunk10708) (.one 10709
    Outputs.chunk10709)) (.one 10716 Outputs.chunk10716)) (.fork 10718 (.fork 10717 (.one 10717 Outputs.chunk10717)
    (.one 10718 Outputs.chunk10718)) (.one 10719 Outputs.chunk10719))) (.fork 10722 (.fork 10721 (.fork 10720
    (.one 10720 Outputs.chunk10720) (.one 10721 Outputs.chunk10721)) (.one 10722 Outputs.chunk10722)) (.fork 10735
    (.one 10735 Outputs.chunk10735) (.one 10736 Outputs.chunk10736)))) (.fork 10741 (.fork 10739 (.fork 10738
    (.fork 10737 (.one 10737 Outputs.chunk10737) (.one 10738 Outputs.chunk10738)) (.one 10739 Outputs.chunk10739))
    (.fork 10740 (.one 10740 Outputs.chunk10740) (.one 10741 Outputs.chunk10741))) (.fork 10750 (.fork 10749
    (.fork 10742 (.one 10742 Outputs.chunk10742) (.one 10749 Outputs.chunk10749)) (.one 10750 Outputs.chunk10750))
    (.fork 10751 (.one 10751 Outputs.chunk10751) (.one 10752 Outputs.chunk10752))))))) (.fork 10820 (.fork 10799
    (.fork 10788 (.fork 10783 (.fork 10755 (.fork 10754 (.fork 10753 (.one 10753 Outputs.chunk10753) (.one 10754
    Outputs.chunk10754)) (.one 10755 Outputs.chunk10755)) (.fork 10782 (.fork 10781 (.one 10781 Outputs.chunk10781)
    (.one 10782 Outputs.chunk10782)) (.one 10783 Outputs.chunk10783))) (.fork 10786 (.fork 10785 (.fork 10784
    (.one 10784 Outputs.chunk10784) (.one 10785 Outputs.chunk10785)) (.one 10786 Outputs.chunk10786)) (.fork 10787
    (.one 10787 Outputs.chunk10787) (.one 10788 Outputs.chunk10788)))) (.fork 10794 (.fork 10791 (.fork 10790
    (.fork 10789 (.one 10789 Outputs.chunk10789) (.one 10790 Outputs.chunk10790)) (.one 10791 Outputs.chunk10791))
    (.fork 10793 (.fork 10792 (.one 10792 Outputs.chunk10792) (.one 10793 Outputs.chunk10793)) (.one 10794
    Outputs.chunk10794))) (.fork 10797 (.fork 10796 (.fork 10795 (.one 10795 Outputs.chunk10795) (.one 10796
    Outputs.chunk10796)) (.one 10797 Outputs.chunk10797)) (.fork 10798 (.one 10798 Outputs.chunk10798) (.one 10799
    Outputs.chunk10799))))) (.fork 10810 (.fork 10805 (.fork 10802 (.fork 10801 (.fork 10800 (.one 10800
    Outputs.chunk10800) (.one 10801 Outputs.chunk10801)) (.one 10802 Outputs.chunk10802)) (.fork 10804 (.fork 10803
    (.one 10803 Outputs.chunk10803) (.one 10804 Outputs.chunk10804)) (.one 10805 Outputs.chunk10805))) (.fork 10808
    (.fork 10807 (.fork 10806 (.one 10806 Outputs.chunk10806) (.one 10807 Outputs.chunk10807)) (.one 10808
    Outputs.chunk10808)) (.fork 10809 (.one 10809 Outputs.chunk10809) (.one 10810 Outputs.chunk10810)))) (.fork 10815
    (.fork 10813 (.fork 10812 (.fork 10811 (.one 10811 Outputs.chunk10811) (.one 10812 Outputs.chunk10812))
    (.one 10813 Outputs.chunk10813)) (.fork 10814 (.one 10814 Outputs.chunk10814) (.one 10815 Outputs.chunk10815)))
    (.fork 10818 (.fork 10817 (.fork 10816 (.one 10816 Outputs.chunk10816) (.one 10817 Outputs.chunk10817))
    (.one 10818 Outputs.chunk10818)) (.fork 10819 (.one 10819 Outputs.chunk10819) (.one 10820
    Outputs.chunk10820)))))) (.fork 10883 (.fork 10869 (.fork 10858 (.fork 10823 (.fork 10822 (.fork 10821
    (.one 10821 Outputs.chunk10821) (.one 10822 Outputs.chunk10822)) (.one 10823 Outputs.chunk10823)) (.fork 10856
    (.fork 10824 (.one 10824 Outputs.chunk10824) (.one 10856 Outputs.chunk10856)) (.one 10858 Outputs.chunk10858)))
    (.fork 10865 (.fork 10862 (.fork 10860 (.one 10860 Outputs.chunk10860) (.one 10862 Outputs.chunk10862))
    (.one 10865 Outputs.chunk10865)) (.fork 10867 (.one 10867 Outputs.chunk10867) (.one 10869 Outputs.chunk10869))))
    (.fork 10878 (.fork 10875 (.fork 10873 (.fork 10871 (.one 10871 Outputs.chunk10871) (.one 10873
    Outputs.chunk10873)) (.one 10875 Outputs.chunk10875)) (.fork 10877 (.fork 10876 (.one 10876 Outputs.chunk10876)
    (.one 10877 Outputs.chunk10877)) (.one 10878 Outputs.chunk10878))) (.fork 10881 (.fork 10880 (.fork 10879
    (.one 10879 Outputs.chunk10879) (.one 10880 Outputs.chunk10880)) (.one 10881 Outputs.chunk10881)) (.fork 10882
    (.one 10882 Outputs.chunk10882) (.one 10883 Outputs.chunk10883))))) (.fork 10894 (.fork 10889 (.fork 10886
    (.fork 10885 (.fork 10884 (.one 10884 Outputs.chunk10884) (.one 10885 Outputs.chunk10885)) (.one 10886
    Outputs.chunk10886)) (.fork 10888 (.fork 10887 (.one 10887 Outputs.chunk10887) (.one 10888 Outputs.chunk10888))
    (.one 10889 Outputs.chunk10889))) (.fork 10892 (.fork 10891 (.fork 10890 (.one 10890 Outputs.chunk10890)
    (.one 10891 Outputs.chunk10891)) (.one 10892 Outputs.chunk10892)) (.fork 10893 (.one 10893 Outputs.chunk10893)
    (.one 10894 Outputs.chunk10894)))) (.fork 10899 (.fork 10897 (.fork 10896 (.fork 10895 (.one 10895
    Outputs.chunk10895) (.one 10896 Outputs.chunk10896)) (.one 10897 Outputs.chunk10897)) (.fork 10898 (.one 10898
    Outputs.chunk10898) (.one 10899 Outputs.chunk10899))) (.fork 10902 (.fork 10901 (.fork 10900 (.one 10900
    Outputs.chunk10900) (.one 10901 Outputs.chunk10901)) (.one 10902 Outputs.chunk10902)) (.fork 10903 (.one 10903
    Outputs.chunk10903) (.one 10904 Outputs.chunk10904))))))))
  cstart := ChunkTree.get (.fork 99 (.fork 86 (.fork 85 (.one 85 CopyStarts.chunk00085) (.one 86
    CopyStarts.chunk00086)) (.fork 98 (.one 98 CopyStarts.chunk00098) (.one 99 CopyStarts.chunk00099))) (.fork 101
    (.fork 100 (.one 100 CopyStarts.chunk00100) (.one 101 CopyStarts.chunk00101)) (.one 103 CopyStarts.chunk00103)))
  copy := ChunkTree.get (.fork 750 (.fork 630 (.fork 628 (.fork 626 (.one 626 Copies.chunk00626) (.one 628
    Copies.chunk00628)) (.fork 629 (.one 629 Copies.chunk00629) (.one 630 Copies.chunk00630))) (.fork 746 (.fork 631
    (.one 631 Copies.chunk00631) (.one 746 Copies.chunk00746)) (.fork 749 (.one 749 Copies.chunk00749) (.one 750
    Copies.chunk00750)))) (.fork 754 (.fork 752 (.fork 751 (.one 751 Copies.chunk00751) (.one 752 Copies.chunk00752))
    (.fork 753 (.one 753 Copies.chunk00753) (.one 754 Copies.chunk00754))) (.fork 760 (.fork 755 (.one 755
    Copies.chunk00755) (.one 760 Copies.chunk00760)) (.fork 761 (.one 761 Copies.chunk00761) (.one 762
    Copies.chunk00762)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 210944 to 210951. -/
theorem rows000 : run test 210944 8 = true := by decide +kernel
/-- Rows 210952 to 210959. -/
theorem rows001 : run test 210952 8 = true := by decide +kernel
/-- Rows 210960 to 210967. -/
theorem rows002 : run test 210960 8 = true := by decide +kernel
/-- Rows 210968 to 210975. -/
theorem rows003 : run test 210968 8 = true := by decide +kernel
/-- Rows 210976 to 210983. -/
theorem rows004 : run test 210976 8 = true := by decide +kernel
/-- Rows 210984 to 210991. -/
theorem rows005 : run test 210984 8 = true := by decide +kernel
/-- Rows 210992 to 210999. -/
theorem rows006 : run test 210992 8 = true := by decide +kernel
/-- Rows 211000 to 211007. -/
theorem rows007 : run test 211000 8 = true := by decide +kernel
/-- Rows 211008 to 211015. -/
theorem rows008 : run test 211008 8 = true := by decide +kernel
/-- Rows 211016 to 211023. -/
theorem rows009 : run test 211016 8 = true := by decide +kernel
/-- Rows 211024 to 211031. -/
theorem rows010 : run test 211024 8 = true := by decide +kernel
/-- Rows 211032 to 211039. -/
theorem rows011 : run test 211032 8 = true := by decide +kernel
/-- Rows 211040 to 211047. -/
theorem rows012 : run test 211040 8 = true := by decide +kernel
/-- Rows 211048 to 211055. -/
theorem rows013 : run test 211048 8 = true := by decide +kernel
/-- Rows 211056 to 211063. -/
theorem rows014 : run test 211056 8 = true := by decide +kernel
/-- Rows 211064 to 211071. -/
theorem rows015 : run test 211064 8 = true := by decide +kernel
/-- Rows 211072 to 211079. -/
theorem rows016 : run test 211072 8 = true := by decide +kernel
/-- Rows 211080 to 211087. -/
theorem rows017 : run test 211080 8 = true := by decide +kernel
/-- Rows 211088 to 211095. -/
theorem rows018 : run test 211088 8 = true := by decide +kernel
/-- Rows 211096 to 211103. -/
theorem rows019 : run test 211096 8 = true := by decide +kernel
/-- Rows 211104 to 211111. -/
theorem rows020 : run test 211104 8 = true := by decide +kernel
/-- Rows 211112 to 211119. -/
theorem rows021 : run test 211112 8 = true := by decide +kernel
/-- Rows 211120 to 211127. -/
theorem rows022 : run test 211120 8 = true := by decide +kernel
/-- Rows 211128 to 211135. -/
theorem rows023 : run test 211128 8 = true := by decide +kernel
/-- Rows 211136 to 211143. -/
theorem rows024 : run test 211136 8 = true := by decide +kernel
/-- Rows 211144 to 211151. -/
theorem rows025 : run test 211144 8 = true := by decide +kernel
/-- Rows 211152 to 211159. -/
theorem rows026 : run test 211152 8 = true := by decide +kernel
/-- Rows 211160 to 211167. -/
theorem rows027 : run test 211160 8 = true := by decide +kernel
/-- Rows 211168 to 211175. -/
theorem rows028 : run test 211168 8 = true := by decide +kernel
/-- Rows 211176 to 211183. -/
theorem rows029 : run test 211176 8 = true := by decide +kernel
/-- Rows 211184 to 211191. -/
theorem rows030 : run test 211184 8 = true := by decide +kernel
/-- Rows 211192 to 211199. -/
theorem rows031 : run test 211192 8 = true := by decide +kernel
/-- Rows 211200 to 211207. -/
theorem rows032 : run test 211200 8 = true := by decide +kernel
/-- Rows 211208 to 211215. -/
theorem rows033 : run test 211208 8 = true := by decide +kernel
/-- Rows 211216 to 211223. -/
theorem rows034 : run test 211216 8 = true := by decide +kernel
/-- Rows 211224 to 211231. -/
theorem rows035 : run test 211224 8 = true := by decide +kernel
/-- Rows 211232 to 211239. -/
theorem rows036 : run test 211232 8 = true := by decide +kernel
/-- Rows 211240 to 211247. -/
theorem rows037 : run test 211240 8 = true := by decide +kernel
/-- Rows 211248 to 211255. -/
theorem rows038 : run test 211248 8 = true := by decide +kernel
/-- Rows 211256 to 211263. -/
theorem rows039 : run test 211256 8 = true := by decide +kernel
/-- Rows 211264 to 211271. -/
theorem rows040 : run test 211264 8 = true := by decide +kernel
/-- Rows 211272 to 211279. -/
theorem rows041 : run test 211272 8 = true := by decide +kernel
/-- Rows 211280 to 211287. -/
theorem rows042 : run test 211280 8 = true := by decide +kernel
/-- Rows 211288 to 211295. -/
theorem rows043 : run test 211288 8 = true := by decide +kernel
/-- Rows 211296 to 211303. -/
theorem rows044 : run test 211296 8 = true := by decide +kernel
/-- Rows 211304 to 211311. -/
theorem rows045 : run test 211304 8 = true := by decide +kernel
/-- Rows 211312 to 211319. -/
theorem rows046 : run test 211312 8 = true := by decide +kernel
/-- Rows 211320 to 211327. -/
theorem rows047 : run test 211320 8 = true := by decide +kernel
/-- Rows 211328 to 211335. -/
theorem rows048 : run test 211328 8 = true := by decide +kernel
/-- Rows 211336 to 211343. -/
theorem rows049 : run test 211336 8 = true := by decide +kernel
/-- Rows 211344 to 211351. -/
theorem rows050 : run test 211344 8 = true := by decide +kernel
/-- Rows 211352 to 211359. -/
theorem rows051 : run test 211352 8 = true := by decide +kernel
/-- Rows 211360 to 211367. -/
theorem rows052 : run test 211360 8 = true := by decide +kernel
/-- Rows 211368 to 211375. -/
theorem rows053 : run test 211368 8 = true := by decide +kernel
/-- Rows 211376 to 211383. -/
theorem rows054 : run test 211376 8 = true := by decide +kernel
/-- Rows 211384 to 211391. -/
theorem rows055 : run test 211384 8 = true := by decide +kernel
/-- Rows 211392 to 211399. -/
theorem rows056 : run test 211392 8 = true := by decide +kernel
/-- Rows 211400 to 211407. -/
theorem rows057 : run test 211400 8 = true := by decide +kernel
/-- Rows 211408 to 211415. -/
theorem rows058 : run test 211408 8 = true := by decide +kernel
/-- Rows 211416 to 211423. -/
theorem rows059 : run test 211416 8 = true := by decide +kernel
/-- Rows 211424 to 211431. -/
theorem rows060 : run test 211424 8 = true := by decide +kernel
/-- Rows 211432 to 211439. -/
theorem rows061 : run test 211432 8 = true := by decide +kernel
/-- Rows 211440 to 211447. -/
theorem rows062 : run test 211440 8 = true := by decide +kernel
/-- Rows 211448 to 211455. -/
theorem rows063 : run test 211448 8 = true := by decide +kernel
/-- Rows 211456 to 211463. -/
theorem rows064 : run test 211456 8 = true := by decide +kernel
/-- Rows 211464 to 211471. -/
theorem rows065 : run test 211464 8 = true := by decide +kernel
/-- Rows 211472 to 211479. -/
theorem rows066 : run test 211472 8 = true := by decide +kernel
/-- Rows 211480 to 211487. -/
theorem rows067 : run test 211480 8 = true := by decide +kernel
/-- Rows 211488 to 211495. -/
theorem rows068 : run test 211488 8 = true := by decide +kernel
/-- Rows 211496 to 211503. -/
theorem rows069 : run test 211496 8 = true := by decide +kernel
/-- Rows 211504 to 211511. -/
theorem rows070 : run test 211504 8 = true := by decide +kernel
/-- Rows 211512 to 211519. -/
theorem rows071 : run test 211512 8 = true := by decide +kernel
/-- Rows 211520 to 211527. -/
theorem rows072 : run test 211520 8 = true := by decide +kernel
/-- Rows 211528 to 211535. -/
theorem rows073 : run test 211528 8 = true := by decide +kernel
/-- Rows 211536 to 211543. -/
theorem rows074 : run test 211536 8 = true := by decide +kernel
/-- Rows 211544 to 211551. -/
theorem rows075 : run test 211544 8 = true := by decide +kernel
/-- Rows 211552 to 211559. -/
theorem rows076 : run test 211552 8 = true := by decide +kernel
/-- Rows 211560 to 211567. -/
theorem rows077 : run test 211560 8 = true := by decide +kernel
/-- Rows 211568 to 211575. -/
theorem rows078 : run test 211568 8 = true := by decide +kernel
/-- Rows 211576 to 211583. -/
theorem rows079 : run test 211576 8 = true := by decide +kernel
/-- Rows 211584 to 211591. -/
theorem rows080 : run test 211584 8 = true := by decide +kernel
/-- Rows 211592 to 211599. -/
theorem rows081 : run test 211592 8 = true := by decide +kernel
/-- Rows 211600 to 211607. -/
theorem rows082 : run test 211600 8 = true := by decide +kernel
/-- Rows 211608 to 211615. -/
theorem rows083 : run test 211608 8 = true := by decide +kernel
/-- Rows 211616 to 211623. -/
theorem rows084 : run test 211616 8 = true := by decide +kernel
/-- Rows 211624 to 211631. -/
theorem rows085 : run test 211624 8 = true := by decide +kernel
/-- Rows 211632 to 211639. -/
theorem rows086 : run test 211632 8 = true := by decide +kernel
/-- Rows 211640 to 211647. -/
theorem rows087 : run test 211640 8 = true := by decide +kernel
/-- Rows 211648 to 211655. -/
theorem rows088 : run test 211648 8 = true := by decide +kernel
/-- Rows 211656 to 211663. -/
theorem rows089 : run test 211656 8 = true := by decide +kernel
/-- Rows 211664 to 211671. -/
theorem rows090 : run test 211664 8 = true := by decide +kernel
/-- Rows 211672 to 211679. -/
theorem rows091 : run test 211672 8 = true := by decide +kernel
/-- Rows 211680 to 211687. -/
theorem rows092 : run test 211680 8 = true := by decide +kernel
/-- Rows 211688 to 211695. -/
theorem rows093 : run test 211688 8 = true := by decide +kernel
/-- Rows 211696 to 211703. -/
theorem rows094 : run test 211696 8 = true := by decide +kernel
/-- Rows 211704 to 211711. -/
theorem rows095 : run test 211704 8 = true := by decide +kernel
/-- Rows 211712 to 211719. -/
theorem rows096 : run test 211712 8 = true := by decide +kernel
/-- Rows 211720 to 211727. -/
theorem rows097 : run test 211720 8 = true := by decide +kernel
/-- Rows 211728 to 211735. -/
theorem rows098 : run test 211728 8 = true := by decide +kernel
/-- Rows 211736 to 211743. -/
theorem rows099 : run test 211736 8 = true := by decide +kernel
/-- Rows 211744 to 211751. -/
theorem rows100 : run test 211744 8 = true := by decide +kernel
/-- Rows 211752 to 211759. -/
theorem rows101 : run test 211752 8 = true := by decide +kernel
/-- Rows 211760 to 211767. -/
theorem rows102 : run test 211760 8 = true := by decide +kernel
/-- Rows 211768 to 211775. -/
theorem rows103 : run test 211768 8 = true := by decide +kernel
/-- Rows 211776 to 211783. -/
theorem rows104 : run test 211776 8 = true := by decide +kernel
/-- Rows 211784 to 211791. -/
theorem rows105 : run test 211784 8 = true := by decide +kernel
/-- Rows 211792 to 211799. -/
theorem rows106 : run test 211792 8 = true := by decide +kernel
/-- Rows 211800 to 211807. -/
theorem rows107 : run test 211800 8 = true := by decide +kernel
/-- Rows 211808 to 211815. -/
theorem rows108 : run test 211808 8 = true := by decide +kernel
/-- Rows 211816 to 211823. -/
theorem rows109 : run test 211816 8 = true := by decide +kernel
/-- Rows 211824 to 211831. -/
theorem rows110 : run test 211824 8 = true := by decide +kernel
/-- Rows 211832 to 211839. -/
theorem rows111 : run test 211832 8 = true := by decide +kernel
/-- Rows 211840 to 211847. -/
theorem rows112 : run test 211840 8 = true := by decide +kernel
/-- Rows 211848 to 211855. -/
theorem rows113 : run test 211848 8 = true := by decide +kernel
/-- Rows 211856 to 211863. -/
theorem rows114 : run test 211856 8 = true := by decide +kernel
/-- Rows 211864 to 211871. -/
theorem rows115 : run test 211864 8 = true := by decide +kernel
/-- Rows 211872 to 211879. -/
theorem rows116 : run test 211872 8 = true := by decide +kernel
/-- Rows 211880 to 211887. -/
theorem rows117 : run test 211880 8 = true := by decide +kernel
/-- Rows 211888 to 211895. -/
theorem rows118 : run test 211888 8 = true := by decide +kernel
/-- Rows 211896 to 211903. -/
theorem rows119 : run test 211896 8 = true := by decide +kernel
/-- Rows 211904 to 211911. -/
theorem rows120 : run test 211904 8 = true := by decide +kernel
/-- Rows 211912 to 211919. -/
theorem rows121 : run test 211912 8 = true := by decide +kernel
/-- Rows 211920 to 211927. -/
theorem rows122 : run test 211920 8 = true := by decide +kernel
/-- Rows 211928 to 211935. -/
theorem rows123 : run test 211928 8 = true := by decide +kernel
/-- Rows 211936 to 211943. -/
theorem rows124 : run test 211936 8 = true := by decide +kernel
/-- Rows 211944 to 211951. -/
theorem rows125 : run test 211944 8 = true := by decide +kernel
/-- Rows 211952 to 211959. -/
theorem rows126 : run test 211952 8 = true := by decide +kernel
/-- Rows 211960 to 211967. -/
theorem rows127 : run test 211960 8 = true := by decide +kernel

/-- Rows 210944 to 211071 pass. -/
theorem upto0016 : Upto test 210944 128 :=
  Upto.nil (p := test) (a := 210944) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 210944 to 211199 pass. -/
theorem upto0032 : Upto test 210944 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 210944 to 211327 pass. -/
theorem upto0048 : Upto test 210944 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 210944 to 211455 pass. -/
theorem upto0064 : Upto test 210944 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 210944 to 211583 pass. -/
theorem upto0080 : Upto test 210944 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 210944 to 211711 pass. -/
theorem upto0096 : Upto test 210944 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 210944 to 211839 pass. -/
theorem upto0112 : Upto test 210944 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 210944 to 211967 pass. -/
theorem rows : Upto test 210944 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part206
