import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179

/-! Rows 302080 to 303103 of the row test, window 295 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part295` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part295
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[784,786,790,792,793,794,795,798,799,800,802,805,806,807,814,815,827,
    828,1166,1167,1168,1169,1170,1171,1176,1177,1178,1179,1180,1181,1182,1183],[295],[98,99,100,101,103,145,146,147,
    148],[10579,10580,10581,10582,10583,10584,10585,10586,10597,10598,10599,10629,10630,10631,10632,10633,10634,10635,
    10636,10642,10643,10644,10645,10646,10647,10648,10649,10656,10657,10658,10659,10660,10661,10662,10663,10669,10670,
    10671,10672,10673,10674,10675,10676,10689,10690,10691,10692,10693,10694,10695,10696,10702,10703,10704,10705,10706,
    10707,10708,10709,10716,10717,10718,10719,10720,10721,10722,10735,10736,10737,10738,10739,10740,10741,10742,10749,
    10750,10751,10752,10753,10754,10755,10781,10782,10783,10784,10785,10786,10787,10788,10789,10790,10791,10792,10793,
    10794,10795,10796,10797,10798,10799,10800,10801,10802,10803,10804,10805,10806,10807,10808,10809,10810,10811,10812,
    10813,10814,10815,10816,10817,10818,10819,10820,10821,10822,10894,10895,10897,10898,10899,10900,10901,10902,10904,
    10906,10907,13904,13905,13907,13912,13913,13914,13915,13916,13917,13918,13919,13921,13923,13925,13927,13928,13929,
    13930,13934,13935,13936,13937,13938,13939,13940,13941,13942,13974,13976,13978,13980,13983,13985,13987,13989,13991,
    13993,13994,13995,13996,13997,13998,13999,14000,14001,14002,14003,14004,14005,14006,14007,14008,14009,14010,14011,
    14012,14013,14014,14015,14016,14017,14018,14019,14020],[98,100,101,103,145,146,147,148],[746,749,750,751,752,753,
    754,760,761,762,763,764,967,968,969,970,971,972,973,981,982],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 815 (.fork 798 (.fork 792 (.fork 786 (.fork 784 (.one 784 Edges.chunk00784) (.one 786
    Edges.chunk00786)) (.fork 790 (.one 790 Edges.chunk00790) (.one 792 Edges.chunk00792))) (.fork 794 (.fork 793
    (.one 793 Edges.chunk00793) (.one 794 Edges.chunk00794)) (.fork 795 (.one 795 Edges.chunk00795) (.one 798
    Edges.chunk00798)))) (.fork 805 (.fork 800 (.fork 799 (.one 799 Edges.chunk00799) (.one 800 Edges.chunk00800))
    (.fork 802 (.one 802 Edges.chunk00802) (.one 805 Edges.chunk00805))) (.fork 807 (.fork 806 (.one 806
    Edges.chunk00806) (.one 807 Edges.chunk00807)) (.fork 814 (.one 814 Edges.chunk00814) (.one 815
    Edges.chunk00815))))) (.fork 1171 (.fork 1167 (.fork 828 (.fork 827 (.one 827 Edges.chunk00827) (.one 828
    Edges.chunk00828)) (.fork 1166 (.one 1166 Edges.chunk01166) (.one 1167 Edges.chunk01167))) (.fork 1169
    (.fork 1168 (.one 1168 Edges.chunk01168) (.one 1169 Edges.chunk01169)) (.fork 1170 (.one 1170 Edges.chunk01170)
    (.one 1171 Edges.chunk01171)))) (.fork 1179 (.fork 1177 (.fork 1176 (.one 1176 Edges.chunk01176) (.one 1177
    Edges.chunk01177)) (.fork 1178 (.one 1178 Edges.chunk01178) (.one 1179 Edges.chunk01179))) (.fork 1181
    (.fork 1180 (.one 1180 Edges.chunk01180) (.one 1181 Edges.chunk01181)) (.fork 1182 (.one 1182 Edges.chunk01182)
    (.one 1183 Edges.chunk01183))))))
  gauge := ChunkTree.get (.one 295 Gauges.chunk00295)
  start := ChunkTree.get (.fork 103 (.fork 100 (.fork 99 (.fork 98 (.one 98 OutputStarts.chunk00098) (.one 99
    OutputStarts.chunk00099)) (.one 100 OutputStarts.chunk00100)) (.fork 101 (.one 101 OutputStarts.chunk00101)
    (.one 103 OutputStarts.chunk00103))) (.fork 146 (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 146
    OutputStarts.chunk00146)) (.fork 147 (.one 147 OutputStarts.chunk00147) (.one 148 OutputStarts.chunk00148))))
  out := ChunkTree.get (.fork 10798 (.fork 10695 (.fork 10647 (.fork 10630 (.fork 10585 (.fork 10582 (.fork 10580
    (.fork 10579 (.one 10579 Outputs.chunk10579) (.one 10580 Outputs.chunk10580)) (.fork 10581 (.one 10581
    Outputs.chunk10581) (.one 10582 Outputs.chunk10582))) (.fork 10584 (.fork 10583 (.one 10583 Outputs.chunk10583)
    (.one 10584 Outputs.chunk10584)) (.one 10585 Outputs.chunk10585))) (.fork 10598 (.fork 10597 (.fork 10586
    (.one 10586 Outputs.chunk10586) (.one 10597 Outputs.chunk10597)) (.one 10598 Outputs.chunk10598)) (.fork 10629
    (.fork 10599 (.one 10599 Outputs.chunk10599) (.one 10629 Outputs.chunk10629)) (.one 10630 Outputs.chunk10630))))
    (.fork 10636 (.fork 10633 (.fork 10632 (.fork 10631 (.one 10631 Outputs.chunk10631) (.one 10632
    Outputs.chunk10632)) (.one 10633 Outputs.chunk10633)) (.fork 10635 (.fork 10634 (.one 10634 Outputs.chunk10634)
    (.one 10635 Outputs.chunk10635)) (.one 10636 Outputs.chunk10636))) (.fork 10644 (.fork 10643 (.fork 10642
    (.one 10642 Outputs.chunk10642) (.one 10643 Outputs.chunk10643)) (.one 10644 Outputs.chunk10644)) (.fork 10646
    (.fork 10645 (.one 10645 Outputs.chunk10645) (.one 10646 Outputs.chunk10646)) (.one 10647 Outputs.chunk10647)))))
    (.fork 10671 (.fork 10660 (.fork 10657 (.fork 10649 (.fork 10648 (.one 10648 Outputs.chunk10648) (.one 10649
    Outputs.chunk10649)) (.fork 10656 (.one 10656 Outputs.chunk10656) (.one 10657 Outputs.chunk10657))) (.fork 10659
    (.fork 10658 (.one 10658 Outputs.chunk10658) (.one 10659 Outputs.chunk10659)) (.one 10660 Outputs.chunk10660)))
    (.fork 10663 (.fork 10662 (.fork 10661 (.one 10661 Outputs.chunk10661) (.one 10662 Outputs.chunk10662))
    (.one 10663 Outputs.chunk10663)) (.fork 10670 (.fork 10669 (.one 10669 Outputs.chunk10669) (.one 10670
    Outputs.chunk10670)) (.one 10671 Outputs.chunk10671)))) (.fork 10689 (.fork 10674 (.fork 10673 (.fork 10672
    (.one 10672 Outputs.chunk10672) (.one 10673 Outputs.chunk10673)) (.one 10674 Outputs.chunk10674)) (.fork 10676
    (.fork 10675 (.one 10675 Outputs.chunk10675) (.one 10676 Outputs.chunk10676)) (.one 10689 Outputs.chunk10689)))
    (.fork 10692 (.fork 10691 (.fork 10690 (.one 10690 Outputs.chunk10690) (.one 10691 Outputs.chunk10691))
    (.one 10692 Outputs.chunk10692)) (.fork 10694 (.fork 10693 (.one 10693 Outputs.chunk10693) (.one 10694
    Outputs.chunk10694)) (.one 10695 Outputs.chunk10695)))))) (.fork 10749 (.fork 10719 (.fork 10707 (.fork 10704
    (.fork 10702 (.fork 10696 (.one 10696 Outputs.chunk10696) (.one 10702 Outputs.chunk10702)) (.fork 10703
    (.one 10703 Outputs.chunk10703) (.one 10704 Outputs.chunk10704))) (.fork 10706 (.fork 10705 (.one 10705
    Outputs.chunk10705) (.one 10706 Outputs.chunk10706)) (.one 10707 Outputs.chunk10707))) (.fork 10716 (.fork 10709
    (.fork 10708 (.one 10708 Outputs.chunk10708) (.one 10709 Outputs.chunk10709)) (.one 10716 Outputs.chunk10716))
    (.fork 10718 (.fork 10717 (.one 10717 Outputs.chunk10717) (.one 10718 Outputs.chunk10718)) (.one 10719
    Outputs.chunk10719)))) (.fork 10737 (.fork 10722 (.fork 10721 (.fork 10720 (.one 10720 Outputs.chunk10720)
    (.one 10721 Outputs.chunk10721)) (.one 10722 Outputs.chunk10722)) (.fork 10736 (.fork 10735 (.one 10735
    Outputs.chunk10735) (.one 10736 Outputs.chunk10736)) (.one 10737 Outputs.chunk10737))) (.fork 10740 (.fork 10739
    (.fork 10738 (.one 10738 Outputs.chunk10738) (.one 10739 Outputs.chunk10739)) (.one 10740 Outputs.chunk10740))
    (.fork 10742 (.fork 10741 (.one 10741 Outputs.chunk10741) (.one 10742 Outputs.chunk10742)) (.one 10749
    Outputs.chunk10749))))) (.fork 10786 (.fork 10755 (.fork 10752 (.fork 10751 (.fork 10750 (.one 10750
    Outputs.chunk10750) (.one 10751 Outputs.chunk10751)) (.one 10752 Outputs.chunk10752)) (.fork 10754 (.fork 10753
    (.one 10753 Outputs.chunk10753) (.one 10754 Outputs.chunk10754)) (.one 10755 Outputs.chunk10755))) (.fork 10783
    (.fork 10782 (.fork 10781 (.one 10781 Outputs.chunk10781) (.one 10782 Outputs.chunk10782)) (.one 10783
    Outputs.chunk10783)) (.fork 10785 (.fork 10784 (.one 10784 Outputs.chunk10784) (.one 10785 Outputs.chunk10785))
    (.one 10786 Outputs.chunk10786)))) (.fork 10792 (.fork 10789 (.fork 10788 (.fork 10787 (.one 10787
    Outputs.chunk10787) (.one 10788 Outputs.chunk10788)) (.one 10789 Outputs.chunk10789)) (.fork 10791 (.fork 10790
    (.one 10790 Outputs.chunk10790) (.one 10791 Outputs.chunk10791)) (.one 10792 Outputs.chunk10792))) (.fork 10795
    (.fork 10794 (.fork 10793 (.one 10793 Outputs.chunk10793) (.one 10794 Outputs.chunk10794)) (.one 10795
    Outputs.chunk10795)) (.fork 10797 (.fork 10796 (.one 10796 Outputs.chunk10796) (.one 10797 Outputs.chunk10797))
    (.one 10798 Outputs.chunk10798))))))) (.fork 13927 (.fork 10894 (.fork 10811 (.fork 10805 (.fork 10802
    (.fork 10800 (.fork 10799 (.one 10799 Outputs.chunk10799) (.one 10800 Outputs.chunk10800)) (.fork 10801
    (.one 10801 Outputs.chunk10801) (.one 10802 Outputs.chunk10802))) (.fork 10804 (.fork 10803 (.one 10803
    Outputs.chunk10803) (.one 10804 Outputs.chunk10804)) (.one 10805 Outputs.chunk10805))) (.fork 10808 (.fork 10807
    (.fork 10806 (.one 10806 Outputs.chunk10806) (.one 10807 Outputs.chunk10807)) (.one 10808 Outputs.chunk10808))
    (.fork 10810 (.fork 10809 (.one 10809 Outputs.chunk10809) (.one 10810 Outputs.chunk10810)) (.one 10811
    Outputs.chunk10811)))) (.fork 10817 (.fork 10814 (.fork 10813 (.fork 10812 (.one 10812 Outputs.chunk10812)
    (.one 10813 Outputs.chunk10813)) (.one 10814 Outputs.chunk10814)) (.fork 10816 (.fork 10815 (.one 10815
    Outputs.chunk10815) (.one 10816 Outputs.chunk10816)) (.one 10817 Outputs.chunk10817))) (.fork 10820 (.fork 10819
    (.fork 10818 (.one 10818 Outputs.chunk10818) (.one 10819 Outputs.chunk10819)) (.one 10820 Outputs.chunk10820))
    (.fork 10822 (.fork 10821 (.one 10821 Outputs.chunk10821) (.one 10822 Outputs.chunk10822)) (.one 10894
    Outputs.chunk10894))))) (.fork 13907 (.fork 10902 (.fork 10899 (.fork 10897 (.fork 10895 (.one 10895
    Outputs.chunk10895) (.one 10897 Outputs.chunk10897)) (.fork 10898 (.one 10898 Outputs.chunk10898) (.one 10899
    Outputs.chunk10899))) (.fork 10901 (.fork 10900 (.one 10900 Outputs.chunk10900) (.one 10901 Outputs.chunk10901))
    (.one 10902 Outputs.chunk10902))) (.fork 10907 (.fork 10906 (.fork 10904 (.one 10904 Outputs.chunk10904)
    (.one 10906 Outputs.chunk10906)) (.one 10907 Outputs.chunk10907)) (.fork 13905 (.fork 13904 (.one 13904
    Outputs.chunk13904) (.one 13905 Outputs.chunk13905)) (.one 13907 Outputs.chunk13907)))) (.fork 13917 (.fork 13914
    (.fork 13913 (.fork 13912 (.one 13912 Outputs.chunk13912) (.one 13913 Outputs.chunk13913)) (.one 13914
    Outputs.chunk13914)) (.fork 13916 (.fork 13915 (.one 13915 Outputs.chunk13915) (.one 13916 Outputs.chunk13916))
    (.one 13917 Outputs.chunk13917))) (.fork 13921 (.fork 13919 (.fork 13918 (.one 13918 Outputs.chunk13918)
    (.one 13919 Outputs.chunk13919)) (.one 13921 Outputs.chunk13921)) (.fork 13925 (.fork 13923 (.one 13923
    Outputs.chunk13923) (.one 13925 Outputs.chunk13925)) (.one 13927 Outputs.chunk13927)))))) (.fork 13996
    (.fork 13974 (.fork 13937 (.fork 13934 (.fork 13929 (.fork 13928 (.one 13928 Outputs.chunk13928) (.one 13929
    Outputs.chunk13929)) (.fork 13930 (.one 13930 Outputs.chunk13930) (.one 13934 Outputs.chunk13934))) (.fork 13936
    (.fork 13935 (.one 13935 Outputs.chunk13935) (.one 13936 Outputs.chunk13936)) (.one 13937 Outputs.chunk13937)))
    (.fork 13940 (.fork 13939 (.fork 13938 (.one 13938 Outputs.chunk13938) (.one 13939 Outputs.chunk13939))
    (.one 13940 Outputs.chunk13940)) (.fork 13942 (.fork 13941 (.one 13941 Outputs.chunk13941) (.one 13942
    Outputs.chunk13942)) (.one 13974 Outputs.chunk13974)))) (.fork 13987 (.fork 13980 (.fork 13978 (.fork 13976
    (.one 13976 Outputs.chunk13976) (.one 13978 Outputs.chunk13978)) (.one 13980 Outputs.chunk13980)) (.fork 13985
    (.fork 13983 (.one 13983 Outputs.chunk13983) (.one 13985 Outputs.chunk13985)) (.one 13987 Outputs.chunk13987)))
    (.fork 13993 (.fork 13991 (.fork 13989 (.one 13989 Outputs.chunk13989) (.one 13991 Outputs.chunk13991))
    (.one 13993 Outputs.chunk13993)) (.fork 13995 (.fork 13994 (.one 13994 Outputs.chunk13994) (.one 13995
    Outputs.chunk13995)) (.one 13996 Outputs.chunk13996))))) (.fork 14008 (.fork 14002 (.fork 13999 (.fork 13998
    (.fork 13997 (.one 13997 Outputs.chunk13997) (.one 13998 Outputs.chunk13998)) (.one 13999 Outputs.chunk13999))
    (.fork 14001 (.fork 14000 (.one 14000 Outputs.chunk14000) (.one 14001 Outputs.chunk14001)) (.one 14002
    Outputs.chunk14002))) (.fork 14005 (.fork 14004 (.fork 14003 (.one 14003 Outputs.chunk14003) (.one 14004
    Outputs.chunk14004)) (.one 14005 Outputs.chunk14005)) (.fork 14007 (.fork 14006 (.one 14006 Outputs.chunk14006)
    (.one 14007 Outputs.chunk14007)) (.one 14008 Outputs.chunk14008)))) (.fork 14014 (.fork 14011 (.fork 14010
    (.fork 14009 (.one 14009 Outputs.chunk14009) (.one 14010 Outputs.chunk14010)) (.one 14011 Outputs.chunk14011))
    (.fork 14013 (.fork 14012 (.one 14012 Outputs.chunk14012) (.one 14013 Outputs.chunk14013)) (.one 14014
    Outputs.chunk14014))) (.fork 14017 (.fork 14016 (.fork 14015 (.one 14015 Outputs.chunk14015) (.one 14016
    Outputs.chunk14016)) (.one 14017 Outputs.chunk14017)) (.fork 14019 (.fork 14018 (.one 14018 Outputs.chunk14018)
    (.one 14019 Outputs.chunk14019)) (.one 14020 Outputs.chunk14020))))))))
  cstart := ChunkTree.get (.fork 103 (.fork 100 (.fork 98 (.one 98 CopyStarts.chunk00098) (.one 100
    CopyStarts.chunk00100)) (.fork 101 (.one 101 CopyStarts.chunk00101) (.one 103 CopyStarts.chunk00103))) (.fork 146
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 146 CopyStarts.chunk00146)) (.fork 147 (.one 147
    CopyStarts.chunk00147) (.one 148 CopyStarts.chunk00148))))
  copy := ChunkTree.get (.fork 763 (.fork 753 (.fork 750 (.fork 749 (.fork 746 (.one 746 Copies.chunk00746) (.one 749
    Copies.chunk00749)) (.one 750 Copies.chunk00750)) (.fork 752 (.fork 751 (.one 751 Copies.chunk00751) (.one 752
    Copies.chunk00752)) (.one 753 Copies.chunk00753))) (.fork 761 (.fork 760 (.fork 754 (.one 754 Copies.chunk00754)
    (.one 760 Copies.chunk00760)) (.one 761 Copies.chunk00761)) (.fork 762 (.one 762 Copies.chunk00762) (.one 763
    Copies.chunk00763)))) (.fork 970 (.fork 968 (.fork 967 (.fork 764 (.one 764 Copies.chunk00764) (.one 967
    Copies.chunk00967)) (.one 968 Copies.chunk00968)) (.fork 969 (.one 969 Copies.chunk00969) (.one 970
    Copies.chunk00970))) (.fork 973 (.fork 972 (.fork 971 (.one 971 Copies.chunk00971) (.one 972 Copies.chunk00972))
    (.one 973 Copies.chunk00973)) (.fork 981 (.one 981 Copies.chunk00981) (.one 982 Copies.chunk00982)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 302080 to 302087. -/
theorem rows000 : run test 302080 8 = true := by decide +kernel
/-- Rows 302088 to 302095. -/
theorem rows001 : run test 302088 8 = true := by decide +kernel
/-- Rows 302096 to 302103. -/
theorem rows002 : run test 302096 8 = true := by decide +kernel
/-- Rows 302104 to 302111. -/
theorem rows003 : run test 302104 8 = true := by decide +kernel
/-- Rows 302112 to 302119. -/
theorem rows004 : run test 302112 8 = true := by decide +kernel
/-- Rows 302120 to 302127. -/
theorem rows005 : run test 302120 8 = true := by decide +kernel
/-- Rows 302128 to 302135. -/
theorem rows006 : run test 302128 8 = true := by decide +kernel
/-- Rows 302136 to 302143. -/
theorem rows007 : run test 302136 8 = true := by decide +kernel
/-- Rows 302144 to 302151. -/
theorem rows008 : run test 302144 8 = true := by decide +kernel
/-- Rows 302152 to 302159. -/
theorem rows009 : run test 302152 8 = true := by decide +kernel
/-- Rows 302160 to 302167. -/
theorem rows010 : run test 302160 8 = true := by decide +kernel
/-- Rows 302168 to 302175. -/
theorem rows011 : run test 302168 8 = true := by decide +kernel
/-- Rows 302176 to 302183. -/
theorem rows012 : run test 302176 8 = true := by decide +kernel
/-- Rows 302184 to 302191. -/
theorem rows013 : run test 302184 8 = true := by decide +kernel
/-- Rows 302192 to 302199. -/
theorem rows014 : run test 302192 8 = true := by decide +kernel
/-- Rows 302200 to 302207. -/
theorem rows015 : run test 302200 8 = true := by decide +kernel
/-- Rows 302208 to 302215. -/
theorem rows016 : run test 302208 8 = true := by decide +kernel
/-- Rows 302216 to 302223. -/
theorem rows017 : run test 302216 8 = true := by decide +kernel
/-- Rows 302224 to 302231. -/
theorem rows018 : run test 302224 8 = true := by decide +kernel
/-- Rows 302232 to 302239. -/
theorem rows019 : run test 302232 8 = true := by decide +kernel
/-- Rows 302240 to 302247. -/
theorem rows020 : run test 302240 8 = true := by decide +kernel
/-- Rows 302248 to 302255. -/
theorem rows021 : run test 302248 8 = true := by decide +kernel
/-- Rows 302256 to 302263. -/
theorem rows022 : run test 302256 8 = true := by decide +kernel
/-- Rows 302264 to 302271. -/
theorem rows023 : run test 302264 8 = true := by decide +kernel
/-- Rows 302272 to 302279. -/
theorem rows024 : run test 302272 8 = true := by decide +kernel
/-- Rows 302280 to 302287. -/
theorem rows025 : run test 302280 8 = true := by decide +kernel
/-- Rows 302288 to 302295. -/
theorem rows026 : run test 302288 8 = true := by decide +kernel
/-- Rows 302296 to 302303. -/
theorem rows027 : run test 302296 8 = true := by decide +kernel
/-- Rows 302304 to 302311. -/
theorem rows028 : run test 302304 8 = true := by decide +kernel
/-- Rows 302312 to 302319. -/
theorem rows029 : run test 302312 8 = true := by decide +kernel
/-- Rows 302320 to 302327. -/
theorem rows030 : run test 302320 8 = true := by decide +kernel
/-- Rows 302328 to 302335. -/
theorem rows031 : run test 302328 8 = true := by decide +kernel
/-- Rows 302336 to 302343. -/
theorem rows032 : run test 302336 8 = true := by decide +kernel
/-- Rows 302344 to 302351. -/
theorem rows033 : run test 302344 8 = true := by decide +kernel
/-- Rows 302352 to 302359. -/
theorem rows034 : run test 302352 8 = true := by decide +kernel
/-- Rows 302360 to 302367. -/
theorem rows035 : run test 302360 8 = true := by decide +kernel
/-- Rows 302368 to 302375. -/
theorem rows036 : run test 302368 8 = true := by decide +kernel
/-- Rows 302376 to 302383. -/
theorem rows037 : run test 302376 8 = true := by decide +kernel
/-- Rows 302384 to 302391. -/
theorem rows038 : run test 302384 8 = true := by decide +kernel
/-- Rows 302392 to 302399. -/
theorem rows039 : run test 302392 8 = true := by decide +kernel
/-- Rows 302400 to 302407. -/
theorem rows040 : run test 302400 8 = true := by decide +kernel
/-- Rows 302408 to 302415. -/
theorem rows041 : run test 302408 8 = true := by decide +kernel
/-- Rows 302416 to 302423. -/
theorem rows042 : run test 302416 8 = true := by decide +kernel
/-- Rows 302424 to 302431. -/
theorem rows043 : run test 302424 8 = true := by decide +kernel
/-- Rows 302432 to 302439. -/
theorem rows044 : run test 302432 8 = true := by decide +kernel
/-- Rows 302440 to 302447. -/
theorem rows045 : run test 302440 8 = true := by decide +kernel
/-- Rows 302448 to 302455. -/
theorem rows046 : run test 302448 8 = true := by decide +kernel
/-- Rows 302456 to 302463. -/
theorem rows047 : run test 302456 8 = true := by decide +kernel
/-- Rows 302464 to 302471. -/
theorem rows048 : run test 302464 8 = true := by decide +kernel
/-- Rows 302472 to 302479. -/
theorem rows049 : run test 302472 8 = true := by decide +kernel
/-- Rows 302480 to 302487. -/
theorem rows050 : run test 302480 8 = true := by decide +kernel
/-- Rows 302488 to 302495. -/
theorem rows051 : run test 302488 8 = true := by decide +kernel
/-- Rows 302496 to 302503. -/
theorem rows052 : run test 302496 8 = true := by decide +kernel
/-- Rows 302504 to 302511. -/
theorem rows053 : run test 302504 8 = true := by decide +kernel
/-- Rows 302512 to 302519. -/
theorem rows054 : run test 302512 8 = true := by decide +kernel
/-- Rows 302520 to 302527. -/
theorem rows055 : run test 302520 8 = true := by decide +kernel
/-- Rows 302528 to 302535. -/
theorem rows056 : run test 302528 8 = true := by decide +kernel
/-- Rows 302536 to 302543. -/
theorem rows057 : run test 302536 8 = true := by decide +kernel
/-- Rows 302544 to 302551. -/
theorem rows058 : run test 302544 8 = true := by decide +kernel
/-- Rows 302552 to 302559. -/
theorem rows059 : run test 302552 8 = true := by decide +kernel
/-- Rows 302560 to 302567. -/
theorem rows060 : run test 302560 8 = true := by decide +kernel
/-- Rows 302568 to 302575. -/
theorem rows061 : run test 302568 8 = true := by decide +kernel
/-- Rows 302576 to 302583. -/
theorem rows062 : run test 302576 8 = true := by decide +kernel
/-- Rows 302584 to 302591. -/
theorem rows063 : run test 302584 8 = true := by decide +kernel
/-- Rows 302592 to 302599. -/
theorem rows064 : run test 302592 8 = true := by decide +kernel
/-- Rows 302600 to 302607. -/
theorem rows065 : run test 302600 8 = true := by decide +kernel
/-- Rows 302608 to 302615. -/
theorem rows066 : run test 302608 8 = true := by decide +kernel
/-- Rows 302616 to 302623. -/
theorem rows067 : run test 302616 8 = true := by decide +kernel
/-- Rows 302624 to 302631. -/
theorem rows068 : run test 302624 8 = true := by decide +kernel
/-- Rows 302632 to 302639. -/
theorem rows069 : run test 302632 8 = true := by decide +kernel
/-- Rows 302640 to 302647. -/
theorem rows070 : run test 302640 8 = true := by decide +kernel
/-- Rows 302648 to 302655. -/
theorem rows071 : run test 302648 8 = true := by decide +kernel
/-- Rows 302656 to 302663. -/
theorem rows072 : run test 302656 8 = true := by decide +kernel
/-- Rows 302664 to 302671. -/
theorem rows073 : run test 302664 8 = true := by decide +kernel
/-- Rows 302672 to 302679. -/
theorem rows074 : run test 302672 8 = true := by decide +kernel
/-- Rows 302680 to 302687. -/
theorem rows075 : run test 302680 8 = true := by decide +kernel
/-- Rows 302688 to 302695. -/
theorem rows076 : run test 302688 8 = true := by decide +kernel
/-- Rows 302696 to 302703. -/
theorem rows077 : run test 302696 8 = true := by decide +kernel
/-- Rows 302704 to 302711. -/
theorem rows078 : run test 302704 8 = true := by decide +kernel
/-- Rows 302712 to 302719. -/
theorem rows079 : run test 302712 8 = true := by decide +kernel
/-- Rows 302720 to 302727. -/
theorem rows080 : run test 302720 8 = true := by decide +kernel
/-- Rows 302728 to 302735. -/
theorem rows081 : run test 302728 8 = true := by decide +kernel
/-- Rows 302736 to 302743. -/
theorem rows082 : run test 302736 8 = true := by decide +kernel
/-- Rows 302744 to 302751. -/
theorem rows083 : run test 302744 8 = true := by decide +kernel
/-- Rows 302752 to 302759. -/
theorem rows084 : run test 302752 8 = true := by decide +kernel
/-- Rows 302760 to 302767. -/
theorem rows085 : run test 302760 8 = true := by decide +kernel
/-- Rows 302768 to 302775. -/
theorem rows086 : run test 302768 8 = true := by decide +kernel
/-- Rows 302776 to 302783. -/
theorem rows087 : run test 302776 8 = true := by decide +kernel
/-- Rows 302784 to 302791. -/
theorem rows088 : run test 302784 8 = true := by decide +kernel
/-- Rows 302792 to 302799. -/
theorem rows089 : run test 302792 8 = true := by decide +kernel
/-- Rows 302800 to 302807. -/
theorem rows090 : run test 302800 8 = true := by decide +kernel
/-- Rows 302808 to 302815. -/
theorem rows091 : run test 302808 8 = true := by decide +kernel
/-- Rows 302816 to 302823. -/
theorem rows092 : run test 302816 8 = true := by decide +kernel
/-- Rows 302824 to 302831. -/
theorem rows093 : run test 302824 8 = true := by decide +kernel
/-- Rows 302832 to 302839. -/
theorem rows094 : run test 302832 8 = true := by decide +kernel
/-- Rows 302840 to 302847. -/
theorem rows095 : run test 302840 8 = true := by decide +kernel
/-- Rows 302848 to 302855. -/
theorem rows096 : run test 302848 8 = true := by decide +kernel
/-- Rows 302856 to 302863. -/
theorem rows097 : run test 302856 8 = true := by decide +kernel
/-- Rows 302864 to 302871. -/
theorem rows098 : run test 302864 8 = true := by decide +kernel
/-- Rows 302872 to 302879. -/
theorem rows099 : run test 302872 8 = true := by decide +kernel
/-- Rows 302880 to 302887. -/
theorem rows100 : run test 302880 8 = true := by decide +kernel
/-- Rows 302888 to 302895. -/
theorem rows101 : run test 302888 8 = true := by decide +kernel
/-- Rows 302896 to 302903. -/
theorem rows102 : run test 302896 8 = true := by decide +kernel
/-- Rows 302904 to 302911. -/
theorem rows103 : run test 302904 8 = true := by decide +kernel
/-- Rows 302912 to 302919. -/
theorem rows104 : run test 302912 8 = true := by decide +kernel
/-- Rows 302920 to 302927. -/
theorem rows105 : run test 302920 8 = true := by decide +kernel
/-- Rows 302928 to 302935. -/
theorem rows106 : run test 302928 8 = true := by decide +kernel
/-- Rows 302936 to 302943. -/
theorem rows107 : run test 302936 8 = true := by decide +kernel
/-- Rows 302944 to 302951. -/
theorem rows108 : run test 302944 8 = true := by decide +kernel
/-- Rows 302952 to 302959. -/
theorem rows109 : run test 302952 8 = true := by decide +kernel
/-- Rows 302960 to 302967. -/
theorem rows110 : run test 302960 8 = true := by decide +kernel
/-- Rows 302968 to 302975. -/
theorem rows111 : run test 302968 8 = true := by decide +kernel
/-- Rows 302976 to 302983. -/
theorem rows112 : run test 302976 8 = true := by decide +kernel
/-- Rows 302984 to 302991. -/
theorem rows113 : run test 302984 8 = true := by decide +kernel
/-- Rows 302992 to 302999. -/
theorem rows114 : run test 302992 8 = true := by decide +kernel
/-- Rows 303000 to 303007. -/
theorem rows115 : run test 303000 8 = true := by decide +kernel
/-- Rows 303008 to 303015. -/
theorem rows116 : run test 303008 8 = true := by decide +kernel
/-- Rows 303016 to 303023. -/
theorem rows117 : run test 303016 8 = true := by decide +kernel
/-- Rows 303024 to 303031. -/
theorem rows118 : run test 303024 8 = true := by decide +kernel
/-- Rows 303032 to 303039. -/
theorem rows119 : run test 303032 8 = true := by decide +kernel
/-- Rows 303040 to 303047. -/
theorem rows120 : run test 303040 8 = true := by decide +kernel
/-- Rows 303048 to 303055. -/
theorem rows121 : run test 303048 8 = true := by decide +kernel
/-- Rows 303056 to 303063. -/
theorem rows122 : run test 303056 8 = true := by decide +kernel
/-- Rows 303064 to 303071. -/
theorem rows123 : run test 303064 8 = true := by decide +kernel
/-- Rows 303072 to 303079. -/
theorem rows124 : run test 303072 8 = true := by decide +kernel
/-- Rows 303080 to 303087. -/
theorem rows125 : run test 303080 8 = true := by decide +kernel
/-- Rows 303088 to 303095. -/
theorem rows126 : run test 303088 8 = true := by decide +kernel
/-- Rows 303096 to 303103. -/
theorem rows127 : run test 303096 8 = true := by decide +kernel

/-- Rows 302080 to 302207 pass. -/
theorem upto0016 : Upto test 302080 128 :=
  Upto.nil (p := test) (a := 302080) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 302080 to 302335 pass. -/
theorem upto0032 : Upto test 302080 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 302080 to 302463 pass. -/
theorem upto0048 : Upto test 302080 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 302080 to 302591 pass. -/
theorem upto0064 : Upto test 302080 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 302080 to 302719 pass. -/
theorem upto0080 : Upto test 302080 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 302080 to 302847 pass. -/
theorem upto0096 : Upto test 302080 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 302080 to 302975 pass. -/
theorem upto0112 : Upto test 302080 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 302080 to 303103 pass. -/
theorem rows : Upto test 302080 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part295
