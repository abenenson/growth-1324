import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part190

/-! Rows 335872 to 336895 of the row test, window 328 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part328` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part328
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[707,708,710,711,712,714,728,729,1156,1157,1158,1159,1161,1162,1310,
    1311,1312,1313,1314,1315],[328],[88,89,91,144,145,163,164],[9652,9653,9655,9664,9665,9667,9668,9676,9697,9712,
    9713,9714,9715,9717,9725,9726,9734,9755,9756,9887,9888,9889,9890,9891,9892,9894,9895,9896,9897,13815,13816,13817,
    13818,13819,13820,13821,13822,13824,13826,13827,13828,13829,13830,13831,13832,13833,13835,13836,13851,13852,13853,
    13854,13855,13856,13857,14829,14831,14835,14837,14838,14839,14840,14841,14842,14843,14844,14845,14846,14847,14848,
    14849,14850,14851,14852,14853,14854,14855,14856,14857,14858,14859,14860,14861,14862],[88,89,91,144,145,164],[675,
    676,677,678,679,680,681,682,683,690,691,692,693,955,956,957,958,959,960],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1157 (.fork 712 (.fork 710 (.fork 708 (.fork 707 (.one 707 Edges.chunk00707) (.one 708
    Edges.chunk00708)) (.one 710 Edges.chunk00710)) (.fork 711 (.one 711 Edges.chunk00711) (.one 712
    Edges.chunk00712))) (.fork 729 (.fork 728 (.fork 714 (.one 714 Edges.chunk00714) (.one 728 Edges.chunk00728))
    (.one 729 Edges.chunk00729)) (.fork 1156 (.one 1156 Edges.chunk01156) (.one 1157 Edges.chunk01157)))) (.fork 1310
    (.fork 1161 (.fork 1159 (.fork 1158 (.one 1158 Edges.chunk01158) (.one 1159 Edges.chunk01159)) (.one 1161
    Edges.chunk01161)) (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1310 Edges.chunk01310))) (.fork 1313
    (.fork 1312 (.fork 1311 (.one 1311 Edges.chunk01311) (.one 1312 Edges.chunk01312)) (.one 1313 Edges.chunk01313))
    (.fork 1314 (.one 1314 Edges.chunk01314) (.one 1315 Edges.chunk01315)))))
  gauge := ChunkTree.get (.one 328 Gauges.chunk00328)
  start := ChunkTree.get (.fork 144 (.fork 89 (.fork 88 (.one 88 OutputStarts.chunk00088) (.one 89
    OutputStarts.chunk00089)) (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 144 OutputStarts.chunk00144)))
    (.fork 163 (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 163 OutputStarts.chunk00163)) (.one 164
    OutputStarts.chunk00164)))
  out := ChunkTree.get (.fork 13829 (.fork 9888 (.fork 9713 (.fork 9667 (.fork 9655 (.fork 9653 (.fork 9652
    (.one 9652 Outputs.chunk09652) (.one 9653 Outputs.chunk09653)) (.one 9655 Outputs.chunk09655)) (.fork 9665
    (.fork 9664 (.one 9664 Outputs.chunk09664) (.one 9665 Outputs.chunk09665)) (.one 9667 Outputs.chunk09667)))
    (.fork 9697 (.fork 9676 (.fork 9668 (.one 9668 Outputs.chunk09668) (.one 9676 Outputs.chunk09676)) (.one 9697
    Outputs.chunk09697)) (.fork 9712 (.one 9712 Outputs.chunk09712) (.one 9713 Outputs.chunk09713)))) (.fork 9726
    (.fork 9717 (.fork 9715 (.fork 9714 (.one 9714 Outputs.chunk09714) (.one 9715 Outputs.chunk09715)) (.one 9717
    Outputs.chunk09717)) (.fork 9725 (.one 9725 Outputs.chunk09725) (.one 9726 Outputs.chunk09726))) (.fork 9756
    (.fork 9755 (.fork 9734 (.one 9734 Outputs.chunk09734) (.one 9755 Outputs.chunk09755)) (.one 9756
    Outputs.chunk09756)) (.fork 9887 (.one 9887 Outputs.chunk09887) (.one 9888 Outputs.chunk09888))))) (.fork 13817
    (.fork 9895 (.fork 9891 (.fork 9890 (.fork 9889 (.one 9889 Outputs.chunk09889) (.one 9890 Outputs.chunk09890))
    (.one 9891 Outputs.chunk09891)) (.fork 9894 (.fork 9892 (.one 9892 Outputs.chunk09892) (.one 9894
    Outputs.chunk09894)) (.one 9895 Outputs.chunk09895))) (.fork 13815 (.fork 9897 (.fork 9896 (.one 9896
    Outputs.chunk09896) (.one 9897 Outputs.chunk09897)) (.one 13815 Outputs.chunk13815)) (.fork 13816 (.one 13816
    Outputs.chunk13816) (.one 13817 Outputs.chunk13817)))) (.fork 13822 (.fork 13820 (.fork 13819 (.fork 13818
    (.one 13818 Outputs.chunk13818) (.one 13819 Outputs.chunk13819)) (.one 13820 Outputs.chunk13820)) (.fork 13821
    (.one 13821 Outputs.chunk13821) (.one 13822 Outputs.chunk13822))) (.fork 13827 (.fork 13826 (.fork 13824
    (.one 13824 Outputs.chunk13824) (.one 13826 Outputs.chunk13826)) (.one 13827 Outputs.chunk13827)) (.fork 13828
    (.one 13828 Outputs.chunk13828) (.one 13829 Outputs.chunk13829)))))) (.fork 14841 (.fork 13855 (.fork 13836
    (.fork 13832 (.fork 13831 (.fork 13830 (.one 13830 Outputs.chunk13830) (.one 13831 Outputs.chunk13831))
    (.one 13832 Outputs.chunk13832)) (.fork 13835 (.fork 13833 (.one 13833 Outputs.chunk13833) (.one 13835
    Outputs.chunk13835)) (.one 13836 Outputs.chunk13836))) (.fork 13853 (.fork 13852 (.fork 13851 (.one 13851
    Outputs.chunk13851) (.one 13852 Outputs.chunk13852)) (.one 13853 Outputs.chunk13853)) (.fork 13854 (.one 13854
    Outputs.chunk13854) (.one 13855 Outputs.chunk13855)))) (.fork 14835 (.fork 14829 (.fork 13857 (.fork 13856
    (.one 13856 Outputs.chunk13856) (.one 13857 Outputs.chunk13857)) (.one 14829 Outputs.chunk14829)) (.fork 14831
    (.one 14831 Outputs.chunk14831) (.one 14835 Outputs.chunk14835))) (.fork 14839 (.fork 14838 (.fork 14837
    (.one 14837 Outputs.chunk14837) (.one 14838 Outputs.chunk14838)) (.one 14839 Outputs.chunk14839)) (.fork 14840
    (.one 14840 Outputs.chunk14840) (.one 14841 Outputs.chunk14841))))) (.fork 14852 (.fork 14847 (.fork 14844
    (.fork 14843 (.fork 14842 (.one 14842 Outputs.chunk14842) (.one 14843 Outputs.chunk14843)) (.one 14844
    Outputs.chunk14844)) (.fork 14846 (.fork 14845 (.one 14845 Outputs.chunk14845) (.one 14846 Outputs.chunk14846))
    (.one 14847 Outputs.chunk14847))) (.fork 14850 (.fork 14849 (.fork 14848 (.one 14848 Outputs.chunk14848)
    (.one 14849 Outputs.chunk14849)) (.one 14850 Outputs.chunk14850)) (.fork 14851 (.one 14851 Outputs.chunk14851)
    (.one 14852 Outputs.chunk14852)))) (.fork 14857 (.fork 14855 (.fork 14854 (.fork 14853 (.one 14853
    Outputs.chunk14853) (.one 14854 Outputs.chunk14854)) (.one 14855 Outputs.chunk14855)) (.fork 14856 (.one 14856
    Outputs.chunk14856) (.one 14857 Outputs.chunk14857))) (.fork 14860 (.fork 14859 (.fork 14858 (.one 14858
    Outputs.chunk14858) (.one 14859 Outputs.chunk14859)) (.one 14860 Outputs.chunk14860)) (.fork 14861 (.one 14861
    Outputs.chunk14861) (.one 14862 Outputs.chunk14862)))))))
  cstart := ChunkTree.get (.fork 91 (.fork 89 (.fork 88 (.one 88 CopyStarts.chunk00088) (.one 89
    CopyStarts.chunk00089)) (.one 91 CopyStarts.chunk00091)) (.fork 145 (.fork 144 (.one 144 CopyStarts.chunk00144)
    (.one 145 CopyStarts.chunk00145)) (.one 164 CopyStarts.chunk00164)))
  copy := ChunkTree.get (.fork 690 (.fork 679 (.fork 677 (.fork 676 (.fork 675 (.one 675 Copies.chunk00675) (.one 676
    Copies.chunk00676)) (.one 677 Copies.chunk00677)) (.fork 678 (.one 678 Copies.chunk00678) (.one 679
    Copies.chunk00679))) (.fork 682 (.fork 681 (.fork 680 (.one 680 Copies.chunk00680) (.one 681 Copies.chunk00681))
    (.one 682 Copies.chunk00682)) (.fork 683 (.one 683 Copies.chunk00683) (.one 690 Copies.chunk00690)))) (.fork 956
    (.fork 693 (.fork 692 (.fork 691 (.one 691 Copies.chunk00691) (.one 692 Copies.chunk00692)) (.one 693
    Copies.chunk00693)) (.fork 955 (.one 955 Copies.chunk00955) (.one 956 Copies.chunk00956))) (.fork 958 (.fork 957
    (.one 957 Copies.chunk00957) (.one 958 Copies.chunk00958)) (.fork 959 (.one 959 Copies.chunk00959) (.one 960
    Copies.chunk00960)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 335872 to 335879. -/
theorem rows000 : run test 335872 8 = true := by decide +kernel
/-- Rows 335880 to 335887. -/
theorem rows001 : run test 335880 8 = true := by decide +kernel
/-- Rows 335888 to 335895. -/
theorem rows002 : run test 335888 8 = true := by decide +kernel
/-- Rows 335896 to 335903. -/
theorem rows003 : run test 335896 8 = true := by decide +kernel
/-- Rows 335904 to 335911. -/
theorem rows004 : run test 335904 8 = true := by decide +kernel
/-- Rows 335912 to 335919. -/
theorem rows005 : run test 335912 8 = true := by decide +kernel
/-- Rows 335920 to 335927. -/
theorem rows006 : run test 335920 8 = true := by decide +kernel
/-- Rows 335928 to 335935. -/
theorem rows007 : run test 335928 8 = true := by decide +kernel
/-- Rows 335936 to 335943. -/
theorem rows008 : run test 335936 8 = true := by decide +kernel
/-- Rows 335944 to 335951. -/
theorem rows009 : run test 335944 8 = true := by decide +kernel
/-- Rows 335952 to 335959. -/
theorem rows010 : run test 335952 8 = true := by decide +kernel
/-- Rows 335960 to 335967. -/
theorem rows011 : run test 335960 8 = true := by decide +kernel
/-- Rows 335968 to 335975. -/
theorem rows012 : run test 335968 8 = true := by decide +kernel
/-- Rows 335976 to 335983. -/
theorem rows013 : run test 335976 8 = true := by decide +kernel
/-- Rows 335984 to 335991. -/
theorem rows014 : run test 335984 8 = true := by decide +kernel
/-- Rows 335992 to 335999. -/
theorem rows015 : run test 335992 8 = true := by decide +kernel
/-- Rows 336000 to 336007. -/
theorem rows016 : run test 336000 8 = true := by decide +kernel
/-- Rows 336008 to 336015. -/
theorem rows017 : run test 336008 8 = true := by decide +kernel
/-- Rows 336016 to 336023. -/
theorem rows018 : run test 336016 8 = true := by decide +kernel
/-- Rows 336024 to 336031. -/
theorem rows019 : run test 336024 8 = true := by decide +kernel
/-- Rows 336032 to 336039. -/
theorem rows020 : run test 336032 8 = true := by decide +kernel
/-- Rows 336040 to 336047. -/
theorem rows021 : run test 336040 8 = true := by decide +kernel
/-- Rows 336048 to 336055. -/
theorem rows022 : run test 336048 8 = true := by decide +kernel
/-- Rows 336056 to 336063. -/
theorem rows023 : run test 336056 8 = true := by decide +kernel
/-- Rows 336064 to 336071. -/
theorem rows024 : run test 336064 8 = true := by decide +kernel
/-- Rows 336072 to 336079. -/
theorem rows025 : run test 336072 8 = true := by decide +kernel
/-- Rows 336080 to 336087. -/
theorem rows026 : run test 336080 8 = true := by decide +kernel
/-- Rows 336088 to 336095. -/
theorem rows027 : run test 336088 8 = true := by decide +kernel
/-- Rows 336096 to 336103. -/
theorem rows028 : run test 336096 8 = true := by decide +kernel
/-- Rows 336104 to 336111. -/
theorem rows029 : run test 336104 8 = true := by decide +kernel
/-- Rows 336112 to 336119. -/
theorem rows030 : run test 336112 8 = true := by decide +kernel
/-- Rows 336120 to 336127. -/
theorem rows031 : run test 336120 8 = true := by decide +kernel
/-- Rows 336128 to 336135. -/
theorem rows032 : run test 336128 8 = true := by decide +kernel
/-- Rows 336136 to 336143. -/
theorem rows033 : run test 336136 8 = true := by decide +kernel
/-- Rows 336144 to 336151. -/
theorem rows034 : run test 336144 8 = true := by decide +kernel
/-- Rows 336152 to 336159. -/
theorem rows035 : run test 336152 8 = true := by decide +kernel
/-- Rows 336160 to 336167. -/
theorem rows036 : run test 336160 8 = true := by decide +kernel
/-- Rows 336168 to 336175. -/
theorem rows037 : run test 336168 8 = true := by decide +kernel
/-- Rows 336176 to 336183. -/
theorem rows038 : run test 336176 8 = true := by decide +kernel
/-- Rows 336184 to 336191. -/
theorem rows039 : run test 336184 8 = true := by decide +kernel
/-- Rows 336192 to 336199. -/
theorem rows040 : run test 336192 8 = true := by decide +kernel
/-- Rows 336200 to 336207. -/
theorem rows041 : run test 336200 8 = true := by decide +kernel
/-- Rows 336208 to 336215. -/
theorem rows042 : run test 336208 8 = true := by decide +kernel
/-- Rows 336216 to 336223. -/
theorem rows043 : run test 336216 8 = true := by decide +kernel
/-- Rows 336224 to 336231. -/
theorem rows044 : run test 336224 8 = true := by decide +kernel
/-- Rows 336232 to 336239. -/
theorem rows045 : run test 336232 8 = true := by decide +kernel
/-- Rows 336240 to 336247. -/
theorem rows046 : run test 336240 8 = true := by decide +kernel
/-- Rows 336248 to 336255. -/
theorem rows047 : run test 336248 8 = true := by decide +kernel
/-- Rows 336256 to 336263. -/
theorem rows048 : run test 336256 8 = true := by decide +kernel
/-- Rows 336264 to 336271. -/
theorem rows049 : run test 336264 8 = true := by decide +kernel
/-- Rows 336272 to 336279. -/
theorem rows050 : run test 336272 8 = true := by decide +kernel
/-- Rows 336280 to 336287. -/
theorem rows051 : run test 336280 8 = true := by decide +kernel
/-- Rows 336288 to 336295. -/
theorem rows052 : run test 336288 8 = true := by decide +kernel
/-- Rows 336296 to 336303. -/
theorem rows053 : run test 336296 8 = true := by decide +kernel
/-- Rows 336304 to 336311. -/
theorem rows054 : run test 336304 8 = true := by decide +kernel
/-- Rows 336312 to 336319. -/
theorem rows055 : run test 336312 8 = true := by decide +kernel
/-- Rows 336320 to 336327. -/
theorem rows056 : run test 336320 8 = true := by decide +kernel
/-- Rows 336328 to 336335. -/
theorem rows057 : run test 336328 8 = true := by decide +kernel
/-- Rows 336336 to 336343. -/
theorem rows058 : run test 336336 8 = true := by decide +kernel
/-- Rows 336344 to 336351. -/
theorem rows059 : run test 336344 8 = true := by decide +kernel
/-- Rows 336352 to 336359. -/
theorem rows060 : run test 336352 8 = true := by decide +kernel
/-- Rows 336360 to 336367. -/
theorem rows061 : run test 336360 8 = true := by decide +kernel
/-- Rows 336368 to 336375. -/
theorem rows062 : run test 336368 8 = true := by decide +kernel
/-- Rows 336376 to 336383. -/
theorem rows063 : run test 336376 8 = true := by decide +kernel
/-- Rows 336384 to 336391. -/
theorem rows064 : run test 336384 8 = true := by decide +kernel
/-- Rows 336392 to 336399. -/
theorem rows065 : run test 336392 8 = true := by decide +kernel
/-- Rows 336400 to 336407. -/
theorem rows066 : run test 336400 8 = true := by decide +kernel
/-- Rows 336408 to 336415. -/
theorem rows067 : run test 336408 8 = true := by decide +kernel
/-- Rows 336416 to 336423. -/
theorem rows068 : run test 336416 8 = true := by decide +kernel
/-- Rows 336424 to 336431. -/
theorem rows069 : run test 336424 8 = true := by decide +kernel
/-- Rows 336432 to 336439. -/
theorem rows070 : run test 336432 8 = true := by decide +kernel
/-- Rows 336440 to 336447. -/
theorem rows071 : run test 336440 8 = true := by decide +kernel
/-- Rows 336448 to 336455. -/
theorem rows072 : run test 336448 8 = true := by decide +kernel
/-- Rows 336456 to 336463. -/
theorem rows073 : run test 336456 8 = true := by decide +kernel
/-- Rows 336464 to 336471. -/
theorem rows074 : run test 336464 8 = true := by decide +kernel
/-- Rows 336472 to 336479. -/
theorem rows075 : run test 336472 8 = true := by decide +kernel
/-- Rows 336480 to 336487. -/
theorem rows076 : run test 336480 8 = true := by decide +kernel
/-- Rows 336488 to 336495. -/
theorem rows077 : run test 336488 8 = true := by decide +kernel
/-- Rows 336496 to 336503. -/
theorem rows078 : run test 336496 8 = true := by decide +kernel
/-- Rows 336504 to 336511. -/
theorem rows079 : run test 336504 8 = true := by decide +kernel
/-- Rows 336512 to 336519. -/
theorem rows080 : run test 336512 8 = true := by decide +kernel
/-- Rows 336520 to 336527. -/
theorem rows081 : run test 336520 8 = true := by decide +kernel
/-- Rows 336528 to 336535. -/
theorem rows082 : run test 336528 8 = true := by decide +kernel
/-- Rows 336536 to 336543. -/
theorem rows083 : run test 336536 8 = true := by decide +kernel
/-- Rows 336544 to 336551. -/
theorem rows084 : run test 336544 8 = true := by decide +kernel
/-- Rows 336552 to 336559. -/
theorem rows085 : run test 336552 8 = true := by decide +kernel
/-- Rows 336560 to 336567. -/
theorem rows086 : run test 336560 8 = true := by decide +kernel
/-- Rows 336568 to 336575. -/
theorem rows087 : run test 336568 8 = true := by decide +kernel
/-- Rows 336576 to 336583. -/
theorem rows088 : run test 336576 8 = true := by decide +kernel
/-- Rows 336584 to 336591. -/
theorem rows089 : run test 336584 8 = true := by decide +kernel
/-- Rows 336592 to 336599. -/
theorem rows090 : run test 336592 8 = true := by decide +kernel
/-- Rows 336600 to 336607. -/
theorem rows091 : run test 336600 8 = true := by decide +kernel
/-- Rows 336608 to 336615. -/
theorem rows092 : run test 336608 8 = true := by decide +kernel
/-- Rows 336616 to 336623. -/
theorem rows093 : run test 336616 8 = true := by decide +kernel
/-- Rows 336624 to 336631. -/
theorem rows094 : run test 336624 8 = true := by decide +kernel
/-- Rows 336632 to 336639. -/
theorem rows095 : run test 336632 8 = true := by decide +kernel
/-- Rows 336640 to 336647. -/
theorem rows096 : run test 336640 8 = true := by decide +kernel
/-- Rows 336648 to 336655. -/
theorem rows097 : run test 336648 8 = true := by decide +kernel
/-- Rows 336656 to 336663. -/
theorem rows098 : run test 336656 8 = true := by decide +kernel
/-- Rows 336664 to 336671. -/
theorem rows099 : run test 336664 8 = true := by decide +kernel
/-- Rows 336672 to 336679. -/
theorem rows100 : run test 336672 8 = true := by decide +kernel
/-- Rows 336680 to 336687. -/
theorem rows101 : run test 336680 8 = true := by decide +kernel
/-- Rows 336688 to 336695. -/
theorem rows102 : run test 336688 8 = true := by decide +kernel
/-- Rows 336696 to 336703. -/
theorem rows103 : run test 336696 8 = true := by decide +kernel
/-- Rows 336704 to 336711. -/
theorem rows104 : run test 336704 8 = true := by decide +kernel
/-- Rows 336712 to 336719. -/
theorem rows105 : run test 336712 8 = true := by decide +kernel
/-- Rows 336720 to 336727. -/
theorem rows106 : run test 336720 8 = true := by decide +kernel
/-- Rows 336728 to 336735. -/
theorem rows107 : run test 336728 8 = true := by decide +kernel
/-- Rows 336736 to 336743. -/
theorem rows108 : run test 336736 8 = true := by decide +kernel
/-- Rows 336744 to 336751. -/
theorem rows109 : run test 336744 8 = true := by decide +kernel
/-- Rows 336752 to 336759. -/
theorem rows110 : run test 336752 8 = true := by decide +kernel
/-- Rows 336760 to 336767. -/
theorem rows111 : run test 336760 8 = true := by decide +kernel
/-- Rows 336768 to 336775. -/
theorem rows112 : run test 336768 8 = true := by decide +kernel
/-- Rows 336776 to 336783. -/
theorem rows113 : run test 336776 8 = true := by decide +kernel
/-- Rows 336784 to 336791. -/
theorem rows114 : run test 336784 8 = true := by decide +kernel
/-- Rows 336792 to 336799. -/
theorem rows115 : run test 336792 8 = true := by decide +kernel
/-- Rows 336800 to 336807. -/
theorem rows116 : run test 336800 8 = true := by decide +kernel
/-- Rows 336808 to 336815. -/
theorem rows117 : run test 336808 8 = true := by decide +kernel
/-- Rows 336816 to 336823. -/
theorem rows118 : run test 336816 8 = true := by decide +kernel
/-- Rows 336824 to 336831. -/
theorem rows119 : run test 336824 8 = true := by decide +kernel
/-- Rows 336832 to 336839. -/
theorem rows120 : run test 336832 8 = true := by decide +kernel
/-- Rows 336840 to 336847. -/
theorem rows121 : run test 336840 8 = true := by decide +kernel
/-- Rows 336848 to 336855. -/
theorem rows122 : run test 336848 8 = true := by decide +kernel
/-- Rows 336856 to 336863. -/
theorem rows123 : run test 336856 8 = true := by decide +kernel
/-- Rows 336864 to 336871. -/
theorem rows124 : run test 336864 8 = true := by decide +kernel
/-- Rows 336872 to 336879. -/
theorem rows125 : run test 336872 8 = true := by decide +kernel
/-- Rows 336880 to 336887. -/
theorem rows126 : run test 336880 8 = true := by decide +kernel
/-- Rows 336888 to 336895. -/
theorem rows127 : run test 336888 8 = true := by decide +kernel

/-- Rows 335872 to 335999 pass. -/
theorem upto0016 : Upto test 335872 128 :=
  Upto.nil (p := test) (a := 335872) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 335872 to 336127 pass. -/
theorem upto0032 : Upto test 335872 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 335872 to 336255 pass. -/
theorem upto0048 : Upto test 335872 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 335872 to 336383 pass. -/
theorem upto0064 : Upto test 335872 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 335872 to 336511 pass. -/
theorem upto0080 : Upto test 335872 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 335872 to 336639 pass. -/
theorem upto0096 : Upto test 335872 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 335872 to 336767 pass. -/
theorem upto0112 : Upto test 335872 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 335872 to 336895 pass. -/
theorem rows : Upto test 335872 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part328
