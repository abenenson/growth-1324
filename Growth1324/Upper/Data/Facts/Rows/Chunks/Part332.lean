import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191

/-! Rows 339968 to 340991 of the row test, window 332 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part332` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part332
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[745,746,748,755,760,763,827,828,1169,1170,1171,1172,1183,1184,1317,
    1323,1324,1327,1328,1329,1330,1331],[332],[93,94,95,103,146,147,148,164,165,166],[10142,10150,10172,10235,10278,
    10286,10294,10324,10894,10895,10897,10898,10899,10900,10901,10902,10904,10906,10907,10908,10909,10910,10911,10913,
    10914,13921,13923,13925,13929,13930,13941,13942,13943,13944,13945,13946,13949,14012,14013,14014,14015,14016,14017,
    14018,14019,14020,14021,14022,14023,14024,14868,14870,14872,14909,14911,14913,14917,14935,14936,14937,14938,14939,
    14940,14941,14942,14943,14944,14945,14946,14947,14948,14949,14950,14951,14952,14953,14954,14955,14956,14957,14958,
    14959],[93,94,95,103,146,147,148,166],[719,720,721,723,724,730,731,732,733,760,761,762,763,764,765,766,969,970,
    971,973,974,981,982,983],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1171 (.fork 763 (.fork 748 (.fork 746 (.fork 745 (.one 745 Edges.chunk00745) (.one 746
    Edges.chunk00746)) (.one 748 Edges.chunk00748)) (.fork 760 (.fork 755 (.one 755 Edges.chunk00755) (.one 760
    Edges.chunk00760)) (.one 763 Edges.chunk00763))) (.fork 1169 (.fork 828 (.fork 827 (.one 827 Edges.chunk00827)
    (.one 828 Edges.chunk00828)) (.one 1169 Edges.chunk01169)) (.fork 1170 (.one 1170 Edges.chunk01170) (.one 1171
    Edges.chunk01171)))) (.fork 1324 (.fork 1184 (.fork 1183 (.fork 1172 (.one 1172 Edges.chunk01172) (.one 1183
    Edges.chunk01183)) (.one 1184 Edges.chunk01184)) (.fork 1323 (.fork 1317 (.one 1317 Edges.chunk01317) (.one 1323
    Edges.chunk01323)) (.one 1324 Edges.chunk01324))) (.fork 1329 (.fork 1328 (.fork 1327 (.one 1327
    Edges.chunk01327) (.one 1328 Edges.chunk01328)) (.one 1329 Edges.chunk01329)) (.fork 1330 (.one 1330
    Edges.chunk01330) (.one 1331 Edges.chunk01331)))))
  gauge := ChunkTree.get (.one 332 Gauges.chunk00332)
  start := ChunkTree.get (.fork 146 (.fork 95 (.fork 94 (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94
    OutputStarts.chunk00094)) (.one 95 OutputStarts.chunk00095)) (.fork 103 (.one 103 OutputStarts.chunk00103)
    (.one 146 OutputStarts.chunk00146))) (.fork 164 (.fork 148 (.fork 147 (.one 147 OutputStarts.chunk00147)
    (.one 148 OutputStarts.chunk00148)) (.one 164 OutputStarts.chunk00164)) (.fork 165 (.one 165
    OutputStarts.chunk00165) (.one 166 OutputStarts.chunk00166))))
  out := ChunkTree.get (.fork 14015 (.fork 10909 (.fork 10897 (.fork 10286 (.fork 10172 (.fork 10150 (.fork 10142
    (.one 10142 Outputs.chunk10142) (.one 10150 Outputs.chunk10150)) (.one 10172 Outputs.chunk10172)) (.fork 10278
    (.fork 10235 (.one 10235 Outputs.chunk10235) (.one 10278 Outputs.chunk10278)) (.one 10286 Outputs.chunk10286)))
    (.fork 10894 (.fork 10324 (.fork 10294 (.one 10294 Outputs.chunk10294) (.one 10324 Outputs.chunk10324))
    (.one 10894 Outputs.chunk10894)) (.fork 10895 (.one 10895 Outputs.chunk10895) (.one 10897 Outputs.chunk10897))))
    (.fork 10902 (.fork 10900 (.fork 10899 (.fork 10898 (.one 10898 Outputs.chunk10898) (.one 10899
    Outputs.chunk10899)) (.one 10900 Outputs.chunk10900)) (.fork 10901 (.one 10901 Outputs.chunk10901) (.one 10902
    Outputs.chunk10902))) (.fork 10907 (.fork 10906 (.fork 10904 (.one 10904 Outputs.chunk10904) (.one 10906
    Outputs.chunk10906)) (.one 10907 Outputs.chunk10907)) (.fork 10908 (.one 10908 Outputs.chunk10908) (.one 10909
    Outputs.chunk10909))))) (.fork 13941 (.fork 13921 (.fork 10913 (.fork 10911 (.fork 10910 (.one 10910
    Outputs.chunk10910) (.one 10911 Outputs.chunk10911)) (.one 10913 Outputs.chunk10913)) (.fork 10914 (.one 10914
    Outputs.chunk10914) (.one 13921 Outputs.chunk13921))) (.fork 13929 (.fork 13925 (.fork 13923 (.one 13923
    Outputs.chunk13923) (.one 13925 Outputs.chunk13925)) (.one 13929 Outputs.chunk13929)) (.fork 13930 (.one 13930
    Outputs.chunk13930) (.one 13941 Outputs.chunk13941)))) (.fork 13946 (.fork 13944 (.fork 13943 (.fork 13942
    (.one 13942 Outputs.chunk13942) (.one 13943 Outputs.chunk13943)) (.one 13944 Outputs.chunk13944)) (.fork 13945
    (.one 13945 Outputs.chunk13945) (.one 13946 Outputs.chunk13946))) (.fork 14013 (.fork 14012 (.fork 13949
    (.one 13949 Outputs.chunk13949) (.one 14012 Outputs.chunk14012)) (.one 14013 Outputs.chunk14013)) (.fork 14014
    (.one 14014 Outputs.chunk14014) (.one 14015 Outputs.chunk14015)))))) (.fork 14939 (.fork 14870 (.fork 14021
    (.fork 14018 (.fork 14017 (.fork 14016 (.one 14016 Outputs.chunk14016) (.one 14017 Outputs.chunk14017))
    (.one 14018 Outputs.chunk14018)) (.fork 14020 (.fork 14019 (.one 14019 Outputs.chunk14019) (.one 14020
    Outputs.chunk14020)) (.one 14021 Outputs.chunk14021))) (.fork 14024 (.fork 14023 (.fork 14022 (.one 14022
    Outputs.chunk14022) (.one 14023 Outputs.chunk14023)) (.one 14024 Outputs.chunk14024)) (.fork 14868 (.one 14868
    Outputs.chunk14868) (.one 14870 Outputs.chunk14870)))) (.fork 14917 (.fork 14911 (.fork 14909 (.fork 14872
    (.one 14872 Outputs.chunk14872) (.one 14909 Outputs.chunk14909)) (.one 14911 Outputs.chunk14911)) (.fork 14913
    (.one 14913 Outputs.chunk14913) (.one 14917 Outputs.chunk14917))) (.fork 14937 (.fork 14936 (.fork 14935
    (.one 14935 Outputs.chunk14935) (.one 14936 Outputs.chunk14936)) (.one 14937 Outputs.chunk14937)) (.fork 14938
    (.one 14938 Outputs.chunk14938) (.one 14939 Outputs.chunk14939))))) (.fork 14949 (.fork 14944 (.fork 14942
    (.fork 14941 (.fork 14940 (.one 14940 Outputs.chunk14940) (.one 14941 Outputs.chunk14941)) (.one 14942
    Outputs.chunk14942)) (.fork 14943 (.one 14943 Outputs.chunk14943) (.one 14944 Outputs.chunk14944))) (.fork 14947
    (.fork 14946 (.fork 14945 (.one 14945 Outputs.chunk14945) (.one 14946 Outputs.chunk14946)) (.one 14947
    Outputs.chunk14947)) (.fork 14948 (.one 14948 Outputs.chunk14948) (.one 14949 Outputs.chunk14949)))) (.fork 14954
    (.fork 14952 (.fork 14951 (.fork 14950 (.one 14950 Outputs.chunk14950) (.one 14951 Outputs.chunk14951))
    (.one 14952 Outputs.chunk14952)) (.fork 14953 (.one 14953 Outputs.chunk14953) (.one 14954 Outputs.chunk14954)))
    (.fork 14957 (.fork 14956 (.fork 14955 (.one 14955 Outputs.chunk14955) (.one 14956 Outputs.chunk14956))
    (.one 14957 Outputs.chunk14957)) (.fork 14958 (.one 14958 Outputs.chunk14958) (.one 14959
    Outputs.chunk14959)))))))
  cstart := ChunkTree.get (.fork 103 (.fork 94 (.fork 93 (.one 93 CopyStarts.chunk00093) (.one 94
    CopyStarts.chunk00094)) (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 103 CopyStarts.chunk00103))) (.fork 147
    (.fork 146 (.one 146 CopyStarts.chunk00146) (.one 147 CopyStarts.chunk00147)) (.fork 148 (.one 148
    CopyStarts.chunk00148) (.one 166 CopyStarts.chunk00166))))
  copy := ChunkTree.get (.fork 762 (.fork 730 (.fork 721 (.fork 720 (.fork 719 (.one 719 Copies.chunk00719) (.one 720
    Copies.chunk00720)) (.one 721 Copies.chunk00721)) (.fork 724 (.fork 723 (.one 723 Copies.chunk00723) (.one 724
    Copies.chunk00724)) (.one 730 Copies.chunk00730))) (.fork 733 (.fork 732 (.fork 731 (.one 731 Copies.chunk00731)
    (.one 732 Copies.chunk00732)) (.one 733 Copies.chunk00733)) (.fork 761 (.fork 760 (.one 760 Copies.chunk00760)
    (.one 761 Copies.chunk00761)) (.one 762 Copies.chunk00762)))) (.fork 970 (.fork 765 (.fork 764 (.fork 763
    (.one 763 Copies.chunk00763) (.one 764 Copies.chunk00764)) (.one 765 Copies.chunk00765)) (.fork 969 (.fork 766
    (.one 766 Copies.chunk00766) (.one 969 Copies.chunk00969)) (.one 970 Copies.chunk00970))) (.fork 974 (.fork 973
    (.fork 971 (.one 971 Copies.chunk00971) (.one 973 Copies.chunk00973)) (.one 974 Copies.chunk00974)) (.fork 982
    (.fork 981 (.one 981 Copies.chunk00981) (.one 982 Copies.chunk00982)) (.one 983 Copies.chunk00983)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 339968 to 339975. -/
theorem rows000 : run test 339968 8 = true := by decide +kernel
/-- Rows 339976 to 339983. -/
theorem rows001 : run test 339976 8 = true := by decide +kernel
/-- Rows 339984 to 339991. -/
theorem rows002 : run test 339984 8 = true := by decide +kernel
/-- Rows 339992 to 339999. -/
theorem rows003 : run test 339992 8 = true := by decide +kernel
/-- Rows 340000 to 340007. -/
theorem rows004 : run test 340000 8 = true := by decide +kernel
/-- Rows 340008 to 340015. -/
theorem rows005 : run test 340008 8 = true := by decide +kernel
/-- Rows 340016 to 340023. -/
theorem rows006 : run test 340016 8 = true := by decide +kernel
/-- Rows 340024 to 340031. -/
theorem rows007 : run test 340024 8 = true := by decide +kernel
/-- Rows 340032 to 340039. -/
theorem rows008 : run test 340032 8 = true := by decide +kernel
/-- Rows 340040 to 340047. -/
theorem rows009 : run test 340040 8 = true := by decide +kernel
/-- Rows 340048 to 340055. -/
theorem rows010 : run test 340048 8 = true := by decide +kernel
/-- Rows 340056 to 340063. -/
theorem rows011 : run test 340056 8 = true := by decide +kernel
/-- Rows 340064 to 340071. -/
theorem rows012 : run test 340064 8 = true := by decide +kernel
/-- Rows 340072 to 340079. -/
theorem rows013 : run test 340072 8 = true := by decide +kernel
/-- Rows 340080 to 340087. -/
theorem rows014 : run test 340080 8 = true := by decide +kernel
/-- Rows 340088 to 340095. -/
theorem rows015 : run test 340088 8 = true := by decide +kernel
/-- Rows 340096 to 340103. -/
theorem rows016 : run test 340096 8 = true := by decide +kernel
/-- Rows 340104 to 340111. -/
theorem rows017 : run test 340104 8 = true := by decide +kernel
/-- Rows 340112 to 340119. -/
theorem rows018 : run test 340112 8 = true := by decide +kernel
/-- Rows 340120 to 340127. -/
theorem rows019 : run test 340120 8 = true := by decide +kernel
/-- Rows 340128 to 340135. -/
theorem rows020 : run test 340128 8 = true := by decide +kernel
/-- Rows 340136 to 340143. -/
theorem rows021 : run test 340136 8 = true := by decide +kernel
/-- Rows 340144 to 340151. -/
theorem rows022 : run test 340144 8 = true := by decide +kernel
/-- Rows 340152 to 340159. -/
theorem rows023 : run test 340152 8 = true := by decide +kernel
/-- Rows 340160 to 340167. -/
theorem rows024 : run test 340160 8 = true := by decide +kernel
/-- Rows 340168 to 340175. -/
theorem rows025 : run test 340168 8 = true := by decide +kernel
/-- Rows 340176 to 340183. -/
theorem rows026 : run test 340176 8 = true := by decide +kernel
/-- Rows 340184 to 340191. -/
theorem rows027 : run test 340184 8 = true := by decide +kernel
/-- Rows 340192 to 340199. -/
theorem rows028 : run test 340192 8 = true := by decide +kernel
/-- Rows 340200 to 340207. -/
theorem rows029 : run test 340200 8 = true := by decide +kernel
/-- Rows 340208 to 340215. -/
theorem rows030 : run test 340208 8 = true := by decide +kernel
/-- Rows 340216 to 340223. -/
theorem rows031 : run test 340216 8 = true := by decide +kernel
/-- Rows 340224 to 340231. -/
theorem rows032 : run test 340224 8 = true := by decide +kernel
/-- Rows 340232 to 340239. -/
theorem rows033 : run test 340232 8 = true := by decide +kernel
/-- Rows 340240 to 340247. -/
theorem rows034 : run test 340240 8 = true := by decide +kernel
/-- Rows 340248 to 340255. -/
theorem rows035 : run test 340248 8 = true := by decide +kernel
/-- Rows 340256 to 340263. -/
theorem rows036 : run test 340256 8 = true := by decide +kernel
/-- Rows 340264 to 340271. -/
theorem rows037 : run test 340264 8 = true := by decide +kernel
/-- Rows 340272 to 340279. -/
theorem rows038 : run test 340272 8 = true := by decide +kernel
/-- Rows 340280 to 340287. -/
theorem rows039 : run test 340280 8 = true := by decide +kernel
/-- Rows 340288 to 340295. -/
theorem rows040 : run test 340288 8 = true := by decide +kernel
/-- Rows 340296 to 340303. -/
theorem rows041 : run test 340296 8 = true := by decide +kernel
/-- Rows 340304 to 340311. -/
theorem rows042 : run test 340304 8 = true := by decide +kernel
/-- Rows 340312 to 340319. -/
theorem rows043 : run test 340312 8 = true := by decide +kernel
/-- Rows 340320 to 340327. -/
theorem rows044 : run test 340320 8 = true := by decide +kernel
/-- Rows 340328 to 340335. -/
theorem rows045 : run test 340328 8 = true := by decide +kernel
/-- Rows 340336 to 340343. -/
theorem rows046 : run test 340336 8 = true := by decide +kernel
/-- Rows 340344 to 340351. -/
theorem rows047 : run test 340344 8 = true := by decide +kernel
/-- Rows 340352 to 340359. -/
theorem rows048 : run test 340352 8 = true := by decide +kernel
/-- Rows 340360 to 340367. -/
theorem rows049 : run test 340360 8 = true := by decide +kernel
/-- Rows 340368 to 340375. -/
theorem rows050 : run test 340368 8 = true := by decide +kernel
/-- Rows 340376 to 340383. -/
theorem rows051 : run test 340376 8 = true := by decide +kernel
/-- Rows 340384 to 340391. -/
theorem rows052 : run test 340384 8 = true := by decide +kernel
/-- Rows 340392 to 340399. -/
theorem rows053 : run test 340392 8 = true := by decide +kernel
/-- Rows 340400 to 340407. -/
theorem rows054 : run test 340400 8 = true := by decide +kernel
/-- Rows 340408 to 340415. -/
theorem rows055 : run test 340408 8 = true := by decide +kernel
/-- Rows 340416 to 340423. -/
theorem rows056 : run test 340416 8 = true := by decide +kernel
/-- Rows 340424 to 340431. -/
theorem rows057 : run test 340424 8 = true := by decide +kernel
/-- Rows 340432 to 340439. -/
theorem rows058 : run test 340432 8 = true := by decide +kernel
/-- Rows 340440 to 340447. -/
theorem rows059 : run test 340440 8 = true := by decide +kernel
/-- Rows 340448 to 340455. -/
theorem rows060 : run test 340448 8 = true := by decide +kernel
/-- Rows 340456 to 340463. -/
theorem rows061 : run test 340456 8 = true := by decide +kernel
/-- Rows 340464 to 340471. -/
theorem rows062 : run test 340464 8 = true := by decide +kernel
/-- Rows 340472 to 340479. -/
theorem rows063 : run test 340472 8 = true := by decide +kernel
/-- Rows 340480 to 340487. -/
theorem rows064 : run test 340480 8 = true := by decide +kernel
/-- Rows 340488 to 340495. -/
theorem rows065 : run test 340488 8 = true := by decide +kernel
/-- Rows 340496 to 340503. -/
theorem rows066 : run test 340496 8 = true := by decide +kernel
/-- Rows 340504 to 340511. -/
theorem rows067 : run test 340504 8 = true := by decide +kernel
/-- Rows 340512 to 340519. -/
theorem rows068 : run test 340512 8 = true := by decide +kernel
/-- Rows 340520 to 340527. -/
theorem rows069 : run test 340520 8 = true := by decide +kernel
/-- Rows 340528 to 340535. -/
theorem rows070 : run test 340528 8 = true := by decide +kernel
/-- Rows 340536 to 340543. -/
theorem rows071 : run test 340536 8 = true := by decide +kernel
/-- Rows 340544 to 340551. -/
theorem rows072 : run test 340544 8 = true := by decide +kernel
/-- Rows 340552 to 340559. -/
theorem rows073 : run test 340552 8 = true := by decide +kernel
/-- Rows 340560 to 340567. -/
theorem rows074 : run test 340560 8 = true := by decide +kernel
/-- Rows 340568 to 340575. -/
theorem rows075 : run test 340568 8 = true := by decide +kernel
/-- Rows 340576 to 340583. -/
theorem rows076 : run test 340576 8 = true := by decide +kernel
/-- Rows 340584 to 340591. -/
theorem rows077 : run test 340584 8 = true := by decide +kernel
/-- Rows 340592 to 340599. -/
theorem rows078 : run test 340592 8 = true := by decide +kernel
/-- Rows 340600 to 340607. -/
theorem rows079 : run test 340600 8 = true := by decide +kernel
/-- Rows 340608 to 340615. -/
theorem rows080 : run test 340608 8 = true := by decide +kernel
/-- Rows 340616 to 340623. -/
theorem rows081 : run test 340616 8 = true := by decide +kernel
/-- Rows 340624 to 340631. -/
theorem rows082 : run test 340624 8 = true := by decide +kernel
/-- Rows 340632 to 340639. -/
theorem rows083 : run test 340632 8 = true := by decide +kernel
/-- Rows 340640 to 340647. -/
theorem rows084 : run test 340640 8 = true := by decide +kernel
/-- Rows 340648 to 340655. -/
theorem rows085 : run test 340648 8 = true := by decide +kernel
/-- Rows 340656 to 340663. -/
theorem rows086 : run test 340656 8 = true := by decide +kernel
/-- Rows 340664 to 340671. -/
theorem rows087 : run test 340664 8 = true := by decide +kernel
/-- Rows 340672 to 340679. -/
theorem rows088 : run test 340672 8 = true := by decide +kernel
/-- Rows 340680 to 340687. -/
theorem rows089 : run test 340680 8 = true := by decide +kernel
/-- Rows 340688 to 340695. -/
theorem rows090 : run test 340688 8 = true := by decide +kernel
/-- Rows 340696 to 340703. -/
theorem rows091 : run test 340696 8 = true := by decide +kernel
/-- Rows 340704 to 340711. -/
theorem rows092 : run test 340704 8 = true := by decide +kernel
/-- Rows 340712 to 340719. -/
theorem rows093 : run test 340712 8 = true := by decide +kernel
/-- Rows 340720 to 340727. -/
theorem rows094 : run test 340720 8 = true := by decide +kernel
/-- Rows 340728 to 340735. -/
theorem rows095 : run test 340728 8 = true := by decide +kernel
/-- Rows 340736 to 340743. -/
theorem rows096 : run test 340736 8 = true := by decide +kernel
/-- Rows 340744 to 340751. -/
theorem rows097 : run test 340744 8 = true := by decide +kernel
/-- Rows 340752 to 340759. -/
theorem rows098 : run test 340752 8 = true := by decide +kernel
/-- Rows 340760 to 340767. -/
theorem rows099 : run test 340760 8 = true := by decide +kernel
/-- Rows 340768 to 340775. -/
theorem rows100 : run test 340768 8 = true := by decide +kernel
/-- Rows 340776 to 340783. -/
theorem rows101 : run test 340776 8 = true := by decide +kernel
/-- Rows 340784 to 340791. -/
theorem rows102 : run test 340784 8 = true := by decide +kernel
/-- Rows 340792 to 340799. -/
theorem rows103 : run test 340792 8 = true := by decide +kernel
/-- Rows 340800 to 340807. -/
theorem rows104 : run test 340800 8 = true := by decide +kernel
/-- Rows 340808 to 340815. -/
theorem rows105 : run test 340808 8 = true := by decide +kernel
/-- Rows 340816 to 340823. -/
theorem rows106 : run test 340816 8 = true := by decide +kernel
/-- Rows 340824 to 340831. -/
theorem rows107 : run test 340824 8 = true := by decide +kernel
/-- Rows 340832 to 340839. -/
theorem rows108 : run test 340832 8 = true := by decide +kernel
/-- Rows 340840 to 340847. -/
theorem rows109 : run test 340840 8 = true := by decide +kernel
/-- Rows 340848 to 340855. -/
theorem rows110 : run test 340848 8 = true := by decide +kernel
/-- Rows 340856 to 340863. -/
theorem rows111 : run test 340856 8 = true := by decide +kernel
/-- Rows 340864 to 340871. -/
theorem rows112 : run test 340864 8 = true := by decide +kernel
/-- Rows 340872 to 340879. -/
theorem rows113 : run test 340872 8 = true := by decide +kernel
/-- Rows 340880 to 340887. -/
theorem rows114 : run test 340880 8 = true := by decide +kernel
/-- Rows 340888 to 340895. -/
theorem rows115 : run test 340888 8 = true := by decide +kernel
/-- Rows 340896 to 340903. -/
theorem rows116 : run test 340896 8 = true := by decide +kernel
/-- Rows 340904 to 340911. -/
theorem rows117 : run test 340904 8 = true := by decide +kernel
/-- Rows 340912 to 340919. -/
theorem rows118 : run test 340912 8 = true := by decide +kernel
/-- Rows 340920 to 340927. -/
theorem rows119 : run test 340920 8 = true := by decide +kernel
/-- Rows 340928 to 340935. -/
theorem rows120 : run test 340928 8 = true := by decide +kernel
/-- Rows 340936 to 340943. -/
theorem rows121 : run test 340936 8 = true := by decide +kernel
/-- Rows 340944 to 340951. -/
theorem rows122 : run test 340944 8 = true := by decide +kernel
/-- Rows 340952 to 340959. -/
theorem rows123 : run test 340952 8 = true := by decide +kernel
/-- Rows 340960 to 340967. -/
theorem rows124 : run test 340960 8 = true := by decide +kernel
/-- Rows 340968 to 340975. -/
theorem rows125 : run test 340968 8 = true := by decide +kernel
/-- Rows 340976 to 340983. -/
theorem rows126 : run test 340976 8 = true := by decide +kernel
/-- Rows 340984 to 340991. -/
theorem rows127 : run test 340984 8 = true := by decide +kernel

/-- Rows 339968 to 340095 pass. -/
theorem upto0016 : Upto test 339968 128 :=
  Upto.nil (p := test) (a := 339968) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 339968 to 340223 pass. -/
theorem upto0032 : Upto test 339968 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 339968 to 340351 pass. -/
theorem upto0048 : Upto test 339968 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 339968 to 340479 pass. -/
theorem upto0064 : Upto test 339968 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 339968 to 340607 pass. -/
theorem upto0080 : Upto test 339968 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 339968 to 340735 pass. -/
theorem upto0096 : Upto test 339968 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 339968 to 340863 pass. -/
theorem upto0112 : Upto test 339968 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 339968 to 340991 pass. -/
theorem rows : Upto test 339968 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part332
