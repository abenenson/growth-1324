import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part193

/-! Rows 348160 to 349183 of the row test, window 340 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part340` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part340
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[870,905,906,908,909,1042,1043,1044,1045,1046,1198,1203,1204,1205,
    1215,1216,1217,1218,1219,1312,1317,1318,1328,1329,1330,1331,1332,1359,1360,1361,1362,1363],[340],[113,130,150,151,
    152,164,166,169,170],[11743,11751,11752,11760,11768,11790,11798,12789,12790,12798,12806,12814,12822,12823,12831,
    12839,12847,12848,12855,12856,12864,12873,12881,14150,14152,14154,14156,14158,14161,14221,14222,14223,14224,14225,
    14226,14227,14230,14232,14233,14234,14236,14237,14238,14239,14243,14245,14246,14247,14839,14868,14870,14872,14874,
    14876,14939,14941,14943,14945,14948,14950,14951,14954,14956,14961,14963,14965,15111,15112,15113,15114,15115,15116,
    15117,15118,15119,15120,15121,15122,15123,15124,15125,15126,15127,15128],[108,113,130,149,150,151,152,170],[795,
    805,806,807,808,809,840,841,842,843,844,845,846,847,848,849,992,994,995,1003,1004,1005],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1216 (.fork 1044 (.fork 908 (.fork 905 (.fork 870 (.one 870 Edges.chunk00870)
    (.one 905 Edges.chunk00905)) (.fork 906 (.one 906 Edges.chunk00906) (.one 908 Edges.chunk00908))) (.fork 1042
    (.fork 909 (.one 909 Edges.chunk00909) (.one 1042 Edges.chunk01042)) (.fork 1043 (.one 1043 Edges.chunk01043)
    (.one 1044 Edges.chunk01044)))) (.fork 1203 (.fork 1046 (.fork 1045 (.one 1045 Edges.chunk01045) (.one 1046
    Edges.chunk01046)) (.fork 1198 (.one 1198 Edges.chunk01198) (.one 1203 Edges.chunk01203))) (.fork 1205
    (.fork 1204 (.one 1204 Edges.chunk01204) (.one 1205 Edges.chunk01205)) (.fork 1215 (.one 1215 Edges.chunk01215)
    (.one 1216 Edges.chunk01216))))) (.fork 1329 (.fork 1312 (.fork 1218 (.fork 1217 (.one 1217 Edges.chunk01217)
    (.one 1218 Edges.chunk01218)) (.fork 1219 (.one 1219 Edges.chunk01219) (.one 1312 Edges.chunk01312))) (.fork 1318
    (.fork 1317 (.one 1317 Edges.chunk01317) (.one 1318 Edges.chunk01318)) (.fork 1328 (.one 1328 Edges.chunk01328)
    (.one 1329 Edges.chunk01329)))) (.fork 1359 (.fork 1331 (.fork 1330 (.one 1330 Edges.chunk01330) (.one 1331
    Edges.chunk01331)) (.fork 1332 (.one 1332 Edges.chunk01332) (.one 1359 Edges.chunk01359))) (.fork 1361
    (.fork 1360 (.one 1360 Edges.chunk01360) (.one 1361 Edges.chunk01361)) (.fork 1362 (.one 1362 Edges.chunk01362)
    (.one 1363 Edges.chunk01363))))))
  gauge := ChunkTree.get (.one 340 Gauges.chunk00340)
  start := ChunkTree.get (.fork 152 (.fork 150 (.fork 130 (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 130
    OutputStarts.chunk00130)) (.one 150 OutputStarts.chunk00150)) (.fork 151 (.one 151 OutputStarts.chunk00151)
    (.one 152 OutputStarts.chunk00152))) (.fork 166 (.fork 164 (.one 164 OutputStarts.chunk00164) (.one 166
    OutputStarts.chunk00166)) (.fork 169 (.one 169 OutputStarts.chunk00169) (.one 170 OutputStarts.chunk00170))))
  out := ChunkTree.get (.fork 14237 (.fork 12864 (.fork 12806 (.fork 11790 (.fork 11752 (.fork 11751 (.fork 11743
    (.one 11743 Outputs.chunk11743) (.one 11751 Outputs.chunk11751)) (.one 11752 Outputs.chunk11752)) (.fork 11768
    (.fork 11760 (.one 11760 Outputs.chunk11760) (.one 11768 Outputs.chunk11768)) (.one 11790 Outputs.chunk11790)))
    (.fork 12790 (.fork 12789 (.fork 11798 (.one 11798 Outputs.chunk11798) (.one 12789 Outputs.chunk12789))
    (.one 12790 Outputs.chunk12790)) (.fork 12798 (.one 12798 Outputs.chunk12798) (.one 12806 Outputs.chunk12806))))
    (.fork 12839 (.fork 12823 (.fork 12822 (.fork 12814 (.one 12814 Outputs.chunk12814) (.one 12822
    Outputs.chunk12822)) (.one 12823 Outputs.chunk12823)) (.fork 12831 (.one 12831 Outputs.chunk12831) (.one 12839
    Outputs.chunk12839))) (.fork 12855 (.fork 12848 (.fork 12847 (.one 12847 Outputs.chunk12847) (.one 12848
    Outputs.chunk12848)) (.one 12855 Outputs.chunk12855)) (.fork 12856 (.one 12856 Outputs.chunk12856) (.one 12864
    Outputs.chunk12864))))) (.fork 14223 (.fork 14156 (.fork 14150 (.fork 12881 (.fork 12873 (.one 12873
    Outputs.chunk12873) (.one 12881 Outputs.chunk12881)) (.one 14150 Outputs.chunk14150)) (.fork 14154 (.fork 14152
    (.one 14152 Outputs.chunk14152) (.one 14154 Outputs.chunk14154)) (.one 14156 Outputs.chunk14156))) (.fork 14221
    (.fork 14161 (.fork 14158 (.one 14158 Outputs.chunk14158) (.one 14161 Outputs.chunk14161)) (.one 14221
    Outputs.chunk14221)) (.fork 14222 (.one 14222 Outputs.chunk14222) (.one 14223 Outputs.chunk14223)))) (.fork 14230
    (.fork 14226 (.fork 14225 (.fork 14224 (.one 14224 Outputs.chunk14224) (.one 14225 Outputs.chunk14225))
    (.one 14226 Outputs.chunk14226)) (.fork 14227 (.one 14227 Outputs.chunk14227) (.one 14230 Outputs.chunk14230)))
    (.fork 14234 (.fork 14233 (.fork 14232 (.one 14232 Outputs.chunk14232) (.one 14233 Outputs.chunk14233))
    (.one 14234 Outputs.chunk14234)) (.fork 14236 (.one 14236 Outputs.chunk14236) (.one 14237
    Outputs.chunk14237)))))) (.fork 14956 (.fork 14874 (.fork 14247 (.fork 14243 (.fork 14239 (.fork 14238
    (.one 14238 Outputs.chunk14238) (.one 14239 Outputs.chunk14239)) (.one 14243 Outputs.chunk14243)) (.fork 14246
    (.fork 14245 (.one 14245 Outputs.chunk14245) (.one 14246 Outputs.chunk14246)) (.one 14247 Outputs.chunk14247)))
    (.fork 14870 (.fork 14868 (.fork 14839 (.one 14839 Outputs.chunk14839) (.one 14868 Outputs.chunk14868))
    (.one 14870 Outputs.chunk14870)) (.fork 14872 (.one 14872 Outputs.chunk14872) (.one 14874 Outputs.chunk14874))))
    (.fork 14945 (.fork 14941 (.fork 14939 (.fork 14876 (.one 14876 Outputs.chunk14876) (.one 14939
    Outputs.chunk14939)) (.one 14941 Outputs.chunk14941)) (.fork 14943 (.one 14943 Outputs.chunk14943) (.one 14945
    Outputs.chunk14945))) (.fork 14951 (.fork 14950 (.fork 14948 (.one 14948 Outputs.chunk14948) (.one 14950
    Outputs.chunk14950)) (.one 14951 Outputs.chunk14951)) (.fork 14954 (.one 14954 Outputs.chunk14954) (.one 14956
    Outputs.chunk14956))))) (.fork 15118 (.fork 15113 (.fork 14965 (.fork 14963 (.fork 14961 (.one 14961
    Outputs.chunk14961) (.one 14963 Outputs.chunk14963)) (.one 14965 Outputs.chunk14965)) (.fork 15112 (.fork 15111
    (.one 15111 Outputs.chunk15111) (.one 15112 Outputs.chunk15112)) (.one 15113 Outputs.chunk15113))) (.fork 15116
    (.fork 15115 (.fork 15114 (.one 15114 Outputs.chunk15114) (.one 15115 Outputs.chunk15115)) (.one 15116
    Outputs.chunk15116)) (.fork 15117 (.one 15117 Outputs.chunk15117) (.one 15118 Outputs.chunk15118)))) (.fork 15123
    (.fork 15121 (.fork 15120 (.fork 15119 (.one 15119 Outputs.chunk15119) (.one 15120 Outputs.chunk15120))
    (.one 15121 Outputs.chunk15121)) (.fork 15122 (.one 15122 Outputs.chunk15122) (.one 15123 Outputs.chunk15123)))
    (.fork 15126 (.fork 15125 (.fork 15124 (.one 15124 Outputs.chunk15124) (.one 15125 Outputs.chunk15125))
    (.one 15126 Outputs.chunk15126)) (.fork 15127 (.one 15127 Outputs.chunk15127) (.one 15128
    Outputs.chunk15128)))))))
  cstart := ChunkTree.get (.fork 149 (.fork 113 (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 113
    CopyStarts.chunk00113)) (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 149 CopyStarts.chunk00149))) (.fork 151
    (.fork 150 (.one 150 CopyStarts.chunk00150) (.one 151 CopyStarts.chunk00151)) (.fork 152 (.one 152
    CopyStarts.chunk00152) (.one 170 CopyStarts.chunk00170))))
  copy := ChunkTree.get (.fork 844 (.fork 809 (.fork 806 (.fork 805 (.fork 795 (.one 795 Copies.chunk00795) (.one 805
    Copies.chunk00805)) (.one 806 Copies.chunk00806)) (.fork 808 (.fork 807 (.one 807 Copies.chunk00807) (.one 808
    Copies.chunk00808)) (.one 809 Copies.chunk00809))) (.fork 842 (.fork 841 (.fork 840 (.one 840 Copies.chunk00840)
    (.one 841 Copies.chunk00841)) (.one 842 Copies.chunk00842)) (.fork 843 (.one 843 Copies.chunk00843) (.one 844
    Copies.chunk00844)))) (.fork 992 (.fork 847 (.fork 846 (.fork 845 (.one 845 Copies.chunk00845) (.one 846
    Copies.chunk00846)) (.one 847 Copies.chunk00847)) (.fork 849 (.fork 848 (.one 848 Copies.chunk00848) (.one 849
    Copies.chunk00849)) (.one 992 Copies.chunk00992))) (.fork 1003 (.fork 995 (.fork 994 (.one 994 Copies.chunk00994)
    (.one 995 Copies.chunk00995)) (.one 1003 Copies.chunk01003)) (.fork 1004 (.one 1004 Copies.chunk01004) (.one 1005
    Copies.chunk01005)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 348160 to 348167. -/
theorem rows000 : run test 348160 8 = true := by decide +kernel
/-- Rows 348168 to 348175. -/
theorem rows001 : run test 348168 8 = true := by decide +kernel
/-- Rows 348176 to 348183. -/
theorem rows002 : run test 348176 8 = true := by decide +kernel
/-- Rows 348184 to 348191. -/
theorem rows003 : run test 348184 8 = true := by decide +kernel
/-- Rows 348192 to 348199. -/
theorem rows004 : run test 348192 8 = true := by decide +kernel
/-- Rows 348200 to 348207. -/
theorem rows005 : run test 348200 8 = true := by decide +kernel
/-- Rows 348208 to 348215. -/
theorem rows006 : run test 348208 8 = true := by decide +kernel
/-- Rows 348216 to 348223. -/
theorem rows007 : run test 348216 8 = true := by decide +kernel
/-- Rows 348224 to 348231. -/
theorem rows008 : run test 348224 8 = true := by decide +kernel
/-- Rows 348232 to 348239. -/
theorem rows009 : run test 348232 8 = true := by decide +kernel
/-- Rows 348240 to 348247. -/
theorem rows010 : run test 348240 8 = true := by decide +kernel
/-- Rows 348248 to 348255. -/
theorem rows011 : run test 348248 8 = true := by decide +kernel
/-- Rows 348256 to 348263. -/
theorem rows012 : run test 348256 8 = true := by decide +kernel
/-- Rows 348264 to 348271. -/
theorem rows013 : run test 348264 8 = true := by decide +kernel
/-- Rows 348272 to 348279. -/
theorem rows014 : run test 348272 8 = true := by decide +kernel
/-- Rows 348280 to 348287. -/
theorem rows015 : run test 348280 8 = true := by decide +kernel
/-- Rows 348288 to 348295. -/
theorem rows016 : run test 348288 8 = true := by decide +kernel
/-- Rows 348296 to 348303. -/
theorem rows017 : run test 348296 8 = true := by decide +kernel
/-- Rows 348304 to 348311. -/
theorem rows018 : run test 348304 8 = true := by decide +kernel
/-- Rows 348312 to 348319. -/
theorem rows019 : run test 348312 8 = true := by decide +kernel
/-- Rows 348320 to 348327. -/
theorem rows020 : run test 348320 8 = true := by decide +kernel
/-- Rows 348328 to 348335. -/
theorem rows021 : run test 348328 8 = true := by decide +kernel
/-- Rows 348336 to 348343. -/
theorem rows022 : run test 348336 8 = true := by decide +kernel
/-- Rows 348344 to 348351. -/
theorem rows023 : run test 348344 8 = true := by decide +kernel
/-- Rows 348352 to 348359. -/
theorem rows024 : run test 348352 8 = true := by decide +kernel
/-- Rows 348360 to 348367. -/
theorem rows025 : run test 348360 8 = true := by decide +kernel
/-- Rows 348368 to 348375. -/
theorem rows026 : run test 348368 8 = true := by decide +kernel
/-- Rows 348376 to 348383. -/
theorem rows027 : run test 348376 8 = true := by decide +kernel
/-- Rows 348384 to 348391. -/
theorem rows028 : run test 348384 8 = true := by decide +kernel
/-- Rows 348392 to 348399. -/
theorem rows029 : run test 348392 8 = true := by decide +kernel
/-- Rows 348400 to 348407. -/
theorem rows030 : run test 348400 8 = true := by decide +kernel
/-- Rows 348408 to 348415. -/
theorem rows031 : run test 348408 8 = true := by decide +kernel
/-- Rows 348416 to 348423. -/
theorem rows032 : run test 348416 8 = true := by decide +kernel
/-- Rows 348424 to 348431. -/
theorem rows033 : run test 348424 8 = true := by decide +kernel
/-- Rows 348432 to 348439. -/
theorem rows034 : run test 348432 8 = true := by decide +kernel
/-- Rows 348440 to 348447. -/
theorem rows035 : run test 348440 8 = true := by decide +kernel
/-- Rows 348448 to 348455. -/
theorem rows036 : run test 348448 8 = true := by decide +kernel
/-- Rows 348456 to 348463. -/
theorem rows037 : run test 348456 8 = true := by decide +kernel
/-- Rows 348464 to 348471. -/
theorem rows038 : run test 348464 8 = true := by decide +kernel
/-- Rows 348472 to 348479. -/
theorem rows039 : run test 348472 8 = true := by decide +kernel
/-- Rows 348480 to 348487. -/
theorem rows040 : run test 348480 8 = true := by decide +kernel
/-- Rows 348488 to 348495. -/
theorem rows041 : run test 348488 8 = true := by decide +kernel
/-- Rows 348496 to 348503. -/
theorem rows042 : run test 348496 8 = true := by decide +kernel
/-- Rows 348504 to 348511. -/
theorem rows043 : run test 348504 8 = true := by decide +kernel
/-- Rows 348512 to 348519. -/
theorem rows044 : run test 348512 8 = true := by decide +kernel
/-- Rows 348520 to 348527. -/
theorem rows045 : run test 348520 8 = true := by decide +kernel
/-- Rows 348528 to 348535. -/
theorem rows046 : run test 348528 8 = true := by decide +kernel
/-- Rows 348536 to 348543. -/
theorem rows047 : run test 348536 8 = true := by decide +kernel
/-- Rows 348544 to 348551. -/
theorem rows048 : run test 348544 8 = true := by decide +kernel
/-- Rows 348552 to 348559. -/
theorem rows049 : run test 348552 8 = true := by decide +kernel
/-- Rows 348560 to 348567. -/
theorem rows050 : run test 348560 8 = true := by decide +kernel
/-- Rows 348568 to 348575. -/
theorem rows051 : run test 348568 8 = true := by decide +kernel
/-- Rows 348576 to 348583. -/
theorem rows052 : run test 348576 8 = true := by decide +kernel
/-- Rows 348584 to 348591. -/
theorem rows053 : run test 348584 8 = true := by decide +kernel
/-- Rows 348592 to 348599. -/
theorem rows054 : run test 348592 8 = true := by decide +kernel
/-- Rows 348600 to 348607. -/
theorem rows055 : run test 348600 8 = true := by decide +kernel
/-- Rows 348608 to 348615. -/
theorem rows056 : run test 348608 8 = true := by decide +kernel
/-- Rows 348616 to 348623. -/
theorem rows057 : run test 348616 8 = true := by decide +kernel
/-- Rows 348624 to 348631. -/
theorem rows058 : run test 348624 8 = true := by decide +kernel
/-- Rows 348632 to 348639. -/
theorem rows059 : run test 348632 8 = true := by decide +kernel
/-- Rows 348640 to 348647. -/
theorem rows060 : run test 348640 8 = true := by decide +kernel
/-- Rows 348648 to 348655. -/
theorem rows061 : run test 348648 8 = true := by decide +kernel
/-- Rows 348656 to 348663. -/
theorem rows062 : run test 348656 8 = true := by decide +kernel
/-- Rows 348664 to 348671. -/
theorem rows063 : run test 348664 8 = true := by decide +kernel
/-- Rows 348672 to 348679. -/
theorem rows064 : run test 348672 8 = true := by decide +kernel
/-- Rows 348680 to 348687. -/
theorem rows065 : run test 348680 8 = true := by decide +kernel
/-- Rows 348688 to 348695. -/
theorem rows066 : run test 348688 8 = true := by decide +kernel
/-- Rows 348696 to 348703. -/
theorem rows067 : run test 348696 8 = true := by decide +kernel
/-- Rows 348704 to 348711. -/
theorem rows068 : run test 348704 8 = true := by decide +kernel
/-- Rows 348712 to 348719. -/
theorem rows069 : run test 348712 8 = true := by decide +kernel
/-- Rows 348720 to 348727. -/
theorem rows070 : run test 348720 8 = true := by decide +kernel
/-- Rows 348728 to 348735. -/
theorem rows071 : run test 348728 8 = true := by decide +kernel
/-- Rows 348736 to 348743. -/
theorem rows072 : run test 348736 8 = true := by decide +kernel
/-- Rows 348744 to 348751. -/
theorem rows073 : run test 348744 8 = true := by decide +kernel
/-- Rows 348752 to 348759. -/
theorem rows074 : run test 348752 8 = true := by decide +kernel
/-- Rows 348760 to 348767. -/
theorem rows075 : run test 348760 8 = true := by decide +kernel
/-- Rows 348768 to 348775. -/
theorem rows076 : run test 348768 8 = true := by decide +kernel
/-- Rows 348776 to 348783. -/
theorem rows077 : run test 348776 8 = true := by decide +kernel
/-- Rows 348784 to 348791. -/
theorem rows078 : run test 348784 8 = true := by decide +kernel
/-- Rows 348792 to 348799. -/
theorem rows079 : run test 348792 8 = true := by decide +kernel
/-- Rows 348800 to 348807. -/
theorem rows080 : run test 348800 8 = true := by decide +kernel
/-- Rows 348808 to 348815. -/
theorem rows081 : run test 348808 8 = true := by decide +kernel
/-- Rows 348816 to 348823. -/
theorem rows082 : run test 348816 8 = true := by decide +kernel
/-- Rows 348824 to 348831. -/
theorem rows083 : run test 348824 8 = true := by decide +kernel
/-- Rows 348832 to 348839. -/
theorem rows084 : run test 348832 8 = true := by decide +kernel
/-- Rows 348840 to 348847. -/
theorem rows085 : run test 348840 8 = true := by decide +kernel
/-- Rows 348848 to 348855. -/
theorem rows086 : run test 348848 8 = true := by decide +kernel
/-- Rows 348856 to 348863. -/
theorem rows087 : run test 348856 8 = true := by decide +kernel
/-- Rows 348864 to 348871. -/
theorem rows088 : run test 348864 8 = true := by decide +kernel
/-- Rows 348872 to 348879. -/
theorem rows089 : run test 348872 8 = true := by decide +kernel
/-- Rows 348880 to 348887. -/
theorem rows090 : run test 348880 8 = true := by decide +kernel
/-- Rows 348888 to 348895. -/
theorem rows091 : run test 348888 8 = true := by decide +kernel
/-- Rows 348896 to 348903. -/
theorem rows092 : run test 348896 8 = true := by decide +kernel
/-- Rows 348904 to 348911. -/
theorem rows093 : run test 348904 8 = true := by decide +kernel
/-- Rows 348912 to 348919. -/
theorem rows094 : run test 348912 8 = true := by decide +kernel
/-- Rows 348920 to 348927. -/
theorem rows095 : run test 348920 8 = true := by decide +kernel
/-- Rows 348928 to 348935. -/
theorem rows096 : run test 348928 8 = true := by decide +kernel
/-- Rows 348936 to 348943. -/
theorem rows097 : run test 348936 8 = true := by decide +kernel
/-- Rows 348944 to 348951. -/
theorem rows098 : run test 348944 8 = true := by decide +kernel
/-- Rows 348952 to 348959. -/
theorem rows099 : run test 348952 8 = true := by decide +kernel
/-- Rows 348960 to 348967. -/
theorem rows100 : run test 348960 8 = true := by decide +kernel
/-- Rows 348968 to 348975. -/
theorem rows101 : run test 348968 8 = true := by decide +kernel
/-- Rows 348976 to 348983. -/
theorem rows102 : run test 348976 8 = true := by decide +kernel
/-- Rows 348984 to 348991. -/
theorem rows103 : run test 348984 8 = true := by decide +kernel
/-- Rows 348992 to 348999. -/
theorem rows104 : run test 348992 8 = true := by decide +kernel
/-- Rows 349000 to 349007. -/
theorem rows105 : run test 349000 8 = true := by decide +kernel
/-- Rows 349008 to 349015. -/
theorem rows106 : run test 349008 8 = true := by decide +kernel
/-- Rows 349016 to 349023. -/
theorem rows107 : run test 349016 8 = true := by decide +kernel
/-- Rows 349024 to 349031. -/
theorem rows108 : run test 349024 8 = true := by decide +kernel
/-- Rows 349032 to 349039. -/
theorem rows109 : run test 349032 8 = true := by decide +kernel
/-- Rows 349040 to 349047. -/
theorem rows110 : run test 349040 8 = true := by decide +kernel
/-- Rows 349048 to 349055. -/
theorem rows111 : run test 349048 8 = true := by decide +kernel
/-- Rows 349056 to 349063. -/
theorem rows112 : run test 349056 8 = true := by decide +kernel
/-- Rows 349064 to 349071. -/
theorem rows113 : run test 349064 8 = true := by decide +kernel
/-- Rows 349072 to 349079. -/
theorem rows114 : run test 349072 8 = true := by decide +kernel
/-- Rows 349080 to 349087. -/
theorem rows115 : run test 349080 8 = true := by decide +kernel
/-- Rows 349088 to 349095. -/
theorem rows116 : run test 349088 8 = true := by decide +kernel
/-- Rows 349096 to 349103. -/
theorem rows117 : run test 349096 8 = true := by decide +kernel
/-- Rows 349104 to 349111. -/
theorem rows118 : run test 349104 8 = true := by decide +kernel
/-- Rows 349112 to 349119. -/
theorem rows119 : run test 349112 8 = true := by decide +kernel
/-- Rows 349120 to 349127. -/
theorem rows120 : run test 349120 8 = true := by decide +kernel
/-- Rows 349128 to 349135. -/
theorem rows121 : run test 349128 8 = true := by decide +kernel
/-- Rows 349136 to 349143. -/
theorem rows122 : run test 349136 8 = true := by decide +kernel
/-- Rows 349144 to 349151. -/
theorem rows123 : run test 349144 8 = true := by decide +kernel
/-- Rows 349152 to 349159. -/
theorem rows124 : run test 349152 8 = true := by decide +kernel
/-- Rows 349160 to 349167. -/
theorem rows125 : run test 349160 8 = true := by decide +kernel
/-- Rows 349168 to 349175. -/
theorem rows126 : run test 349168 8 = true := by decide +kernel
/-- Rows 349176 to 349183. -/
theorem rows127 : run test 349176 8 = true := by decide +kernel

/-- Rows 348160 to 348287 pass. -/
theorem upto0016 : Upto test 348160 128 :=
  Upto.nil (p := test) (a := 348160) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 348160 to 348415 pass. -/
theorem upto0032 : Upto test 348160 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 348160 to 348543 pass. -/
theorem upto0048 : Upto test 348160 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 348160 to 348671 pass. -/
theorem upto0064 : Upto test 348160 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 348160 to 348799 pass. -/
theorem upto0080 : Upto test 348160 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 348160 to 348927 pass. -/
theorem upto0096 : Upto test 348160 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 348160 to 349055 pass. -/
theorem upto0112 : Upto test 348160 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 348160 to 349183 pass. -/
theorem rows : Upto test 348160 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part340
