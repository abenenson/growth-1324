import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part184
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part194

/-! Rows 350208 to 351231 of the row test, window 342 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part342` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part342
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[922,925,927,935,1209,1210,1211,1231,1232,1233,1322,1323,1324,1367,
    1368,1369,1370,1371],[342],[115,116,151,153,154,165,170,171],[11963,11993,11994,12023,12024,12078,12086,12087,
    14186,14188,14191,14192,14193,14195,14198,14199,14200,14337,14338,14339,14340,14341,14342,14343,14344,14345,14346,
    14347,14348,14349,14351,14352,14353,14354,14355,14356,14904,14906,14909,14911,14913,14915,14917,15143,15144,15145,
    15146,15147,15148,15149,15150,15151,15152,15153,15154,15155,15156,15157,15158,15159,15160,15161,15162,15163,15164,
    15165,15166,15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,
    15184,15185,15186,15187,15188,15189,15190,15191,15192,15193,15194,15195,15196],[115,116,151,153,154,171],[818,819,
    820,821,822,823,825,826,998,999,1000,1001,1015,1016,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,
    1090],[0,3,5,7,8,9,11,12,13,14,16,17,18,19,20,21,23,25,26,27,29,30,31,32,33],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1232 (.fork 1209 (.fork 927 (.fork 925 (.fork 922 (.one 922 Edges.chunk00922)
    (.one 925 Edges.chunk00925)) (.one 927 Edges.chunk00927)) (.fork 935 (.one 935 Edges.chunk00935) (.one 1209
    Edges.chunk01209))) (.fork 1211 (.fork 1210 (.one 1210 Edges.chunk01210) (.one 1211 Edges.chunk01211))
    (.fork 1231 (.one 1231 Edges.chunk01231) (.one 1232 Edges.chunk01232)))) (.fork 1367 (.fork 1323 (.fork 1322
    (.fork 1233 (.one 1233 Edges.chunk01233) (.one 1322 Edges.chunk01322)) (.one 1323 Edges.chunk01323)) (.fork 1324
    (.one 1324 Edges.chunk01324) (.one 1367 Edges.chunk01367))) (.fork 1369 (.fork 1368 (.one 1368 Edges.chunk01368)
    (.one 1369 Edges.chunk01369)) (.fork 1370 (.one 1370 Edges.chunk01370) (.one 1371 Edges.chunk01371)))))
  gauge := ChunkTree.get (.one 342 Gauges.chunk00342)
  start := ChunkTree.get (.fork 153 (.fork 116 (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 116
    OutputStarts.chunk00116)) (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 153 OutputStarts.chunk00153)))
    (.fork 165 (.fork 154 (.one 154 OutputStarts.chunk00154) (.one 165 OutputStarts.chunk00165)) (.fork 170 (.one 170
    OutputStarts.chunk00170) (.one 171 OutputStarts.chunk00171))))
  out := ChunkTree.get (.fork 15148 (.fork 14344 (.fork 14193 (.fork 12086 (.fork 12023 (.fork 11993 (.fork 11963
    (.one 11963 Outputs.chunk11963) (.one 11993 Outputs.chunk11993)) (.fork 11994 (.one 11994 Outputs.chunk11994)
    (.one 12023 Outputs.chunk12023))) (.fork 12078 (.fork 12024 (.one 12024 Outputs.chunk12024) (.one 12078
    Outputs.chunk12078)) (.one 12086 Outputs.chunk12086))) (.fork 14188 (.fork 14186 (.fork 12087 (.one 12087
    Outputs.chunk12087) (.one 14186 Outputs.chunk14186)) (.one 14188 Outputs.chunk14188)) (.fork 14192 (.fork 14191
    (.one 14191 Outputs.chunk14191) (.one 14192 Outputs.chunk14192)) (.one 14193 Outputs.chunk14193)))) (.fork 14338
    (.fork 14199 (.fork 14198 (.fork 14195 (.one 14195 Outputs.chunk14195) (.one 14198 Outputs.chunk14198))
    (.one 14199 Outputs.chunk14199)) (.fork 14337 (.fork 14200 (.one 14200 Outputs.chunk14200) (.one 14337
    Outputs.chunk14337)) (.one 14338 Outputs.chunk14338))) (.fork 14341 (.fork 14340 (.fork 14339 (.one 14339
    Outputs.chunk14339) (.one 14340 Outputs.chunk14340)) (.one 14341 Outputs.chunk14341)) (.fork 14343 (.fork 14342
    (.one 14342 Outputs.chunk14342) (.one 14343 Outputs.chunk14343)) (.one 14344 Outputs.chunk14344))))) (.fork 14904
    (.fork 14351 (.fork 14347 (.fork 14346 (.fork 14345 (.one 14345 Outputs.chunk14345) (.one 14346
    Outputs.chunk14346)) (.one 14347 Outputs.chunk14347)) (.fork 14349 (.fork 14348 (.one 14348 Outputs.chunk14348)
    (.one 14349 Outputs.chunk14349)) (.one 14351 Outputs.chunk14351))) (.fork 14354 (.fork 14353 (.fork 14352
    (.one 14352 Outputs.chunk14352) (.one 14353 Outputs.chunk14353)) (.one 14354 Outputs.chunk14354)) (.fork 14356
    (.fork 14355 (.one 14355 Outputs.chunk14355) (.one 14356 Outputs.chunk14356)) (.one 14904 Outputs.chunk14904))))
    (.fork 14917 (.fork 14911 (.fork 14909 (.fork 14906 (.one 14906 Outputs.chunk14906) (.one 14909
    Outputs.chunk14909)) (.one 14911 Outputs.chunk14911)) (.fork 14915 (.fork 14913 (.one 14913 Outputs.chunk14913)
    (.one 14915 Outputs.chunk14915)) (.one 14917 Outputs.chunk14917))) (.fork 15145 (.fork 15144 (.fork 15143
    (.one 15143 Outputs.chunk15143) (.one 15144 Outputs.chunk15144)) (.one 15145 Outputs.chunk15145)) (.fork 15147
    (.fork 15146 (.one 15146 Outputs.chunk15146) (.one 15147 Outputs.chunk15147)) (.one 15148
    Outputs.chunk15148)))))) (.fork 15172 (.fork 15160 (.fork 15154 (.fork 15151 (.fork 15150 (.fork 15149
    (.one 15149 Outputs.chunk15149) (.one 15150 Outputs.chunk15150)) (.one 15151 Outputs.chunk15151)) (.fork 15153
    (.fork 15152 (.one 15152 Outputs.chunk15152) (.one 15153 Outputs.chunk15153)) (.one 15154 Outputs.chunk15154)))
    (.fork 15157 (.fork 15156 (.fork 15155 (.one 15155 Outputs.chunk15155) (.one 15156 Outputs.chunk15156))
    (.one 15157 Outputs.chunk15157)) (.fork 15159 (.fork 15158 (.one 15158 Outputs.chunk15158) (.one 15159
    Outputs.chunk15159)) (.one 15160 Outputs.chunk15160)))) (.fork 15166 (.fork 15163 (.fork 15162 (.fork 15161
    (.one 15161 Outputs.chunk15161) (.one 15162 Outputs.chunk15162)) (.one 15163 Outputs.chunk15163)) (.fork 15165
    (.fork 15164 (.one 15164 Outputs.chunk15164) (.one 15165 Outputs.chunk15165)) (.one 15166 Outputs.chunk15166)))
    (.fork 15169 (.fork 15168 (.fork 15167 (.one 15167 Outputs.chunk15167) (.one 15168 Outputs.chunk15168))
    (.one 15169 Outputs.chunk15169)) (.fork 15171 (.fork 15170 (.one 15170 Outputs.chunk15170) (.one 15171
    Outputs.chunk15171)) (.one 15172 Outputs.chunk15172))))) (.fork 15184 (.fork 15178 (.fork 15175 (.fork 15174
    (.fork 15173 (.one 15173 Outputs.chunk15173) (.one 15174 Outputs.chunk15174)) (.one 15175 Outputs.chunk15175))
    (.fork 15177 (.fork 15176 (.one 15176 Outputs.chunk15176) (.one 15177 Outputs.chunk15177)) (.one 15178
    Outputs.chunk15178))) (.fork 15181 (.fork 15180 (.fork 15179 (.one 15179 Outputs.chunk15179) (.one 15180
    Outputs.chunk15180)) (.one 15181 Outputs.chunk15181)) (.fork 15183 (.fork 15182 (.one 15182 Outputs.chunk15182)
    (.one 15183 Outputs.chunk15183)) (.one 15184 Outputs.chunk15184)))) (.fork 15190 (.fork 15187 (.fork 15186
    (.fork 15185 (.one 15185 Outputs.chunk15185) (.one 15186 Outputs.chunk15186)) (.one 15187 Outputs.chunk15187))
    (.fork 15189 (.fork 15188 (.one 15188 Outputs.chunk15188) (.one 15189 Outputs.chunk15189)) (.one 15190
    Outputs.chunk15190))) (.fork 15193 (.fork 15192 (.fork 15191 (.one 15191 Outputs.chunk15191) (.one 15192
    Outputs.chunk15192)) (.one 15193 Outputs.chunk15193)) (.fork 15195 (.fork 15194 (.one 15194 Outputs.chunk15194)
    (.one 15195 Outputs.chunk15195)) (.one 15196 Outputs.chunk15196)))))))
  cstart := ChunkTree.get (.fork 151 (.fork 116 (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 116
    CopyStarts.chunk00116)) (.one 151 CopyStarts.chunk00151)) (.fork 154 (.fork 153 (.one 153 CopyStarts.chunk00153)
    (.one 154 CopyStarts.chunk00154)) (.one 171 CopyStarts.chunk00171)))
  copy := ChunkTree.get (.fork 1016 (.fork 825 (.fork 821 (.fork 819 (.fork 818 (.one 818 Copies.chunk00818)
    (.one 819 Copies.chunk00819)) (.fork 820 (.one 820 Copies.chunk00820) (.one 821 Copies.chunk00821))) (.fork 823
    (.fork 822 (.one 822 Copies.chunk00822) (.one 823 Copies.chunk00823)) (.one 825 Copies.chunk00825))) (.fork 1000
    (.fork 998 (.fork 826 (.one 826 Copies.chunk00826) (.one 998 Copies.chunk00998)) (.fork 999 (.one 999
    Copies.chunk00999) (.one 1000 Copies.chunk01000))) (.fork 1015 (.fork 1001 (.one 1001 Copies.chunk01001)
    (.one 1015 Copies.chunk01015)) (.one 1016 Copies.chunk01016)))) (.fork 1084 (.fork 1081 (.fork 1079 (.fork 1078
    (.one 1078 Copies.chunk01078) (.one 1079 Copies.chunk01079)) (.fork 1080 (.one 1080 Copies.chunk01080) (.one 1081
    Copies.chunk01081))) (.fork 1083 (.fork 1082 (.one 1082 Copies.chunk01082) (.one 1083 Copies.chunk01083))
    (.one 1084 Copies.chunk01084))) (.fork 1087 (.fork 1086 (.fork 1085 (.one 1085 Copies.chunk01085) (.one 1086
    Copies.chunk01086)) (.one 1087 Copies.chunk01087)) (.fork 1089 (.fork 1088 (.one 1088 Copies.chunk01088)
    (.one 1089 Copies.chunk01089)) (.one 1090 Copies.chunk01090)))))
  label := ChunkTree.get (.fork 18 (.fork 11 (.fork 7 (.fork 3 (.fork 0 (.one 0 Labels.chunk00000) (.one 3
    Labels.chunk00003)) (.fork 5 (.one 5 Labels.chunk00005) (.one 7 Labels.chunk00007))) (.fork 9 (.fork 8 (.one 8
    Labels.chunk00008) (.one 9 Labels.chunk00009)) (.one 11 Labels.chunk00011))) (.fork 14 (.fork 13 (.fork 12
    (.one 12 Labels.chunk00012) (.one 13 Labels.chunk00013)) (.one 14 Labels.chunk00014)) (.fork 17 (.fork 16
    (.one 16 Labels.chunk00016) (.one 17 Labels.chunk00017)) (.one 18 Labels.chunk00018)))) (.fork 26 (.fork 21
    (.fork 20 (.fork 19 (.one 19 Labels.chunk00019) (.one 20 Labels.chunk00020)) (.one 21 Labels.chunk00021))
    (.fork 25 (.fork 23 (.one 23 Labels.chunk00023) (.one 25 Labels.chunk00025)) (.one 26 Labels.chunk00026)))
    (.fork 30 (.fork 29 (.fork 27 (.one 27 Labels.chunk00027) (.one 29 Labels.chunk00029)) (.one 30
    Labels.chunk00030)) (.fork 32 (.fork 31 (.one 31 Labels.chunk00031) (.one 32 Labels.chunk00032)) (.one 33
    Labels.chunk00033)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 350208 to 350215. -/
theorem rows000 : run test 350208 8 = true := by decide +kernel
/-- Rows 350216 to 350223. -/
theorem rows001 : run test 350216 8 = true := by decide +kernel
/-- Rows 350224 to 350231. -/
theorem rows002 : run test 350224 8 = true := by decide +kernel
/-- Rows 350232 to 350239. -/
theorem rows003 : run test 350232 8 = true := by decide +kernel
/-- Rows 350240 to 350247. -/
theorem rows004 : run test 350240 8 = true := by decide +kernel
/-- Rows 350248 to 350255. -/
theorem rows005 : run test 350248 8 = true := by decide +kernel
/-- Rows 350256 to 350263. -/
theorem rows006 : run test 350256 8 = true := by decide +kernel
/-- Rows 350264 to 350271. -/
theorem rows007 : run test 350264 8 = true := by decide +kernel
/-- Rows 350272 to 350279. -/
theorem rows008 : run test 350272 8 = true := by decide +kernel
/-- Rows 350280 to 350287. -/
theorem rows009 : run test 350280 8 = true := by decide +kernel
/-- Rows 350288 to 350295. -/
theorem rows010 : run test 350288 8 = true := by decide +kernel
/-- Rows 350296 to 350303. -/
theorem rows011 : run test 350296 8 = true := by decide +kernel
/-- Rows 350304 to 350311. -/
theorem rows012 : run test 350304 8 = true := by decide +kernel
/-- Rows 350312 to 350319. -/
theorem rows013 : run test 350312 8 = true := by decide +kernel
/-- Rows 350320 to 350327. -/
theorem rows014 : run test 350320 8 = true := by decide +kernel
/-- Rows 350328 to 350335. -/
theorem rows015 : run test 350328 8 = true := by decide +kernel
/-- Rows 350336 to 350343. -/
theorem rows016 : run test 350336 8 = true := by decide +kernel
/-- Rows 350344 to 350351. -/
theorem rows017 : run test 350344 8 = true := by decide +kernel
/-- Rows 350352 to 350359. -/
theorem rows018 : run test 350352 8 = true := by decide +kernel
/-- Rows 350360 to 350367. -/
theorem rows019 : run test 350360 8 = true := by decide +kernel
/-- Rows 350368 to 350375. -/
theorem rows020 : run test 350368 8 = true := by decide +kernel
/-- Rows 350376 to 350383. -/
theorem rows021 : run test 350376 8 = true := by decide +kernel
/-- Rows 350384 to 350391. -/
theorem rows022 : run test 350384 8 = true := by decide +kernel
/-- Rows 350392 to 350399. -/
theorem rows023 : run test 350392 8 = true := by decide +kernel
/-- Rows 350400 to 350407. -/
theorem rows024 : run test 350400 8 = true := by decide +kernel
/-- Rows 350408 to 350415. -/
theorem rows025 : run test 350408 8 = true := by decide +kernel
/-- Rows 350416 to 350423. -/
theorem rows026 : run test 350416 8 = true := by decide +kernel
/-- Rows 350424 to 350431. -/
theorem rows027 : run test 350424 8 = true := by decide +kernel
/-- Rows 350432 to 350439. -/
theorem rows028 : run test 350432 8 = true := by decide +kernel
/-- Rows 350440 to 350447. -/
theorem rows029 : run test 350440 8 = true := by decide +kernel
/-- Rows 350448 to 350455. -/
theorem rows030 : run test 350448 8 = true := by decide +kernel
/-- Rows 350456 to 350463. -/
theorem rows031 : run test 350456 8 = true := by decide +kernel
/-- Rows 350464 to 350471. -/
theorem rows032 : run test 350464 8 = true := by decide +kernel
/-- Rows 350472 to 350479. -/
theorem rows033 : run test 350472 8 = true := by decide +kernel
/-- Rows 350480 to 350487. -/
theorem rows034 : run test 350480 8 = true := by decide +kernel
/-- Rows 350488 to 350495. -/
theorem rows035 : run test 350488 8 = true := by decide +kernel
/-- Rows 350496 to 350503. -/
theorem rows036 : run test 350496 8 = true := by decide +kernel
/-- Rows 350504 to 350511. -/
theorem rows037 : run test 350504 8 = true := by decide +kernel
/-- Rows 350512 to 350519. -/
theorem rows038 : run test 350512 8 = true := by decide +kernel
/-- Rows 350520 to 350527. -/
theorem rows039 : run test 350520 8 = true := by decide +kernel
/-- Rows 350528 to 350535. -/
theorem rows040 : run test 350528 8 = true := by decide +kernel
/-- Rows 350536 to 350543. -/
theorem rows041 : run test 350536 8 = true := by decide +kernel
/-- Rows 350544 to 350551. -/
theorem rows042 : run test 350544 8 = true := by decide +kernel
/-- Rows 350552 to 350559. -/
theorem rows043 : run test 350552 8 = true := by decide +kernel
/-- Rows 350560 to 350567. -/
theorem rows044 : run test 350560 8 = true := by decide +kernel
/-- Rows 350568 to 350575. -/
theorem rows045 : run test 350568 8 = true := by decide +kernel
/-- Rows 350576 to 350583. -/
theorem rows046 : run test 350576 8 = true := by decide +kernel
/-- Rows 350584 to 350591. -/
theorem rows047 : run test 350584 8 = true := by decide +kernel
/-- Rows 350592 to 350599. -/
theorem rows048 : run test 350592 8 = true := by decide +kernel
/-- Rows 350600 to 350607. -/
theorem rows049 : run test 350600 8 = true := by decide +kernel
/-- Rows 350608 to 350615. -/
theorem rows050 : run test 350608 8 = true := by decide +kernel
/-- Rows 350616 to 350623. -/
theorem rows051 : run test 350616 8 = true := by decide +kernel
/-- Rows 350624 to 350631. -/
theorem rows052 : run test 350624 8 = true := by decide +kernel
/-- Rows 350632 to 350639. -/
theorem rows053 : run test 350632 8 = true := by decide +kernel
/-- Rows 350640 to 350647. -/
theorem rows054 : run test 350640 8 = true := by decide +kernel
/-- Rows 350648 to 350655. -/
theorem rows055 : run test 350648 8 = true := by decide +kernel
/-- Rows 350656 to 350663. -/
theorem rows056 : run test 350656 8 = true := by decide +kernel
/-- Rows 350664 to 350671. -/
theorem rows057 : run test 350664 8 = true := by decide +kernel
/-- Rows 350672 to 350679. -/
theorem rows058 : run test 350672 8 = true := by decide +kernel
/-- Rows 350680 to 350687. -/
theorem rows059 : run test 350680 8 = true := by decide +kernel
/-- Rows 350688 to 350695. -/
theorem rows060 : run test 350688 8 = true := by decide +kernel
/-- Rows 350696 to 350703. -/
theorem rows061 : run test 350696 8 = true := by decide +kernel
/-- Rows 350704 to 350711. -/
theorem rows062 : run test 350704 8 = true := by decide +kernel
/-- Rows 350712 to 350719. -/
theorem rows063 : run test 350712 8 = true := by decide +kernel
/-- Rows 350720 to 350727. -/
theorem rows064 : run test 350720 8 = true := by decide +kernel
/-- Rows 350728 to 350735. -/
theorem rows065 : run test 350728 8 = true := by decide +kernel
/-- Rows 350736 to 350743. -/
theorem rows066 : run test 350736 8 = true := by decide +kernel
/-- Rows 350744 to 350751. -/
theorem rows067 : run test 350744 8 = true := by decide +kernel
/-- Rows 350752 to 350759. -/
theorem rows068 : run test 350752 8 = true := by decide +kernel
/-- Rows 350760 to 350767. -/
theorem rows069 : run test 350760 8 = true := by decide +kernel
/-- Rows 350768 to 350775. -/
theorem rows070 : run test 350768 8 = true := by decide +kernel
/-- Rows 350776 to 350783. -/
theorem rows071 : run test 350776 8 = true := by decide +kernel
/-- Rows 350784 to 350791. -/
theorem rows072 : run test 350784 8 = true := by decide +kernel
/-- Rows 350792 to 350799. -/
theorem rows073 : run test 350792 8 = true := by decide +kernel
/-- Rows 350800 to 350807. -/
theorem rows074 : run test 350800 8 = true := by decide +kernel
/-- Rows 350808 to 350815. -/
theorem rows075 : run test 350808 8 = true := by decide +kernel
/-- Rows 350816 to 350823. -/
theorem rows076 : run test 350816 8 = true := by decide +kernel
/-- Rows 350824 to 350831. -/
theorem rows077 : run test 350824 8 = true := by decide +kernel
/-- Rows 350832 to 350839. -/
theorem rows078 : run test 350832 8 = true := by decide +kernel
/-- Rows 350840 to 350847. -/
theorem rows079 : run test 350840 8 = true := by decide +kernel
/-- Rows 350848 to 350855. -/
theorem rows080 : run test 350848 8 = true := by decide +kernel
/-- Rows 350856 to 350863. -/
theorem rows081 : run test 350856 8 = true := by decide +kernel
/-- Rows 350864 to 350871. -/
theorem rows082 : run test 350864 8 = true := by decide +kernel
/-- Rows 350872 to 350879. -/
theorem rows083 : run test 350872 8 = true := by decide +kernel
/-- Rows 350880 to 350887. -/
theorem rows084 : run test 350880 8 = true := by decide +kernel
/-- Rows 350888 to 350895. -/
theorem rows085 : run test 350888 8 = true := by decide +kernel
/-- Rows 350896 to 350903. -/
theorem rows086 : run test 350896 8 = true := by decide +kernel
/-- Rows 350904 to 350911. -/
theorem rows087 : run test 350904 8 = true := by decide +kernel
/-- Rows 350912 to 350919. -/
theorem rows088 : run test 350912 8 = true := by decide +kernel
/-- Rows 350920 to 350927. -/
theorem rows089 : run test 350920 8 = true := by decide +kernel
/-- Rows 350928 to 350935. -/
theorem rows090 : run test 350928 8 = true := by decide +kernel
/-- Rows 350936 to 350943. -/
theorem rows091 : run test 350936 8 = true := by decide +kernel
/-- Rows 350944 to 350951. -/
theorem rows092 : run test 350944 8 = true := by decide +kernel
/-- Rows 350952 to 350959. -/
theorem rows093 : run test 350952 8 = true := by decide +kernel
/-- Rows 350960 to 350967. -/
theorem rows094 : run test 350960 8 = true := by decide +kernel
/-- Rows 350968 to 350975. -/
theorem rows095 : run test 350968 8 = true := by decide +kernel
/-- Rows 350976 to 350983. -/
theorem rows096 : run test 350976 8 = true := by decide +kernel
/-- Rows 350984 to 350991. -/
theorem rows097 : run test 350984 8 = true := by decide +kernel
/-- Rows 350992 to 350999. -/
theorem rows098 : run test 350992 8 = true := by decide +kernel
/-- Rows 351000 to 351007. -/
theorem rows099 : run test 351000 8 = true := by decide +kernel
/-- Rows 351008 to 351015. -/
theorem rows100 : run test 351008 8 = true := by decide +kernel
/-- Rows 351016 to 351023. -/
theorem rows101 : run test 351016 8 = true := by decide +kernel
/-- Rows 351024 to 351031. -/
theorem rows102 : run test 351024 8 = true := by decide +kernel
/-- Rows 351032 to 351039. -/
theorem rows103 : run test 351032 8 = true := by decide +kernel
/-- Rows 351040 to 351047. -/
theorem rows104 : run test 351040 8 = true := by decide +kernel
/-- Rows 351048 to 351055. -/
theorem rows105 : run test 351048 8 = true := by decide +kernel
/-- Rows 351056 to 351063. -/
theorem rows106 : run test 351056 8 = true := by decide +kernel
/-- Rows 351064 to 351071. -/
theorem rows107 : run test 351064 8 = true := by decide +kernel
/-- Rows 351072 to 351079. -/
theorem rows108 : run test 351072 8 = true := by decide +kernel
/-- Rows 351080 to 351087. -/
theorem rows109 : run test 351080 8 = true := by decide +kernel
/-- Rows 351088 to 351095. -/
theorem rows110 : run test 351088 8 = true := by decide +kernel
/-- Rows 351096 to 351103. -/
theorem rows111 : run test 351096 8 = true := by decide +kernel
/-- Rows 351104 to 351111. -/
theorem rows112 : run test 351104 8 = true := by decide +kernel
/-- Rows 351112 to 351119. -/
theorem rows113 : run test 351112 8 = true := by decide +kernel
/-- Rows 351120 to 351127. -/
theorem rows114 : run test 351120 8 = true := by decide +kernel
/-- Rows 351128 to 351135. -/
theorem rows115 : run test 351128 8 = true := by decide +kernel
/-- Rows 351136 to 351143. -/
theorem rows116 : run test 351136 8 = true := by decide +kernel
/-- Rows 351144 to 351151. -/
theorem rows117 : run test 351144 8 = true := by decide +kernel
/-- Rows 351152 to 351159. -/
theorem rows118 : run test 351152 8 = true := by decide +kernel
/-- Rows 351160 to 351167. -/
theorem rows119 : run test 351160 8 = true := by decide +kernel
/-- Rows 351168 to 351175. -/
theorem rows120 : run test 351168 8 = true := by decide +kernel
/-- Rows 351176 to 351183. -/
theorem rows121 : run test 351176 8 = true := by decide +kernel
/-- Rows 351184 to 351191. -/
theorem rows122 : run test 351184 8 = true := by decide +kernel
/-- Rows 351192 to 351199. -/
theorem rows123 : run test 351192 8 = true := by decide +kernel
/-- Rows 351200 to 351207. -/
theorem rows124 : run test 351200 8 = true := by decide +kernel
/-- Rows 351208 to 351215. -/
theorem rows125 : run test 351208 8 = true := by decide +kernel
/-- Rows 351216 to 351223. -/
theorem rows126 : run test 351216 8 = true := by decide +kernel
/-- Rows 351224 to 351231. -/
theorem rows127 : run test 351224 8 = true := by decide +kernel

/-- Rows 350208 to 350335 pass. -/
theorem upto0016 : Upto test 350208 128 :=
  Upto.nil (p := test) (a := 350208) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 350208 to 350463 pass. -/
theorem upto0032 : Upto test 350208 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 350208 to 350591 pass. -/
theorem upto0048 : Upto test 350208 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 350208 to 350719 pass. -/
theorem upto0064 : Upto test 350208 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 350208 to 350847 pass. -/
theorem upto0080 : Upto test 350208 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 350208 to 350975 pass. -/
theorem upto0096 : Upto test 350208 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 350208 to 351103 pass. -/
theorem upto0112 : Upto test 350208 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 350208 to 351231 pass. -/
theorem rows : Upto test 350208 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part342
