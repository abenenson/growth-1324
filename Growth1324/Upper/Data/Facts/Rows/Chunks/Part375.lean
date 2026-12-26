import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part196
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part205

/-! Rows 384000 to 385023 of the row test, window 375 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part375` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part375
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1125,1126,1127,
    1128,1129,1130,1131,1134,1135,1147,1148,1225,1378,1379,1380,1381,1429,1430,1431,1432,1433,1434,1435,1441,1451,
    1452,1453,1500,1501,1502,1503],[375],[139,140,141,143,153,172,178,179,180,181,187,188],[13462,13493,13515,13516,
    13576,13593,13598,13599,13635,13636,13719,14272,14273,15324,15606,15607,15608,15609,15610,15611,15612,15613,15614,
    15615,15616,15617,15618,15619,15620,15621,15623,15624,15625,15626,15627,15628,15629,15630,15631,15632,15633,15634,
    15635,15636,15637,15674,15729,15730,15731,15732,15733,15734,15735,15736,15737,15738,15739,15740,15741,16020,16021,
    16022,16023,16024,16025,16026,16027,16028,16029,16030,16031,16032,16033,16034,16035,16036],[139,140,141,143,153,
    172,187,188],[915,916,917,918,919,920,921,922,923,924,925,927,928,929,930,931,932,933,934,936,937,938,944,945,946,
    947,1006,1007,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1148 (.fork 1125 (.fork 1117 (.fork 1114 (.fork 1113 (.fork 1112 (.one 1112
    Edges.chunk01112) (.one 1113 Edges.chunk01113)) (.one 1114 Edges.chunk01114)) (.fork 1116 (.fork 1115 (.one 1115
    Edges.chunk01115) (.one 1116 Edges.chunk01116)) (.one 1117 Edges.chunk01117))) (.fork 1120 (.fork 1119
    (.fork 1118 (.one 1118 Edges.chunk01118) (.one 1119 Edges.chunk01119)) (.one 1120 Edges.chunk01120)) (.fork 1121
    (.one 1121 Edges.chunk01121) (.one 1125 Edges.chunk01125)))) (.fork 1130 (.fork 1128 (.fork 1127 (.fork 1126
    (.one 1126 Edges.chunk01126) (.one 1127 Edges.chunk01127)) (.one 1128 Edges.chunk01128)) (.fork 1129 (.one 1129
    Edges.chunk01129) (.one 1130 Edges.chunk01130))) (.fork 1135 (.fork 1134 (.fork 1131 (.one 1131 Edges.chunk01131)
    (.one 1134 Edges.chunk01134)) (.one 1135 Edges.chunk01135)) (.fork 1147 (.one 1147 Edges.chunk01147) (.one 1148
    Edges.chunk01148))))) (.fork 1433 (.fork 1381 (.fork 1379 (.fork 1378 (.fork 1225 (.one 1225 Edges.chunk01225)
    (.one 1378 Edges.chunk01378)) (.one 1379 Edges.chunk01379)) (.fork 1380 (.one 1380 Edges.chunk01380) (.one 1381
    Edges.chunk01381))) (.fork 1431 (.fork 1430 (.fork 1429 (.one 1429 Edges.chunk01429) (.one 1430
    Edges.chunk01430)) (.one 1431 Edges.chunk01431)) (.fork 1432 (.one 1432 Edges.chunk01432) (.one 1433
    Edges.chunk01433)))) (.fork 1452 (.fork 1441 (.fork 1435 (.fork 1434 (.one 1434 Edges.chunk01434) (.one 1435
    Edges.chunk01435)) (.one 1441 Edges.chunk01441)) (.fork 1451 (.one 1451 Edges.chunk01451) (.one 1452
    Edges.chunk01452))) (.fork 1501 (.fork 1500 (.fork 1453 (.one 1453 Edges.chunk01453) (.one 1500
    Edges.chunk01500)) (.one 1501 Edges.chunk01501)) (.fork 1502 (.one 1502 Edges.chunk01502) (.one 1503
    Edges.chunk01503))))))
  gauge := ChunkTree.get (.one 375 Gauges.chunk00375)
  start := ChunkTree.get (.fork 172 (.fork 141 (.fork 140 (.fork 139 (.one 139 OutputStarts.chunk00139) (.one 140
    OutputStarts.chunk00140)) (.one 141 OutputStarts.chunk00141)) (.fork 153 (.fork 143 (.one 143
    OutputStarts.chunk00143) (.one 153 OutputStarts.chunk00153)) (.one 172 OutputStarts.chunk00172))) (.fork 180
    (.fork 179 (.fork 178 (.one 178 OutputStarts.chunk00178) (.one 179 OutputStarts.chunk00179)) (.one 180
    OutputStarts.chunk00180)) (.fork 187 (.fork 181 (.one 181 OutputStarts.chunk00181) (.one 187
    OutputStarts.chunk00187)) (.one 188 OutputStarts.chunk00188))))
  out := ChunkTree.get (.fork 15630 (.fork 15610 (.fork 13636 (.fork 13576 (.fork 13515 (.fork 13493 (.fork 13462
    (.one 13462 Outputs.chunk13462) (.one 13493 Outputs.chunk13493)) (.one 13515 Outputs.chunk13515)) (.fork 13516
    (.one 13516 Outputs.chunk13516) (.one 13576 Outputs.chunk13576))) (.fork 13599 (.fork 13598 (.fork 13593
    (.one 13593 Outputs.chunk13593) (.one 13598 Outputs.chunk13598)) (.one 13599 Outputs.chunk13599)) (.fork 13635
    (.one 13635 Outputs.chunk13635) (.one 13636 Outputs.chunk13636)))) (.fork 15606 (.fork 14273 (.fork 14272
    (.fork 13719 (.one 13719 Outputs.chunk13719) (.one 14272 Outputs.chunk14272)) (.one 14273 Outputs.chunk14273))
    (.fork 15324 (.one 15324 Outputs.chunk15324) (.one 15606 Outputs.chunk15606))) (.fork 15608 (.fork 15607
    (.one 15607 Outputs.chunk15607) (.one 15608 Outputs.chunk15608)) (.fork 15609 (.one 15609 Outputs.chunk15609)
    (.one 15610 Outputs.chunk15610))))) (.fork 15620 (.fork 15615 (.fork 15613 (.fork 15612 (.fork 15611 (.one 15611
    Outputs.chunk15611) (.one 15612 Outputs.chunk15612)) (.one 15613 Outputs.chunk15613)) (.fork 15614 (.one 15614
    Outputs.chunk15614) (.one 15615 Outputs.chunk15615))) (.fork 15618 (.fork 15617 (.fork 15616 (.one 15616
    Outputs.chunk15616) (.one 15617 Outputs.chunk15617)) (.one 15618 Outputs.chunk15618)) (.fork 15619 (.one 15619
    Outputs.chunk15619) (.one 15620 Outputs.chunk15620)))) (.fork 15626 (.fork 15624 (.fork 15623 (.fork 15621
    (.one 15621 Outputs.chunk15621) (.one 15623 Outputs.chunk15623)) (.one 15624 Outputs.chunk15624)) (.fork 15625
    (.one 15625 Outputs.chunk15625) (.one 15626 Outputs.chunk15626))) (.fork 15628 (.fork 15627 (.one 15627
    Outputs.chunk15627) (.one 15628 Outputs.chunk15628)) (.fork 15629 (.one 15629 Outputs.chunk15629) (.one 15630
    Outputs.chunk15630)))))) (.fork 15739 (.fork 15730 (.fork 15635 (.fork 15633 (.fork 15632 (.fork 15631
    (.one 15631 Outputs.chunk15631) (.one 15632 Outputs.chunk15632)) (.one 15633 Outputs.chunk15633)) (.fork 15634
    (.one 15634 Outputs.chunk15634) (.one 15635 Outputs.chunk15635))) (.fork 15674 (.fork 15637 (.fork 15636
    (.one 15636 Outputs.chunk15636) (.one 15637 Outputs.chunk15637)) (.one 15674 Outputs.chunk15674)) (.fork 15729
    (.one 15729 Outputs.chunk15729) (.one 15730 Outputs.chunk15730)))) (.fork 15735 (.fork 15733 (.fork 15732
    (.fork 15731 (.one 15731 Outputs.chunk15731) (.one 15732 Outputs.chunk15732)) (.one 15733 Outputs.chunk15733))
    (.fork 15734 (.one 15734 Outputs.chunk15734) (.one 15735 Outputs.chunk15735))) (.fork 15737 (.fork 15736
    (.one 15736 Outputs.chunk15736) (.one 15737 Outputs.chunk15737)) (.fork 15738 (.one 15738 Outputs.chunk15738)
    (.one 15739 Outputs.chunk15739))))) (.fork 16027 (.fork 16022 (.fork 16020 (.fork 15741 (.fork 15740 (.one 15740
    Outputs.chunk15740) (.one 15741 Outputs.chunk15741)) (.one 16020 Outputs.chunk16020)) (.fork 16021 (.one 16021
    Outputs.chunk16021) (.one 16022 Outputs.chunk16022))) (.fork 16025 (.fork 16024 (.fork 16023 (.one 16023
    Outputs.chunk16023) (.one 16024 Outputs.chunk16024)) (.one 16025 Outputs.chunk16025)) (.fork 16026 (.one 16026
    Outputs.chunk16026) (.one 16027 Outputs.chunk16027)))) (.fork 16032 (.fork 16030 (.fork 16029 (.fork 16028
    (.one 16028 Outputs.chunk16028) (.one 16029 Outputs.chunk16029)) (.one 16030 Outputs.chunk16030)) (.fork 16031
    (.one 16031 Outputs.chunk16031) (.one 16032 Outputs.chunk16032))) (.fork 16034 (.fork 16033 (.one 16033
    Outputs.chunk16033) (.one 16034 Outputs.chunk16034)) (.fork 16035 (.one 16035 Outputs.chunk16035) (.one 16036
    Outputs.chunk16036)))))))
  cstart := ChunkTree.get (.fork 143 (.fork 140 (.fork 139 (.one 139 CopyStarts.chunk00139) (.one 140
    CopyStarts.chunk00140)) (.fork 141 (.one 141 CopyStarts.chunk00141) (.one 143 CopyStarts.chunk00143))) (.fork 172
    (.fork 153 (.one 153 CopyStarts.chunk00153) (.one 172 CopyStarts.chunk00172)) (.fork 187 (.one 187
    CopyStarts.chunk00187) (.one 188 CopyStarts.chunk00188))))
  copy := ChunkTree.get (.fork 936 (.fork 924 (.fork 919 (.fork 917 (.fork 916 (.fork 915 (.one 915
    Copies.chunk00915) (.one 916 Copies.chunk00916)) (.one 917 Copies.chunk00917)) (.fork 918 (.one 918
    Copies.chunk00918) (.one 919 Copies.chunk00919))) (.fork 922 (.fork 921 (.fork 920 (.one 920 Copies.chunk00920)
    (.one 921 Copies.chunk00921)) (.one 922 Copies.chunk00922)) (.fork 923 (.one 923 Copies.chunk00923) (.one 924
    Copies.chunk00924)))) (.fork 930 (.fork 928 (.fork 927 (.fork 925 (.one 925 Copies.chunk00925) (.one 927
    Copies.chunk00927)) (.one 928 Copies.chunk00928)) (.fork 929 (.one 929 Copies.chunk00929) (.one 930
    Copies.chunk00930))) (.fork 933 (.fork 932 (.fork 931 (.one 931 Copies.chunk00931) (.one 932 Copies.chunk00932))
    (.one 933 Copies.chunk00933)) (.fork 934 (.one 934 Copies.chunk00934) (.one 936 Copies.chunk00936)))))
    (.fork 1110 (.fork 946 (.fork 944 (.fork 938 (.fork 937 (.one 937 Copies.chunk00937) (.one 938
    Copies.chunk00938)) (.one 944 Copies.chunk00944)) (.fork 945 (.one 945 Copies.chunk00945) (.one 946
    Copies.chunk00946))) (.fork 1007 (.fork 1006 (.fork 947 (.one 947 Copies.chunk00947) (.one 1006
    Copies.chunk01006)) (.one 1007 Copies.chunk01007)) (.fork 1109 (.one 1109 Copies.chunk01109) (.one 1110
    Copies.chunk01110)))) (.fork 1115 (.fork 1113 (.fork 1112 (.fork 1111 (.one 1111 Copies.chunk01111) (.one 1112
    Copies.chunk01112)) (.one 1113 Copies.chunk01113)) (.fork 1114 (.one 1114 Copies.chunk01114) (.one 1115
    Copies.chunk01115))) (.fork 1118 (.fork 1117 (.fork 1116 (.one 1116 Copies.chunk01116) (.one 1117
    Copies.chunk01117)) (.one 1118 Copies.chunk01118)) (.fork 1119 (.one 1119 Copies.chunk01119) (.one 1120
    Copies.chunk01120))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 384000 to 384007. -/
theorem rows000 : run test 384000 8 = true := by decide +kernel
/-- Rows 384008 to 384015. -/
theorem rows001 : run test 384008 8 = true := by decide +kernel
/-- Rows 384016 to 384023. -/
theorem rows002 : run test 384016 8 = true := by decide +kernel
/-- Rows 384024 to 384031. -/
theorem rows003 : run test 384024 8 = true := by decide +kernel
/-- Rows 384032 to 384039. -/
theorem rows004 : run test 384032 8 = true := by decide +kernel
/-- Rows 384040 to 384047. -/
theorem rows005 : run test 384040 8 = true := by decide +kernel
/-- Rows 384048 to 384055. -/
theorem rows006 : run test 384048 8 = true := by decide +kernel
/-- Rows 384056 to 384063. -/
theorem rows007 : run test 384056 8 = true := by decide +kernel
/-- Rows 384064 to 384071. -/
theorem rows008 : run test 384064 8 = true := by decide +kernel
/-- Rows 384072 to 384079. -/
theorem rows009 : run test 384072 8 = true := by decide +kernel
/-- Rows 384080 to 384087. -/
theorem rows010 : run test 384080 8 = true := by decide +kernel
/-- Rows 384088 to 384095. -/
theorem rows011 : run test 384088 8 = true := by decide +kernel
/-- Rows 384096 to 384103. -/
theorem rows012 : run test 384096 8 = true := by decide +kernel
/-- Rows 384104 to 384111. -/
theorem rows013 : run test 384104 8 = true := by decide +kernel
/-- Rows 384112 to 384119. -/
theorem rows014 : run test 384112 8 = true := by decide +kernel
/-- Rows 384120 to 384127. -/
theorem rows015 : run test 384120 8 = true := by decide +kernel
/-- Rows 384128 to 384135. -/
theorem rows016 : run test 384128 8 = true := by decide +kernel
/-- Rows 384136 to 384143. -/
theorem rows017 : run test 384136 8 = true := by decide +kernel
/-- Rows 384144 to 384151. -/
theorem rows018 : run test 384144 8 = true := by decide +kernel
/-- Rows 384152 to 384159. -/
theorem rows019 : run test 384152 8 = true := by decide +kernel
/-- Rows 384160 to 384167. -/
theorem rows020 : run test 384160 8 = true := by decide +kernel
/-- Rows 384168 to 384175. -/
theorem rows021 : run test 384168 8 = true := by decide +kernel
/-- Rows 384176 to 384183. -/
theorem rows022 : run test 384176 8 = true := by decide +kernel
/-- Rows 384184 to 384191. -/
theorem rows023 : run test 384184 8 = true := by decide +kernel
/-- Rows 384192 to 384199. -/
theorem rows024 : run test 384192 8 = true := by decide +kernel
/-- Rows 384200 to 384207. -/
theorem rows025 : run test 384200 8 = true := by decide +kernel
/-- Rows 384208 to 384215. -/
theorem rows026 : run test 384208 8 = true := by decide +kernel
/-- Rows 384216 to 384223. -/
theorem rows027 : run test 384216 8 = true := by decide +kernel
/-- Rows 384224 to 384231. -/
theorem rows028 : run test 384224 8 = true := by decide +kernel
/-- Rows 384232 to 384239. -/
theorem rows029 : run test 384232 8 = true := by decide +kernel
/-- Rows 384240 to 384247. -/
theorem rows030 : run test 384240 8 = true := by decide +kernel
/-- Rows 384248 to 384255. -/
theorem rows031 : run test 384248 8 = true := by decide +kernel
/-- Rows 384256 to 384263. -/
theorem rows032 : run test 384256 8 = true := by decide +kernel
/-- Rows 384264 to 384271. -/
theorem rows033 : run test 384264 8 = true := by decide +kernel
/-- Rows 384272 to 384279. -/
theorem rows034 : run test 384272 8 = true := by decide +kernel
/-- Rows 384280 to 384287. -/
theorem rows035 : run test 384280 8 = true := by decide +kernel
/-- Rows 384288 to 384295. -/
theorem rows036 : run test 384288 8 = true := by decide +kernel
/-- Rows 384296 to 384303. -/
theorem rows037 : run test 384296 8 = true := by decide +kernel
/-- Rows 384304 to 384311. -/
theorem rows038 : run test 384304 8 = true := by decide +kernel
/-- Rows 384312 to 384319. -/
theorem rows039 : run test 384312 8 = true := by decide +kernel
/-- Rows 384320 to 384327. -/
theorem rows040 : run test 384320 8 = true := by decide +kernel
/-- Rows 384328 to 384335. -/
theorem rows041 : run test 384328 8 = true := by decide +kernel
/-- Rows 384336 to 384343. -/
theorem rows042 : run test 384336 8 = true := by decide +kernel
/-- Rows 384344 to 384351. -/
theorem rows043 : run test 384344 8 = true := by decide +kernel
/-- Rows 384352 to 384359. -/
theorem rows044 : run test 384352 8 = true := by decide +kernel
/-- Rows 384360 to 384367. -/
theorem rows045 : run test 384360 8 = true := by decide +kernel
/-- Rows 384368 to 384375. -/
theorem rows046 : run test 384368 8 = true := by decide +kernel
/-- Rows 384376 to 384383. -/
theorem rows047 : run test 384376 8 = true := by decide +kernel
/-- Rows 384384 to 384391. -/
theorem rows048 : run test 384384 8 = true := by decide +kernel
/-- Rows 384392 to 384399. -/
theorem rows049 : run test 384392 8 = true := by decide +kernel
/-- Rows 384400 to 384407. -/
theorem rows050 : run test 384400 8 = true := by decide +kernel
/-- Rows 384408 to 384415. -/
theorem rows051 : run test 384408 8 = true := by decide +kernel
/-- Rows 384416 to 384423. -/
theorem rows052 : run test 384416 8 = true := by decide +kernel
/-- Rows 384424 to 384431. -/
theorem rows053 : run test 384424 8 = true := by decide +kernel
/-- Rows 384432 to 384439. -/
theorem rows054 : run test 384432 8 = true := by decide +kernel
/-- Rows 384440 to 384447. -/
theorem rows055 : run test 384440 8 = true := by decide +kernel
/-- Rows 384448 to 384455. -/
theorem rows056 : run test 384448 8 = true := by decide +kernel
/-- Rows 384456 to 384463. -/
theorem rows057 : run test 384456 8 = true := by decide +kernel
/-- Rows 384464 to 384471. -/
theorem rows058 : run test 384464 8 = true := by decide +kernel
/-- Rows 384472 to 384479. -/
theorem rows059 : run test 384472 8 = true := by decide +kernel
/-- Rows 384480 to 384487. -/
theorem rows060 : run test 384480 8 = true := by decide +kernel
/-- Rows 384488 to 384495. -/
theorem rows061 : run test 384488 8 = true := by decide +kernel
/-- Rows 384496 to 384503. -/
theorem rows062 : run test 384496 8 = true := by decide +kernel
/-- Rows 384504 to 384511. -/
theorem rows063 : run test 384504 8 = true := by decide +kernel
/-- Rows 384512 to 384519. -/
theorem rows064 : run test 384512 8 = true := by decide +kernel
/-- Rows 384520 to 384527. -/
theorem rows065 : run test 384520 8 = true := by decide +kernel
/-- Rows 384528 to 384535. -/
theorem rows066 : run test 384528 8 = true := by decide +kernel
/-- Rows 384536 to 384543. -/
theorem rows067 : run test 384536 8 = true := by decide +kernel
/-- Rows 384544 to 384551. -/
theorem rows068 : run test 384544 8 = true := by decide +kernel
/-- Rows 384552 to 384559. -/
theorem rows069 : run test 384552 8 = true := by decide +kernel
/-- Rows 384560 to 384567. -/
theorem rows070 : run test 384560 8 = true := by decide +kernel
/-- Rows 384568 to 384575. -/
theorem rows071 : run test 384568 8 = true := by decide +kernel
/-- Rows 384576 to 384583. -/
theorem rows072 : run test 384576 8 = true := by decide +kernel
/-- Rows 384584 to 384591. -/
theorem rows073 : run test 384584 8 = true := by decide +kernel
/-- Rows 384592 to 384599. -/
theorem rows074 : run test 384592 8 = true := by decide +kernel
/-- Rows 384600 to 384607. -/
theorem rows075 : run test 384600 8 = true := by decide +kernel
/-- Rows 384608 to 384615. -/
theorem rows076 : run test 384608 8 = true := by decide +kernel
/-- Rows 384616 to 384623. -/
theorem rows077 : run test 384616 8 = true := by decide +kernel
/-- Rows 384624 to 384631. -/
theorem rows078 : run test 384624 8 = true := by decide +kernel
/-- Rows 384632 to 384639. -/
theorem rows079 : run test 384632 8 = true := by decide +kernel
/-- Rows 384640 to 384647. -/
theorem rows080 : run test 384640 8 = true := by decide +kernel
/-- Rows 384648 to 384655. -/
theorem rows081 : run test 384648 8 = true := by decide +kernel
/-- Rows 384656 to 384663. -/
theorem rows082 : run test 384656 8 = true := by decide +kernel
/-- Rows 384664 to 384671. -/
theorem rows083 : run test 384664 8 = true := by decide +kernel
/-- Rows 384672 to 384679. -/
theorem rows084 : run test 384672 8 = true := by decide +kernel
/-- Rows 384680 to 384687. -/
theorem rows085 : run test 384680 8 = true := by decide +kernel
/-- Rows 384688 to 384695. -/
theorem rows086 : run test 384688 8 = true := by decide +kernel
/-- Rows 384696 to 384703. -/
theorem rows087 : run test 384696 8 = true := by decide +kernel
/-- Rows 384704 to 384711. -/
theorem rows088 : run test 384704 8 = true := by decide +kernel
/-- Rows 384712 to 384719. -/
theorem rows089 : run test 384712 8 = true := by decide +kernel
/-- Rows 384720 to 384727. -/
theorem rows090 : run test 384720 8 = true := by decide +kernel
/-- Rows 384728 to 384735. -/
theorem rows091 : run test 384728 8 = true := by decide +kernel
/-- Rows 384736 to 384743. -/
theorem rows092 : run test 384736 8 = true := by decide +kernel
/-- Rows 384744 to 384751. -/
theorem rows093 : run test 384744 8 = true := by decide +kernel
/-- Rows 384752 to 384759. -/
theorem rows094 : run test 384752 8 = true := by decide +kernel
/-- Rows 384760 to 384767. -/
theorem rows095 : run test 384760 8 = true := by decide +kernel
/-- Rows 384768 to 384775. -/
theorem rows096 : run test 384768 8 = true := by decide +kernel
/-- Rows 384776 to 384783. -/
theorem rows097 : run test 384776 8 = true := by decide +kernel
/-- Rows 384784 to 384791. -/
theorem rows098 : run test 384784 8 = true := by decide +kernel
/-- Rows 384792 to 384799. -/
theorem rows099 : run test 384792 8 = true := by decide +kernel
/-- Rows 384800 to 384807. -/
theorem rows100 : run test 384800 8 = true := by decide +kernel
/-- Rows 384808 to 384815. -/
theorem rows101 : run test 384808 8 = true := by decide +kernel
/-- Rows 384816 to 384823. -/
theorem rows102 : run test 384816 8 = true := by decide +kernel
/-- Rows 384824 to 384831. -/
theorem rows103 : run test 384824 8 = true := by decide +kernel
/-- Rows 384832 to 384839. -/
theorem rows104 : run test 384832 8 = true := by decide +kernel
/-- Rows 384840 to 384847. -/
theorem rows105 : run test 384840 8 = true := by decide +kernel
/-- Rows 384848 to 384855. -/
theorem rows106 : run test 384848 8 = true := by decide +kernel
/-- Rows 384856 to 384863. -/
theorem rows107 : run test 384856 8 = true := by decide +kernel
/-- Rows 384864 to 384871. -/
theorem rows108 : run test 384864 8 = true := by decide +kernel
/-- Rows 384872 to 384879. -/
theorem rows109 : run test 384872 8 = true := by decide +kernel
/-- Rows 384880 to 384887. -/
theorem rows110 : run test 384880 8 = true := by decide +kernel
/-- Rows 384888 to 384895. -/
theorem rows111 : run test 384888 8 = true := by decide +kernel
/-- Rows 384896 to 384903. -/
theorem rows112 : run test 384896 8 = true := by decide +kernel
/-- Rows 384904 to 384911. -/
theorem rows113 : run test 384904 8 = true := by decide +kernel
/-- Rows 384912 to 384919. -/
theorem rows114 : run test 384912 8 = true := by decide +kernel
/-- Rows 384920 to 384927. -/
theorem rows115 : run test 384920 8 = true := by decide +kernel
/-- Rows 384928 to 384935. -/
theorem rows116 : run test 384928 8 = true := by decide +kernel
/-- Rows 384936 to 384943. -/
theorem rows117 : run test 384936 8 = true := by decide +kernel
/-- Rows 384944 to 384951. -/
theorem rows118 : run test 384944 8 = true := by decide +kernel
/-- Rows 384952 to 384959. -/
theorem rows119 : run test 384952 8 = true := by decide +kernel
/-- Rows 384960 to 384967. -/
theorem rows120 : run test 384960 8 = true := by decide +kernel
/-- Rows 384968 to 384975. -/
theorem rows121 : run test 384968 8 = true := by decide +kernel
/-- Rows 384976 to 384983. -/
theorem rows122 : run test 384976 8 = true := by decide +kernel
/-- Rows 384984 to 384991. -/
theorem rows123 : run test 384984 8 = true := by decide +kernel
/-- Rows 384992 to 384999. -/
theorem rows124 : run test 384992 8 = true := by decide +kernel
/-- Rows 385000 to 385007. -/
theorem rows125 : run test 385000 8 = true := by decide +kernel
/-- Rows 385008 to 385015. -/
theorem rows126 : run test 385008 8 = true := by decide +kernel
/-- Rows 385016 to 385023. -/
theorem rows127 : run test 385016 8 = true := by decide +kernel

/-- Rows 384000 to 384127 pass. -/
theorem upto0016 : Upto test 384000 128 :=
  Upto.nil (p := test) (a := 384000) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 384000 to 384255 pass. -/
theorem upto0032 : Upto test 384000 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 384000 to 384383 pass. -/
theorem upto0048 : Upto test 384000 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 384000 to 384511 pass. -/
theorem upto0064 : Upto test 384000 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 384000 to 384639 pass. -/
theorem upto0080 : Upto test 384000 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 384000 to 384767 pass. -/
theorem upto0096 : Upto test 384000 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 384000 to 384895 pass. -/
theorem upto0112 : Upto test 384000 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 384000 to 385023 pass. -/
theorem rows : Upto test 384000 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part375
