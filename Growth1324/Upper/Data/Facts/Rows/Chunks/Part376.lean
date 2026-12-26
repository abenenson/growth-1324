import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part205

/-! Rows 385024 to 386047 of the row test, window 376 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part376` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part376
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1149,1150,1151,1152,1153,1154,1155,1156,1158,1161,1162,1163,1164,
    1165,1166,1167,1171,1183,1184,1225,1226,1227,1228,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1504,1505,
    1506,1507],[376],[143,144,145,146,147,153,179,180,188],[13761,13792,13809,13815,13852,13860,13862,13869,13889,
    13890,13901,13935,14014,14018,14279,14310,15640,15641,15642,15643,15644,15645,15646,15647,15648,15649,15650,15651,
    15652,15653,15654,15655,15657,15658,15659,15660,15661,15662,15663,15664,15665,15666,15667,15668,15669,15670,15671,
    15675,15676,15677,15678,15679,15680,15681,15682,15683,15684,15685,15686,15687,16036,16037,16038,16039,16040,16041,
    16042,16043,16044,16045,16046,16047,16048,16049,16050,16051,16052],[143,144,145,146,147,148,153,188],[947,948,949,
    950,951,952,953,954,955,956,957,959,960,961,962,963,964,965,966,968,971,972,981,982,983,984,1007,1008,1009,1010,
    1011,1012,1013,1014,1015],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1184 (.fork 1161 (.fork 1153 (.fork 1151 (.fork 1150 (.fork 1149 (.one 1149
    Edges.chunk01149) (.one 1150 Edges.chunk01150)) (.one 1151 Edges.chunk01151)) (.fork 1152 (.one 1152
    Edges.chunk01152) (.one 1153 Edges.chunk01153))) (.fork 1156 (.fork 1155 (.fork 1154 (.one 1154 Edges.chunk01154)
    (.one 1155 Edges.chunk01155)) (.one 1156 Edges.chunk01156)) (.fork 1158 (.one 1158 Edges.chunk01158) (.one 1161
    Edges.chunk01161)))) (.fork 1166 (.fork 1164 (.fork 1163 (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1163
    Edges.chunk01163)) (.one 1164 Edges.chunk01164)) (.fork 1165 (.one 1165 Edges.chunk01165) (.one 1166
    Edges.chunk01166))) (.fork 1171 (.fork 1167 (.one 1167 Edges.chunk01167) (.one 1171 Edges.chunk01171))
    (.fork 1183 (.one 1183 Edges.chunk01183) (.one 1184 Edges.chunk01184))))) (.fork 1439 (.fork 1435 (.fork 1227
    (.fork 1226 (.fork 1225 (.one 1225 Edges.chunk01225) (.one 1226 Edges.chunk01226)) (.one 1227 Edges.chunk01227))
    (.fork 1228 (.one 1228 Edges.chunk01228) (.one 1435 Edges.chunk01435))) (.fork 1437 (.fork 1436 (.one 1436
    Edges.chunk01436) (.one 1437 Edges.chunk01437)) (.fork 1438 (.one 1438 Edges.chunk01438) (.one 1439
    Edges.chunk01439)))) (.fork 1444 (.fork 1442 (.fork 1441 (.fork 1440 (.one 1440 Edges.chunk01440) (.one 1441
    Edges.chunk01441)) (.one 1442 Edges.chunk01442)) (.fork 1443 (.one 1443 Edges.chunk01443) (.one 1444
    Edges.chunk01444))) (.fork 1505 (.fork 1504 (.one 1504 Edges.chunk01504) (.one 1505 Edges.chunk01505))
    (.fork 1506 (.one 1506 Edges.chunk01506) (.one 1507 Edges.chunk01507))))))
  gauge := ChunkTree.get (.one 376 Gauges.chunk00376)
  start := ChunkTree.get (.fork 147 (.fork 145 (.fork 144 (.fork 143 (.one 143 OutputStarts.chunk00143) (.one 144
    OutputStarts.chunk00144)) (.one 145 OutputStarts.chunk00145)) (.fork 146 (.one 146 OutputStarts.chunk00146)
    (.one 147 OutputStarts.chunk00147))) (.fork 179 (.fork 153 (.one 153 OutputStarts.chunk00153) (.one 179
    OutputStarts.chunk00179)) (.fork 180 (.one 180 OutputStarts.chunk00180) (.one 188 OutputStarts.chunk00188))))
  out := ChunkTree.get (.fork 15663 (.fork 15643 (.fork 13890 (.fork 13852 (.fork 13809 (.fork 13792 (.fork 13761
    (.one 13761 Outputs.chunk13761) (.one 13792 Outputs.chunk13792)) (.one 13809 Outputs.chunk13809)) (.fork 13815
    (.one 13815 Outputs.chunk13815) (.one 13852 Outputs.chunk13852))) (.fork 13869 (.fork 13862 (.fork 13860
    (.one 13860 Outputs.chunk13860) (.one 13862 Outputs.chunk13862)) (.one 13869 Outputs.chunk13869)) (.fork 13889
    (.one 13889 Outputs.chunk13889) (.one 13890 Outputs.chunk13890)))) (.fork 14279 (.fork 14014 (.fork 13935
    (.fork 13901 (.one 13901 Outputs.chunk13901) (.one 13935 Outputs.chunk13935)) (.one 14014 Outputs.chunk14014))
    (.fork 14018 (.one 14018 Outputs.chunk14018) (.one 14279 Outputs.chunk14279))) (.fork 15641 (.fork 15640
    (.fork 14310 (.one 14310 Outputs.chunk14310) (.one 15640 Outputs.chunk15640)) (.one 15641 Outputs.chunk15641))
    (.fork 15642 (.one 15642 Outputs.chunk15642) (.one 15643 Outputs.chunk15643))))) (.fork 15653 (.fork 15648
    (.fork 15646 (.fork 15645 (.fork 15644 (.one 15644 Outputs.chunk15644) (.one 15645 Outputs.chunk15645))
    (.one 15646 Outputs.chunk15646)) (.fork 15647 (.one 15647 Outputs.chunk15647) (.one 15648 Outputs.chunk15648)))
    (.fork 15651 (.fork 15650 (.fork 15649 (.one 15649 Outputs.chunk15649) (.one 15650 Outputs.chunk15650))
    (.one 15651 Outputs.chunk15651)) (.fork 15652 (.one 15652 Outputs.chunk15652) (.one 15653 Outputs.chunk15653))))
    (.fork 15659 (.fork 15657 (.fork 15655 (.fork 15654 (.one 15654 Outputs.chunk15654) (.one 15655
    Outputs.chunk15655)) (.one 15657 Outputs.chunk15657)) (.fork 15658 (.one 15658 Outputs.chunk15658) (.one 15659
    Outputs.chunk15659))) (.fork 15661 (.fork 15660 (.one 15660 Outputs.chunk15660) (.one 15661 Outputs.chunk15661))
    (.fork 15662 (.one 15662 Outputs.chunk15662) (.one 15663 Outputs.chunk15663)))))) (.fork 15685 (.fork 15676
    (.fork 15668 (.fork 15666 (.fork 15665 (.fork 15664 (.one 15664 Outputs.chunk15664) (.one 15665
    Outputs.chunk15665)) (.one 15666 Outputs.chunk15666)) (.fork 15667 (.one 15667 Outputs.chunk15667) (.one 15668
    Outputs.chunk15668))) (.fork 15671 (.fork 15670 (.fork 15669 (.one 15669 Outputs.chunk15669) (.one 15670
    Outputs.chunk15670)) (.one 15671 Outputs.chunk15671)) (.fork 15675 (.one 15675 Outputs.chunk15675) (.one 15676
    Outputs.chunk15676)))) (.fork 15681 (.fork 15679 (.fork 15678 (.fork 15677 (.one 15677 Outputs.chunk15677)
    (.one 15678 Outputs.chunk15678)) (.one 15679 Outputs.chunk15679)) (.fork 15680 (.one 15680 Outputs.chunk15680)
    (.one 15681 Outputs.chunk15681))) (.fork 15683 (.fork 15682 (.one 15682 Outputs.chunk15682) (.one 15683
    Outputs.chunk15683)) (.fork 15684 (.one 15684 Outputs.chunk15684) (.one 15685 Outputs.chunk15685)))))
    (.fork 16043 (.fork 16038 (.fork 16036 (.fork 15687 (.fork 15686 (.one 15686 Outputs.chunk15686) (.one 15687
    Outputs.chunk15687)) (.one 16036 Outputs.chunk16036)) (.fork 16037 (.one 16037 Outputs.chunk16037) (.one 16038
    Outputs.chunk16038))) (.fork 16041 (.fork 16040 (.fork 16039 (.one 16039 Outputs.chunk16039) (.one 16040
    Outputs.chunk16040)) (.one 16041 Outputs.chunk16041)) (.fork 16042 (.one 16042 Outputs.chunk16042) (.one 16043
    Outputs.chunk16043)))) (.fork 16048 (.fork 16046 (.fork 16045 (.fork 16044 (.one 16044 Outputs.chunk16044)
    (.one 16045 Outputs.chunk16045)) (.one 16046 Outputs.chunk16046)) (.fork 16047 (.one 16047 Outputs.chunk16047)
    (.one 16048 Outputs.chunk16048))) (.fork 16050 (.fork 16049 (.one 16049 Outputs.chunk16049) (.one 16050
    Outputs.chunk16050)) (.fork 16051 (.one 16051 Outputs.chunk16051) (.one 16052 Outputs.chunk16052)))))))
  cstart := ChunkTree.get (.fork 146 (.fork 144 (.fork 143 (.one 143 CopyStarts.chunk00143) (.one 144
    CopyStarts.chunk00144)) (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 146 CopyStarts.chunk00146))) (.fork 148
    (.fork 147 (.one 147 CopyStarts.chunk00147) (.one 148 CopyStarts.chunk00148)) (.fork 153 (.one 153
    CopyStarts.chunk00153) (.one 188 CopyStarts.chunk00188))))
  copy := ChunkTree.get (.fork 965 (.fork 955 (.fork 951 (.fork 949 (.fork 948 (.fork 947 (.one 947
    Copies.chunk00947) (.one 948 Copies.chunk00948)) (.one 949 Copies.chunk00949)) (.fork 950 (.one 950
    Copies.chunk00950) (.one 951 Copies.chunk00951))) (.fork 953 (.fork 952 (.one 952 Copies.chunk00952) (.one 953
    Copies.chunk00953)) (.fork 954 (.one 954 Copies.chunk00954) (.one 955 Copies.chunk00955)))) (.fork 961 (.fork 959
    (.fork 957 (.fork 956 (.one 956 Copies.chunk00956) (.one 957 Copies.chunk00957)) (.one 959 Copies.chunk00959))
    (.fork 960 (.one 960 Copies.chunk00960) (.one 961 Copies.chunk00961))) (.fork 963 (.fork 962 (.one 962
    Copies.chunk00962) (.one 963 Copies.chunk00963)) (.fork 964 (.one 964 Copies.chunk00964) (.one 965
    Copies.chunk00965))))) (.fork 1007 (.fork 981 (.fork 971 (.fork 968 (.fork 966 (.one 966 Copies.chunk00966)
    (.one 968 Copies.chunk00968)) (.one 971 Copies.chunk00971)) (.fork 972 (.one 972 Copies.chunk00972) (.one 981
    Copies.chunk00981))) (.fork 983 (.fork 982 (.one 982 Copies.chunk00982) (.one 983 Copies.chunk00983)) (.fork 984
    (.one 984 Copies.chunk00984) (.one 1007 Copies.chunk01007)))) (.fork 1011 (.fork 1009 (.fork 1008 (.one 1008
    Copies.chunk01008) (.one 1009 Copies.chunk01009)) (.fork 1010 (.one 1010 Copies.chunk01010) (.one 1011
    Copies.chunk01011))) (.fork 1013 (.fork 1012 (.one 1012 Copies.chunk01012) (.one 1013 Copies.chunk01013))
    (.fork 1014 (.one 1014 Copies.chunk01014) (.one 1015 Copies.chunk01015))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 385024 to 385031. -/
theorem rows000 : run test 385024 8 = true := by decide +kernel
/-- Rows 385032 to 385039. -/
theorem rows001 : run test 385032 8 = true := by decide +kernel
/-- Rows 385040 to 385047. -/
theorem rows002 : run test 385040 8 = true := by decide +kernel
/-- Rows 385048 to 385055. -/
theorem rows003 : run test 385048 8 = true := by decide +kernel
/-- Rows 385056 to 385063. -/
theorem rows004 : run test 385056 8 = true := by decide +kernel
/-- Rows 385064 to 385071. -/
theorem rows005 : run test 385064 8 = true := by decide +kernel
/-- Rows 385072 to 385079. -/
theorem rows006 : run test 385072 8 = true := by decide +kernel
/-- Rows 385080 to 385087. -/
theorem rows007 : run test 385080 8 = true := by decide +kernel
/-- Rows 385088 to 385095. -/
theorem rows008 : run test 385088 8 = true := by decide +kernel
/-- Rows 385096 to 385103. -/
theorem rows009 : run test 385096 8 = true := by decide +kernel
/-- Rows 385104 to 385111. -/
theorem rows010 : run test 385104 8 = true := by decide +kernel
/-- Rows 385112 to 385119. -/
theorem rows011 : run test 385112 8 = true := by decide +kernel
/-- Rows 385120 to 385127. -/
theorem rows012 : run test 385120 8 = true := by decide +kernel
/-- Rows 385128 to 385135. -/
theorem rows013 : run test 385128 8 = true := by decide +kernel
/-- Rows 385136 to 385143. -/
theorem rows014 : run test 385136 8 = true := by decide +kernel
/-- Rows 385144 to 385151. -/
theorem rows015 : run test 385144 8 = true := by decide +kernel
/-- Rows 385152 to 385159. -/
theorem rows016 : run test 385152 8 = true := by decide +kernel
/-- Rows 385160 to 385167. -/
theorem rows017 : run test 385160 8 = true := by decide +kernel
/-- Rows 385168 to 385175. -/
theorem rows018 : run test 385168 8 = true := by decide +kernel
/-- Rows 385176 to 385183. -/
theorem rows019 : run test 385176 8 = true := by decide +kernel
/-- Rows 385184 to 385191. -/
theorem rows020 : run test 385184 8 = true := by decide +kernel
/-- Rows 385192 to 385199. -/
theorem rows021 : run test 385192 8 = true := by decide +kernel
/-- Rows 385200 to 385207. -/
theorem rows022 : run test 385200 8 = true := by decide +kernel
/-- Rows 385208 to 385215. -/
theorem rows023 : run test 385208 8 = true := by decide +kernel
/-- Rows 385216 to 385223. -/
theorem rows024 : run test 385216 8 = true := by decide +kernel
/-- Rows 385224 to 385231. -/
theorem rows025 : run test 385224 8 = true := by decide +kernel
/-- Rows 385232 to 385239. -/
theorem rows026 : run test 385232 8 = true := by decide +kernel
/-- Rows 385240 to 385247. -/
theorem rows027 : run test 385240 8 = true := by decide +kernel
/-- Rows 385248 to 385255. -/
theorem rows028 : run test 385248 8 = true := by decide +kernel
/-- Rows 385256 to 385263. -/
theorem rows029 : run test 385256 8 = true := by decide +kernel
/-- Rows 385264 to 385271. -/
theorem rows030 : run test 385264 8 = true := by decide +kernel
/-- Rows 385272 to 385279. -/
theorem rows031 : run test 385272 8 = true := by decide +kernel
/-- Rows 385280 to 385287. -/
theorem rows032 : run test 385280 8 = true := by decide +kernel
/-- Rows 385288 to 385295. -/
theorem rows033 : run test 385288 8 = true := by decide +kernel
/-- Rows 385296 to 385303. -/
theorem rows034 : run test 385296 8 = true := by decide +kernel
/-- Rows 385304 to 385311. -/
theorem rows035 : run test 385304 8 = true := by decide +kernel
/-- Rows 385312 to 385319. -/
theorem rows036 : run test 385312 8 = true := by decide +kernel
/-- Rows 385320 to 385327. -/
theorem rows037 : run test 385320 8 = true := by decide +kernel
/-- Rows 385328 to 385335. -/
theorem rows038 : run test 385328 8 = true := by decide +kernel
/-- Rows 385336 to 385343. -/
theorem rows039 : run test 385336 8 = true := by decide +kernel
/-- Rows 385344 to 385351. -/
theorem rows040 : run test 385344 8 = true := by decide +kernel
/-- Rows 385352 to 385359. -/
theorem rows041 : run test 385352 8 = true := by decide +kernel
/-- Rows 385360 to 385367. -/
theorem rows042 : run test 385360 8 = true := by decide +kernel
/-- Rows 385368 to 385375. -/
theorem rows043 : run test 385368 8 = true := by decide +kernel
/-- Rows 385376 to 385383. -/
theorem rows044 : run test 385376 8 = true := by decide +kernel
/-- Rows 385384 to 385391. -/
theorem rows045 : run test 385384 8 = true := by decide +kernel
/-- Rows 385392 to 385399. -/
theorem rows046 : run test 385392 8 = true := by decide +kernel
/-- Rows 385400 to 385407. -/
theorem rows047 : run test 385400 8 = true := by decide +kernel
/-- Rows 385408 to 385415. -/
theorem rows048 : run test 385408 8 = true := by decide +kernel
/-- Rows 385416 to 385423. -/
theorem rows049 : run test 385416 8 = true := by decide +kernel
/-- Rows 385424 to 385431. -/
theorem rows050 : run test 385424 8 = true := by decide +kernel
/-- Rows 385432 to 385439. -/
theorem rows051 : run test 385432 8 = true := by decide +kernel
/-- Rows 385440 to 385447. -/
theorem rows052 : run test 385440 8 = true := by decide +kernel
/-- Rows 385448 to 385455. -/
theorem rows053 : run test 385448 8 = true := by decide +kernel
/-- Rows 385456 to 385463. -/
theorem rows054 : run test 385456 8 = true := by decide +kernel
/-- Rows 385464 to 385471. -/
theorem rows055 : run test 385464 8 = true := by decide +kernel
/-- Rows 385472 to 385479. -/
theorem rows056 : run test 385472 8 = true := by decide +kernel
/-- Rows 385480 to 385487. -/
theorem rows057 : run test 385480 8 = true := by decide +kernel
/-- Rows 385488 to 385495. -/
theorem rows058 : run test 385488 8 = true := by decide +kernel
/-- Rows 385496 to 385503. -/
theorem rows059 : run test 385496 8 = true := by decide +kernel
/-- Rows 385504 to 385511. -/
theorem rows060 : run test 385504 8 = true := by decide +kernel
/-- Rows 385512 to 385519. -/
theorem rows061 : run test 385512 8 = true := by decide +kernel
/-- Rows 385520 to 385527. -/
theorem rows062 : run test 385520 8 = true := by decide +kernel
/-- Rows 385528 to 385535. -/
theorem rows063 : run test 385528 8 = true := by decide +kernel
/-- Rows 385536 to 385543. -/
theorem rows064 : run test 385536 8 = true := by decide +kernel
/-- Rows 385544 to 385551. -/
theorem rows065 : run test 385544 8 = true := by decide +kernel
/-- Rows 385552 to 385559. -/
theorem rows066 : run test 385552 8 = true := by decide +kernel
/-- Rows 385560 to 385567. -/
theorem rows067 : run test 385560 8 = true := by decide +kernel
/-- Rows 385568 to 385575. -/
theorem rows068 : run test 385568 8 = true := by decide +kernel
/-- Rows 385576 to 385583. -/
theorem rows069 : run test 385576 8 = true := by decide +kernel
/-- Rows 385584 to 385591. -/
theorem rows070 : run test 385584 8 = true := by decide +kernel
/-- Rows 385592 to 385599. -/
theorem rows071 : run test 385592 8 = true := by decide +kernel
/-- Rows 385600 to 385607. -/
theorem rows072 : run test 385600 8 = true := by decide +kernel
/-- Rows 385608 to 385615. -/
theorem rows073 : run test 385608 8 = true := by decide +kernel
/-- Rows 385616 to 385623. -/
theorem rows074 : run test 385616 8 = true := by decide +kernel
/-- Rows 385624 to 385631. -/
theorem rows075 : run test 385624 8 = true := by decide +kernel
/-- Rows 385632 to 385639. -/
theorem rows076 : run test 385632 8 = true := by decide +kernel
/-- Rows 385640 to 385647. -/
theorem rows077 : run test 385640 8 = true := by decide +kernel
/-- Rows 385648 to 385655. -/
theorem rows078 : run test 385648 8 = true := by decide +kernel
/-- Rows 385656 to 385663. -/
theorem rows079 : run test 385656 8 = true := by decide +kernel
/-- Rows 385664 to 385671. -/
theorem rows080 : run test 385664 8 = true := by decide +kernel
/-- Rows 385672 to 385679. -/
theorem rows081 : run test 385672 8 = true := by decide +kernel
/-- Rows 385680 to 385687. -/
theorem rows082 : run test 385680 8 = true := by decide +kernel
/-- Rows 385688 to 385695. -/
theorem rows083 : run test 385688 8 = true := by decide +kernel
/-- Rows 385696 to 385703. -/
theorem rows084 : run test 385696 8 = true := by decide +kernel
/-- Rows 385704 to 385711. -/
theorem rows085 : run test 385704 8 = true := by decide +kernel
/-- Rows 385712 to 385719. -/
theorem rows086 : run test 385712 8 = true := by decide +kernel
/-- Rows 385720 to 385727. -/
theorem rows087 : run test 385720 8 = true := by decide +kernel
/-- Rows 385728 to 385735. -/
theorem rows088 : run test 385728 8 = true := by decide +kernel
/-- Rows 385736 to 385743. -/
theorem rows089 : run test 385736 8 = true := by decide +kernel
/-- Rows 385744 to 385751. -/
theorem rows090 : run test 385744 8 = true := by decide +kernel
/-- Rows 385752 to 385759. -/
theorem rows091 : run test 385752 8 = true := by decide +kernel
/-- Rows 385760 to 385767. -/
theorem rows092 : run test 385760 8 = true := by decide +kernel
/-- Rows 385768 to 385775. -/
theorem rows093 : run test 385768 8 = true := by decide +kernel
/-- Rows 385776 to 385783. -/
theorem rows094 : run test 385776 8 = true := by decide +kernel
/-- Rows 385784 to 385791. -/
theorem rows095 : run test 385784 8 = true := by decide +kernel
/-- Rows 385792 to 385799. -/
theorem rows096 : run test 385792 8 = true := by decide +kernel
/-- Rows 385800 to 385807. -/
theorem rows097 : run test 385800 8 = true := by decide +kernel
/-- Rows 385808 to 385815. -/
theorem rows098 : run test 385808 8 = true := by decide +kernel
/-- Rows 385816 to 385823. -/
theorem rows099 : run test 385816 8 = true := by decide +kernel
/-- Rows 385824 to 385831. -/
theorem rows100 : run test 385824 8 = true := by decide +kernel
/-- Rows 385832 to 385839. -/
theorem rows101 : run test 385832 8 = true := by decide +kernel
/-- Rows 385840 to 385847. -/
theorem rows102 : run test 385840 8 = true := by decide +kernel
/-- Rows 385848 to 385855. -/
theorem rows103 : run test 385848 8 = true := by decide +kernel
/-- Rows 385856 to 385863. -/
theorem rows104 : run test 385856 8 = true := by decide +kernel
/-- Rows 385864 to 385871. -/
theorem rows105 : run test 385864 8 = true := by decide +kernel
/-- Rows 385872 to 385879. -/
theorem rows106 : run test 385872 8 = true := by decide +kernel
/-- Rows 385880 to 385887. -/
theorem rows107 : run test 385880 8 = true := by decide +kernel
/-- Rows 385888 to 385895. -/
theorem rows108 : run test 385888 8 = true := by decide +kernel
/-- Rows 385896 to 385903. -/
theorem rows109 : run test 385896 8 = true := by decide +kernel
/-- Rows 385904 to 385911. -/
theorem rows110 : run test 385904 8 = true := by decide +kernel
/-- Rows 385912 to 385919. -/
theorem rows111 : run test 385912 8 = true := by decide +kernel
/-- Rows 385920 to 385927. -/
theorem rows112 : run test 385920 8 = true := by decide +kernel
/-- Rows 385928 to 385935. -/
theorem rows113 : run test 385928 8 = true := by decide +kernel
/-- Rows 385936 to 385943. -/
theorem rows114 : run test 385936 8 = true := by decide +kernel
/-- Rows 385944 to 385951. -/
theorem rows115 : run test 385944 8 = true := by decide +kernel
/-- Rows 385952 to 385959. -/
theorem rows116 : run test 385952 8 = true := by decide +kernel
/-- Rows 385960 to 385967. -/
theorem rows117 : run test 385960 8 = true := by decide +kernel
/-- Rows 385968 to 385975. -/
theorem rows118 : run test 385968 8 = true := by decide +kernel
/-- Rows 385976 to 385983. -/
theorem rows119 : run test 385976 8 = true := by decide +kernel
/-- Rows 385984 to 385991. -/
theorem rows120 : run test 385984 8 = true := by decide +kernel
/-- Rows 385992 to 385999. -/
theorem rows121 : run test 385992 8 = true := by decide +kernel
/-- Rows 386000 to 386007. -/
theorem rows122 : run test 386000 8 = true := by decide +kernel
/-- Rows 386008 to 386015. -/
theorem rows123 : run test 386008 8 = true := by decide +kernel
/-- Rows 386016 to 386023. -/
theorem rows124 : run test 386016 8 = true := by decide +kernel
/-- Rows 386024 to 386031. -/
theorem rows125 : run test 386024 8 = true := by decide +kernel
/-- Rows 386032 to 386039. -/
theorem rows126 : run test 386032 8 = true := by decide +kernel
/-- Rows 386040 to 386047. -/
theorem rows127 : run test 386040 8 = true := by decide +kernel

/-- Rows 385024 to 385151 pass. -/
theorem upto0016 : Upto test 385024 128 :=
  Upto.nil (p := test) (a := 385024) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 385024 to 385279 pass. -/
theorem upto0032 : Upto test 385024 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 385024 to 385407 pass. -/
theorem upto0048 : Upto test 385024 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 385024 to 385535 pass. -/
theorem upto0064 : Upto test 385024 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 385024 to 385663 pass. -/
theorem upto0080 : Upto test 385024 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 385024 to 385791 pass. -/
theorem upto0096 : Upto test 385024 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 385024 to 385919 pass. -/
theorem upto0112 : Upto test 385024 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 385024 to 386047 pass. -/
theorem rows : Upto test 385024 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part376
