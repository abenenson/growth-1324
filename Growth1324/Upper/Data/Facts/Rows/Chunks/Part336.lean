import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part192

/-! Rows 344064 to 345087 of the row test, window 336 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part336` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part336
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[833,834,836,1089,1090,1187,1188,1226,1227,1300,1301,1302,1343,1344,
    1345,1346,1347],[336],[104,136,148,153,162,167,168],[10993,10994,11002,11010,11018,11019,11040,11048,11049,13184,
    13186,13187,13188,13189,13191,13192,13193,13194,13195,13196,13198,13199,13200,13201,13203,13204,13205,13206,13208,
    13209,13210,14046,14047,14048,14049,14050,14051,14052,14053,14054,14055,14057,14293,14294,14295,14296,14297,14298,
    14299,14300,14301,14302,14303,14304,14305,14306,14764,14766,14768,14770,14772,14775,15024,15025,15026,15027,15028,
    15029,15030,15031,15032,15033,15034,15035,15036,15037,15038,15039,15040,15041,15042,15043,15044,15045,15046,15047,
    15048,15049,15050,15051],[104,136,148,153,168],[772,773,774,775,879,880,881,882,883,884,885,886,985,986,1010,
    1011],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1227 (.fork 1090 (.fork 836 (.fork 834 (.fork 833 (.one 833 Edges.chunk00833)
    (.one 834 Edges.chunk00834)) (.one 836 Edges.chunk00836)) (.fork 1089 (.one 1089 Edges.chunk01089) (.one 1090
    Edges.chunk01090))) (.fork 1188 (.fork 1187 (.one 1187 Edges.chunk01187) (.one 1188 Edges.chunk01188))
    (.fork 1226 (.one 1226 Edges.chunk01226) (.one 1227 Edges.chunk01227)))) (.fork 1343 (.fork 1301 (.fork 1300
    (.one 1300 Edges.chunk01300) (.one 1301 Edges.chunk01301)) (.fork 1302 (.one 1302 Edges.chunk01302) (.one 1343
    Edges.chunk01343))) (.fork 1345 (.fork 1344 (.one 1344 Edges.chunk01344) (.one 1345 Edges.chunk01345))
    (.fork 1346 (.one 1346 Edges.chunk01346) (.one 1347 Edges.chunk01347)))))
  gauge := ChunkTree.get (.one 336 Gauges.chunk00336)
  start := ChunkTree.get (.fork 153 (.fork 136 (.fork 104 (.one 104 OutputStarts.chunk00104) (.one 136
    OutputStarts.chunk00136)) (.fork 148 (.one 148 OutputStarts.chunk00148) (.one 153 OutputStarts.chunk00153)))
    (.fork 167 (.fork 162 (.one 162 OutputStarts.chunk00162) (.one 167 OutputStarts.chunk00167)) (.one 168
    OutputStarts.chunk00168)))
  out := ChunkTree.get (.fork 14295 (.fork 13200 (.fork 13187 (.fork 11019 (.fork 11002 (.fork 10994 (.fork 10993
    (.one 10993 Outputs.chunk10993) (.one 10994 Outputs.chunk10994)) (.one 11002 Outputs.chunk11002)) (.fork 11018
    (.fork 11010 (.one 11010 Outputs.chunk11010) (.one 11018 Outputs.chunk11018)) (.one 11019 Outputs.chunk11019)))
    (.fork 11049 (.fork 11048 (.fork 11040 (.one 11040 Outputs.chunk11040) (.one 11048 Outputs.chunk11048))
    (.one 11049 Outputs.chunk11049)) (.fork 13186 (.fork 13184 (.one 13184 Outputs.chunk13184) (.one 13186
    Outputs.chunk13186)) (.one 13187 Outputs.chunk13187)))) (.fork 13194 (.fork 13191 (.fork 13189 (.fork 13188
    (.one 13188 Outputs.chunk13188) (.one 13189 Outputs.chunk13189)) (.one 13191 Outputs.chunk13191)) (.fork 13193
    (.fork 13192 (.one 13192 Outputs.chunk13192) (.one 13193 Outputs.chunk13193)) (.one 13194 Outputs.chunk13194)))
    (.fork 13198 (.fork 13196 (.fork 13195 (.one 13195 Outputs.chunk13195) (.one 13196 Outputs.chunk13196))
    (.one 13198 Outputs.chunk13198)) (.fork 13199 (.one 13199 Outputs.chunk13199) (.one 13200 Outputs.chunk13200)))))
    (.fork 14048 (.fork 13208 (.fork 13204 (.fork 13203 (.fork 13201 (.one 13201 Outputs.chunk13201) (.one 13203
    Outputs.chunk13203)) (.one 13204 Outputs.chunk13204)) (.fork 13206 (.fork 13205 (.one 13205 Outputs.chunk13205)
    (.one 13206 Outputs.chunk13206)) (.one 13208 Outputs.chunk13208))) (.fork 14046 (.fork 13210 (.fork 13209
    (.one 13209 Outputs.chunk13209) (.one 13210 Outputs.chunk13210)) (.one 14046 Outputs.chunk14046)) (.fork 14047
    (.one 14047 Outputs.chunk14047) (.one 14048 Outputs.chunk14048)))) (.fork 14054 (.fork 14051 (.fork 14050
    (.fork 14049 (.one 14049 Outputs.chunk14049) (.one 14050 Outputs.chunk14050)) (.one 14051 Outputs.chunk14051))
    (.fork 14053 (.fork 14052 (.one 14052 Outputs.chunk14052) (.one 14053 Outputs.chunk14053)) (.one 14054
    Outputs.chunk14054))) (.fork 14293 (.fork 14057 (.fork 14055 (.one 14055 Outputs.chunk14055) (.one 14057
    Outputs.chunk14057)) (.one 14293 Outputs.chunk14293)) (.fork 14294 (.one 14294 Outputs.chunk14294) (.one 14295
    Outputs.chunk14295)))))) (.fork 15029 (.fork 14764 (.fork 14301 (.fork 14298 (.fork 14297 (.fork 14296
    (.one 14296 Outputs.chunk14296) (.one 14297 Outputs.chunk14297)) (.one 14298 Outputs.chunk14298)) (.fork 14300
    (.fork 14299 (.one 14299 Outputs.chunk14299) (.one 14300 Outputs.chunk14300)) (.one 14301 Outputs.chunk14301)))
    (.fork 14304 (.fork 14303 (.fork 14302 (.one 14302 Outputs.chunk14302) (.one 14303 Outputs.chunk14303))
    (.one 14304 Outputs.chunk14304)) (.fork 14306 (.fork 14305 (.one 14305 Outputs.chunk14305) (.one 14306
    Outputs.chunk14306)) (.one 14764 Outputs.chunk14764)))) (.fork 15024 (.fork 14770 (.fork 14768 (.fork 14766
    (.one 14766 Outputs.chunk14766) (.one 14768 Outputs.chunk14768)) (.one 14770 Outputs.chunk14770)) (.fork 14775
    (.fork 14772 (.one 14772 Outputs.chunk14772) (.one 14775 Outputs.chunk14775)) (.one 15024 Outputs.chunk15024)))
    (.fork 15027 (.fork 15026 (.fork 15025 (.one 15025 Outputs.chunk15025) (.one 15026 Outputs.chunk15026))
    (.one 15027 Outputs.chunk15027)) (.fork 15028 (.one 15028 Outputs.chunk15028) (.one 15029 Outputs.chunk15029)))))
    (.fork 15040 (.fork 15035 (.fork 15032 (.fork 15031 (.fork 15030 (.one 15030 Outputs.chunk15030) (.one 15031
    Outputs.chunk15031)) (.one 15032 Outputs.chunk15032)) (.fork 15034 (.fork 15033 (.one 15033 Outputs.chunk15033)
    (.one 15034 Outputs.chunk15034)) (.one 15035 Outputs.chunk15035))) (.fork 15038 (.fork 15037 (.fork 15036
    (.one 15036 Outputs.chunk15036) (.one 15037 Outputs.chunk15037)) (.one 15038 Outputs.chunk15038)) (.fork 15039
    (.one 15039 Outputs.chunk15039) (.one 15040 Outputs.chunk15040)))) (.fork 15046 (.fork 15043 (.fork 15042
    (.fork 15041 (.one 15041 Outputs.chunk15041) (.one 15042 Outputs.chunk15042)) (.one 15043 Outputs.chunk15043))
    (.fork 15045 (.fork 15044 (.one 15044 Outputs.chunk15044) (.one 15045 Outputs.chunk15045)) (.one 15046
    Outputs.chunk15046))) (.fork 15049 (.fork 15048 (.fork 15047 (.one 15047 Outputs.chunk15047) (.one 15048
    Outputs.chunk15048)) (.one 15049 Outputs.chunk15049)) (.fork 15050 (.one 15050 Outputs.chunk15050) (.one 15051
    Outputs.chunk15051)))))))
  cstart := ChunkTree.get (.fork 148 (.fork 136 (.fork 104 (.one 104 CopyStarts.chunk00104) (.one 136
    CopyStarts.chunk00136)) (.one 148 CopyStarts.chunk00148)) (.fork 153 (.one 153 CopyStarts.chunk00153) (.one 168
    CopyStarts.chunk00168)))
  copy := ChunkTree.get (.fork 882 (.fork 775 (.fork 773 (.fork 772 (.one 772 Copies.chunk00772) (.one 773
    Copies.chunk00773)) (.fork 774 (.one 774 Copies.chunk00774) (.one 775 Copies.chunk00775))) (.fork 880 (.fork 879
    (.one 879 Copies.chunk00879) (.one 880 Copies.chunk00880)) (.fork 881 (.one 881 Copies.chunk00881) (.one 882
    Copies.chunk00882)))) (.fork 886 (.fork 884 (.fork 883 (.one 883 Copies.chunk00883) (.one 884 Copies.chunk00884))
    (.fork 885 (.one 885 Copies.chunk00885) (.one 886 Copies.chunk00886))) (.fork 986 (.fork 985 (.one 985
    Copies.chunk00985) (.one 986 Copies.chunk00986)) (.fork 1010 (.one 1010 Copies.chunk01010) (.one 1011
    Copies.chunk01011)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 344064 to 344071. -/
theorem rows000 : run test 344064 8 = true := by decide +kernel
/-- Rows 344072 to 344079. -/
theorem rows001 : run test 344072 8 = true := by decide +kernel
/-- Rows 344080 to 344087. -/
theorem rows002 : run test 344080 8 = true := by decide +kernel
/-- Rows 344088 to 344095. -/
theorem rows003 : run test 344088 8 = true := by decide +kernel
/-- Rows 344096 to 344103. -/
theorem rows004 : run test 344096 8 = true := by decide +kernel
/-- Rows 344104 to 344111. -/
theorem rows005 : run test 344104 8 = true := by decide +kernel
/-- Rows 344112 to 344119. -/
theorem rows006 : run test 344112 8 = true := by decide +kernel
/-- Rows 344120 to 344127. -/
theorem rows007 : run test 344120 8 = true := by decide +kernel
/-- Rows 344128 to 344135. -/
theorem rows008 : run test 344128 8 = true := by decide +kernel
/-- Rows 344136 to 344143. -/
theorem rows009 : run test 344136 8 = true := by decide +kernel
/-- Rows 344144 to 344151. -/
theorem rows010 : run test 344144 8 = true := by decide +kernel
/-- Rows 344152 to 344159. -/
theorem rows011 : run test 344152 8 = true := by decide +kernel
/-- Rows 344160 to 344167. -/
theorem rows012 : run test 344160 8 = true := by decide +kernel
/-- Rows 344168 to 344175. -/
theorem rows013 : run test 344168 8 = true := by decide +kernel
/-- Rows 344176 to 344183. -/
theorem rows014 : run test 344176 8 = true := by decide +kernel
/-- Rows 344184 to 344191. -/
theorem rows015 : run test 344184 8 = true := by decide +kernel
/-- Rows 344192 to 344199. -/
theorem rows016 : run test 344192 8 = true := by decide +kernel
/-- Rows 344200 to 344207. -/
theorem rows017 : run test 344200 8 = true := by decide +kernel
/-- Rows 344208 to 344215. -/
theorem rows018 : run test 344208 8 = true := by decide +kernel
/-- Rows 344216 to 344223. -/
theorem rows019 : run test 344216 8 = true := by decide +kernel
/-- Rows 344224 to 344231. -/
theorem rows020 : run test 344224 8 = true := by decide +kernel
/-- Rows 344232 to 344239. -/
theorem rows021 : run test 344232 8 = true := by decide +kernel
/-- Rows 344240 to 344247. -/
theorem rows022 : run test 344240 8 = true := by decide +kernel
/-- Rows 344248 to 344255. -/
theorem rows023 : run test 344248 8 = true := by decide +kernel
/-- Rows 344256 to 344263. -/
theorem rows024 : run test 344256 8 = true := by decide +kernel
/-- Rows 344264 to 344271. -/
theorem rows025 : run test 344264 8 = true := by decide +kernel
/-- Rows 344272 to 344279. -/
theorem rows026 : run test 344272 8 = true := by decide +kernel
/-- Rows 344280 to 344287. -/
theorem rows027 : run test 344280 8 = true := by decide +kernel
/-- Rows 344288 to 344295. -/
theorem rows028 : run test 344288 8 = true := by decide +kernel
/-- Rows 344296 to 344303. -/
theorem rows029 : run test 344296 8 = true := by decide +kernel
/-- Rows 344304 to 344311. -/
theorem rows030 : run test 344304 8 = true := by decide +kernel
/-- Rows 344312 to 344319. -/
theorem rows031 : run test 344312 8 = true := by decide +kernel
/-- Rows 344320 to 344327. -/
theorem rows032 : run test 344320 8 = true := by decide +kernel
/-- Rows 344328 to 344335. -/
theorem rows033 : run test 344328 8 = true := by decide +kernel
/-- Rows 344336 to 344343. -/
theorem rows034 : run test 344336 8 = true := by decide +kernel
/-- Rows 344344 to 344351. -/
theorem rows035 : run test 344344 8 = true := by decide +kernel
/-- Rows 344352 to 344359. -/
theorem rows036 : run test 344352 8 = true := by decide +kernel
/-- Rows 344360 to 344367. -/
theorem rows037 : run test 344360 8 = true := by decide +kernel
/-- Rows 344368 to 344375. -/
theorem rows038 : run test 344368 8 = true := by decide +kernel
/-- Rows 344376 to 344383. -/
theorem rows039 : run test 344376 8 = true := by decide +kernel
/-- Rows 344384 to 344391. -/
theorem rows040 : run test 344384 8 = true := by decide +kernel
/-- Rows 344392 to 344399. -/
theorem rows041 : run test 344392 8 = true := by decide +kernel
/-- Rows 344400 to 344407. -/
theorem rows042 : run test 344400 8 = true := by decide +kernel
/-- Rows 344408 to 344415. -/
theorem rows043 : run test 344408 8 = true := by decide +kernel
/-- Rows 344416 to 344423. -/
theorem rows044 : run test 344416 8 = true := by decide +kernel
/-- Rows 344424 to 344431. -/
theorem rows045 : run test 344424 8 = true := by decide +kernel
/-- Rows 344432 to 344439. -/
theorem rows046 : run test 344432 8 = true := by decide +kernel
/-- Rows 344440 to 344447. -/
theorem rows047 : run test 344440 8 = true := by decide +kernel
/-- Rows 344448 to 344455. -/
theorem rows048 : run test 344448 8 = true := by decide +kernel
/-- Rows 344456 to 344463. -/
theorem rows049 : run test 344456 8 = true := by decide +kernel
/-- Rows 344464 to 344471. -/
theorem rows050 : run test 344464 8 = true := by decide +kernel
/-- Rows 344472 to 344479. -/
theorem rows051 : run test 344472 8 = true := by decide +kernel
/-- Rows 344480 to 344487. -/
theorem rows052 : run test 344480 8 = true := by decide +kernel
/-- Rows 344488 to 344495. -/
theorem rows053 : run test 344488 8 = true := by decide +kernel
/-- Rows 344496 to 344503. -/
theorem rows054 : run test 344496 8 = true := by decide +kernel
/-- Rows 344504 to 344511. -/
theorem rows055 : run test 344504 8 = true := by decide +kernel
/-- Rows 344512 to 344519. -/
theorem rows056 : run test 344512 8 = true := by decide +kernel
/-- Rows 344520 to 344527. -/
theorem rows057 : run test 344520 8 = true := by decide +kernel
/-- Rows 344528 to 344535. -/
theorem rows058 : run test 344528 8 = true := by decide +kernel
/-- Rows 344536 to 344543. -/
theorem rows059 : run test 344536 8 = true := by decide +kernel
/-- Rows 344544 to 344551. -/
theorem rows060 : run test 344544 8 = true := by decide +kernel
/-- Rows 344552 to 344559. -/
theorem rows061 : run test 344552 8 = true := by decide +kernel
/-- Rows 344560 to 344567. -/
theorem rows062 : run test 344560 8 = true := by decide +kernel
/-- Rows 344568 to 344575. -/
theorem rows063 : run test 344568 8 = true := by decide +kernel
/-- Rows 344576 to 344583. -/
theorem rows064 : run test 344576 8 = true := by decide +kernel
/-- Rows 344584 to 344591. -/
theorem rows065 : run test 344584 8 = true := by decide +kernel
/-- Rows 344592 to 344599. -/
theorem rows066 : run test 344592 8 = true := by decide +kernel
/-- Rows 344600 to 344607. -/
theorem rows067 : run test 344600 8 = true := by decide +kernel
/-- Rows 344608 to 344615. -/
theorem rows068 : run test 344608 8 = true := by decide +kernel
/-- Rows 344616 to 344623. -/
theorem rows069 : run test 344616 8 = true := by decide +kernel
/-- Rows 344624 to 344631. -/
theorem rows070 : run test 344624 8 = true := by decide +kernel
/-- Rows 344632 to 344639. -/
theorem rows071 : run test 344632 8 = true := by decide +kernel
/-- Rows 344640 to 344647. -/
theorem rows072 : run test 344640 8 = true := by decide +kernel
/-- Rows 344648 to 344655. -/
theorem rows073 : run test 344648 8 = true := by decide +kernel
/-- Rows 344656 to 344663. -/
theorem rows074 : run test 344656 8 = true := by decide +kernel
/-- Rows 344664 to 344671. -/
theorem rows075 : run test 344664 8 = true := by decide +kernel
/-- Rows 344672 to 344679. -/
theorem rows076 : run test 344672 8 = true := by decide +kernel
/-- Rows 344680 to 344687. -/
theorem rows077 : run test 344680 8 = true := by decide +kernel
/-- Rows 344688 to 344695. -/
theorem rows078 : run test 344688 8 = true := by decide +kernel
/-- Rows 344696 to 344703. -/
theorem rows079 : run test 344696 8 = true := by decide +kernel
/-- Rows 344704 to 344711. -/
theorem rows080 : run test 344704 8 = true := by decide +kernel
/-- Rows 344712 to 344719. -/
theorem rows081 : run test 344712 8 = true := by decide +kernel
/-- Rows 344720 to 344727. -/
theorem rows082 : run test 344720 8 = true := by decide +kernel
/-- Rows 344728 to 344735. -/
theorem rows083 : run test 344728 8 = true := by decide +kernel
/-- Rows 344736 to 344743. -/
theorem rows084 : run test 344736 8 = true := by decide +kernel
/-- Rows 344744 to 344751. -/
theorem rows085 : run test 344744 8 = true := by decide +kernel
/-- Rows 344752 to 344759. -/
theorem rows086 : run test 344752 8 = true := by decide +kernel
/-- Rows 344760 to 344767. -/
theorem rows087 : run test 344760 8 = true := by decide +kernel
/-- Rows 344768 to 344775. -/
theorem rows088 : run test 344768 8 = true := by decide +kernel
/-- Rows 344776 to 344783. -/
theorem rows089 : run test 344776 8 = true := by decide +kernel
/-- Rows 344784 to 344791. -/
theorem rows090 : run test 344784 8 = true := by decide +kernel
/-- Rows 344792 to 344799. -/
theorem rows091 : run test 344792 8 = true := by decide +kernel
/-- Rows 344800 to 344807. -/
theorem rows092 : run test 344800 8 = true := by decide +kernel
/-- Rows 344808 to 344815. -/
theorem rows093 : run test 344808 8 = true := by decide +kernel
/-- Rows 344816 to 344823. -/
theorem rows094 : run test 344816 8 = true := by decide +kernel
/-- Rows 344824 to 344831. -/
theorem rows095 : run test 344824 8 = true := by decide +kernel
/-- Rows 344832 to 344839. -/
theorem rows096 : run test 344832 8 = true := by decide +kernel
/-- Rows 344840 to 344847. -/
theorem rows097 : run test 344840 8 = true := by decide +kernel
/-- Rows 344848 to 344855. -/
theorem rows098 : run test 344848 8 = true := by decide +kernel
/-- Rows 344856 to 344863. -/
theorem rows099 : run test 344856 8 = true := by decide +kernel
/-- Rows 344864 to 344871. -/
theorem rows100 : run test 344864 8 = true := by decide +kernel
/-- Rows 344872 to 344879. -/
theorem rows101 : run test 344872 8 = true := by decide +kernel
/-- Rows 344880 to 344887. -/
theorem rows102 : run test 344880 8 = true := by decide +kernel
/-- Rows 344888 to 344895. -/
theorem rows103 : run test 344888 8 = true := by decide +kernel
/-- Rows 344896 to 344903. -/
theorem rows104 : run test 344896 8 = true := by decide +kernel
/-- Rows 344904 to 344911. -/
theorem rows105 : run test 344904 8 = true := by decide +kernel
/-- Rows 344912 to 344919. -/
theorem rows106 : run test 344912 8 = true := by decide +kernel
/-- Rows 344920 to 344927. -/
theorem rows107 : run test 344920 8 = true := by decide +kernel
/-- Rows 344928 to 344935. -/
theorem rows108 : run test 344928 8 = true := by decide +kernel
/-- Rows 344936 to 344943. -/
theorem rows109 : run test 344936 8 = true := by decide +kernel
/-- Rows 344944 to 344951. -/
theorem rows110 : run test 344944 8 = true := by decide +kernel
/-- Rows 344952 to 344959. -/
theorem rows111 : run test 344952 8 = true := by decide +kernel
/-- Rows 344960 to 344967. -/
theorem rows112 : run test 344960 8 = true := by decide +kernel
/-- Rows 344968 to 344975. -/
theorem rows113 : run test 344968 8 = true := by decide +kernel
/-- Rows 344976 to 344983. -/
theorem rows114 : run test 344976 8 = true := by decide +kernel
/-- Rows 344984 to 344991. -/
theorem rows115 : run test 344984 8 = true := by decide +kernel
/-- Rows 344992 to 344999. -/
theorem rows116 : run test 344992 8 = true := by decide +kernel
/-- Rows 345000 to 345007. -/
theorem rows117 : run test 345000 8 = true := by decide +kernel
/-- Rows 345008 to 345015. -/
theorem rows118 : run test 345008 8 = true := by decide +kernel
/-- Rows 345016 to 345023. -/
theorem rows119 : run test 345016 8 = true := by decide +kernel
/-- Rows 345024 to 345031. -/
theorem rows120 : run test 345024 8 = true := by decide +kernel
/-- Rows 345032 to 345039. -/
theorem rows121 : run test 345032 8 = true := by decide +kernel
/-- Rows 345040 to 345047. -/
theorem rows122 : run test 345040 8 = true := by decide +kernel
/-- Rows 345048 to 345055. -/
theorem rows123 : run test 345048 8 = true := by decide +kernel
/-- Rows 345056 to 345063. -/
theorem rows124 : run test 345056 8 = true := by decide +kernel
/-- Rows 345064 to 345071. -/
theorem rows125 : run test 345064 8 = true := by decide +kernel
/-- Rows 345072 to 345079. -/
theorem rows126 : run test 345072 8 = true := by decide +kernel
/-- Rows 345080 to 345087. -/
theorem rows127 : run test 345080 8 = true := by decide +kernel

/-- Rows 344064 to 344191 pass. -/
theorem upto0016 : Upto test 344064 128 :=
  Upto.nil (p := test) (a := 344064) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 344064 to 344319 pass. -/
theorem upto0032 : Upto test 344064 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 344064 to 344447 pass. -/
theorem upto0048 : Upto test 344064 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 344064 to 344575 pass. -/
theorem upto0064 : Upto test 344064 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 344064 to 344703 pass. -/
theorem upto0080 : Upto test 344064 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 344064 to 344831 pass. -/
theorem upto0096 : Upto test 344064 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 344064 to 344959 pass. -/
theorem upto0112 : Upto test 344064 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 344064 to 345087 pass. -/
theorem rows : Upto test 344064 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part336
