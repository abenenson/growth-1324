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
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part192

/-! Rows 343040 to 344063 of the row test, window 335 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part335` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part335
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[829,830,831,833,1088,1089,1185,1186,1225,1226,1298,1299,1339,1340,
    1341,1342,1343],[335],[103,104,136,148,153,162,167,168],[10930,10938,10939,10947,10955,10963,10964,10985,13159,
    13160,13161,13162,13164,13165,13166,13167,13169,13170,13171,13172,13173,13174,13176,13177,13179,13181,13182,13183,
    13184,14034,14036,14038,14039,14040,14042,14043,14044,14279,14280,14281,14282,14283,14284,14285,14286,14287,14288,
    14289,14290,14291,14292,14293,14752,14754,14756,14758,14760,14761,14999,15000,15001,15002,15003,15004,15005,15006,
    15007,15008,15009,15010,15011,15012,15013,15014,15015,15016,15017,15018,15019,15020,15021,15022,15023,15024,
    15025],[103,104,136,148,153,167,168],[769,770,771,772,872,873,874,875,876,877,878,879,984,985,1007,1008,1009,
    1010],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1225 (.fork 1088 (.fork 831 (.fork 830 (.fork 829 (.one 829 Edges.chunk00829)
    (.one 830 Edges.chunk00830)) (.one 831 Edges.chunk00831)) (.fork 833 (.one 833 Edges.chunk00833) (.one 1088
    Edges.chunk01088))) (.fork 1185 (.fork 1089 (.one 1089 Edges.chunk01089) (.one 1185 Edges.chunk01185))
    (.fork 1186 (.one 1186 Edges.chunk01186) (.one 1225 Edges.chunk01225)))) (.fork 1339 (.fork 1298 (.fork 1226
    (.one 1226 Edges.chunk01226) (.one 1298 Edges.chunk01298)) (.fork 1299 (.one 1299 Edges.chunk01299) (.one 1339
    Edges.chunk01339))) (.fork 1341 (.fork 1340 (.one 1340 Edges.chunk01340) (.one 1341 Edges.chunk01341))
    (.fork 1342 (.one 1342 Edges.chunk01342) (.one 1343 Edges.chunk01343)))))
  gauge := ChunkTree.get (.one 335 Gauges.chunk00335)
  start := ChunkTree.get (.fork 148 (.fork 104 (.fork 103 (.one 103 OutputStarts.chunk00103) (.one 104
    OutputStarts.chunk00104)) (.fork 136 (.one 136 OutputStarts.chunk00136) (.one 148 OutputStarts.chunk00148)))
    (.fork 162 (.fork 153 (.one 153 OutputStarts.chunk00153) (.one 162 OutputStarts.chunk00162)) (.fork 167 (.one 167
    OutputStarts.chunk00167) (.one 168 OutputStarts.chunk00168))))
  out := ChunkTree.get (.fork 14284 (.fork 13174 (.fork 13161 (.fork 10963 (.fork 10939 (.fork 10938 (.fork 10930
    (.one 10930 Outputs.chunk10930) (.one 10938 Outputs.chunk10938)) (.one 10939 Outputs.chunk10939)) (.fork 10955
    (.fork 10947 (.one 10947 Outputs.chunk10947) (.one 10955 Outputs.chunk10955)) (.one 10963 Outputs.chunk10963)))
    (.fork 13159 (.fork 10985 (.fork 10964 (.one 10964 Outputs.chunk10964) (.one 10985 Outputs.chunk10985))
    (.one 13159 Outputs.chunk13159)) (.fork 13160 (.one 13160 Outputs.chunk13160) (.one 13161 Outputs.chunk13161))))
    (.fork 13169 (.fork 13165 (.fork 13164 (.fork 13162 (.one 13162 Outputs.chunk13162) (.one 13164
    Outputs.chunk13164)) (.one 13165 Outputs.chunk13165)) (.fork 13167 (.fork 13166 (.one 13166 Outputs.chunk13166)
    (.one 13167 Outputs.chunk13167)) (.one 13169 Outputs.chunk13169))) (.fork 13172 (.fork 13171 (.fork 13170
    (.one 13170 Outputs.chunk13170) (.one 13171 Outputs.chunk13171)) (.one 13172 Outputs.chunk13172)) (.fork 13173
    (.one 13173 Outputs.chunk13173) (.one 13174 Outputs.chunk13174))))) (.fork 14039 (.fork 13183 (.fork 13179
    (.fork 13177 (.fork 13176 (.one 13176 Outputs.chunk13176) (.one 13177 Outputs.chunk13177)) (.one 13179
    Outputs.chunk13179)) (.fork 13182 (.fork 13181 (.one 13181 Outputs.chunk13181) (.one 13182 Outputs.chunk13182))
    (.one 13183 Outputs.chunk13183))) (.fork 14036 (.fork 14034 (.fork 13184 (.one 13184 Outputs.chunk13184)
    (.one 14034 Outputs.chunk14034)) (.one 14036 Outputs.chunk14036)) (.fork 14038 (.one 14038 Outputs.chunk14038)
    (.one 14039 Outputs.chunk14039)))) (.fork 14279 (.fork 14043 (.fork 14042 (.fork 14040 (.one 14040
    Outputs.chunk14040) (.one 14042 Outputs.chunk14042)) (.one 14043 Outputs.chunk14043)) (.fork 14044 (.one 14044
    Outputs.chunk14044) (.one 14279 Outputs.chunk14279))) (.fork 14282 (.fork 14281 (.fork 14280 (.one 14280
    Outputs.chunk14280) (.one 14281 Outputs.chunk14281)) (.one 14282 Outputs.chunk14282)) (.fork 14283 (.one 14283
    Outputs.chunk14283) (.one 14284 Outputs.chunk14284)))))) (.fork 15004 (.fork 14754 (.fork 14290 (.fork 14287
    (.fork 14286 (.fork 14285 (.one 14285 Outputs.chunk14285) (.one 14286 Outputs.chunk14286)) (.one 14287
    Outputs.chunk14287)) (.fork 14289 (.fork 14288 (.one 14288 Outputs.chunk14288) (.one 14289 Outputs.chunk14289))
    (.one 14290 Outputs.chunk14290))) (.fork 14293 (.fork 14292 (.fork 14291 (.one 14291 Outputs.chunk14291)
    (.one 14292 Outputs.chunk14292)) (.one 14293 Outputs.chunk14293)) (.fork 14752 (.one 14752 Outputs.chunk14752)
    (.one 14754 Outputs.chunk14754)))) (.fork 14999 (.fork 14760 (.fork 14758 (.fork 14756 (.one 14756
    Outputs.chunk14756) (.one 14758 Outputs.chunk14758)) (.one 14760 Outputs.chunk14760)) (.fork 14761 (.one 14761
    Outputs.chunk14761) (.one 14999 Outputs.chunk14999))) (.fork 15002 (.fork 15001 (.fork 15000 (.one 15000
    Outputs.chunk15000) (.one 15001 Outputs.chunk15001)) (.one 15002 Outputs.chunk15002)) (.fork 15003 (.one 15003
    Outputs.chunk15003) (.one 15004 Outputs.chunk15004))))) (.fork 15015 (.fork 15010 (.fork 15007 (.fork 15006
    (.fork 15005 (.one 15005 Outputs.chunk15005) (.one 15006 Outputs.chunk15006)) (.one 15007 Outputs.chunk15007))
    (.fork 15009 (.fork 15008 (.one 15008 Outputs.chunk15008) (.one 15009 Outputs.chunk15009)) (.one 15010
    Outputs.chunk15010))) (.fork 15013 (.fork 15012 (.fork 15011 (.one 15011 Outputs.chunk15011) (.one 15012
    Outputs.chunk15012)) (.one 15013 Outputs.chunk15013)) (.fork 15014 (.one 15014 Outputs.chunk15014) (.one 15015
    Outputs.chunk15015)))) (.fork 15020 (.fork 15018 (.fork 15017 (.fork 15016 (.one 15016 Outputs.chunk15016)
    (.one 15017 Outputs.chunk15017)) (.one 15018 Outputs.chunk15018)) (.fork 15019 (.one 15019 Outputs.chunk15019)
    (.one 15020 Outputs.chunk15020))) (.fork 15023 (.fork 15022 (.fork 15021 (.one 15021 Outputs.chunk15021)
    (.one 15022 Outputs.chunk15022)) (.one 15023 Outputs.chunk15023)) (.fork 15024 (.one 15024 Outputs.chunk15024)
    (.one 15025 Outputs.chunk15025)))))))
  cstart := ChunkTree.get (.fork 148 (.fork 104 (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 104
    CopyStarts.chunk00104)) (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 148 CopyStarts.chunk00148))) (.fork 167
    (.fork 153 (.one 153 CopyStarts.chunk00153) (.one 167 CopyStarts.chunk00167)) (.one 168 CopyStarts.chunk00168)))
  copy := ChunkTree.get (.fork 876 (.fork 872 (.fork 771 (.fork 770 (.fork 769 (.one 769 Copies.chunk00769) (.one 770
    Copies.chunk00770)) (.one 771 Copies.chunk00771)) (.fork 772 (.one 772 Copies.chunk00772) (.one 872
    Copies.chunk00872))) (.fork 874 (.fork 873 (.one 873 Copies.chunk00873) (.one 874 Copies.chunk00874)) (.fork 875
    (.one 875 Copies.chunk00875) (.one 876 Copies.chunk00876)))) (.fork 985 (.fork 879 (.fork 878 (.fork 877
    (.one 877 Copies.chunk00877) (.one 878 Copies.chunk00878)) (.one 879 Copies.chunk00879)) (.fork 984 (.one 984
    Copies.chunk00984) (.one 985 Copies.chunk00985))) (.fork 1008 (.fork 1007 (.one 1007 Copies.chunk01007)
    (.one 1008 Copies.chunk01008)) (.fork 1009 (.one 1009 Copies.chunk01009) (.one 1010 Copies.chunk01010)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 343040 to 343047. -/
theorem rows000 : run test 343040 8 = true := by decide +kernel
/-- Rows 343048 to 343055. -/
theorem rows001 : run test 343048 8 = true := by decide +kernel
/-- Rows 343056 to 343063. -/
theorem rows002 : run test 343056 8 = true := by decide +kernel
/-- Rows 343064 to 343071. -/
theorem rows003 : run test 343064 8 = true := by decide +kernel
/-- Rows 343072 to 343079. -/
theorem rows004 : run test 343072 8 = true := by decide +kernel
/-- Rows 343080 to 343087. -/
theorem rows005 : run test 343080 8 = true := by decide +kernel
/-- Rows 343088 to 343095. -/
theorem rows006 : run test 343088 8 = true := by decide +kernel
/-- Rows 343096 to 343103. -/
theorem rows007 : run test 343096 8 = true := by decide +kernel
/-- Rows 343104 to 343111. -/
theorem rows008 : run test 343104 8 = true := by decide +kernel
/-- Rows 343112 to 343119. -/
theorem rows009 : run test 343112 8 = true := by decide +kernel
/-- Rows 343120 to 343127. -/
theorem rows010 : run test 343120 8 = true := by decide +kernel
/-- Rows 343128 to 343135. -/
theorem rows011 : run test 343128 8 = true := by decide +kernel
/-- Rows 343136 to 343143. -/
theorem rows012 : run test 343136 8 = true := by decide +kernel
/-- Rows 343144 to 343151. -/
theorem rows013 : run test 343144 8 = true := by decide +kernel
/-- Rows 343152 to 343159. -/
theorem rows014 : run test 343152 8 = true := by decide +kernel
/-- Rows 343160 to 343167. -/
theorem rows015 : run test 343160 8 = true := by decide +kernel
/-- Rows 343168 to 343175. -/
theorem rows016 : run test 343168 8 = true := by decide +kernel
/-- Rows 343176 to 343183. -/
theorem rows017 : run test 343176 8 = true := by decide +kernel
/-- Rows 343184 to 343191. -/
theorem rows018 : run test 343184 8 = true := by decide +kernel
/-- Rows 343192 to 343199. -/
theorem rows019 : run test 343192 8 = true := by decide +kernel
/-- Rows 343200 to 343207. -/
theorem rows020 : run test 343200 8 = true := by decide +kernel
/-- Rows 343208 to 343215. -/
theorem rows021 : run test 343208 8 = true := by decide +kernel
/-- Rows 343216 to 343223. -/
theorem rows022 : run test 343216 8 = true := by decide +kernel
/-- Rows 343224 to 343231. -/
theorem rows023 : run test 343224 8 = true := by decide +kernel
/-- Rows 343232 to 343239. -/
theorem rows024 : run test 343232 8 = true := by decide +kernel
/-- Rows 343240 to 343247. -/
theorem rows025 : run test 343240 8 = true := by decide +kernel
/-- Rows 343248 to 343255. -/
theorem rows026 : run test 343248 8 = true := by decide +kernel
/-- Rows 343256 to 343263. -/
theorem rows027 : run test 343256 8 = true := by decide +kernel
/-- Rows 343264 to 343271. -/
theorem rows028 : run test 343264 8 = true := by decide +kernel
/-- Rows 343272 to 343279. -/
theorem rows029 : run test 343272 8 = true := by decide +kernel
/-- Rows 343280 to 343287. -/
theorem rows030 : run test 343280 8 = true := by decide +kernel
/-- Rows 343288 to 343295. -/
theorem rows031 : run test 343288 8 = true := by decide +kernel
/-- Rows 343296 to 343303. -/
theorem rows032 : run test 343296 8 = true := by decide +kernel
/-- Rows 343304 to 343311. -/
theorem rows033 : run test 343304 8 = true := by decide +kernel
/-- Rows 343312 to 343319. -/
theorem rows034 : run test 343312 8 = true := by decide +kernel
/-- Rows 343320 to 343327. -/
theorem rows035 : run test 343320 8 = true := by decide +kernel
/-- Rows 343328 to 343335. -/
theorem rows036 : run test 343328 8 = true := by decide +kernel
/-- Rows 343336 to 343343. -/
theorem rows037 : run test 343336 8 = true := by decide +kernel
/-- Rows 343344 to 343351. -/
theorem rows038 : run test 343344 8 = true := by decide +kernel
/-- Rows 343352 to 343359. -/
theorem rows039 : run test 343352 8 = true := by decide +kernel
/-- Rows 343360 to 343367. -/
theorem rows040 : run test 343360 8 = true := by decide +kernel
/-- Rows 343368 to 343375. -/
theorem rows041 : run test 343368 8 = true := by decide +kernel
/-- Rows 343376 to 343383. -/
theorem rows042 : run test 343376 8 = true := by decide +kernel
/-- Rows 343384 to 343391. -/
theorem rows043 : run test 343384 8 = true := by decide +kernel
/-- Rows 343392 to 343399. -/
theorem rows044 : run test 343392 8 = true := by decide +kernel
/-- Rows 343400 to 343407. -/
theorem rows045 : run test 343400 8 = true := by decide +kernel
/-- Rows 343408 to 343415. -/
theorem rows046 : run test 343408 8 = true := by decide +kernel
/-- Rows 343416 to 343423. -/
theorem rows047 : run test 343416 8 = true := by decide +kernel
/-- Rows 343424 to 343431. -/
theorem rows048 : run test 343424 8 = true := by decide +kernel
/-- Rows 343432 to 343439. -/
theorem rows049 : run test 343432 8 = true := by decide +kernel
/-- Rows 343440 to 343447. -/
theorem rows050 : run test 343440 8 = true := by decide +kernel
/-- Rows 343448 to 343455. -/
theorem rows051 : run test 343448 8 = true := by decide +kernel
/-- Rows 343456 to 343463. -/
theorem rows052 : run test 343456 8 = true := by decide +kernel
/-- Rows 343464 to 343471. -/
theorem rows053 : run test 343464 8 = true := by decide +kernel
/-- Rows 343472 to 343479. -/
theorem rows054 : run test 343472 8 = true := by decide +kernel
/-- Rows 343480 to 343487. -/
theorem rows055 : run test 343480 8 = true := by decide +kernel
/-- Rows 343488 to 343495. -/
theorem rows056 : run test 343488 8 = true := by decide +kernel
/-- Rows 343496 to 343503. -/
theorem rows057 : run test 343496 8 = true := by decide +kernel
/-- Rows 343504 to 343511. -/
theorem rows058 : run test 343504 8 = true := by decide +kernel
/-- Rows 343512 to 343519. -/
theorem rows059 : run test 343512 8 = true := by decide +kernel
/-- Rows 343520 to 343527. -/
theorem rows060 : run test 343520 8 = true := by decide +kernel
/-- Rows 343528 to 343535. -/
theorem rows061 : run test 343528 8 = true := by decide +kernel
/-- Rows 343536 to 343543. -/
theorem rows062 : run test 343536 8 = true := by decide +kernel
/-- Rows 343544 to 343551. -/
theorem rows063 : run test 343544 8 = true := by decide +kernel
/-- Rows 343552 to 343559. -/
theorem rows064 : run test 343552 8 = true := by decide +kernel
/-- Rows 343560 to 343567. -/
theorem rows065 : run test 343560 8 = true := by decide +kernel
/-- Rows 343568 to 343575. -/
theorem rows066 : run test 343568 8 = true := by decide +kernel
/-- Rows 343576 to 343583. -/
theorem rows067 : run test 343576 8 = true := by decide +kernel
/-- Rows 343584 to 343591. -/
theorem rows068 : run test 343584 8 = true := by decide +kernel
/-- Rows 343592 to 343599. -/
theorem rows069 : run test 343592 8 = true := by decide +kernel
/-- Rows 343600 to 343607. -/
theorem rows070 : run test 343600 8 = true := by decide +kernel
/-- Rows 343608 to 343615. -/
theorem rows071 : run test 343608 8 = true := by decide +kernel
/-- Rows 343616 to 343623. -/
theorem rows072 : run test 343616 8 = true := by decide +kernel
/-- Rows 343624 to 343631. -/
theorem rows073 : run test 343624 8 = true := by decide +kernel
/-- Rows 343632 to 343639. -/
theorem rows074 : run test 343632 8 = true := by decide +kernel
/-- Rows 343640 to 343647. -/
theorem rows075 : run test 343640 8 = true := by decide +kernel
/-- Rows 343648 to 343655. -/
theorem rows076 : run test 343648 8 = true := by decide +kernel
/-- Rows 343656 to 343663. -/
theorem rows077 : run test 343656 8 = true := by decide +kernel
/-- Rows 343664 to 343671. -/
theorem rows078 : run test 343664 8 = true := by decide +kernel
/-- Rows 343672 to 343679. -/
theorem rows079 : run test 343672 8 = true := by decide +kernel
/-- Rows 343680 to 343687. -/
theorem rows080 : run test 343680 8 = true := by decide +kernel
/-- Rows 343688 to 343695. -/
theorem rows081 : run test 343688 8 = true := by decide +kernel
/-- Rows 343696 to 343703. -/
theorem rows082 : run test 343696 8 = true := by decide +kernel
/-- Rows 343704 to 343711. -/
theorem rows083 : run test 343704 8 = true := by decide +kernel
/-- Rows 343712 to 343719. -/
theorem rows084 : run test 343712 8 = true := by decide +kernel
/-- Rows 343720 to 343727. -/
theorem rows085 : run test 343720 8 = true := by decide +kernel
/-- Rows 343728 to 343735. -/
theorem rows086 : run test 343728 8 = true := by decide +kernel
/-- Rows 343736 to 343743. -/
theorem rows087 : run test 343736 8 = true := by decide +kernel
/-- Rows 343744 to 343751. -/
theorem rows088 : run test 343744 8 = true := by decide +kernel
/-- Rows 343752 to 343759. -/
theorem rows089 : run test 343752 8 = true := by decide +kernel
/-- Rows 343760 to 343767. -/
theorem rows090 : run test 343760 8 = true := by decide +kernel
/-- Rows 343768 to 343775. -/
theorem rows091 : run test 343768 8 = true := by decide +kernel
/-- Rows 343776 to 343783. -/
theorem rows092 : run test 343776 8 = true := by decide +kernel
/-- Rows 343784 to 343791. -/
theorem rows093 : run test 343784 8 = true := by decide +kernel
/-- Rows 343792 to 343799. -/
theorem rows094 : run test 343792 8 = true := by decide +kernel
/-- Rows 343800 to 343807. -/
theorem rows095 : run test 343800 8 = true := by decide +kernel
/-- Rows 343808 to 343815. -/
theorem rows096 : run test 343808 8 = true := by decide +kernel
/-- Rows 343816 to 343823. -/
theorem rows097 : run test 343816 8 = true := by decide +kernel
/-- Rows 343824 to 343831. -/
theorem rows098 : run test 343824 8 = true := by decide +kernel
/-- Rows 343832 to 343839. -/
theorem rows099 : run test 343832 8 = true := by decide +kernel
/-- Rows 343840 to 343847. -/
theorem rows100 : run test 343840 8 = true := by decide +kernel
/-- Rows 343848 to 343855. -/
theorem rows101 : run test 343848 8 = true := by decide +kernel
/-- Rows 343856 to 343863. -/
theorem rows102 : run test 343856 8 = true := by decide +kernel
/-- Rows 343864 to 343871. -/
theorem rows103 : run test 343864 8 = true := by decide +kernel
/-- Rows 343872 to 343879. -/
theorem rows104 : run test 343872 8 = true := by decide +kernel
/-- Rows 343880 to 343887. -/
theorem rows105 : run test 343880 8 = true := by decide +kernel
/-- Rows 343888 to 343895. -/
theorem rows106 : run test 343888 8 = true := by decide +kernel
/-- Rows 343896 to 343903. -/
theorem rows107 : run test 343896 8 = true := by decide +kernel
/-- Rows 343904 to 343911. -/
theorem rows108 : run test 343904 8 = true := by decide +kernel
/-- Rows 343912 to 343919. -/
theorem rows109 : run test 343912 8 = true := by decide +kernel
/-- Rows 343920 to 343927. -/
theorem rows110 : run test 343920 8 = true := by decide +kernel
/-- Rows 343928 to 343935. -/
theorem rows111 : run test 343928 8 = true := by decide +kernel
/-- Rows 343936 to 343943. -/
theorem rows112 : run test 343936 8 = true := by decide +kernel
/-- Rows 343944 to 343951. -/
theorem rows113 : run test 343944 8 = true := by decide +kernel
/-- Rows 343952 to 343959. -/
theorem rows114 : run test 343952 8 = true := by decide +kernel
/-- Rows 343960 to 343967. -/
theorem rows115 : run test 343960 8 = true := by decide +kernel
/-- Rows 343968 to 343975. -/
theorem rows116 : run test 343968 8 = true := by decide +kernel
/-- Rows 343976 to 343983. -/
theorem rows117 : run test 343976 8 = true := by decide +kernel
/-- Rows 343984 to 343991. -/
theorem rows118 : run test 343984 8 = true := by decide +kernel
/-- Rows 343992 to 343999. -/
theorem rows119 : run test 343992 8 = true := by decide +kernel
/-- Rows 344000 to 344007. -/
theorem rows120 : run test 344000 8 = true := by decide +kernel
/-- Rows 344008 to 344015. -/
theorem rows121 : run test 344008 8 = true := by decide +kernel
/-- Rows 344016 to 344023. -/
theorem rows122 : run test 344016 8 = true := by decide +kernel
/-- Rows 344024 to 344031. -/
theorem rows123 : run test 344024 8 = true := by decide +kernel
/-- Rows 344032 to 344039. -/
theorem rows124 : run test 344032 8 = true := by decide +kernel
/-- Rows 344040 to 344047. -/
theorem rows125 : run test 344040 8 = true := by decide +kernel
/-- Rows 344048 to 344055. -/
theorem rows126 : run test 344048 8 = true := by decide +kernel
/-- Rows 344056 to 344063. -/
theorem rows127 : run test 344056 8 = true := by decide +kernel

/-- Rows 343040 to 343167 pass. -/
theorem upto0016 : Upto test 343040 128 :=
  Upto.nil (p := test) (a := 343040) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 343040 to 343295 pass. -/
theorem upto0032 : Upto test 343040 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 343040 to 343423 pass. -/
theorem upto0048 : Upto test 343040 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 343040 to 343551 pass. -/
theorem upto0064 : Upto test 343040 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 343040 to 343679 pass. -/
theorem upto0080 : Upto test 343040 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 343040 to 343807 pass. -/
theorem upto0096 : Upto test 343040 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 343040 to 343935 pass. -/
theorem upto0112 : Upto test 343040 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 343040 to 344063 pass. -/
theorem rows : Upto test 343040 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part335
