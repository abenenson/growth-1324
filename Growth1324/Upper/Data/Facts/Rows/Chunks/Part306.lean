import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183

/-! Rows 313344 to 314367 of the row test, window 306 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part306` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part306
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[999,1001,1004,1006,1008,1011,1013,1087,1088,1089,1090,1091,1177,1178,
    1179,1185,1186,1187,1188,1189,1190,1191,1209,1210,1211,1223,1224,1225,1226,1227],[306],[124,125,126,135,136,147,
    148,151,152,153],[12541,12542,12543,12544,12545,12546,12547,12548,12558,12559,12560,12561,12574,12575,12576,12577,
    12578,12579,12580,12581,12587,12588,12589,12590,12591,12592,12593,12594,12601,12602,12603,12604,12605,12606,12607,
    12620,12621,12622,12623,12624,12625,12626,12627,12634,12635,12636,12637,12638,12639,12640,13147,13148,13149,13150,
    13152,13153,13154,13155,13156,13157,13159,13160,13161,13162,13164,13165,13166,13167,13169,13170,13171,13172,13173,
    13174,13176,13177,13178,13179,13181,13182,13183,13184,13186,13187,13188,13189,13191,13192,13193,13194,13195,13196,
    13198,13199,13200,13201,13203,13204,13205,13206,13208,13209,13210,13211,13213,13214,13216,13217,13978,13979,13980,
    13982,13983,13984,13986,13989,13991,14034,14036,14038,14039,14040,14042,14043,14044,14046,14047,14048,14049,14050,
    14051,14052,14053,14054,14055,14057,14059,14061,14062,14063,14065,14066,14067,14068,14069,14070,14072,14073,14074,
    14075,14187,14189,14191,14193,14195,14198,14200,14266,14267,14268,14269,14270,14271,14272,14273,14274,14275,14276,
    14277,14278,14279,14280,14281,14282,14283,14284,14285,14286,14287,14288,14289,14290,14291,14292,14293,14294,14295,
    14296,14297,14298,14299,14300,14301,14302,14303,14304,14305,14306,14307,14308,14309,14310,14311],[125,135,136,147,
    148,153],[837,838,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,977,978,979,984,
    985,986,987,1006,1007,1008,1009,1010,1011,1012],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1179 (.fork 1087 (.fork 1006 (.fork 1001 (.fork 999 (.one 999 Edges.chunk00999)
    (.one 1001 Edges.chunk01001)) (.fork 1004 (.one 1004 Edges.chunk01004) (.one 1006 Edges.chunk01006))) (.fork 1011
    (.fork 1008 (.one 1008 Edges.chunk01008) (.one 1011 Edges.chunk01011)) (.fork 1013 (.one 1013 Edges.chunk01013)
    (.one 1087 Edges.chunk01087)))) (.fork 1091 (.fork 1089 (.fork 1088 (.one 1088 Edges.chunk01088) (.one 1089
    Edges.chunk01089)) (.fork 1090 (.one 1090 Edges.chunk01090) (.one 1091 Edges.chunk01091))) (.fork 1178
    (.fork 1177 (.one 1177 Edges.chunk01177) (.one 1178 Edges.chunk01178)) (.one 1179 Edges.chunk01179))))
    (.fork 1209 (.fork 1188 (.fork 1186 (.fork 1185 (.one 1185 Edges.chunk01185) (.one 1186 Edges.chunk01186))
    (.fork 1187 (.one 1187 Edges.chunk01187) (.one 1188 Edges.chunk01188))) (.fork 1190 (.fork 1189 (.one 1189
    Edges.chunk01189) (.one 1190 Edges.chunk01190)) (.fork 1191 (.one 1191 Edges.chunk01191) (.one 1209
    Edges.chunk01209)))) (.fork 1224 (.fork 1211 (.fork 1210 (.one 1210 Edges.chunk01210) (.one 1211
    Edges.chunk01211)) (.fork 1223 (.one 1223 Edges.chunk01223) (.one 1224 Edges.chunk01224))) (.fork 1226
    (.fork 1225 (.one 1225 Edges.chunk01225) (.one 1226 Edges.chunk01226)) (.one 1227 Edges.chunk01227)))))
  gauge := ChunkTree.get (.one 306 Gauges.chunk00306)
  start := ChunkTree.get (.fork 136 (.fork 126 (.fork 125 (.fork 124 (.one 124 OutputStarts.chunk00124) (.one 125
    OutputStarts.chunk00125)) (.one 126 OutputStarts.chunk00126)) (.fork 135 (.one 135 OutputStarts.chunk00135)
    (.one 136 OutputStarts.chunk00136))) (.fork 151 (.fork 148 (.fork 147 (.one 147 OutputStarts.chunk00147)
    (.one 148 OutputStarts.chunk00148)) (.one 151 OutputStarts.chunk00151)) (.fork 152 (.one 152
    OutputStarts.chunk00152) (.one 153 OutputStarts.chunk00153))))
  out := ChunkTree.get (.fork 13209 (.fork 13147 (.fork 12592 (.fork 12574 (.fork 12547 (.fork 12544 (.fork 12542
    (.fork 12541 (.one 12541 Outputs.chunk12541) (.one 12542 Outputs.chunk12542)) (.fork 12543 (.one 12543
    Outputs.chunk12543) (.one 12544 Outputs.chunk12544))) (.fork 12546 (.fork 12545 (.one 12545 Outputs.chunk12545)
    (.one 12546 Outputs.chunk12546)) (.one 12547 Outputs.chunk12547))) (.fork 12559 (.fork 12558 (.fork 12548
    (.one 12548 Outputs.chunk12548) (.one 12558 Outputs.chunk12558)) (.one 12559 Outputs.chunk12559)) (.fork 12561
    (.fork 12560 (.one 12560 Outputs.chunk12560) (.one 12561 Outputs.chunk12561)) (.one 12574 Outputs.chunk12574))))
    (.fork 12581 (.fork 12578 (.fork 12576 (.fork 12575 (.one 12575 Outputs.chunk12575) (.one 12576
    Outputs.chunk12576)) (.fork 12577 (.one 12577 Outputs.chunk12577) (.one 12578 Outputs.chunk12578))) (.fork 12580
    (.fork 12579 (.one 12579 Outputs.chunk12579) (.one 12580 Outputs.chunk12580)) (.one 12581 Outputs.chunk12581)))
    (.fork 12589 (.fork 12588 (.fork 12587 (.one 12587 Outputs.chunk12587) (.one 12588 Outputs.chunk12588))
    (.one 12589 Outputs.chunk12589)) (.fork 12591 (.fork 12590 (.one 12590 Outputs.chunk12590) (.one 12591
    Outputs.chunk12591)) (.one 12592 Outputs.chunk12592))))) (.fork 12623 (.fork 12605 (.fork 12602 (.fork 12594
    (.fork 12593 (.one 12593 Outputs.chunk12593) (.one 12594 Outputs.chunk12594)) (.fork 12601 (.one 12601
    Outputs.chunk12601) (.one 12602 Outputs.chunk12602))) (.fork 12604 (.fork 12603 (.one 12603 Outputs.chunk12603)
    (.one 12604 Outputs.chunk12604)) (.one 12605 Outputs.chunk12605))) (.fork 12620 (.fork 12607 (.fork 12606
    (.one 12606 Outputs.chunk12606) (.one 12607 Outputs.chunk12607)) (.one 12620 Outputs.chunk12620)) (.fork 12622
    (.fork 12621 (.one 12621 Outputs.chunk12621) (.one 12622 Outputs.chunk12622)) (.one 12623 Outputs.chunk12623))))
    (.fork 12635 (.fork 12626 (.fork 12625 (.fork 12624 (.one 12624 Outputs.chunk12624) (.one 12625
    Outputs.chunk12625)) (.one 12626 Outputs.chunk12626)) (.fork 12634 (.fork 12627 (.one 12627 Outputs.chunk12627)
    (.one 12634 Outputs.chunk12634)) (.one 12635 Outputs.chunk12635))) (.fork 12638 (.fork 12637 (.fork 12636
    (.one 12636 Outputs.chunk12636) (.one 12637 Outputs.chunk12637)) (.one 12638 Outputs.chunk12638)) (.fork 12640
    (.fork 12639 (.one 12639 Outputs.chunk12639) (.one 12640 Outputs.chunk12640)) (.one 13147
    Outputs.chunk13147)))))) (.fork 13178 (.fork 13162 (.fork 13155 (.fork 13152 (.fork 13149 (.fork 13148
    (.one 13148 Outputs.chunk13148) (.one 13149 Outputs.chunk13149)) (.fork 13150 (.one 13150 Outputs.chunk13150)
    (.one 13152 Outputs.chunk13152))) (.fork 13154 (.fork 13153 (.one 13153 Outputs.chunk13153) (.one 13154
    Outputs.chunk13154)) (.one 13155 Outputs.chunk13155))) (.fork 13159 (.fork 13157 (.fork 13156 (.one 13156
    Outputs.chunk13156) (.one 13157 Outputs.chunk13157)) (.one 13159 Outputs.chunk13159)) (.fork 13161 (.fork 13160
    (.one 13160 Outputs.chunk13160) (.one 13161 Outputs.chunk13161)) (.one 13162 Outputs.chunk13162)))) (.fork 13171
    (.fork 13167 (.fork 13165 (.fork 13164 (.one 13164 Outputs.chunk13164) (.one 13165 Outputs.chunk13165))
    (.fork 13166 (.one 13166 Outputs.chunk13166) (.one 13167 Outputs.chunk13167))) (.fork 13170 (.fork 13169
    (.one 13169 Outputs.chunk13169) (.one 13170 Outputs.chunk13170)) (.one 13171 Outputs.chunk13171))) (.fork 13174
    (.fork 13173 (.fork 13172 (.one 13172 Outputs.chunk13172) (.one 13173 Outputs.chunk13173)) (.one 13174
    Outputs.chunk13174)) (.fork 13177 (.fork 13176 (.one 13176 Outputs.chunk13176) (.one 13177 Outputs.chunk13177))
    (.one 13178 Outputs.chunk13178))))) (.fork 13194 (.fork 13187 (.fork 13183 (.fork 13181 (.fork 13179 (.one 13179
    Outputs.chunk13179) (.one 13181 Outputs.chunk13181)) (.fork 13182 (.one 13182 Outputs.chunk13182) (.one 13183
    Outputs.chunk13183))) (.fork 13186 (.fork 13184 (.one 13184 Outputs.chunk13184) (.one 13186 Outputs.chunk13186))
    (.one 13187 Outputs.chunk13187))) (.fork 13191 (.fork 13189 (.fork 13188 (.one 13188 Outputs.chunk13188)
    (.one 13189 Outputs.chunk13189)) (.one 13191 Outputs.chunk13191)) (.fork 13193 (.fork 13192 (.one 13192
    Outputs.chunk13192) (.one 13193 Outputs.chunk13193)) (.one 13194 Outputs.chunk13194)))) (.fork 13201 (.fork 13198
    (.fork 13196 (.fork 13195 (.one 13195 Outputs.chunk13195) (.one 13196 Outputs.chunk13196)) (.one 13198
    Outputs.chunk13198)) (.fork 13200 (.fork 13199 (.one 13199 Outputs.chunk13199) (.one 13200 Outputs.chunk13200))
    (.one 13201 Outputs.chunk13201))) (.fork 13205 (.fork 13204 (.fork 13203 (.one 13203 Outputs.chunk13203)
    (.one 13204 Outputs.chunk13204)) (.one 13205 Outputs.chunk13205)) (.fork 13208 (.fork 13206 (.one 13206
    Outputs.chunk13206) (.one 13208 Outputs.chunk13208)) (.one 13209 Outputs.chunk13209))))))) (.fork 14191
    (.fork 14048 (.fork 13986 (.fork 13978 (.fork 13214 (.fork 13211 (.fork 13210 (.one 13210 Outputs.chunk13210)
    (.one 13211 Outputs.chunk13211)) (.fork 13213 (.one 13213 Outputs.chunk13213) (.one 13214 Outputs.chunk13214)))
    (.fork 13217 (.fork 13216 (.one 13216 Outputs.chunk13216) (.one 13217 Outputs.chunk13217)) (.one 13978
    Outputs.chunk13978))) (.fork 13982 (.fork 13980 (.fork 13979 (.one 13979 Outputs.chunk13979) (.one 13980
    Outputs.chunk13980)) (.one 13982 Outputs.chunk13982)) (.fork 13984 (.fork 13983 (.one 13983 Outputs.chunk13983)
    (.one 13984 Outputs.chunk13984)) (.one 13986 Outputs.chunk13986)))) (.fork 14040 (.fork 14036 (.fork 13991
    (.fork 13989 (.one 13989 Outputs.chunk13989) (.one 13991 Outputs.chunk13991)) (.fork 14034 (.one 14034
    Outputs.chunk14034) (.one 14036 Outputs.chunk14036))) (.fork 14039 (.fork 14038 (.one 14038 Outputs.chunk14038)
    (.one 14039 Outputs.chunk14039)) (.one 14040 Outputs.chunk14040))) (.fork 14044 (.fork 14043 (.fork 14042
    (.one 14042 Outputs.chunk14042) (.one 14043 Outputs.chunk14043)) (.one 14044 Outputs.chunk14044)) (.fork 14047
    (.fork 14046 (.one 14046 Outputs.chunk14046) (.one 14047 Outputs.chunk14047)) (.one 14048 Outputs.chunk14048)))))
    (.fork 14065 (.fork 14055 (.fork 14052 (.fork 14050 (.fork 14049 (.one 14049 Outputs.chunk14049) (.one 14050
    Outputs.chunk14050)) (.fork 14051 (.one 14051 Outputs.chunk14051) (.one 14052 Outputs.chunk14052))) (.fork 14054
    (.fork 14053 (.one 14053 Outputs.chunk14053) (.one 14054 Outputs.chunk14054)) (.one 14055 Outputs.chunk14055)))
    (.fork 14061 (.fork 14059 (.fork 14057 (.one 14057 Outputs.chunk14057) (.one 14059 Outputs.chunk14059))
    (.one 14061 Outputs.chunk14061)) (.fork 14063 (.fork 14062 (.one 14062 Outputs.chunk14062) (.one 14063
    Outputs.chunk14063)) (.one 14065 Outputs.chunk14065)))) (.fork 14072 (.fork 14068 (.fork 14067 (.fork 14066
    (.one 14066 Outputs.chunk14066) (.one 14067 Outputs.chunk14067)) (.one 14068 Outputs.chunk14068)) (.fork 14070
    (.fork 14069 (.one 14069 Outputs.chunk14069) (.one 14070 Outputs.chunk14070)) (.one 14072 Outputs.chunk14072)))
    (.fork 14075 (.fork 14074 (.fork 14073 (.one 14073 Outputs.chunk14073) (.one 14074 Outputs.chunk14074))
    (.one 14075 Outputs.chunk14075)) (.fork 14189 (.fork 14187 (.one 14187 Outputs.chunk14187) (.one 14189
    Outputs.chunk14189)) (.one 14191 Outputs.chunk14191)))))) (.fork 14286 (.fork 14274 (.fork 14268 (.fork 14200
    (.fork 14195 (.fork 14193 (.one 14193 Outputs.chunk14193) (.one 14195 Outputs.chunk14195)) (.fork 14198
    (.one 14198 Outputs.chunk14198) (.one 14200 Outputs.chunk14200))) (.fork 14267 (.fork 14266 (.one 14266
    Outputs.chunk14266) (.one 14267 Outputs.chunk14267)) (.one 14268 Outputs.chunk14268))) (.fork 14271 (.fork 14270
    (.fork 14269 (.one 14269 Outputs.chunk14269) (.one 14270 Outputs.chunk14270)) (.one 14271 Outputs.chunk14271))
    (.fork 14273 (.fork 14272 (.one 14272 Outputs.chunk14272) (.one 14273 Outputs.chunk14273)) (.one 14274
    Outputs.chunk14274)))) (.fork 14280 (.fork 14277 (.fork 14276 (.fork 14275 (.one 14275 Outputs.chunk14275)
    (.one 14276 Outputs.chunk14276)) (.one 14277 Outputs.chunk14277)) (.fork 14279 (.fork 14278 (.one 14278
    Outputs.chunk14278) (.one 14279 Outputs.chunk14279)) (.one 14280 Outputs.chunk14280))) (.fork 14283 (.fork 14282
    (.fork 14281 (.one 14281 Outputs.chunk14281) (.one 14282 Outputs.chunk14282)) (.one 14283 Outputs.chunk14283))
    (.fork 14285 (.fork 14284 (.one 14284 Outputs.chunk14284) (.one 14285 Outputs.chunk14285)) (.one 14286
    Outputs.chunk14286))))) (.fork 14299 (.fork 14293 (.fork 14290 (.fork 14288 (.fork 14287 (.one 14287
    Outputs.chunk14287) (.one 14288 Outputs.chunk14288)) (.fork 14289 (.one 14289 Outputs.chunk14289) (.one 14290
    Outputs.chunk14290))) (.fork 14292 (.fork 14291 (.one 14291 Outputs.chunk14291) (.one 14292 Outputs.chunk14292))
    (.one 14293 Outputs.chunk14293))) (.fork 14296 (.fork 14295 (.fork 14294 (.one 14294 Outputs.chunk14294)
    (.one 14295 Outputs.chunk14295)) (.one 14296 Outputs.chunk14296)) (.fork 14298 (.fork 14297 (.one 14297
    Outputs.chunk14297) (.one 14298 Outputs.chunk14298)) (.one 14299 Outputs.chunk14299)))) (.fork 14305 (.fork 14302
    (.fork 14301 (.fork 14300 (.one 14300 Outputs.chunk14300) (.one 14301 Outputs.chunk14301)) (.one 14302
    Outputs.chunk14302)) (.fork 14304 (.fork 14303 (.one 14303 Outputs.chunk14303) (.one 14304 Outputs.chunk14304))
    (.one 14305 Outputs.chunk14305))) (.fork 14308 (.fork 14307 (.fork 14306 (.one 14306 Outputs.chunk14306)
    (.one 14307 Outputs.chunk14307)) (.one 14308 Outputs.chunk14308)) (.fork 14310 (.fork 14309 (.one 14309
    Outputs.chunk14309) (.one 14310 Outputs.chunk14310)) (.one 14311 Outputs.chunk14311))))))))
  cstart := ChunkTree.get (.fork 136 (.fork 135 (.fork 125 (.one 125 CopyStarts.chunk00125) (.one 135
    CopyStarts.chunk00135)) (.one 136 CopyStarts.chunk00136)) (.fork 148 (.fork 147 (.one 147 CopyStarts.chunk00147)
    (.one 148 CopyStarts.chunk00148)) (.one 153 CopyStarts.chunk00153)))
  copy := ChunkTree.get (.fork 884 (.fork 875 (.fork 871 (.fork 869 (.fork 838 (.fork 837 (.one 837
    Copies.chunk00837) (.one 838 Copies.chunk00838)) (.one 869 Copies.chunk00869)) (.fork 870 (.one 870
    Copies.chunk00870) (.one 871 Copies.chunk00871))) (.fork 873 (.fork 872 (.one 872 Copies.chunk00872) (.one 873
    Copies.chunk00873)) (.fork 874 (.one 874 Copies.chunk00874) (.one 875 Copies.chunk00875)))) (.fork 880 (.fork 878
    (.fork 877 (.fork 876 (.one 876 Copies.chunk00876) (.one 877 Copies.chunk00877)) (.one 878 Copies.chunk00878))
    (.fork 879 (.one 879 Copies.chunk00879) (.one 880 Copies.chunk00880))) (.fork 882 (.fork 881 (.one 881
    Copies.chunk00881) (.one 882 Copies.chunk00882)) (.fork 883 (.one 883 Copies.chunk00883) (.one 884
    Copies.chunk00884))))) (.fork 985 (.fork 977 (.fork 887 (.fork 886 (.fork 885 (.one 885 Copies.chunk00885)
    (.one 886 Copies.chunk00886)) (.one 887 Copies.chunk00887)) (.fork 888 (.one 888 Copies.chunk00888) (.one 977
    Copies.chunk00977))) (.fork 979 (.fork 978 (.one 978 Copies.chunk00978) (.one 979 Copies.chunk00979)) (.fork 984
    (.one 984 Copies.chunk00984) (.one 985 Copies.chunk00985)))) (.fork 1008 (.fork 1006 (.fork 987 (.fork 986
    (.one 986 Copies.chunk00986) (.one 987 Copies.chunk00987)) (.one 1006 Copies.chunk01006)) (.fork 1007 (.one 1007
    Copies.chunk01007) (.one 1008 Copies.chunk01008))) (.fork 1010 (.fork 1009 (.one 1009 Copies.chunk01009)
    (.one 1010 Copies.chunk01010)) (.fork 1011 (.one 1011 Copies.chunk01011) (.one 1012 Copies.chunk01012))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 313344 to 313351. -/
theorem rows000 : run test 313344 8 = true := by decide +kernel
/-- Rows 313352 to 313359. -/
theorem rows001 : run test 313352 8 = true := by decide +kernel
/-- Rows 313360 to 313367. -/
theorem rows002 : run test 313360 8 = true := by decide +kernel
/-- Rows 313368 to 313375. -/
theorem rows003 : run test 313368 8 = true := by decide +kernel
/-- Rows 313376 to 313383. -/
theorem rows004 : run test 313376 8 = true := by decide +kernel
/-- Rows 313384 to 313391. -/
theorem rows005 : run test 313384 8 = true := by decide +kernel
/-- Rows 313392 to 313399. -/
theorem rows006 : run test 313392 8 = true := by decide +kernel
/-- Rows 313400 to 313407. -/
theorem rows007 : run test 313400 8 = true := by decide +kernel
/-- Rows 313408 to 313415. -/
theorem rows008 : run test 313408 8 = true := by decide +kernel
/-- Rows 313416 to 313423. -/
theorem rows009 : run test 313416 8 = true := by decide +kernel
/-- Rows 313424 to 313431. -/
theorem rows010 : run test 313424 8 = true := by decide +kernel
/-- Rows 313432 to 313439. -/
theorem rows011 : run test 313432 8 = true := by decide +kernel
/-- Rows 313440 to 313447. -/
theorem rows012 : run test 313440 8 = true := by decide +kernel
/-- Rows 313448 to 313455. -/
theorem rows013 : run test 313448 8 = true := by decide +kernel
/-- Rows 313456 to 313463. -/
theorem rows014 : run test 313456 8 = true := by decide +kernel
/-- Rows 313464 to 313471. -/
theorem rows015 : run test 313464 8 = true := by decide +kernel
/-- Rows 313472 to 313479. -/
theorem rows016 : run test 313472 8 = true := by decide +kernel
/-- Rows 313480 to 313487. -/
theorem rows017 : run test 313480 8 = true := by decide +kernel
/-- Rows 313488 to 313495. -/
theorem rows018 : run test 313488 8 = true := by decide +kernel
/-- Rows 313496 to 313503. -/
theorem rows019 : run test 313496 8 = true := by decide +kernel
/-- Rows 313504 to 313511. -/
theorem rows020 : run test 313504 8 = true := by decide +kernel
/-- Rows 313512 to 313519. -/
theorem rows021 : run test 313512 8 = true := by decide +kernel
/-- Rows 313520 to 313527. -/
theorem rows022 : run test 313520 8 = true := by decide +kernel
/-- Rows 313528 to 313535. -/
theorem rows023 : run test 313528 8 = true := by decide +kernel
/-- Rows 313536 to 313543. -/
theorem rows024 : run test 313536 8 = true := by decide +kernel
/-- Rows 313544 to 313551. -/
theorem rows025 : run test 313544 8 = true := by decide +kernel
/-- Rows 313552 to 313559. -/
theorem rows026 : run test 313552 8 = true := by decide +kernel
/-- Rows 313560 to 313567. -/
theorem rows027 : run test 313560 8 = true := by decide +kernel
/-- Rows 313568 to 313575. -/
theorem rows028 : run test 313568 8 = true := by decide +kernel
/-- Rows 313576 to 313583. -/
theorem rows029 : run test 313576 8 = true := by decide +kernel
/-- Rows 313584 to 313591. -/
theorem rows030 : run test 313584 8 = true := by decide +kernel
/-- Rows 313592 to 313599. -/
theorem rows031 : run test 313592 8 = true := by decide +kernel
/-- Rows 313600 to 313607. -/
theorem rows032 : run test 313600 8 = true := by decide +kernel
/-- Rows 313608 to 313615. -/
theorem rows033 : run test 313608 8 = true := by decide +kernel
/-- Rows 313616 to 313623. -/
theorem rows034 : run test 313616 8 = true := by decide +kernel
/-- Rows 313624 to 313631. -/
theorem rows035 : run test 313624 8 = true := by decide +kernel
/-- Rows 313632 to 313639. -/
theorem rows036 : run test 313632 8 = true := by decide +kernel
/-- Rows 313640 to 313647. -/
theorem rows037 : run test 313640 8 = true := by decide +kernel
/-- Rows 313648 to 313655. -/
theorem rows038 : run test 313648 8 = true := by decide +kernel
/-- Rows 313656 to 313663. -/
theorem rows039 : run test 313656 8 = true := by decide +kernel
/-- Rows 313664 to 313671. -/
theorem rows040 : run test 313664 8 = true := by decide +kernel
/-- Rows 313672 to 313679. -/
theorem rows041 : run test 313672 8 = true := by decide +kernel
/-- Rows 313680 to 313687. -/
theorem rows042 : run test 313680 8 = true := by decide +kernel
/-- Rows 313688 to 313695. -/
theorem rows043 : run test 313688 8 = true := by decide +kernel
/-- Rows 313696 to 313703. -/
theorem rows044 : run test 313696 8 = true := by decide +kernel
/-- Rows 313704 to 313711. -/
theorem rows045 : run test 313704 8 = true := by decide +kernel
/-- Rows 313712 to 313719. -/
theorem rows046 : run test 313712 8 = true := by decide +kernel
/-- Rows 313720 to 313727. -/
theorem rows047 : run test 313720 8 = true := by decide +kernel
/-- Rows 313728 to 313735. -/
theorem rows048 : run test 313728 8 = true := by decide +kernel
/-- Rows 313736 to 313743. -/
theorem rows049 : run test 313736 8 = true := by decide +kernel
/-- Rows 313744 to 313751. -/
theorem rows050 : run test 313744 8 = true := by decide +kernel
/-- Rows 313752 to 313759. -/
theorem rows051 : run test 313752 8 = true := by decide +kernel
/-- Rows 313760 to 313767. -/
theorem rows052 : run test 313760 8 = true := by decide +kernel
/-- Rows 313768 to 313775. -/
theorem rows053 : run test 313768 8 = true := by decide +kernel
/-- Rows 313776 to 313783. -/
theorem rows054 : run test 313776 8 = true := by decide +kernel
/-- Rows 313784 to 313791. -/
theorem rows055 : run test 313784 8 = true := by decide +kernel
/-- Rows 313792 to 313799. -/
theorem rows056 : run test 313792 8 = true := by decide +kernel
/-- Rows 313800 to 313807. -/
theorem rows057 : run test 313800 8 = true := by decide +kernel
/-- Rows 313808 to 313815. -/
theorem rows058 : run test 313808 8 = true := by decide +kernel
/-- Rows 313816 to 313823. -/
theorem rows059 : run test 313816 8 = true := by decide +kernel
/-- Rows 313824 to 313831. -/
theorem rows060 : run test 313824 8 = true := by decide +kernel
/-- Rows 313832 to 313839. -/
theorem rows061 : run test 313832 8 = true := by decide +kernel
/-- Rows 313840 to 313847. -/
theorem rows062 : run test 313840 8 = true := by decide +kernel
/-- Rows 313848 to 313855. -/
theorem rows063 : run test 313848 8 = true := by decide +kernel
/-- Rows 313856 to 313863. -/
theorem rows064 : run test 313856 8 = true := by decide +kernel
/-- Rows 313864 to 313871. -/
theorem rows065 : run test 313864 8 = true := by decide +kernel
/-- Rows 313872 to 313879. -/
theorem rows066 : run test 313872 8 = true := by decide +kernel
/-- Rows 313880 to 313887. -/
theorem rows067 : run test 313880 8 = true := by decide +kernel
/-- Rows 313888 to 313895. -/
theorem rows068 : run test 313888 8 = true := by decide +kernel
/-- Rows 313896 to 313903. -/
theorem rows069 : run test 313896 8 = true := by decide +kernel
/-- Rows 313904 to 313911. -/
theorem rows070 : run test 313904 8 = true := by decide +kernel
/-- Rows 313912 to 313919. -/
theorem rows071 : run test 313912 8 = true := by decide +kernel
/-- Rows 313920 to 313927. -/
theorem rows072 : run test 313920 8 = true := by decide +kernel
/-- Rows 313928 to 313935. -/
theorem rows073 : run test 313928 8 = true := by decide +kernel
/-- Rows 313936 to 313943. -/
theorem rows074 : run test 313936 8 = true := by decide +kernel
/-- Rows 313944 to 313951. -/
theorem rows075 : run test 313944 8 = true := by decide +kernel
/-- Rows 313952 to 313959. -/
theorem rows076 : run test 313952 8 = true := by decide +kernel
/-- Rows 313960 to 313967. -/
theorem rows077 : run test 313960 8 = true := by decide +kernel
/-- Rows 313968 to 313975. -/
theorem rows078 : run test 313968 8 = true := by decide +kernel
/-- Rows 313976 to 313983. -/
theorem rows079 : run test 313976 8 = true := by decide +kernel
/-- Rows 313984 to 313991. -/
theorem rows080 : run test 313984 8 = true := by decide +kernel
/-- Rows 313992 to 313999. -/
theorem rows081 : run test 313992 8 = true := by decide +kernel
/-- Rows 314000 to 314007. -/
theorem rows082 : run test 314000 8 = true := by decide +kernel
/-- Rows 314008 to 314015. -/
theorem rows083 : run test 314008 8 = true := by decide +kernel
/-- Rows 314016 to 314023. -/
theorem rows084 : run test 314016 8 = true := by decide +kernel
/-- Rows 314024 to 314031. -/
theorem rows085 : run test 314024 8 = true := by decide +kernel
/-- Rows 314032 to 314039. -/
theorem rows086 : run test 314032 8 = true := by decide +kernel
/-- Rows 314040 to 314047. -/
theorem rows087 : run test 314040 8 = true := by decide +kernel
/-- Rows 314048 to 314055. -/
theorem rows088 : run test 314048 8 = true := by decide +kernel
/-- Rows 314056 to 314063. -/
theorem rows089 : run test 314056 8 = true := by decide +kernel
/-- Rows 314064 to 314071. -/
theorem rows090 : run test 314064 8 = true := by decide +kernel
/-- Rows 314072 to 314079. -/
theorem rows091 : run test 314072 8 = true := by decide +kernel
/-- Rows 314080 to 314087. -/
theorem rows092 : run test 314080 8 = true := by decide +kernel
/-- Rows 314088 to 314095. -/
theorem rows093 : run test 314088 8 = true := by decide +kernel
/-- Rows 314096 to 314103. -/
theorem rows094 : run test 314096 8 = true := by decide +kernel
/-- Rows 314104 to 314111. -/
theorem rows095 : run test 314104 8 = true := by decide +kernel
/-- Rows 314112 to 314119. -/
theorem rows096 : run test 314112 8 = true := by decide +kernel
/-- Rows 314120 to 314127. -/
theorem rows097 : run test 314120 8 = true := by decide +kernel
/-- Rows 314128 to 314135. -/
theorem rows098 : run test 314128 8 = true := by decide +kernel
/-- Rows 314136 to 314143. -/
theorem rows099 : run test 314136 8 = true := by decide +kernel
/-- Rows 314144 to 314151. -/
theorem rows100 : run test 314144 8 = true := by decide +kernel
/-- Rows 314152 to 314159. -/
theorem rows101 : run test 314152 8 = true := by decide +kernel
/-- Rows 314160 to 314167. -/
theorem rows102 : run test 314160 8 = true := by decide +kernel
/-- Rows 314168 to 314175. -/
theorem rows103 : run test 314168 8 = true := by decide +kernel
/-- Rows 314176 to 314183. -/
theorem rows104 : run test 314176 8 = true := by decide +kernel
/-- Rows 314184 to 314191. -/
theorem rows105 : run test 314184 8 = true := by decide +kernel
/-- Rows 314192 to 314199. -/
theorem rows106 : run test 314192 8 = true := by decide +kernel
/-- Rows 314200 to 314207. -/
theorem rows107 : run test 314200 8 = true := by decide +kernel
/-- Rows 314208 to 314215. -/
theorem rows108 : run test 314208 8 = true := by decide +kernel
/-- Rows 314216 to 314223. -/
theorem rows109 : run test 314216 8 = true := by decide +kernel
/-- Rows 314224 to 314231. -/
theorem rows110 : run test 314224 8 = true := by decide +kernel
/-- Rows 314232 to 314239. -/
theorem rows111 : run test 314232 8 = true := by decide +kernel
/-- Rows 314240 to 314247. -/
theorem rows112 : run test 314240 8 = true := by decide +kernel
/-- Rows 314248 to 314255. -/
theorem rows113 : run test 314248 8 = true := by decide +kernel
/-- Rows 314256 to 314263. -/
theorem rows114 : run test 314256 8 = true := by decide +kernel
/-- Rows 314264 to 314271. -/
theorem rows115 : run test 314264 8 = true := by decide +kernel
/-- Rows 314272 to 314279. -/
theorem rows116 : run test 314272 8 = true := by decide +kernel
/-- Rows 314280 to 314287. -/
theorem rows117 : run test 314280 8 = true := by decide +kernel
/-- Rows 314288 to 314295. -/
theorem rows118 : run test 314288 8 = true := by decide +kernel
/-- Rows 314296 to 314303. -/
theorem rows119 : run test 314296 8 = true := by decide +kernel
/-- Rows 314304 to 314311. -/
theorem rows120 : run test 314304 8 = true := by decide +kernel
/-- Rows 314312 to 314319. -/
theorem rows121 : run test 314312 8 = true := by decide +kernel
/-- Rows 314320 to 314327. -/
theorem rows122 : run test 314320 8 = true := by decide +kernel
/-- Rows 314328 to 314335. -/
theorem rows123 : run test 314328 8 = true := by decide +kernel
/-- Rows 314336 to 314343. -/
theorem rows124 : run test 314336 8 = true := by decide +kernel
/-- Rows 314344 to 314351. -/
theorem rows125 : run test 314344 8 = true := by decide +kernel
/-- Rows 314352 to 314359. -/
theorem rows126 : run test 314352 8 = true := by decide +kernel
/-- Rows 314360 to 314367. -/
theorem rows127 : run test 314360 8 = true := by decide +kernel

/-- Rows 313344 to 313471 pass. -/
theorem upto0016 : Upto test 313344 128 :=
  Upto.nil (p := test) (a := 313344) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 313344 to 313599 pass. -/
theorem upto0032 : Upto test 313344 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 313344 to 313727 pass. -/
theorem upto0048 : Upto test 313344 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 313344 to 313855 pass. -/
theorem upto0064 : Upto test 313344 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 313344 to 313983 pass. -/
theorem upto0080 : Upto test 313344 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 313344 to 314111 pass. -/
theorem upto0096 : Upto test 313344 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 313344 to 314239 pass. -/
theorem upto0112 : Upto test 313344 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 313344 to 314367 pass. -/
theorem rows : Upto test 313344 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part306
