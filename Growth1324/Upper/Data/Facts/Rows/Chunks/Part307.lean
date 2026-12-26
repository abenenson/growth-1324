import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183

/-! Rows 314368 to 315391 of the row test, window 307 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part307` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part307
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,295,1091,1092,1094,1095,1192,1193,1194,1195,1196,1197,1198,1199,
    1200,1201,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1215,1216,1217,1218,1219,1220,1227,1228,1229,
    1230,1231],[307],[36,136,149,150,151,152,153,154],[3130,3131,3149,3160,13218,13219,13221,13222,13223,13224,13226,
    13227,13228,13229,13230,13231,13233,13234,13235,13236,13238,13239,13240,13241,13243,13244,13245,13246,13248,13249,
    13258,13259,13260,13261,13262,14078,14079,14081,14082,14083,14084,14085,14086,14087,14089,14090,14091,14092,14093,
    14094,14095,14098,14100,14102,14104,14105,14106,14107,14111,14113,14115,14117,14119,14120,14121,14122,14123,14124,
    14126,14127,14128,14132,14133,14134,14135,14136,14137,14139,14140,14141,14142,14150,14151,14152,14153,14154,14156,
    14158,14161,14162,14163,14165,14166,14167,14169,14170,14171,14172,14173,14174,14176,14178,14182,14183,14184,14185,
    14186,14187,14188,14189,14191,14192,14193,14195,14198,14199,14200,14204,14206,14207,14208,14211,14212,14213,14221,
    14222,14223,14224,14225,14226,14227,14228,14230,14232,14233,14234,14236,14237,14238,14239,14243,14245,14246,14247,
    14249,14250,14251,14252,14311,14312,14313,14314,14315,14316,14317,14318,14319,14320,14321,14322,14323,14324,14325,
    14326,14327,14328,14329,14330,14331,14332,14333,14334,14335,14336,14337,14338,14339,14340,14341,14342,14343],[36,
    136,149,150,151,152,153,154],[252,253,256,257,264,268,888,889,890,891,892,893,894,895,896,897,987,988,989,990,991,
    992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1013,1014,1015],[66],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1205 (.fork 1195 (.fork 1094 (.fork 1091 (.fork 295 (.fork 294 (.one 294
    Edges.chunk00294) (.one 295 Edges.chunk00295)) (.one 1091 Edges.chunk01091)) (.fork 1092 (.one 1092
    Edges.chunk01092) (.one 1094 Edges.chunk01094))) (.fork 1193 (.fork 1192 (.fork 1095 (.one 1095 Edges.chunk01095)
    (.one 1192 Edges.chunk01192)) (.one 1193 Edges.chunk01193)) (.fork 1194 (.one 1194 Edges.chunk01194) (.one 1195
    Edges.chunk01195)))) (.fork 1200 (.fork 1198 (.fork 1197 (.fork 1196 (.one 1196 Edges.chunk01196) (.one 1197
    Edges.chunk01197)) (.one 1198 Edges.chunk01198)) (.fork 1199 (.one 1199 Edges.chunk01199) (.one 1200
    Edges.chunk01200))) (.fork 1203 (.fork 1201 (.one 1201 Edges.chunk01201) (.one 1203 Edges.chunk01203))
    (.fork 1204 (.one 1204 Edges.chunk01204) (.one 1205 Edges.chunk01205))))) (.fork 1216 (.fork 1210 (.fork 1208
    (.fork 1207 (.fork 1206 (.one 1206 Edges.chunk01206) (.one 1207 Edges.chunk01207)) (.one 1208 Edges.chunk01208))
    (.fork 1209 (.one 1209 Edges.chunk01209) (.one 1210 Edges.chunk01210))) (.fork 1213 (.fork 1212 (.fork 1211
    (.one 1211 Edges.chunk01211) (.one 1212 Edges.chunk01212)) (.one 1213 Edges.chunk01213)) (.fork 1215 (.one 1215
    Edges.chunk01215) (.one 1216 Edges.chunk01216)))) (.fork 1227 (.fork 1219 (.fork 1218 (.fork 1217 (.one 1217
    Edges.chunk01217) (.one 1218 Edges.chunk01218)) (.one 1219 Edges.chunk01219)) (.fork 1220 (.one 1220
    Edges.chunk01220) (.one 1227 Edges.chunk01227))) (.fork 1229 (.fork 1228 (.one 1228 Edges.chunk01228) (.one 1229
    Edges.chunk01229)) (.fork 1230 (.one 1230 Edges.chunk01230) (.one 1231 Edges.chunk01231))))))
  gauge := ChunkTree.get (.one 307 Gauges.chunk00307)
  start := ChunkTree.get (.fork 150 (.fork 136 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 136
    OutputStarts.chunk00136)) (.fork 149 (.one 149 OutputStarts.chunk00149) (.one 150 OutputStarts.chunk00150)))
    (.fork 152 (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 152 OutputStarts.chunk00152)) (.fork 153 (.one 153
    OutputStarts.chunk00153) (.one 154 OutputStarts.chunk00154))))
  out := ChunkTree.get (.fork 14163 (.fork 14090 (.fork 13240 (.fork 13227 (.fork 13219 (.fork 3149 (.fork 3131
    (.fork 3130 (.one 3130 Outputs.chunk03130) (.one 3131 Outputs.chunk03131)) (.one 3149 Outputs.chunk03149))
    (.fork 13218 (.fork 3160 (.one 3160 Outputs.chunk03160) (.one 13218 Outputs.chunk13218)) (.one 13219
    Outputs.chunk13219))) (.fork 13223 (.fork 13222 (.fork 13221 (.one 13221 Outputs.chunk13221) (.one 13222
    Outputs.chunk13222)) (.one 13223 Outputs.chunk13223)) (.fork 13226 (.fork 13224 (.one 13224 Outputs.chunk13224)
    (.one 13226 Outputs.chunk13226)) (.one 13227 Outputs.chunk13227)))) (.fork 13234 (.fork 13230 (.fork 13229
    (.fork 13228 (.one 13228 Outputs.chunk13228) (.one 13229 Outputs.chunk13229)) (.one 13230 Outputs.chunk13230))
    (.fork 13233 (.fork 13231 (.one 13231 Outputs.chunk13231) (.one 13233 Outputs.chunk13233)) (.one 13234
    Outputs.chunk13234))) (.fork 13238 (.fork 13236 (.fork 13235 (.one 13235 Outputs.chunk13235) (.one 13236
    Outputs.chunk13236)) (.one 13238 Outputs.chunk13238)) (.fork 13239 (.one 13239 Outputs.chunk13239) (.one 13240
    Outputs.chunk13240))))) (.fork 13262 (.fork 13248 (.fork 13244 (.fork 13243 (.fork 13241 (.one 13241
    Outputs.chunk13241) (.one 13243 Outputs.chunk13243)) (.one 13244 Outputs.chunk13244)) (.fork 13246 (.fork 13245
    (.one 13245 Outputs.chunk13245) (.one 13246 Outputs.chunk13246)) (.one 13248 Outputs.chunk13248))) (.fork 13259
    (.fork 13258 (.fork 13249 (.one 13249 Outputs.chunk13249) (.one 13258 Outputs.chunk13258)) (.one 13259
    Outputs.chunk13259)) (.fork 13261 (.fork 13260 (.one 13260 Outputs.chunk13260) (.one 13261 Outputs.chunk13261))
    (.one 13262 Outputs.chunk13262)))) (.fork 14084 (.fork 14081 (.fork 14079 (.fork 14078 (.one 14078
    Outputs.chunk14078) (.one 14079 Outputs.chunk14079)) (.one 14081 Outputs.chunk14081)) (.fork 14083 (.fork 14082
    (.one 14082 Outputs.chunk14082) (.one 14083 Outputs.chunk14083)) (.one 14084 Outputs.chunk14084))) (.fork 14087
    (.fork 14086 (.fork 14085 (.one 14085 Outputs.chunk14085) (.one 14086 Outputs.chunk14086)) (.one 14087
    Outputs.chunk14087)) (.fork 14089 (.one 14089 Outputs.chunk14089) (.one 14090 Outputs.chunk14090))))))
    (.fork 14126 (.fork 14107 (.fork 14098 (.fork 14093 (.fork 14092 (.fork 14091 (.one 14091 Outputs.chunk14091)
    (.one 14092 Outputs.chunk14092)) (.one 14093 Outputs.chunk14093)) (.fork 14095 (.fork 14094 (.one 14094
    Outputs.chunk14094) (.one 14095 Outputs.chunk14095)) (.one 14098 Outputs.chunk14098))) (.fork 14104 (.fork 14102
    (.fork 14100 (.one 14100 Outputs.chunk14100) (.one 14102 Outputs.chunk14102)) (.one 14104 Outputs.chunk14104))
    (.fork 14106 (.fork 14105 (.one 14105 Outputs.chunk14105) (.one 14106 Outputs.chunk14106)) (.one 14107
    Outputs.chunk14107)))) (.fork 14120 (.fork 14115 (.fork 14113 (.fork 14111 (.one 14111 Outputs.chunk14111)
    (.one 14113 Outputs.chunk14113)) (.one 14115 Outputs.chunk14115)) (.fork 14119 (.fork 14117 (.one 14117
    Outputs.chunk14117) (.one 14119 Outputs.chunk14119)) (.one 14120 Outputs.chunk14120))) (.fork 14123 (.fork 14122
    (.fork 14121 (.one 14121 Outputs.chunk14121) (.one 14122 Outputs.chunk14122)) (.one 14123 Outputs.chunk14123))
    (.fork 14124 (.one 14124 Outputs.chunk14124) (.one 14126 Outputs.chunk14126))))) (.fork 14141 (.fork 14135
    (.fork 14132 (.fork 14128 (.fork 14127 (.one 14127 Outputs.chunk14127) (.one 14128 Outputs.chunk14128))
    (.one 14132 Outputs.chunk14132)) (.fork 14134 (.fork 14133 (.one 14133 Outputs.chunk14133) (.one 14134
    Outputs.chunk14134)) (.one 14135 Outputs.chunk14135))) (.fork 14139 (.fork 14137 (.fork 14136 (.one 14136
    Outputs.chunk14136) (.one 14137 Outputs.chunk14137)) (.one 14139 Outputs.chunk14139)) (.fork 14140 (.one 14140
    Outputs.chunk14140) (.one 14141 Outputs.chunk14141)))) (.fork 14154 (.fork 14151 (.fork 14150 (.fork 14142
    (.one 14142 Outputs.chunk14142) (.one 14150 Outputs.chunk14150)) (.one 14151 Outputs.chunk14151)) (.fork 14153
    (.fork 14152 (.one 14152 Outputs.chunk14152) (.one 14153 Outputs.chunk14153)) (.one 14154 Outputs.chunk14154)))
    (.fork 14161 (.fork 14158 (.fork 14156 (.one 14156 Outputs.chunk14156) (.one 14158 Outputs.chunk14158))
    (.one 14161 Outputs.chunk14161)) (.fork 14162 (.one 14162 Outputs.chunk14162) (.one 14163
    Outputs.chunk14163))))))) (.fork 14234 (.fork 14195 (.fork 14182 (.fork 14171 (.fork 14167 (.fork 14166
    (.fork 14165 (.one 14165 Outputs.chunk14165) (.one 14166 Outputs.chunk14166)) (.one 14167 Outputs.chunk14167))
    (.fork 14170 (.fork 14169 (.one 14169 Outputs.chunk14169) (.one 14170 Outputs.chunk14170)) (.one 14171
    Outputs.chunk14171))) (.fork 14174 (.fork 14173 (.fork 14172 (.one 14172 Outputs.chunk14172) (.one 14173
    Outputs.chunk14173)) (.one 14174 Outputs.chunk14174)) (.fork 14178 (.fork 14176 (.one 14176 Outputs.chunk14176)
    (.one 14178 Outputs.chunk14178)) (.one 14182 Outputs.chunk14182)))) (.fork 14188 (.fork 14185 (.fork 14184
    (.fork 14183 (.one 14183 Outputs.chunk14183) (.one 14184 Outputs.chunk14184)) (.one 14185 Outputs.chunk14185))
    (.fork 14187 (.fork 14186 (.one 14186 Outputs.chunk14186) (.one 14187 Outputs.chunk14187)) (.one 14188
    Outputs.chunk14188))) (.fork 14192 (.fork 14191 (.fork 14189 (.one 14189 Outputs.chunk14189) (.one 14191
    Outputs.chunk14191)) (.one 14192 Outputs.chunk14192)) (.fork 14193 (.one 14193 Outputs.chunk14193) (.one 14195
    Outputs.chunk14195))))) (.fork 14221 (.fork 14207 (.fork 14200 (.fork 14199 (.fork 14198 (.one 14198
    Outputs.chunk14198) (.one 14199 Outputs.chunk14199)) (.one 14200 Outputs.chunk14200)) (.fork 14206 (.fork 14204
    (.one 14204 Outputs.chunk14204) (.one 14206 Outputs.chunk14206)) (.one 14207 Outputs.chunk14207))) (.fork 14212
    (.fork 14211 (.fork 14208 (.one 14208 Outputs.chunk14208) (.one 14211 Outputs.chunk14211)) (.one 14212
    Outputs.chunk14212)) (.fork 14213 (.one 14213 Outputs.chunk14213) (.one 14221 Outputs.chunk14221)))) (.fork 14227
    (.fork 14224 (.fork 14223 (.fork 14222 (.one 14222 Outputs.chunk14222) (.one 14223 Outputs.chunk14223))
    (.one 14224 Outputs.chunk14224)) (.fork 14226 (.fork 14225 (.one 14225 Outputs.chunk14225) (.one 14226
    Outputs.chunk14226)) (.one 14227 Outputs.chunk14227))) (.fork 14232 (.fork 14230 (.fork 14228 (.one 14228
    Outputs.chunk14228) (.one 14230 Outputs.chunk14230)) (.one 14232 Outputs.chunk14232)) (.fork 14233 (.one 14233
    Outputs.chunk14233) (.one 14234 Outputs.chunk14234)))))) (.fork 14321 (.fork 14252 (.fork 14245 (.fork 14238
    (.fork 14237 (.fork 14236 (.one 14236 Outputs.chunk14236) (.one 14237 Outputs.chunk14237)) (.one 14238
    Outputs.chunk14238)) (.fork 14243 (.fork 14239 (.one 14239 Outputs.chunk14239) (.one 14243 Outputs.chunk14243))
    (.one 14245 Outputs.chunk14245))) (.fork 14249 (.fork 14247 (.fork 14246 (.one 14246 Outputs.chunk14246)
    (.one 14247 Outputs.chunk14247)) (.one 14249 Outputs.chunk14249)) (.fork 14251 (.fork 14250 (.one 14250
    Outputs.chunk14250) (.one 14251 Outputs.chunk14251)) (.one 14252 Outputs.chunk14252)))) (.fork 14316 (.fork 14313
    (.fork 14312 (.fork 14311 (.one 14311 Outputs.chunk14311) (.one 14312 Outputs.chunk14312)) (.one 14313
    Outputs.chunk14313)) (.fork 14315 (.fork 14314 (.one 14314 Outputs.chunk14314) (.one 14315 Outputs.chunk14315))
    (.one 14316 Outputs.chunk14316))) (.fork 14319 (.fork 14318 (.fork 14317 (.one 14317 Outputs.chunk14317)
    (.one 14318 Outputs.chunk14318)) (.one 14319 Outputs.chunk14319)) (.fork 14320 (.one 14320 Outputs.chunk14320)
    (.one 14321 Outputs.chunk14321))))) (.fork 14332 (.fork 14327 (.fork 14324 (.fork 14323 (.fork 14322 (.one 14322
    Outputs.chunk14322) (.one 14323 Outputs.chunk14323)) (.one 14324 Outputs.chunk14324)) (.fork 14326 (.fork 14325
    (.one 14325 Outputs.chunk14325) (.one 14326 Outputs.chunk14326)) (.one 14327 Outputs.chunk14327))) (.fork 14330
    (.fork 14329 (.fork 14328 (.one 14328 Outputs.chunk14328) (.one 14329 Outputs.chunk14329)) (.one 14330
    Outputs.chunk14330)) (.fork 14331 (.one 14331 Outputs.chunk14331) (.one 14332 Outputs.chunk14332)))) (.fork 14338
    (.fork 14335 (.fork 14334 (.fork 14333 (.one 14333 Outputs.chunk14333) (.one 14334 Outputs.chunk14334))
    (.one 14335 Outputs.chunk14335)) (.fork 14337 (.fork 14336 (.one 14336 Outputs.chunk14336) (.one 14337
    Outputs.chunk14337)) (.one 14338 Outputs.chunk14338))) (.fork 14341 (.fork 14340 (.fork 14339 (.one 14339
    Outputs.chunk14339) (.one 14340 Outputs.chunk14340)) (.one 14341 Outputs.chunk14341)) (.fork 14342 (.one 14342
    Outputs.chunk14342) (.one 14343 Outputs.chunk14343))))))))
  cstart := ChunkTree.get (.fork 150 (.fork 136 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 136
    CopyStarts.chunk00136)) (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 150 CopyStarts.chunk00150))) (.fork 152
    (.fork 151 (.one 151 CopyStarts.chunk00151) (.one 152 CopyStarts.chunk00152)) (.fork 153 (.one 153
    CopyStarts.chunk00153) (.one 154 CopyStarts.chunk00154))))
  copy := ChunkTree.get (.fork 989 (.fork 891 (.fork 264 (.fork 256 (.fork 253 (.fork 252 (.one 252
    Copies.chunk00252) (.one 253 Copies.chunk00253)) (.one 256 Copies.chunk00256)) (.fork 257 (.one 257
    Copies.chunk00257) (.one 264 Copies.chunk00264))) (.fork 889 (.fork 888 (.fork 268 (.one 268 Copies.chunk00268)
    (.one 888 Copies.chunk00888)) (.one 889 Copies.chunk00889)) (.fork 890 (.one 890 Copies.chunk00890) (.one 891
    Copies.chunk00891)))) (.fork 896 (.fork 894 (.fork 893 (.fork 892 (.one 892 Copies.chunk00892) (.one 893
    Copies.chunk00893)) (.one 894 Copies.chunk00894)) (.fork 895 (.one 895 Copies.chunk00895) (.one 896
    Copies.chunk00896))) (.fork 987 (.fork 897 (.one 897 Copies.chunk00897) (.one 987 Copies.chunk00987)) (.fork 988
    (.one 988 Copies.chunk00988) (.one 989 Copies.chunk00989))))) (.fork 999 (.fork 994 (.fork 992 (.fork 991
    (.fork 990 (.one 990 Copies.chunk00990) (.one 991 Copies.chunk00991)) (.one 992 Copies.chunk00992)) (.fork 993
    (.one 993 Copies.chunk00993) (.one 994 Copies.chunk00994))) (.fork 997 (.fork 996 (.fork 995 (.one 995
    Copies.chunk00995) (.one 996 Copies.chunk00996)) (.one 997 Copies.chunk00997)) (.fork 998 (.one 998
    Copies.chunk00998) (.one 999 Copies.chunk00999)))) (.fork 1004 (.fork 1002 (.fork 1001 (.fork 1000 (.one 1000
    Copies.chunk01000) (.one 1001 Copies.chunk01001)) (.one 1002 Copies.chunk01002)) (.fork 1003 (.one 1003
    Copies.chunk01003) (.one 1004 Copies.chunk01004))) (.fork 1013 (.fork 1005 (.one 1005 Copies.chunk01005)
    (.one 1013 Copies.chunk01013)) (.fork 1014 (.one 1014 Copies.chunk01014) (.one 1015 Copies.chunk01015))))))
  label := ChunkTree.get (.one 66 Labels.chunk00066)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 314368 to 314375. -/
theorem rows000 : run test 314368 8 = true := by decide +kernel
/-- Rows 314376 to 314383. -/
theorem rows001 : run test 314376 8 = true := by decide +kernel
/-- Rows 314384 to 314391. -/
theorem rows002 : run test 314384 8 = true := by decide +kernel
/-- Rows 314392 to 314399. -/
theorem rows003 : run test 314392 8 = true := by decide +kernel
/-- Rows 314400 to 314407. -/
theorem rows004 : run test 314400 8 = true := by decide +kernel
/-- Rows 314408 to 314415. -/
theorem rows005 : run test 314408 8 = true := by decide +kernel
/-- Rows 314416 to 314423. -/
theorem rows006 : run test 314416 8 = true := by decide +kernel
/-- Rows 314424 to 314431. -/
theorem rows007 : run test 314424 8 = true := by decide +kernel
/-- Rows 314432 to 314439. -/
theorem rows008 : run test 314432 8 = true := by decide +kernel
/-- Rows 314440 to 314447. -/
theorem rows009 : run test 314440 8 = true := by decide +kernel
/-- Rows 314448 to 314455. -/
theorem rows010 : run test 314448 8 = true := by decide +kernel
/-- Rows 314456 to 314463. -/
theorem rows011 : run test 314456 8 = true := by decide +kernel
/-- Rows 314464 to 314471. -/
theorem rows012 : run test 314464 8 = true := by decide +kernel
/-- Rows 314472 to 314479. -/
theorem rows013 : run test 314472 8 = true := by decide +kernel
/-- Rows 314480 to 314487. -/
theorem rows014 : run test 314480 8 = true := by decide +kernel
/-- Rows 314488 to 314495. -/
theorem rows015 : run test 314488 8 = true := by decide +kernel
/-- Rows 314496 to 314503. -/
theorem rows016 : run test 314496 8 = true := by decide +kernel
/-- Rows 314504 to 314511. -/
theorem rows017 : run test 314504 8 = true := by decide +kernel
/-- Rows 314512 to 314519. -/
theorem rows018 : run test 314512 8 = true := by decide +kernel
/-- Rows 314520 to 314527. -/
theorem rows019 : run test 314520 8 = true := by decide +kernel
/-- Rows 314528 to 314535. -/
theorem rows020 : run test 314528 8 = true := by decide +kernel
/-- Rows 314536 to 314543. -/
theorem rows021 : run test 314536 8 = true := by decide +kernel
/-- Rows 314544 to 314551. -/
theorem rows022 : run test 314544 8 = true := by decide +kernel
/-- Rows 314552 to 314559. -/
theorem rows023 : run test 314552 8 = true := by decide +kernel
/-- Rows 314560 to 314567. -/
theorem rows024 : run test 314560 8 = true := by decide +kernel
/-- Rows 314568 to 314575. -/
theorem rows025 : run test 314568 8 = true := by decide +kernel
/-- Rows 314576 to 314583. -/
theorem rows026 : run test 314576 8 = true := by decide +kernel
/-- Rows 314584 to 314591. -/
theorem rows027 : run test 314584 8 = true := by decide +kernel
/-- Rows 314592 to 314599. -/
theorem rows028 : run test 314592 8 = true := by decide +kernel
/-- Rows 314600 to 314607. -/
theorem rows029 : run test 314600 8 = true := by decide +kernel
/-- Rows 314608 to 314615. -/
theorem rows030 : run test 314608 8 = true := by decide +kernel
/-- Rows 314616 to 314623. -/
theorem rows031 : run test 314616 8 = true := by decide +kernel
/-- Rows 314624 to 314631. -/
theorem rows032 : run test 314624 8 = true := by decide +kernel
/-- Rows 314632 to 314639. -/
theorem rows033 : run test 314632 8 = true := by decide +kernel
/-- Rows 314640 to 314647. -/
theorem rows034 : run test 314640 8 = true := by decide +kernel
/-- Rows 314648 to 314655. -/
theorem rows035 : run test 314648 8 = true := by decide +kernel
/-- Rows 314656 to 314663. -/
theorem rows036 : run test 314656 8 = true := by decide +kernel
/-- Rows 314664 to 314671. -/
theorem rows037 : run test 314664 8 = true := by decide +kernel
/-- Rows 314672 to 314679. -/
theorem rows038 : run test 314672 8 = true := by decide +kernel
/-- Rows 314680 to 314687. -/
theorem rows039 : run test 314680 8 = true := by decide +kernel
/-- Rows 314688 to 314695. -/
theorem rows040 : run test 314688 8 = true := by decide +kernel
/-- Rows 314696 to 314703. -/
theorem rows041 : run test 314696 8 = true := by decide +kernel
/-- Rows 314704 to 314711. -/
theorem rows042 : run test 314704 8 = true := by decide +kernel
/-- Rows 314712 to 314719. -/
theorem rows043 : run test 314712 8 = true := by decide +kernel
/-- Rows 314720 to 314727. -/
theorem rows044 : run test 314720 8 = true := by decide +kernel
/-- Rows 314728 to 314735. -/
theorem rows045 : run test 314728 8 = true := by decide +kernel
/-- Rows 314736 to 314743. -/
theorem rows046 : run test 314736 8 = true := by decide +kernel
/-- Rows 314744 to 314751. -/
theorem rows047 : run test 314744 8 = true := by decide +kernel
/-- Rows 314752 to 314759. -/
theorem rows048 : run test 314752 8 = true := by decide +kernel
/-- Rows 314760 to 314767. -/
theorem rows049 : run test 314760 8 = true := by decide +kernel
/-- Rows 314768 to 314775. -/
theorem rows050 : run test 314768 8 = true := by decide +kernel
/-- Rows 314776 to 314783. -/
theorem rows051 : run test 314776 8 = true := by decide +kernel
/-- Rows 314784 to 314791. -/
theorem rows052 : run test 314784 8 = true := by decide +kernel
/-- Rows 314792 to 314799. -/
theorem rows053 : run test 314792 8 = true := by decide +kernel
/-- Rows 314800 to 314807. -/
theorem rows054 : run test 314800 8 = true := by decide +kernel
/-- Rows 314808 to 314815. -/
theorem rows055 : run test 314808 8 = true := by decide +kernel
/-- Rows 314816 to 314823. -/
theorem rows056 : run test 314816 8 = true := by decide +kernel
/-- Rows 314824 to 314831. -/
theorem rows057 : run test 314824 8 = true := by decide +kernel
/-- Rows 314832 to 314839. -/
theorem rows058 : run test 314832 8 = true := by decide +kernel
/-- Rows 314840 to 314847. -/
theorem rows059 : run test 314840 8 = true := by decide +kernel
/-- Rows 314848 to 314855. -/
theorem rows060 : run test 314848 8 = true := by decide +kernel
/-- Rows 314856 to 314863. -/
theorem rows061 : run test 314856 8 = true := by decide +kernel
/-- Rows 314864 to 314871. -/
theorem rows062 : run test 314864 8 = true := by decide +kernel
/-- Rows 314872 to 314879. -/
theorem rows063 : run test 314872 8 = true := by decide +kernel
/-- Rows 314880 to 314887. -/
theorem rows064 : run test 314880 8 = true := by decide +kernel
/-- Rows 314888 to 314895. -/
theorem rows065 : run test 314888 8 = true := by decide +kernel
/-- Rows 314896 to 314903. -/
theorem rows066 : run test 314896 8 = true := by decide +kernel
/-- Rows 314904 to 314911. -/
theorem rows067 : run test 314904 8 = true := by decide +kernel
/-- Rows 314912 to 314919. -/
theorem rows068 : run test 314912 8 = true := by decide +kernel
/-- Rows 314920 to 314927. -/
theorem rows069 : run test 314920 8 = true := by decide +kernel
/-- Rows 314928 to 314935. -/
theorem rows070 : run test 314928 8 = true := by decide +kernel
/-- Rows 314936 to 314943. -/
theorem rows071 : run test 314936 8 = true := by decide +kernel
/-- Rows 314944 to 314951. -/
theorem rows072 : run test 314944 8 = true := by decide +kernel
/-- Rows 314952 to 314959. -/
theorem rows073 : run test 314952 8 = true := by decide +kernel
/-- Rows 314960 to 314967. -/
theorem rows074 : run test 314960 8 = true := by decide +kernel
/-- Rows 314968 to 314975. -/
theorem rows075 : run test 314968 8 = true := by decide +kernel
/-- Rows 314976 to 314983. -/
theorem rows076 : run test 314976 8 = true := by decide +kernel
/-- Rows 314984 to 314991. -/
theorem rows077 : run test 314984 8 = true := by decide +kernel
/-- Rows 314992 to 314999. -/
theorem rows078 : run test 314992 8 = true := by decide +kernel
/-- Rows 315000 to 315007. -/
theorem rows079 : run test 315000 8 = true := by decide +kernel
/-- Rows 315008 to 315015. -/
theorem rows080 : run test 315008 8 = true := by decide +kernel
/-- Rows 315016 to 315023. -/
theorem rows081 : run test 315016 8 = true := by decide +kernel
/-- Rows 315024 to 315031. -/
theorem rows082 : run test 315024 8 = true := by decide +kernel
/-- Rows 315032 to 315039. -/
theorem rows083 : run test 315032 8 = true := by decide +kernel
/-- Rows 315040 to 315047. -/
theorem rows084 : run test 315040 8 = true := by decide +kernel
/-- Rows 315048 to 315055. -/
theorem rows085 : run test 315048 8 = true := by decide +kernel
/-- Rows 315056 to 315063. -/
theorem rows086 : run test 315056 8 = true := by decide +kernel
/-- Rows 315064 to 315071. -/
theorem rows087 : run test 315064 8 = true := by decide +kernel
/-- Rows 315072 to 315079. -/
theorem rows088 : run test 315072 8 = true := by decide +kernel
/-- Rows 315080 to 315087. -/
theorem rows089 : run test 315080 8 = true := by decide +kernel
/-- Rows 315088 to 315095. -/
theorem rows090 : run test 315088 8 = true := by decide +kernel
/-- Rows 315096 to 315103. -/
theorem rows091 : run test 315096 8 = true := by decide +kernel
/-- Rows 315104 to 315111. -/
theorem rows092 : run test 315104 8 = true := by decide +kernel
/-- Rows 315112 to 315119. -/
theorem rows093 : run test 315112 8 = true := by decide +kernel
/-- Rows 315120 to 315127. -/
theorem rows094 : run test 315120 8 = true := by decide +kernel
/-- Rows 315128 to 315135. -/
theorem rows095 : run test 315128 8 = true := by decide +kernel
/-- Rows 315136 to 315143. -/
theorem rows096 : run test 315136 8 = true := by decide +kernel
/-- Rows 315144 to 315151. -/
theorem rows097 : run test 315144 8 = true := by decide +kernel
/-- Rows 315152 to 315159. -/
theorem rows098 : run test 315152 8 = true := by decide +kernel
/-- Rows 315160 to 315167. -/
theorem rows099 : run test 315160 8 = true := by decide +kernel
/-- Rows 315168 to 315175. -/
theorem rows100 : run test 315168 8 = true := by decide +kernel
/-- Rows 315176 to 315183. -/
theorem rows101 : run test 315176 8 = true := by decide +kernel
/-- Rows 315184 to 315191. -/
theorem rows102 : run test 315184 8 = true := by decide +kernel
/-- Rows 315192 to 315199. -/
theorem rows103 : run test 315192 8 = true := by decide +kernel
/-- Rows 315200 to 315207. -/
theorem rows104 : run test 315200 8 = true := by decide +kernel
/-- Rows 315208 to 315215. -/
theorem rows105 : run test 315208 8 = true := by decide +kernel
/-- Rows 315216 to 315223. -/
theorem rows106 : run test 315216 8 = true := by decide +kernel
/-- Rows 315224 to 315231. -/
theorem rows107 : run test 315224 8 = true := by decide +kernel
/-- Rows 315232 to 315239. -/
theorem rows108 : run test 315232 8 = true := by decide +kernel
/-- Rows 315240 to 315247. -/
theorem rows109 : run test 315240 8 = true := by decide +kernel
/-- Rows 315248 to 315255. -/
theorem rows110 : run test 315248 8 = true := by decide +kernel
/-- Rows 315256 to 315263. -/
theorem rows111 : run test 315256 8 = true := by decide +kernel
/-- Rows 315264 to 315271. -/
theorem rows112 : run test 315264 8 = true := by decide +kernel
/-- Rows 315272 to 315279. -/
theorem rows113 : run test 315272 8 = true := by decide +kernel
/-- Rows 315280 to 315287. -/
theorem rows114 : run test 315280 8 = true := by decide +kernel
/-- Rows 315288 to 315295. -/
theorem rows115 : run test 315288 8 = true := by decide +kernel
/-- Rows 315296 to 315303. -/
theorem rows116 : run test 315296 8 = true := by decide +kernel
/-- Rows 315304 to 315311. -/
theorem rows117 : run test 315304 8 = true := by decide +kernel
/-- Rows 315312 to 315319. -/
theorem rows118 : run test 315312 8 = true := by decide +kernel
/-- Rows 315320 to 315327. -/
theorem rows119 : run test 315320 8 = true := by decide +kernel
/-- Rows 315328 to 315335. -/
theorem rows120 : run test 315328 8 = true := by decide +kernel
/-- Rows 315336 to 315343. -/
theorem rows121 : run test 315336 8 = true := by decide +kernel
/-- Rows 315344 to 315351. -/
theorem rows122 : run test 315344 8 = true := by decide +kernel
/-- Rows 315352 to 315359. -/
theorem rows123 : run test 315352 8 = true := by decide +kernel
/-- Rows 315360 to 315367. -/
theorem rows124 : run test 315360 8 = true := by decide +kernel
/-- Rows 315368 to 315375. -/
theorem rows125 : run test 315368 8 = true := by decide +kernel
/-- Rows 315376 to 315383. -/
theorem rows126 : run test 315376 8 = true := by decide +kernel
/-- Rows 315384 to 315391. -/
theorem rows127 : run test 315384 8 = true := by decide +kernel

/-- Rows 314368 to 314495 pass. -/
theorem upto0016 : Upto test 314368 128 :=
  Upto.nil (p := test) (a := 314368) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 314368 to 314623 pass. -/
theorem upto0032 : Upto test 314368 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 314368 to 314751 pass. -/
theorem upto0048 : Upto test 314368 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 314368 to 314879 pass. -/
theorem upto0064 : Upto test 314368 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 314368 to 315007 pass. -/
theorem upto0080 : Upto test 314368 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 314368 to 315135 pass. -/
theorem upto0096 : Upto test 314368 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 314368 to 315263 pass. -/
theorem upto0112 : Upto test 314368 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 314368 to 315391 pass. -/
theorem rows : Upto test 314368 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part307
