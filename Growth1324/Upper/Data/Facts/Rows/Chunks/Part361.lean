import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part184
import Growth1324.Upper.Data.Rows.Outputs.Part194
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201

/-! Rows 369664 to 370687 of the row test, window 361 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part361` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part361
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1194,1195,1196,1197,1198,1199,1200,1201,1203,1204,1205,1206,1207,
    1208,1209,1210,1211,1212,1213,1215,1216,1217,1218,1219,1220,1228,1229,1231,1232,1233,1234,1235,1369,1370,1371,
    1372,1425,1426,1437,1438,1439,1440,1441,1444,1445,1446,1447],[361],[149,150,151,152,153,154,171,178,179,180,181],
    [14091,14092,14093,14094,14095,14098,14099,14100,14102,14104,14105,14106,14107,14111,14113,14115,14117,14119,
    14120,14121,14122,14123,14124,14126,14127,14128,14132,14133,14134,14135,14136,14137,14139,14140,14141,14150,14151,
    14152,14153,14154,14156,14158,14161,14162,14163,14165,14166,14167,14169,14170,14171,14172,14173,14174,14176,14178,
    14182,14183,14184,14185,14186,14187,14188,14189,14191,14192,14193,14195,14198,14199,14200,14204,14205,14206,14207,
    14208,14211,14212,14213,14221,14222,14223,14224,14225,14226,14227,14228,14230,14232,14233,14234,14236,14237,14238,
    14239,14243,14245,14246,14247,14249,14250,14251,14252,14326,14327,14328,14337,14338,14339,14340,14341,14342,14343,
    14344,14345,14346,14347,14348,14349,14351,14352,14353,14354,14355,14356,14357,14358,14359,14361,14363,14364,14365,
    14366,15149,15150,15151,15152,15153,15154,15155,15156,15157,15158,15159,15160,15161,15162,15163,15164,15165,15166,
    15167,15168,15169,15170,15171,15172,15173,15174,15175,15176,15177,15178,15179,15180,15181,15182,15183,15184,15185,
    15186,15187,15188,15189,15190,15191,15192,15193,15194,15195,15196,15197,15198,15199,15200,15201,15202,15203,15204,
    15205,15206,15207,15208,15580,15581,15582,15583,15584,15585,15648,15649,15650,15651,15652,15653,15654,15655,15657,
    15658,15659,15660,15661,15662,15663,15664,15665,15666,15667,15668,15669,15670,15671,15687,15688,15689,15690,15691,
    15692,15693,15694,15695,15696,15697,15698,15699,15700,15701,15702,15703,15704,15705,15706,15707,15708],[149,150,
    151,152,153,154,171,180,181],[988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,
    1015,1016,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090,1091,1092],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1219 (.fork 1206 (.fork 1199 (.fork 1196 (.fork 1195 (.fork 1194 (.one 1194
    Edges.chunk01194) (.one 1195 Edges.chunk01195)) (.one 1196 Edges.chunk01196)) (.fork 1198 (.fork 1197 (.one 1197
    Edges.chunk01197) (.one 1198 Edges.chunk01198)) (.one 1199 Edges.chunk01199))) (.fork 1203 (.fork 1201
    (.fork 1200 (.one 1200 Edges.chunk01200) (.one 1201 Edges.chunk01201)) (.one 1203 Edges.chunk01203)) (.fork 1205
    (.fork 1204 (.one 1204 Edges.chunk01204) (.one 1205 Edges.chunk01205)) (.one 1206 Edges.chunk01206))))
    (.fork 1212 (.fork 1209 (.fork 1208 (.fork 1207 (.one 1207 Edges.chunk01207) (.one 1208 Edges.chunk01208))
    (.one 1209 Edges.chunk01209)) (.fork 1211 (.fork 1210 (.one 1210 Edges.chunk01210) (.one 1211 Edges.chunk01211))
    (.one 1212 Edges.chunk01212))) (.fork 1216 (.fork 1215 (.fork 1213 (.one 1213 Edges.chunk01213) (.one 1215
    Edges.chunk01215)) (.one 1216 Edges.chunk01216)) (.fork 1218 (.fork 1217 (.one 1217 Edges.chunk01217) (.one 1218
    Edges.chunk01218)) (.one 1219 Edges.chunk01219))))) (.fork 1372 (.fork 1233 (.fork 1229 (.fork 1228 (.fork 1220
    (.one 1220 Edges.chunk01220) (.one 1228 Edges.chunk01228)) (.one 1229 Edges.chunk01229)) (.fork 1232 (.fork 1231
    (.one 1231 Edges.chunk01231) (.one 1232 Edges.chunk01232)) (.one 1233 Edges.chunk01233))) (.fork 1369 (.fork 1235
    (.fork 1234 (.one 1234 Edges.chunk01234) (.one 1235 Edges.chunk01235)) (.one 1369 Edges.chunk01369)) (.fork 1371
    (.fork 1370 (.one 1370 Edges.chunk01370) (.one 1371 Edges.chunk01371)) (.one 1372 Edges.chunk01372))))
    (.fork 1440 (.fork 1437 (.fork 1426 (.fork 1425 (.one 1425 Edges.chunk01425) (.one 1426 Edges.chunk01426))
    (.one 1437 Edges.chunk01437)) (.fork 1439 (.fork 1438 (.one 1438 Edges.chunk01438) (.one 1439 Edges.chunk01439))
    (.one 1440 Edges.chunk01440))) (.fork 1445 (.fork 1444 (.fork 1441 (.one 1441 Edges.chunk01441) (.one 1444
    Edges.chunk01444)) (.one 1445 Edges.chunk01445)) (.fork 1446 (.one 1446 Edges.chunk01446) (.one 1447
    Edges.chunk01447))))))
  gauge := ChunkTree.get (.one 361 Gauges.chunk00361)
  start := ChunkTree.get (.fork 154 (.fork 151 (.fork 150 (.fork 149 (.one 149 OutputStarts.chunk00149) (.one 150
    OutputStarts.chunk00150)) (.one 151 OutputStarts.chunk00151)) (.fork 153 (.fork 152 (.one 152
    OutputStarts.chunk00152) (.one 153 OutputStarts.chunk00153)) (.one 154 OutputStarts.chunk00154))) (.fork 179
    (.fork 178 (.fork 171 (.one 171 OutputStarts.chunk00171) (.one 178 OutputStarts.chunk00178)) (.one 179
    OutputStarts.chunk00179)) (.fork 180 (.one 180 OutputStarts.chunk00180) (.one 181 OutputStarts.chunk00181))))
  out := ChunkTree.get (.fork 14353 (.fork 14186 (.fork 14136 (.fork 14115 (.fork 14100 (.fork 14094 (.fork 14092
    (.fork 14091 (.one 14091 Outputs.chunk14091) (.one 14092 Outputs.chunk14092)) (.fork 14093 (.one 14093
    Outputs.chunk14093) (.one 14094 Outputs.chunk14094))) (.fork 14098 (.fork 14095 (.one 14095 Outputs.chunk14095)
    (.one 14098 Outputs.chunk14098)) (.fork 14099 (.one 14099 Outputs.chunk14099) (.one 14100 Outputs.chunk14100))))
    (.fork 14106 (.fork 14104 (.fork 14102 (.one 14102 Outputs.chunk14102) (.one 14104 Outputs.chunk14104))
    (.fork 14105 (.one 14105 Outputs.chunk14105) (.one 14106 Outputs.chunk14106))) (.fork 14111 (.fork 14107
    (.one 14107 Outputs.chunk14107) (.one 14111 Outputs.chunk14111)) (.fork 14113 (.one 14113 Outputs.chunk14113)
    (.one 14115 Outputs.chunk14115))))) (.fork 14126 (.fork 14121 (.fork 14119 (.fork 14117 (.one 14117
    Outputs.chunk14117) (.one 14119 Outputs.chunk14119)) (.fork 14120 (.one 14120 Outputs.chunk14120) (.one 14121
    Outputs.chunk14121))) (.fork 14123 (.fork 14122 (.one 14122 Outputs.chunk14122) (.one 14123 Outputs.chunk14123))
    (.fork 14124 (.one 14124 Outputs.chunk14124) (.one 14126 Outputs.chunk14126)))) (.fork 14133 (.fork 14128
    (.fork 14127 (.one 14127 Outputs.chunk14127) (.one 14128 Outputs.chunk14128)) (.fork 14132 (.one 14132
    Outputs.chunk14132) (.one 14133 Outputs.chunk14133))) (.fork 14135 (.fork 14134 (.one 14134 Outputs.chunk14134)
    (.one 14135 Outputs.chunk14135)) (.one 14136 Outputs.chunk14136))))) (.fork 14165 (.fork 14153 (.fork 14141
    (.fork 14139 (.fork 14137 (.one 14137 Outputs.chunk14137) (.one 14139 Outputs.chunk14139)) (.fork 14140
    (.one 14140 Outputs.chunk14140) (.one 14141 Outputs.chunk14141))) (.fork 14151 (.fork 14150 (.one 14150
    Outputs.chunk14150) (.one 14151 Outputs.chunk14151)) (.fork 14152 (.one 14152 Outputs.chunk14152) (.one 14153
    Outputs.chunk14153)))) (.fork 14161 (.fork 14156 (.fork 14154 (.one 14154 Outputs.chunk14154) (.one 14156
    Outputs.chunk14156)) (.fork 14158 (.one 14158 Outputs.chunk14158) (.one 14161 Outputs.chunk14161))) (.fork 14163
    (.fork 14162 (.one 14162 Outputs.chunk14162) (.one 14163 Outputs.chunk14163)) (.one 14165 Outputs.chunk14165))))
    (.fork 14174 (.fork 14170 (.fork 14167 (.fork 14166 (.one 14166 Outputs.chunk14166) (.one 14167
    Outputs.chunk14167)) (.fork 14169 (.one 14169 Outputs.chunk14169) (.one 14170 Outputs.chunk14170))) (.fork 14172
    (.fork 14171 (.one 14171 Outputs.chunk14171) (.one 14172 Outputs.chunk14172)) (.fork 14173 (.one 14173
    Outputs.chunk14173) (.one 14174 Outputs.chunk14174)))) (.fork 14183 (.fork 14178 (.fork 14176 (.one 14176
    Outputs.chunk14176) (.one 14178 Outputs.chunk14178)) (.fork 14182 (.one 14182 Outputs.chunk14182) (.one 14183
    Outputs.chunk14183))) (.fork 14185 (.fork 14184 (.one 14184 Outputs.chunk14184) (.one 14185 Outputs.chunk14185))
    (.one 14186 Outputs.chunk14186)))))) (.fork 14236 (.fork 14211 (.fork 14198 (.fork 14191 (.fork 14188
    (.fork 14187 (.one 14187 Outputs.chunk14187) (.one 14188 Outputs.chunk14188)) (.fork 14189 (.one 14189
    Outputs.chunk14189) (.one 14191 Outputs.chunk14191))) (.fork 14193 (.fork 14192 (.one 14192 Outputs.chunk14192)
    (.one 14193 Outputs.chunk14193)) (.fork 14195 (.one 14195 Outputs.chunk14195) (.one 14198 Outputs.chunk14198))))
    (.fork 14205 (.fork 14200 (.fork 14199 (.one 14199 Outputs.chunk14199) (.one 14200 Outputs.chunk14200))
    (.fork 14204 (.one 14204 Outputs.chunk14204) (.one 14205 Outputs.chunk14205))) (.fork 14207 (.fork 14206
    (.one 14206 Outputs.chunk14206) (.one 14207 Outputs.chunk14207)) (.fork 14208 (.one 14208 Outputs.chunk14208)
    (.one 14211 Outputs.chunk14211))))) (.fork 14226 (.fork 14222 (.fork 14213 (.fork 14212 (.one 14212
    Outputs.chunk14212) (.one 14213 Outputs.chunk14213)) (.fork 14221 (.one 14221 Outputs.chunk14221) (.one 14222
    Outputs.chunk14222))) (.fork 14224 (.fork 14223 (.one 14223 Outputs.chunk14223) (.one 14224 Outputs.chunk14224))
    (.fork 14225 (.one 14225 Outputs.chunk14225) (.one 14226 Outputs.chunk14226)))) (.fork 14232 (.fork 14228
    (.fork 14227 (.one 14227 Outputs.chunk14227) (.one 14228 Outputs.chunk14228)) (.fork 14230 (.one 14230
    Outputs.chunk14230) (.one 14232 Outputs.chunk14232))) (.fork 14234 (.fork 14233 (.one 14233 Outputs.chunk14233)
    (.one 14234 Outputs.chunk14234)) (.one 14236 Outputs.chunk14236))))) (.fork 14337 (.fork 14249 (.fork 14243
    (.fork 14238 (.fork 14237 (.one 14237 Outputs.chunk14237) (.one 14238 Outputs.chunk14238)) (.fork 14239
    (.one 14239 Outputs.chunk14239) (.one 14243 Outputs.chunk14243))) (.fork 14246 (.fork 14245 (.one 14245
    Outputs.chunk14245) (.one 14246 Outputs.chunk14246)) (.fork 14247 (.one 14247 Outputs.chunk14247) (.one 14249
    Outputs.chunk14249)))) (.fork 14326 (.fork 14251 (.fork 14250 (.one 14250 Outputs.chunk14250) (.one 14251
    Outputs.chunk14251)) (.fork 14252 (.one 14252 Outputs.chunk14252) (.one 14326 Outputs.chunk14326))) (.fork 14328
    (.fork 14327 (.one 14327 Outputs.chunk14327) (.one 14328 Outputs.chunk14328)) (.one 14337 Outputs.chunk14337))))
    (.fork 14345 (.fork 14341 (.fork 14339 (.fork 14338 (.one 14338 Outputs.chunk14338) (.one 14339
    Outputs.chunk14339)) (.fork 14340 (.one 14340 Outputs.chunk14340) (.one 14341 Outputs.chunk14341))) (.fork 14343
    (.fork 14342 (.one 14342 Outputs.chunk14342) (.one 14343 Outputs.chunk14343)) (.fork 14344 (.one 14344
    Outputs.chunk14344) (.one 14345 Outputs.chunk14345)))) (.fork 14349 (.fork 14347 (.fork 14346 (.one 14346
    Outputs.chunk14346) (.one 14347 Outputs.chunk14347)) (.fork 14348 (.one 14348 Outputs.chunk14348) (.one 14349
    Outputs.chunk14349))) (.fork 14352 (.fork 14351 (.one 14351 Outputs.chunk14351) (.one 14352 Outputs.chunk14352))
    (.one 14353 Outputs.chunk14353))))))) (.fork 15198 (.fork 15168 (.fork 15153 (.fork 14363 (.fork 14357
    (.fork 14355 (.fork 14354 (.one 14354 Outputs.chunk14354) (.one 14355 Outputs.chunk14355)) (.fork 14356
    (.one 14356 Outputs.chunk14356) (.one 14357 Outputs.chunk14357))) (.fork 14359 (.fork 14358 (.one 14358
    Outputs.chunk14358) (.one 14359 Outputs.chunk14359)) (.fork 14361 (.one 14361 Outputs.chunk14361) (.one 14363
    Outputs.chunk14363)))) (.fork 15149 (.fork 14365 (.fork 14364 (.one 14364 Outputs.chunk14364) (.one 14365
    Outputs.chunk14365)) (.fork 14366 (.one 14366 Outputs.chunk14366) (.one 15149 Outputs.chunk15149))) (.fork 15151
    (.fork 15150 (.one 15150 Outputs.chunk15150) (.one 15151 Outputs.chunk15151)) (.fork 15152 (.one 15152
    Outputs.chunk15152) (.one 15153 Outputs.chunk15153))))) (.fork 15161 (.fork 15157 (.fork 15155 (.fork 15154
    (.one 15154 Outputs.chunk15154) (.one 15155 Outputs.chunk15155)) (.fork 15156 (.one 15156 Outputs.chunk15156)
    (.one 15157 Outputs.chunk15157))) (.fork 15159 (.fork 15158 (.one 15158 Outputs.chunk15158) (.one 15159
    Outputs.chunk15159)) (.fork 15160 (.one 15160 Outputs.chunk15160) (.one 15161 Outputs.chunk15161)))) (.fork 15165
    (.fork 15163 (.fork 15162 (.one 15162 Outputs.chunk15162) (.one 15163 Outputs.chunk15163)) (.fork 15164
    (.one 15164 Outputs.chunk15164) (.one 15165 Outputs.chunk15165))) (.fork 15167 (.fork 15166 (.one 15166
    Outputs.chunk15166) (.one 15167 Outputs.chunk15167)) (.one 15168 Outputs.chunk15168))))) (.fork 15183
    (.fork 15176 (.fork 15172 (.fork 15170 (.fork 15169 (.one 15169 Outputs.chunk15169) (.one 15170
    Outputs.chunk15170)) (.fork 15171 (.one 15171 Outputs.chunk15171) (.one 15172 Outputs.chunk15172))) (.fork 15174
    (.fork 15173 (.one 15173 Outputs.chunk15173) (.one 15174 Outputs.chunk15174)) (.fork 15175 (.one 15175
    Outputs.chunk15175) (.one 15176 Outputs.chunk15176)))) (.fork 15180 (.fork 15178 (.fork 15177 (.one 15177
    Outputs.chunk15177) (.one 15178 Outputs.chunk15178)) (.fork 15179 (.one 15179 Outputs.chunk15179) (.one 15180
    Outputs.chunk15180))) (.fork 15182 (.fork 15181 (.one 15181 Outputs.chunk15181) (.one 15182 Outputs.chunk15182))
    (.one 15183 Outputs.chunk15183)))) (.fork 15191 (.fork 15187 (.fork 15185 (.fork 15184 (.one 15184
    Outputs.chunk15184) (.one 15185 Outputs.chunk15185)) (.fork 15186 (.one 15186 Outputs.chunk15186) (.one 15187
    Outputs.chunk15187))) (.fork 15189 (.fork 15188 (.one 15188 Outputs.chunk15188) (.one 15189 Outputs.chunk15189))
    (.fork 15190 (.one 15190 Outputs.chunk15190) (.one 15191 Outputs.chunk15191)))) (.fork 15195 (.fork 15193
    (.fork 15192 (.one 15192 Outputs.chunk15192) (.one 15193 Outputs.chunk15193)) (.fork 15194 (.one 15194
    Outputs.chunk15194) (.one 15195 Outputs.chunk15195))) (.fork 15197 (.fork 15196 (.one 15196 Outputs.chunk15196)
    (.one 15197 Outputs.chunk15197)) (.one 15198 Outputs.chunk15198)))))) (.fork 15663 (.fork 15585 (.fork 15206
    (.fork 15202 (.fork 15200 (.fork 15199 (.one 15199 Outputs.chunk15199) (.one 15200 Outputs.chunk15200))
    (.fork 15201 (.one 15201 Outputs.chunk15201) (.one 15202 Outputs.chunk15202))) (.fork 15204 (.fork 15203
    (.one 15203 Outputs.chunk15203) (.one 15204 Outputs.chunk15204)) (.fork 15205 (.one 15205 Outputs.chunk15205)
    (.one 15206 Outputs.chunk15206)))) (.fork 15581 (.fork 15208 (.fork 15207 (.one 15207 Outputs.chunk15207)
    (.one 15208 Outputs.chunk15208)) (.fork 15580 (.one 15580 Outputs.chunk15580) (.one 15581 Outputs.chunk15581)))
    (.fork 15583 (.fork 15582 (.one 15582 Outputs.chunk15582) (.one 15583 Outputs.chunk15583)) (.fork 15584
    (.one 15584 Outputs.chunk15584) (.one 15585 Outputs.chunk15585))))) (.fork 15655 (.fork 15651 (.fork 15649
    (.fork 15648 (.one 15648 Outputs.chunk15648) (.one 15649 Outputs.chunk15649)) (.fork 15650 (.one 15650
    Outputs.chunk15650) (.one 15651 Outputs.chunk15651))) (.fork 15653 (.fork 15652 (.one 15652 Outputs.chunk15652)
    (.one 15653 Outputs.chunk15653)) (.fork 15654 (.one 15654 Outputs.chunk15654) (.one 15655 Outputs.chunk15655))))
    (.fork 15660 (.fork 15658 (.fork 15657 (.one 15657 Outputs.chunk15657) (.one 15658 Outputs.chunk15658))
    (.fork 15659 (.one 15659 Outputs.chunk15659) (.one 15660 Outputs.chunk15660))) (.fork 15662 (.fork 15661
    (.one 15661 Outputs.chunk15661) (.one 15662 Outputs.chunk15662)) (.one 15663 Outputs.chunk15663))))) (.fork 15693
    (.fork 15671 (.fork 15667 (.fork 15665 (.fork 15664 (.one 15664 Outputs.chunk15664) (.one 15665
    Outputs.chunk15665)) (.fork 15666 (.one 15666 Outputs.chunk15666) (.one 15667 Outputs.chunk15667))) (.fork 15669
    (.fork 15668 (.one 15668 Outputs.chunk15668) (.one 15669 Outputs.chunk15669)) (.fork 15670 (.one 15670
    Outputs.chunk15670) (.one 15671 Outputs.chunk15671)))) (.fork 15690 (.fork 15688 (.fork 15687 (.one 15687
    Outputs.chunk15687) (.one 15688 Outputs.chunk15688)) (.fork 15689 (.one 15689 Outputs.chunk15689) (.one 15690
    Outputs.chunk15690))) (.fork 15692 (.fork 15691 (.one 15691 Outputs.chunk15691) (.one 15692 Outputs.chunk15692))
    (.one 15693 Outputs.chunk15693)))) (.fork 15701 (.fork 15697 (.fork 15695 (.fork 15694 (.one 15694
    Outputs.chunk15694) (.one 15695 Outputs.chunk15695)) (.fork 15696 (.one 15696 Outputs.chunk15696) (.one 15697
    Outputs.chunk15697))) (.fork 15699 (.fork 15698 (.one 15698 Outputs.chunk15698) (.one 15699 Outputs.chunk15699))
    (.fork 15700 (.one 15700 Outputs.chunk15700) (.one 15701 Outputs.chunk15701)))) (.fork 15705 (.fork 15703
    (.fork 15702 (.one 15702 Outputs.chunk15702) (.one 15703 Outputs.chunk15703)) (.fork 15704 (.one 15704
    Outputs.chunk15704) (.one 15705 Outputs.chunk15705))) (.fork 15707 (.fork 15706 (.one 15706 Outputs.chunk15706)
    (.one 15707 Outputs.chunk15707)) (.one 15708 Outputs.chunk15708))))))))
  cstart := ChunkTree.get (.fork 153 (.fork 151 (.fork 150 (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 150
    CopyStarts.chunk00150)) (.one 151 CopyStarts.chunk00151)) (.fork 152 (.one 152 CopyStarts.chunk00152) (.one 153
    CopyStarts.chunk00153))) (.fork 171 (.fork 154 (.one 154 CopyStarts.chunk00154) (.one 171 CopyStarts.chunk00171))
    (.fork 180 (.one 180 CopyStarts.chunk00180) (.one 181 CopyStarts.chunk00181))))
  copy := ChunkTree.get (.fork 1005 (.fork 996 (.fork 992 (.fork 990 (.fork 989 (.fork 988 (.one 988
    Copies.chunk00988) (.one 989 Copies.chunk00989)) (.one 990 Copies.chunk00990)) (.fork 991 (.one 991
    Copies.chunk00991) (.one 992 Copies.chunk00992))) (.fork 994 (.fork 993 (.one 993 Copies.chunk00993) (.one 994
    Copies.chunk00994)) (.fork 995 (.one 995 Copies.chunk00995) (.one 996 Copies.chunk00996)))) (.fork 1001
    (.fork 999 (.fork 998 (.fork 997 (.one 997 Copies.chunk00997) (.one 998 Copies.chunk00998)) (.one 999
    Copies.chunk00999)) (.fork 1000 (.one 1000 Copies.chunk01000) (.one 1001 Copies.chunk01001))) (.fork 1003
    (.fork 1002 (.one 1002 Copies.chunk01002) (.one 1003 Copies.chunk01003)) (.fork 1004 (.one 1004
    Copies.chunk01004) (.one 1005 Copies.chunk01005))))) (.fork 1083 (.fork 1079 (.fork 1016 (.fork 1015 (.fork 1006
    (.one 1006 Copies.chunk01006) (.one 1015 Copies.chunk01015)) (.one 1016 Copies.chunk01016)) (.fork 1078
    (.one 1078 Copies.chunk01078) (.one 1079 Copies.chunk01079))) (.fork 1081 (.fork 1080 (.one 1080
    Copies.chunk01080) (.one 1081 Copies.chunk01081)) (.fork 1082 (.one 1082 Copies.chunk01082) (.one 1083
    Copies.chunk01083)))) (.fork 1088 (.fork 1086 (.fork 1085 (.fork 1084 (.one 1084 Copies.chunk01084) (.one 1085
    Copies.chunk01085)) (.one 1086 Copies.chunk01086)) (.fork 1087 (.one 1087 Copies.chunk01087) (.one 1088
    Copies.chunk01088))) (.fork 1090 (.fork 1089 (.one 1089 Copies.chunk01089) (.one 1090 Copies.chunk01090))
    (.fork 1091 (.one 1091 Copies.chunk01091) (.one 1092 Copies.chunk01092))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 369664 to 369671. -/
theorem rows000 : run test 369664 8 = true := by decide +kernel
/-- Rows 369672 to 369679. -/
theorem rows001 : run test 369672 8 = true := by decide +kernel
/-- Rows 369680 to 369687. -/
theorem rows002 : run test 369680 8 = true := by decide +kernel
/-- Rows 369688 to 369695. -/
theorem rows003 : run test 369688 8 = true := by decide +kernel
/-- Rows 369696 to 369703. -/
theorem rows004 : run test 369696 8 = true := by decide +kernel
/-- Rows 369704 to 369711. -/
theorem rows005 : run test 369704 8 = true := by decide +kernel
/-- Rows 369712 to 369719. -/
theorem rows006 : run test 369712 8 = true := by decide +kernel
/-- Rows 369720 to 369727. -/
theorem rows007 : run test 369720 8 = true := by decide +kernel
/-- Rows 369728 to 369735. -/
theorem rows008 : run test 369728 8 = true := by decide +kernel
/-- Rows 369736 to 369743. -/
theorem rows009 : run test 369736 8 = true := by decide +kernel
/-- Rows 369744 to 369751. -/
theorem rows010 : run test 369744 8 = true := by decide +kernel
/-- Rows 369752 to 369759. -/
theorem rows011 : run test 369752 8 = true := by decide +kernel
/-- Rows 369760 to 369767. -/
theorem rows012 : run test 369760 8 = true := by decide +kernel
/-- Rows 369768 to 369775. -/
theorem rows013 : run test 369768 8 = true := by decide +kernel
/-- Rows 369776 to 369783. -/
theorem rows014 : run test 369776 8 = true := by decide +kernel
/-- Rows 369784 to 369791. -/
theorem rows015 : run test 369784 8 = true := by decide +kernel
/-- Rows 369792 to 369799. -/
theorem rows016 : run test 369792 8 = true := by decide +kernel
/-- Rows 369800 to 369807. -/
theorem rows017 : run test 369800 8 = true := by decide +kernel
/-- Rows 369808 to 369815. -/
theorem rows018 : run test 369808 8 = true := by decide +kernel
/-- Rows 369816 to 369823. -/
theorem rows019 : run test 369816 8 = true := by decide +kernel
/-- Rows 369824 to 369831. -/
theorem rows020 : run test 369824 8 = true := by decide +kernel
/-- Rows 369832 to 369839. -/
theorem rows021 : run test 369832 8 = true := by decide +kernel
/-- Rows 369840 to 369847. -/
theorem rows022 : run test 369840 8 = true := by decide +kernel
/-- Rows 369848 to 369855. -/
theorem rows023 : run test 369848 8 = true := by decide +kernel
/-- Rows 369856 to 369863. -/
theorem rows024 : run test 369856 8 = true := by decide +kernel
/-- Rows 369864 to 369871. -/
theorem rows025 : run test 369864 8 = true := by decide +kernel
/-- Rows 369872 to 369879. -/
theorem rows026 : run test 369872 8 = true := by decide +kernel
/-- Rows 369880 to 369887. -/
theorem rows027 : run test 369880 8 = true := by decide +kernel
/-- Rows 369888 to 369895. -/
theorem rows028 : run test 369888 8 = true := by decide +kernel
/-- Rows 369896 to 369903. -/
theorem rows029 : run test 369896 8 = true := by decide +kernel
/-- Rows 369904 to 369911. -/
theorem rows030 : run test 369904 8 = true := by decide +kernel
/-- Rows 369912 to 369919. -/
theorem rows031 : run test 369912 8 = true := by decide +kernel
/-- Rows 369920 to 369927. -/
theorem rows032 : run test 369920 8 = true := by decide +kernel
/-- Rows 369928 to 369935. -/
theorem rows033 : run test 369928 8 = true := by decide +kernel
/-- Rows 369936 to 369943. -/
theorem rows034 : run test 369936 8 = true := by decide +kernel
/-- Rows 369944 to 369951. -/
theorem rows035 : run test 369944 8 = true := by decide +kernel
/-- Rows 369952 to 369959. -/
theorem rows036 : run test 369952 8 = true := by decide +kernel
/-- Rows 369960 to 369967. -/
theorem rows037 : run test 369960 8 = true := by decide +kernel
/-- Rows 369968 to 369975. -/
theorem rows038 : run test 369968 8 = true := by decide +kernel
/-- Rows 369976 to 369983. -/
theorem rows039 : run test 369976 8 = true := by decide +kernel
/-- Rows 369984 to 369991. -/
theorem rows040 : run test 369984 8 = true := by decide +kernel
/-- Rows 369992 to 369999. -/
theorem rows041 : run test 369992 8 = true := by decide +kernel
/-- Rows 370000 to 370007. -/
theorem rows042 : run test 370000 8 = true := by decide +kernel
/-- Rows 370008 to 370015. -/
theorem rows043 : run test 370008 8 = true := by decide +kernel
/-- Rows 370016 to 370023. -/
theorem rows044 : run test 370016 8 = true := by decide +kernel
/-- Rows 370024 to 370031. -/
theorem rows045 : run test 370024 8 = true := by decide +kernel
/-- Rows 370032 to 370039. -/
theorem rows046 : run test 370032 8 = true := by decide +kernel
/-- Rows 370040 to 370047. -/
theorem rows047 : run test 370040 8 = true := by decide +kernel
/-- Rows 370048 to 370055. -/
theorem rows048 : run test 370048 8 = true := by decide +kernel
/-- Rows 370056 to 370063. -/
theorem rows049 : run test 370056 8 = true := by decide +kernel
/-- Rows 370064 to 370071. -/
theorem rows050 : run test 370064 8 = true := by decide +kernel
/-- Rows 370072 to 370079. -/
theorem rows051 : run test 370072 8 = true := by decide +kernel
/-- Rows 370080 to 370087. -/
theorem rows052 : run test 370080 8 = true := by decide +kernel
/-- Rows 370088 to 370095. -/
theorem rows053 : run test 370088 8 = true := by decide +kernel
/-- Rows 370096 to 370103. -/
theorem rows054 : run test 370096 8 = true := by decide +kernel
/-- Rows 370104 to 370111. -/
theorem rows055 : run test 370104 8 = true := by decide +kernel
/-- Rows 370112 to 370119. -/
theorem rows056 : run test 370112 8 = true := by decide +kernel
/-- Rows 370120 to 370127. -/
theorem rows057 : run test 370120 8 = true := by decide +kernel
/-- Rows 370128 to 370135. -/
theorem rows058 : run test 370128 8 = true := by decide +kernel
/-- Rows 370136 to 370143. -/
theorem rows059 : run test 370136 8 = true := by decide +kernel
/-- Rows 370144 to 370151. -/
theorem rows060 : run test 370144 8 = true := by decide +kernel
/-- Rows 370152 to 370159. -/
theorem rows061 : run test 370152 8 = true := by decide +kernel
/-- Rows 370160 to 370167. -/
theorem rows062 : run test 370160 8 = true := by decide +kernel
/-- Rows 370168 to 370175. -/
theorem rows063 : run test 370168 8 = true := by decide +kernel
/-- Rows 370176 to 370183. -/
theorem rows064 : run test 370176 8 = true := by decide +kernel
/-- Rows 370184 to 370191. -/
theorem rows065 : run test 370184 8 = true := by decide +kernel
/-- Rows 370192 to 370199. -/
theorem rows066 : run test 370192 8 = true := by decide +kernel
/-- Rows 370200 to 370207. -/
theorem rows067 : run test 370200 8 = true := by decide +kernel
/-- Rows 370208 to 370215. -/
theorem rows068 : run test 370208 8 = true := by decide +kernel
/-- Rows 370216 to 370223. -/
theorem rows069 : run test 370216 8 = true := by decide +kernel
/-- Rows 370224 to 370231. -/
theorem rows070 : run test 370224 8 = true := by decide +kernel
/-- Rows 370232 to 370239. -/
theorem rows071 : run test 370232 8 = true := by decide +kernel
/-- Rows 370240 to 370247. -/
theorem rows072 : run test 370240 8 = true := by decide +kernel
/-- Rows 370248 to 370255. -/
theorem rows073 : run test 370248 8 = true := by decide +kernel
/-- Rows 370256 to 370263. -/
theorem rows074 : run test 370256 8 = true := by decide +kernel
/-- Rows 370264 to 370271. -/
theorem rows075 : run test 370264 8 = true := by decide +kernel
/-- Rows 370272 to 370279. -/
theorem rows076 : run test 370272 8 = true := by decide +kernel
/-- Rows 370280 to 370287. -/
theorem rows077 : run test 370280 8 = true := by decide +kernel
/-- Rows 370288 to 370295. -/
theorem rows078 : run test 370288 8 = true := by decide +kernel
/-- Rows 370296 to 370303. -/
theorem rows079 : run test 370296 8 = true := by decide +kernel
/-- Rows 370304 to 370311. -/
theorem rows080 : run test 370304 8 = true := by decide +kernel
/-- Rows 370312 to 370319. -/
theorem rows081 : run test 370312 8 = true := by decide +kernel
/-- Rows 370320 to 370327. -/
theorem rows082 : run test 370320 8 = true := by decide +kernel
/-- Rows 370328 to 370335. -/
theorem rows083 : run test 370328 8 = true := by decide +kernel
/-- Rows 370336 to 370343. -/
theorem rows084 : run test 370336 8 = true := by decide +kernel
/-- Rows 370344 to 370351. -/
theorem rows085 : run test 370344 8 = true := by decide +kernel
/-- Rows 370352 to 370359. -/
theorem rows086 : run test 370352 8 = true := by decide +kernel
/-- Rows 370360 to 370367. -/
theorem rows087 : run test 370360 8 = true := by decide +kernel
/-- Rows 370368 to 370375. -/
theorem rows088 : run test 370368 8 = true := by decide +kernel
/-- Rows 370376 to 370383. -/
theorem rows089 : run test 370376 8 = true := by decide +kernel
/-- Rows 370384 to 370391. -/
theorem rows090 : run test 370384 8 = true := by decide +kernel
/-- Rows 370392 to 370399. -/
theorem rows091 : run test 370392 8 = true := by decide +kernel
/-- Rows 370400 to 370407. -/
theorem rows092 : run test 370400 8 = true := by decide +kernel
/-- Rows 370408 to 370415. -/
theorem rows093 : run test 370408 8 = true := by decide +kernel
/-- Rows 370416 to 370423. -/
theorem rows094 : run test 370416 8 = true := by decide +kernel
/-- Rows 370424 to 370431. -/
theorem rows095 : run test 370424 8 = true := by decide +kernel
/-- Rows 370432 to 370439. -/
theorem rows096 : run test 370432 8 = true := by decide +kernel
/-- Rows 370440 to 370447. -/
theorem rows097 : run test 370440 8 = true := by decide +kernel
/-- Rows 370448 to 370455. -/
theorem rows098 : run test 370448 8 = true := by decide +kernel
/-- Rows 370456 to 370463. -/
theorem rows099 : run test 370456 8 = true := by decide +kernel
/-- Rows 370464 to 370471. -/
theorem rows100 : run test 370464 8 = true := by decide +kernel
/-- Rows 370472 to 370479. -/
theorem rows101 : run test 370472 8 = true := by decide +kernel
/-- Rows 370480 to 370487. -/
theorem rows102 : run test 370480 8 = true := by decide +kernel
/-- Rows 370488 to 370495. -/
theorem rows103 : run test 370488 8 = true := by decide +kernel
/-- Rows 370496 to 370503. -/
theorem rows104 : run test 370496 8 = true := by decide +kernel
/-- Rows 370504 to 370511. -/
theorem rows105 : run test 370504 8 = true := by decide +kernel
/-- Rows 370512 to 370519. -/
theorem rows106 : run test 370512 8 = true := by decide +kernel
/-- Rows 370520 to 370527. -/
theorem rows107 : run test 370520 8 = true := by decide +kernel
/-- Rows 370528 to 370535. -/
theorem rows108 : run test 370528 8 = true := by decide +kernel
/-- Rows 370536 to 370543. -/
theorem rows109 : run test 370536 8 = true := by decide +kernel
/-- Rows 370544 to 370551. -/
theorem rows110 : run test 370544 8 = true := by decide +kernel
/-- Rows 370552 to 370559. -/
theorem rows111 : run test 370552 8 = true := by decide +kernel
/-- Rows 370560 to 370567. -/
theorem rows112 : run test 370560 8 = true := by decide +kernel
/-- Rows 370568 to 370575. -/
theorem rows113 : run test 370568 8 = true := by decide +kernel
/-- Rows 370576 to 370583. -/
theorem rows114 : run test 370576 8 = true := by decide +kernel
/-- Rows 370584 to 370591. -/
theorem rows115 : run test 370584 8 = true := by decide +kernel
/-- Rows 370592 to 370599. -/
theorem rows116 : run test 370592 8 = true := by decide +kernel
/-- Rows 370600 to 370607. -/
theorem rows117 : run test 370600 8 = true := by decide +kernel
/-- Rows 370608 to 370615. -/
theorem rows118 : run test 370608 8 = true := by decide +kernel
/-- Rows 370616 to 370623. -/
theorem rows119 : run test 370616 8 = true := by decide +kernel
/-- Rows 370624 to 370631. -/
theorem rows120 : run test 370624 8 = true := by decide +kernel
/-- Rows 370632 to 370639. -/
theorem rows121 : run test 370632 8 = true := by decide +kernel
/-- Rows 370640 to 370647. -/
theorem rows122 : run test 370640 8 = true := by decide +kernel
/-- Rows 370648 to 370655. -/
theorem rows123 : run test 370648 8 = true := by decide +kernel
/-- Rows 370656 to 370663. -/
theorem rows124 : run test 370656 8 = true := by decide +kernel
/-- Rows 370664 to 370671. -/
theorem rows125 : run test 370664 8 = true := by decide +kernel
/-- Rows 370672 to 370679. -/
theorem rows126 : run test 370672 8 = true := by decide +kernel
/-- Rows 370680 to 370687. -/
theorem rows127 : run test 370680 8 = true := by decide +kernel

/-- Rows 369664 to 369791 pass. -/
theorem upto0016 : Upto test 369664 128 :=
  Upto.nil (p := test) (a := 369664) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 369664 to 369919 pass. -/
theorem upto0032 : Upto test 369664 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 369664 to 370047 pass. -/
theorem upto0048 : Upto test 369664 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 369664 to 370175 pass. -/
theorem upto0064 : Upto test 369664 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 369664 to 370303 pass. -/
theorem upto0080 : Upto test 369664 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 369664 to 370431 pass. -/
theorem upto0096 : Upto test 369664 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 369664 to 370559 pass. -/
theorem upto0112 : Upto test 369664 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 369664 to 370687 pass. -/
theorem rows : Upto test 369664 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part361
