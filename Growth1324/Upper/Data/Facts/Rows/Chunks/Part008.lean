import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014

/-! Rows 8192 to 9215 of the row test, window 8 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part008` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part008
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[2,9,10,11,12,13,31,32,33,34,35],[8],[0,1,3,4],[75,76,77,78,79,80,81,
    82,83,84,85,289,290,291,292,293,294,295,296,297,298,299,305,306,307,308,309,310,311,312,313,314,315,316,317,318,
    319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,
    347,348,349,350,351,352,360,361,362,363,366,367,368,369,370,374,375,376,377,381,382,383,384,385,389,390,391,392,
    393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,
    1006,1013,1021,1022,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,
    1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,
    1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,
    1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,
    1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,
    1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,
    1151],[0,1,4],[33,34,94,95,96,97,98,99,100,101,102],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 13 (.fork 10 (.fork 9 (.fork 2 (.one 2 Edges.chunk00002) (.one 9 Edges.chunk00009))
    (.one 10 Edges.chunk00010)) (.fork 12 (.fork 11 (.one 11 Edges.chunk00011) (.one 12 Edges.chunk00012)) (.one 13
    Edges.chunk00013))) (.fork 33 (.fork 32 (.fork 31 (.one 31 Edges.chunk00031) (.one 32 Edges.chunk00032)) (.one 33
    Edges.chunk00033)) (.fork 34 (.one 34 Edges.chunk00034) (.one 35 Edges.chunk00035))))
  gauge := ChunkTree.get (.one 8 Gauges.chunk00008)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 4 OutputStarts.chunk00004)))
  out := ChunkTree.get (.fork 1025 (.fork 346 (.fork 314 (.fork 293 (.fork 82 (.fork 78 (.fork 76 (.fork 75 (.one 75
    Outputs.chunk00075) (.one 76 Outputs.chunk00076)) (.fork 77 (.one 77 Outputs.chunk00077) (.one 78
    Outputs.chunk00078))) (.fork 80 (.fork 79 (.one 79 Outputs.chunk00079) (.one 80 Outputs.chunk00080)) (.fork 81
    (.one 81 Outputs.chunk00081) (.one 82 Outputs.chunk00082)))) (.fork 289 (.fork 84 (.fork 83 (.one 83
    Outputs.chunk00083) (.one 84 Outputs.chunk00084)) (.fork 85 (.one 85 Outputs.chunk00085) (.one 289
    Outputs.chunk00289))) (.fork 291 (.fork 290 (.one 290 Outputs.chunk00290) (.one 291 Outputs.chunk00291))
    (.fork 292 (.one 292 Outputs.chunk00292) (.one 293 Outputs.chunk00293))))) (.fork 306 (.fork 297 (.fork 295
    (.fork 294 (.one 294 Outputs.chunk00294) (.one 295 Outputs.chunk00295)) (.fork 296 (.one 296 Outputs.chunk00296)
    (.one 297 Outputs.chunk00297))) (.fork 299 (.fork 298 (.one 298 Outputs.chunk00298) (.one 299
    Outputs.chunk00299)) (.fork 305 (.one 305 Outputs.chunk00305) (.one 306 Outputs.chunk00306)))) (.fork 310
    (.fork 308 (.fork 307 (.one 307 Outputs.chunk00307) (.one 308 Outputs.chunk00308)) (.fork 309 (.one 309
    Outputs.chunk00309) (.one 310 Outputs.chunk00310))) (.fork 312 (.fork 311 (.one 311 Outputs.chunk00311) (.one 312
    Outputs.chunk00312)) (.fork 313 (.one 313 Outputs.chunk00313) (.one 314 Outputs.chunk00314)))))) (.fork 330
    (.fork 322 (.fork 318 (.fork 316 (.fork 315 (.one 315 Outputs.chunk00315) (.one 316 Outputs.chunk00316))
    (.fork 317 (.one 317 Outputs.chunk00317) (.one 318 Outputs.chunk00318))) (.fork 320 (.fork 319 (.one 319
    Outputs.chunk00319) (.one 320 Outputs.chunk00320)) (.fork 321 (.one 321 Outputs.chunk00321) (.one 322
    Outputs.chunk00322)))) (.fork 326 (.fork 324 (.fork 323 (.one 323 Outputs.chunk00323) (.one 324
    Outputs.chunk00324)) (.fork 325 (.one 325 Outputs.chunk00325) (.one 326 Outputs.chunk00326))) (.fork 328
    (.fork 327 (.one 327 Outputs.chunk00327) (.one 328 Outputs.chunk00328)) (.fork 329 (.one 329 Outputs.chunk00329)
    (.one 330 Outputs.chunk00330))))) (.fork 338 (.fork 334 (.fork 332 (.fork 331 (.one 331 Outputs.chunk00331)
    (.one 332 Outputs.chunk00332)) (.fork 333 (.one 333 Outputs.chunk00333) (.one 334 Outputs.chunk00334)))
    (.fork 336 (.fork 335 (.one 335 Outputs.chunk00335) (.one 336 Outputs.chunk00336)) (.fork 337 (.one 337
    Outputs.chunk00337) (.one 338 Outputs.chunk00338)))) (.fork 342 (.fork 340 (.fork 339 (.one 339
    Outputs.chunk00339) (.one 340 Outputs.chunk00340)) (.fork 341 (.one 341 Outputs.chunk00341) (.one 342
    Outputs.chunk00342))) (.fork 344 (.fork 343 (.one 343 Outputs.chunk00343) (.one 344 Outputs.chunk00344))
    (.fork 345 (.one 345 Outputs.chunk00345) (.one 346 Outputs.chunk00346))))))) (.fork 396 (.fork 374 (.fork 361
    (.fork 350 (.fork 348 (.fork 347 (.one 347 Outputs.chunk00347) (.one 348 Outputs.chunk00348)) (.fork 349
    (.one 349 Outputs.chunk00349) (.one 350 Outputs.chunk00350))) (.fork 352 (.fork 351 (.one 351 Outputs.chunk00351)
    (.one 352 Outputs.chunk00352)) (.fork 360 (.one 360 Outputs.chunk00360) (.one 361 Outputs.chunk00361))))
    (.fork 367 (.fork 363 (.fork 362 (.one 362 Outputs.chunk00362) (.one 363 Outputs.chunk00363)) (.fork 366
    (.one 366 Outputs.chunk00366) (.one 367 Outputs.chunk00367))) (.fork 369 (.fork 368 (.one 368 Outputs.chunk00368)
    (.one 369 Outputs.chunk00369)) (.fork 370 (.one 370 Outputs.chunk00370) (.one 374 Outputs.chunk00374)))))
    (.fork 385 (.fork 381 (.fork 376 (.fork 375 (.one 375 Outputs.chunk00375) (.one 376 Outputs.chunk00376))
    (.fork 377 (.one 377 Outputs.chunk00377) (.one 381 Outputs.chunk00381))) (.fork 383 (.fork 382 (.one 382
    Outputs.chunk00382) (.one 383 Outputs.chunk00383)) (.fork 384 (.one 384 Outputs.chunk00384) (.one 385
    Outputs.chunk00385)))) (.fork 392 (.fork 390 (.fork 389 (.one 389 Outputs.chunk00389) (.one 390
    Outputs.chunk00390)) (.fork 391 (.one 391 Outputs.chunk00391) (.one 392 Outputs.chunk00392))) (.fork 394
    (.fork 393 (.one 393 Outputs.chunk00393) (.one 394 Outputs.chunk00394)) (.fork 395 (.one 395 Outputs.chunk00395)
    (.one 396 Outputs.chunk00396)))))) (.fork 412 (.fork 404 (.fork 400 (.fork 398 (.fork 397 (.one 397
    Outputs.chunk00397) (.one 398 Outputs.chunk00398)) (.fork 399 (.one 399 Outputs.chunk00399) (.one 400
    Outputs.chunk00400))) (.fork 402 (.fork 401 (.one 401 Outputs.chunk00401) (.one 402 Outputs.chunk00402))
    (.fork 403 (.one 403 Outputs.chunk00403) (.one 404 Outputs.chunk00404)))) (.fork 408 (.fork 406 (.fork 405
    (.one 405 Outputs.chunk00405) (.one 406 Outputs.chunk00406)) (.fork 407 (.one 407 Outputs.chunk00407) (.one 408
    Outputs.chunk00408))) (.fork 410 (.fork 409 (.one 409 Outputs.chunk00409) (.one 410 Outputs.chunk00410))
    (.fork 411 (.one 411 Outputs.chunk00411) (.one 412 Outputs.chunk00412))))) (.fork 420 (.fork 416 (.fork 414
    (.fork 413 (.one 413 Outputs.chunk00413) (.one 414 Outputs.chunk00414)) (.fork 415 (.one 415 Outputs.chunk00415)
    (.one 416 Outputs.chunk00416))) (.fork 418 (.fork 417 (.one 417 Outputs.chunk00417) (.one 418
    Outputs.chunk00418)) (.fork 419 (.one 419 Outputs.chunk00419) (.one 420 Outputs.chunk00420)))) (.fork 1022
    (.fork 1013 (.fork 1006 (.one 1006 Outputs.chunk01006) (.one 1013 Outputs.chunk01013)) (.fork 1021 (.one 1021
    Outputs.chunk01021) (.one 1022 Outputs.chunk01022))) (.fork 1024 (.fork 1023 (.one 1023 Outputs.chunk01023)
    (.one 1024 Outputs.chunk01024)) (.one 1025 Outputs.chunk01025))))))) (.fork 1088 (.fork 1057 (.fork 1041
    (.fork 1033 (.fork 1029 (.fork 1027 (.fork 1026 (.one 1026 Outputs.chunk01026) (.one 1027 Outputs.chunk01027))
    (.fork 1028 (.one 1028 Outputs.chunk01028) (.one 1029 Outputs.chunk01029))) (.fork 1031 (.fork 1030 (.one 1030
    Outputs.chunk01030) (.one 1031 Outputs.chunk01031)) (.fork 1032 (.one 1032 Outputs.chunk01032) (.one 1033
    Outputs.chunk01033)))) (.fork 1037 (.fork 1035 (.fork 1034 (.one 1034 Outputs.chunk01034) (.one 1035
    Outputs.chunk01035)) (.fork 1036 (.one 1036 Outputs.chunk01036) (.one 1037 Outputs.chunk01037))) (.fork 1039
    (.fork 1038 (.one 1038 Outputs.chunk01038) (.one 1039 Outputs.chunk01039)) (.fork 1040 (.one 1040
    Outputs.chunk01040) (.one 1041 Outputs.chunk01041))))) (.fork 1049 (.fork 1045 (.fork 1043 (.fork 1042 (.one 1042
    Outputs.chunk01042) (.one 1043 Outputs.chunk01043)) (.fork 1044 (.one 1044 Outputs.chunk01044) (.one 1045
    Outputs.chunk01045))) (.fork 1047 (.fork 1046 (.one 1046 Outputs.chunk01046) (.one 1047 Outputs.chunk01047))
    (.fork 1048 (.one 1048 Outputs.chunk01048) (.one 1049 Outputs.chunk01049)))) (.fork 1053 (.fork 1051 (.fork 1050
    (.one 1050 Outputs.chunk01050) (.one 1051 Outputs.chunk01051)) (.fork 1052 (.one 1052 Outputs.chunk01052)
    (.one 1053 Outputs.chunk01053))) (.fork 1055 (.fork 1054 (.one 1054 Outputs.chunk01054) (.one 1055
    Outputs.chunk01055)) (.fork 1056 (.one 1056 Outputs.chunk01056) (.one 1057 Outputs.chunk01057)))))) (.fork 1073
    (.fork 1065 (.fork 1061 (.fork 1059 (.fork 1058 (.one 1058 Outputs.chunk01058) (.one 1059 Outputs.chunk01059))
    (.fork 1060 (.one 1060 Outputs.chunk01060) (.one 1061 Outputs.chunk01061))) (.fork 1063 (.fork 1062 (.one 1062
    Outputs.chunk01062) (.one 1063 Outputs.chunk01063)) (.fork 1064 (.one 1064 Outputs.chunk01064) (.one 1065
    Outputs.chunk01065)))) (.fork 1069 (.fork 1067 (.fork 1066 (.one 1066 Outputs.chunk01066) (.one 1067
    Outputs.chunk01067)) (.fork 1068 (.one 1068 Outputs.chunk01068) (.one 1069 Outputs.chunk01069))) (.fork 1071
    (.fork 1070 (.one 1070 Outputs.chunk01070) (.one 1071 Outputs.chunk01071)) (.fork 1072 (.one 1072
    Outputs.chunk01072) (.one 1073 Outputs.chunk01073))))) (.fork 1081 (.fork 1077 (.fork 1075 (.fork 1074 (.one 1074
    Outputs.chunk01074) (.one 1075 Outputs.chunk01075)) (.fork 1076 (.one 1076 Outputs.chunk01076) (.one 1077
    Outputs.chunk01077))) (.fork 1079 (.fork 1078 (.one 1078 Outputs.chunk01078) (.one 1079 Outputs.chunk01079))
    (.fork 1080 (.one 1080 Outputs.chunk01080) (.one 1081 Outputs.chunk01081)))) (.fork 1085 (.fork 1083 (.fork 1082
    (.one 1082 Outputs.chunk01082) (.one 1083 Outputs.chunk01083)) (.fork 1084 (.one 1084 Outputs.chunk01084)
    (.one 1085 Outputs.chunk01085))) (.fork 1087 (.fork 1086 (.one 1086 Outputs.chunk01086) (.one 1087
    Outputs.chunk01087)) (.one 1088 Outputs.chunk01088)))))) (.fork 1120 (.fork 1104 (.fork 1096 (.fork 1092
    (.fork 1090 (.fork 1089 (.one 1089 Outputs.chunk01089) (.one 1090 Outputs.chunk01090)) (.fork 1091 (.one 1091
    Outputs.chunk01091) (.one 1092 Outputs.chunk01092))) (.fork 1094 (.fork 1093 (.one 1093 Outputs.chunk01093)
    (.one 1094 Outputs.chunk01094)) (.fork 1095 (.one 1095 Outputs.chunk01095) (.one 1096 Outputs.chunk01096))))
    (.fork 1100 (.fork 1098 (.fork 1097 (.one 1097 Outputs.chunk01097) (.one 1098 Outputs.chunk01098)) (.fork 1099
    (.one 1099 Outputs.chunk01099) (.one 1100 Outputs.chunk01100))) (.fork 1102 (.fork 1101 (.one 1101
    Outputs.chunk01101) (.one 1102 Outputs.chunk01102)) (.fork 1103 (.one 1103 Outputs.chunk01103) (.one 1104
    Outputs.chunk01104))))) (.fork 1112 (.fork 1108 (.fork 1106 (.fork 1105 (.one 1105 Outputs.chunk01105) (.one 1106
    Outputs.chunk01106)) (.fork 1107 (.one 1107 Outputs.chunk01107) (.one 1108 Outputs.chunk01108))) (.fork 1110
    (.fork 1109 (.one 1109 Outputs.chunk01109) (.one 1110 Outputs.chunk01110)) (.fork 1111 (.one 1111
    Outputs.chunk01111) (.one 1112 Outputs.chunk01112)))) (.fork 1116 (.fork 1114 (.fork 1113 (.one 1113
    Outputs.chunk01113) (.one 1114 Outputs.chunk01114)) (.fork 1115 (.one 1115 Outputs.chunk01115) (.one 1116
    Outputs.chunk01116))) (.fork 1118 (.fork 1117 (.one 1117 Outputs.chunk01117) (.one 1118 Outputs.chunk01118))
    (.fork 1119 (.one 1119 Outputs.chunk01119) (.one 1120 Outputs.chunk01120)))))) (.fork 1136 (.fork 1128
    (.fork 1124 (.fork 1122 (.fork 1121 (.one 1121 Outputs.chunk01121) (.one 1122 Outputs.chunk01122)) (.fork 1123
    (.one 1123 Outputs.chunk01123) (.one 1124 Outputs.chunk01124))) (.fork 1126 (.fork 1125 (.one 1125
    Outputs.chunk01125) (.one 1126 Outputs.chunk01126)) (.fork 1127 (.one 1127 Outputs.chunk01127) (.one 1128
    Outputs.chunk01128)))) (.fork 1132 (.fork 1130 (.fork 1129 (.one 1129 Outputs.chunk01129) (.one 1130
    Outputs.chunk01130)) (.fork 1131 (.one 1131 Outputs.chunk01131) (.one 1132 Outputs.chunk01132))) (.fork 1134
    (.fork 1133 (.one 1133 Outputs.chunk01133) (.one 1134 Outputs.chunk01134)) (.fork 1135 (.one 1135
    Outputs.chunk01135) (.one 1136 Outputs.chunk01136))))) (.fork 1144 (.fork 1140 (.fork 1138 (.fork 1137 (.one 1137
    Outputs.chunk01137) (.one 1138 Outputs.chunk01138)) (.fork 1139 (.one 1139 Outputs.chunk01139) (.one 1140
    Outputs.chunk01140))) (.fork 1142 (.fork 1141 (.one 1141 Outputs.chunk01141) (.one 1142 Outputs.chunk01142))
    (.fork 1143 (.one 1143 Outputs.chunk01143) (.one 1144 Outputs.chunk01144)))) (.fork 1148 (.fork 1146 (.fork 1145
    (.one 1145 Outputs.chunk01145) (.one 1146 Outputs.chunk01146)) (.fork 1147 (.one 1147 Outputs.chunk01147)
    (.one 1148 Outputs.chunk01148))) (.fork 1150 (.fork 1149 (.one 1149 Outputs.chunk01149) (.one 1150
    Outputs.chunk01150)) (.one 1151 Outputs.chunk01151))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.one 4
    CopyStarts.chunk00004))
  copy := ChunkTree.get (.fork 97 (.fork 94 (.fork 34 (.fork 33 (.one 33 Copies.chunk00033) (.one 34
    Copies.chunk00034)) (.one 94 Copies.chunk00094)) (.fork 96 (.fork 95 (.one 95 Copies.chunk00095) (.one 96
    Copies.chunk00096)) (.one 97 Copies.chunk00097))) (.fork 100 (.fork 99 (.fork 98 (.one 98 Copies.chunk00098)
    (.one 99 Copies.chunk00099)) (.one 100 Copies.chunk00100)) (.fork 101 (.one 101 Copies.chunk00101) (.one 102
    Copies.chunk00102))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 8192 to 8199. -/
theorem rows000 : run test 8192 8 = true := by decide +kernel
/-- Rows 8200 to 8207. -/
theorem rows001 : run test 8200 8 = true := by decide +kernel
/-- Rows 8208 to 8215. -/
theorem rows002 : run test 8208 8 = true := by decide +kernel
/-- Rows 8216 to 8223. -/
theorem rows003 : run test 8216 8 = true := by decide +kernel
/-- Rows 8224 to 8231. -/
theorem rows004 : run test 8224 8 = true := by decide +kernel
/-- Rows 8232 to 8239. -/
theorem rows005 : run test 8232 8 = true := by decide +kernel
/-- Rows 8240 to 8247. -/
theorem rows006 : run test 8240 8 = true := by decide +kernel
/-- Rows 8248 to 8255. -/
theorem rows007 : run test 8248 8 = true := by decide +kernel
/-- Rows 8256 to 8263. -/
theorem rows008 : run test 8256 8 = true := by decide +kernel
/-- Rows 8264 to 8271. -/
theorem rows009 : run test 8264 8 = true := by decide +kernel
/-- Rows 8272 to 8279. -/
theorem rows010 : run test 8272 8 = true := by decide +kernel
/-- Rows 8280 to 8287. -/
theorem rows011 : run test 8280 8 = true := by decide +kernel
/-- Rows 8288 to 8295. -/
theorem rows012 : run test 8288 8 = true := by decide +kernel
/-- Rows 8296 to 8303. -/
theorem rows013 : run test 8296 8 = true := by decide +kernel
/-- Rows 8304 to 8311. -/
theorem rows014 : run test 8304 8 = true := by decide +kernel
/-- Rows 8312 to 8319. -/
theorem rows015 : run test 8312 8 = true := by decide +kernel
/-- Rows 8320 to 8327. -/
theorem rows016 : run test 8320 8 = true := by decide +kernel
/-- Rows 8328 to 8335. -/
theorem rows017 : run test 8328 8 = true := by decide +kernel
/-- Rows 8336 to 8343. -/
theorem rows018 : run test 8336 8 = true := by decide +kernel
/-- Rows 8344 to 8351. -/
theorem rows019 : run test 8344 8 = true := by decide +kernel
/-- Rows 8352 to 8359. -/
theorem rows020 : run test 8352 8 = true := by decide +kernel
/-- Rows 8360 to 8367. -/
theorem rows021 : run test 8360 8 = true := by decide +kernel
/-- Rows 8368 to 8375. -/
theorem rows022 : run test 8368 8 = true := by decide +kernel
/-- Rows 8376 to 8383. -/
theorem rows023 : run test 8376 8 = true := by decide +kernel
/-- Rows 8384 to 8391. -/
theorem rows024 : run test 8384 8 = true := by decide +kernel
/-- Rows 8392 to 8399. -/
theorem rows025 : run test 8392 8 = true := by decide +kernel
/-- Rows 8400 to 8407. -/
theorem rows026 : run test 8400 8 = true := by decide +kernel
/-- Rows 8408 to 8415. -/
theorem rows027 : run test 8408 8 = true := by decide +kernel
/-- Rows 8416 to 8423. -/
theorem rows028 : run test 8416 8 = true := by decide +kernel
/-- Rows 8424 to 8431. -/
theorem rows029 : run test 8424 8 = true := by decide +kernel
/-- Rows 8432 to 8439. -/
theorem rows030 : run test 8432 8 = true := by decide +kernel
/-- Rows 8440 to 8447. -/
theorem rows031 : run test 8440 8 = true := by decide +kernel
/-- Rows 8448 to 8455. -/
theorem rows032 : run test 8448 8 = true := by decide +kernel
/-- Rows 8456 to 8463. -/
theorem rows033 : run test 8456 8 = true := by decide +kernel
/-- Rows 8464 to 8471. -/
theorem rows034 : run test 8464 8 = true := by decide +kernel
/-- Rows 8472 to 8479. -/
theorem rows035 : run test 8472 8 = true := by decide +kernel
/-- Rows 8480 to 8487. -/
theorem rows036 : run test 8480 8 = true := by decide +kernel
/-- Rows 8488 to 8495. -/
theorem rows037 : run test 8488 8 = true := by decide +kernel
/-- Rows 8496 to 8503. -/
theorem rows038 : run test 8496 8 = true := by decide +kernel
/-- Rows 8504 to 8511. -/
theorem rows039 : run test 8504 8 = true := by decide +kernel
/-- Rows 8512 to 8519. -/
theorem rows040 : run test 8512 8 = true := by decide +kernel
/-- Rows 8520 to 8527. -/
theorem rows041 : run test 8520 8 = true := by decide +kernel
/-- Rows 8528 to 8535. -/
theorem rows042 : run test 8528 8 = true := by decide +kernel
/-- Rows 8536 to 8543. -/
theorem rows043 : run test 8536 8 = true := by decide +kernel
/-- Rows 8544 to 8551. -/
theorem rows044 : run test 8544 8 = true := by decide +kernel
/-- Rows 8552 to 8559. -/
theorem rows045 : run test 8552 8 = true := by decide +kernel
/-- Rows 8560 to 8567. -/
theorem rows046 : run test 8560 8 = true := by decide +kernel
/-- Rows 8568 to 8575. -/
theorem rows047 : run test 8568 8 = true := by decide +kernel
/-- Rows 8576 to 8583. -/
theorem rows048 : run test 8576 8 = true := by decide +kernel
/-- Rows 8584 to 8591. -/
theorem rows049 : run test 8584 8 = true := by decide +kernel
/-- Rows 8592 to 8599. -/
theorem rows050 : run test 8592 8 = true := by decide +kernel
/-- Rows 8600 to 8607. -/
theorem rows051 : run test 8600 8 = true := by decide +kernel
/-- Rows 8608 to 8615. -/
theorem rows052 : run test 8608 8 = true := by decide +kernel
/-- Rows 8616 to 8623. -/
theorem rows053 : run test 8616 8 = true := by decide +kernel
/-- Rows 8624 to 8631. -/
theorem rows054 : run test 8624 8 = true := by decide +kernel
/-- Rows 8632 to 8639. -/
theorem rows055 : run test 8632 8 = true := by decide +kernel
/-- Rows 8640 to 8647. -/
theorem rows056 : run test 8640 8 = true := by decide +kernel
/-- Rows 8648 to 8655. -/
theorem rows057 : run test 8648 8 = true := by decide +kernel
/-- Rows 8656 to 8663. -/
theorem rows058 : run test 8656 8 = true := by decide +kernel
/-- Rows 8664 to 8671. -/
theorem rows059 : run test 8664 8 = true := by decide +kernel
/-- Rows 8672 to 8679. -/
theorem rows060 : run test 8672 8 = true := by decide +kernel
/-- Rows 8680 to 8687. -/
theorem rows061 : run test 8680 8 = true := by decide +kernel
/-- Rows 8688 to 8695. -/
theorem rows062 : run test 8688 8 = true := by decide +kernel
/-- Rows 8696 to 8703. -/
theorem rows063 : run test 8696 8 = true := by decide +kernel
/-- Rows 8704 to 8711. -/
theorem rows064 : run test 8704 8 = true := by decide +kernel
/-- Rows 8712 to 8719. -/
theorem rows065 : run test 8712 8 = true := by decide +kernel
/-- Rows 8720 to 8727. -/
theorem rows066 : run test 8720 8 = true := by decide +kernel
/-- Rows 8728 to 8735. -/
theorem rows067 : run test 8728 8 = true := by decide +kernel
/-- Rows 8736 to 8743. -/
theorem rows068 : run test 8736 8 = true := by decide +kernel
/-- Rows 8744 to 8751. -/
theorem rows069 : run test 8744 8 = true := by decide +kernel
/-- Rows 8752 to 8759. -/
theorem rows070 : run test 8752 8 = true := by decide +kernel
/-- Rows 8760 to 8767. -/
theorem rows071 : run test 8760 8 = true := by decide +kernel
/-- Rows 8768 to 8775. -/
theorem rows072 : run test 8768 8 = true := by decide +kernel
/-- Rows 8776 to 8783. -/
theorem rows073 : run test 8776 8 = true := by decide +kernel
/-- Rows 8784 to 8791. -/
theorem rows074 : run test 8784 8 = true := by decide +kernel
/-- Rows 8792 to 8799. -/
theorem rows075 : run test 8792 8 = true := by decide +kernel
/-- Rows 8800 to 8807. -/
theorem rows076 : run test 8800 8 = true := by decide +kernel
/-- Rows 8808 to 8815. -/
theorem rows077 : run test 8808 8 = true := by decide +kernel
/-- Rows 8816 to 8823. -/
theorem rows078 : run test 8816 8 = true := by decide +kernel
/-- Rows 8824 to 8831. -/
theorem rows079 : run test 8824 8 = true := by decide +kernel
/-- Rows 8832 to 8839. -/
theorem rows080 : run test 8832 8 = true := by decide +kernel
/-- Rows 8840 to 8847. -/
theorem rows081 : run test 8840 8 = true := by decide +kernel
/-- Rows 8848 to 8855. -/
theorem rows082 : run test 8848 8 = true := by decide +kernel
/-- Rows 8856 to 8863. -/
theorem rows083 : run test 8856 8 = true := by decide +kernel
/-- Rows 8864 to 8871. -/
theorem rows084 : run test 8864 8 = true := by decide +kernel
/-- Rows 8872 to 8879. -/
theorem rows085 : run test 8872 8 = true := by decide +kernel
/-- Rows 8880 to 8887. -/
theorem rows086 : run test 8880 8 = true := by decide +kernel
/-- Rows 8888 to 8895. -/
theorem rows087 : run test 8888 8 = true := by decide +kernel
/-- Rows 8896 to 8903. -/
theorem rows088 : run test 8896 8 = true := by decide +kernel
/-- Rows 8904 to 8911. -/
theorem rows089 : run test 8904 8 = true := by decide +kernel
/-- Rows 8912 to 8919. -/
theorem rows090 : run test 8912 8 = true := by decide +kernel
/-- Rows 8920 to 8927. -/
theorem rows091 : run test 8920 8 = true := by decide +kernel
/-- Rows 8928 to 8935. -/
theorem rows092 : run test 8928 8 = true := by decide +kernel
/-- Rows 8936 to 8943. -/
theorem rows093 : run test 8936 8 = true := by decide +kernel
/-- Rows 8944 to 8951. -/
theorem rows094 : run test 8944 8 = true := by decide +kernel
/-- Rows 8952 to 8959. -/
theorem rows095 : run test 8952 8 = true := by decide +kernel
/-- Rows 8960 to 8967. -/
theorem rows096 : run test 8960 8 = true := by decide +kernel
/-- Rows 8968 to 8975. -/
theorem rows097 : run test 8968 8 = true := by decide +kernel
/-- Rows 8976 to 8983. -/
theorem rows098 : run test 8976 8 = true := by decide +kernel
/-- Rows 8984 to 8991. -/
theorem rows099 : run test 8984 8 = true := by decide +kernel
/-- Rows 8992 to 8999. -/
theorem rows100 : run test 8992 8 = true := by decide +kernel
/-- Rows 9000 to 9007. -/
theorem rows101 : run test 9000 8 = true := by decide +kernel
/-- Rows 9008 to 9015. -/
theorem rows102 : run test 9008 8 = true := by decide +kernel
/-- Rows 9016 to 9023. -/
theorem rows103 : run test 9016 8 = true := by decide +kernel
/-- Rows 9024 to 9031. -/
theorem rows104 : run test 9024 8 = true := by decide +kernel
/-- Rows 9032 to 9039. -/
theorem rows105 : run test 9032 8 = true := by decide +kernel
/-- Rows 9040 to 9047. -/
theorem rows106 : run test 9040 8 = true := by decide +kernel
/-- Rows 9048 to 9055. -/
theorem rows107 : run test 9048 8 = true := by decide +kernel
/-- Rows 9056 to 9063. -/
theorem rows108 : run test 9056 8 = true := by decide +kernel
/-- Rows 9064 to 9071. -/
theorem rows109 : run test 9064 8 = true := by decide +kernel
/-- Rows 9072 to 9079. -/
theorem rows110 : run test 9072 8 = true := by decide +kernel
/-- Rows 9080 to 9087. -/
theorem rows111 : run test 9080 8 = true := by decide +kernel
/-- Rows 9088 to 9095. -/
theorem rows112 : run test 9088 8 = true := by decide +kernel
/-- Rows 9096 to 9103. -/
theorem rows113 : run test 9096 8 = true := by decide +kernel
/-- Rows 9104 to 9111. -/
theorem rows114 : run test 9104 8 = true := by decide +kernel
/-- Rows 9112 to 9119. -/
theorem rows115 : run test 9112 8 = true := by decide +kernel
/-- Rows 9120 to 9127. -/
theorem rows116 : run test 9120 8 = true := by decide +kernel
/-- Rows 9128 to 9135. -/
theorem rows117 : run test 9128 8 = true := by decide +kernel
/-- Rows 9136 to 9143. -/
theorem rows118 : run test 9136 8 = true := by decide +kernel
/-- Rows 9144 to 9151. -/
theorem rows119 : run test 9144 8 = true := by decide +kernel
/-- Rows 9152 to 9159. -/
theorem rows120 : run test 9152 8 = true := by decide +kernel
/-- Rows 9160 to 9167. -/
theorem rows121 : run test 9160 8 = true := by decide +kernel
/-- Rows 9168 to 9175. -/
theorem rows122 : run test 9168 8 = true := by decide +kernel
/-- Rows 9176 to 9183. -/
theorem rows123 : run test 9176 8 = true := by decide +kernel
/-- Rows 9184 to 9191. -/
theorem rows124 : run test 9184 8 = true := by decide +kernel
/-- Rows 9192 to 9199. -/
theorem rows125 : run test 9192 8 = true := by decide +kernel
/-- Rows 9200 to 9207. -/
theorem rows126 : run test 9200 8 = true := by decide +kernel
/-- Rows 9208 to 9215. -/
theorem rows127 : run test 9208 8 = true := by decide +kernel

/-- Rows 8192 to 8319 pass. -/
theorem upto0016 : Upto test 8192 128 :=
  Upto.nil (p := test) (a := 8192) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 8192 to 8447 pass. -/
theorem upto0032 : Upto test 8192 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 8192 to 8575 pass. -/
theorem upto0048 : Upto test 8192 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 8192 to 8703 pass. -/
theorem upto0064 : Upto test 8192 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 8192 to 8831 pass. -/
theorem upto0080 : Upto test 8192 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 8192 to 8959 pass. -/
theorem upto0096 : Upto test 8192 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 8192 to 9087 pass. -/
theorem upto0112 : Upto test 8192 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 8192 to 9215 pass. -/
theorem rows : Upto test 8192 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part008
