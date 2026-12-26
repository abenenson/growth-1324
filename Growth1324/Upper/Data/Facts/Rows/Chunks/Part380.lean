import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part207
import Growth1324.Upper.Data.Rows.Outputs.Part208

/-! Rows 389120 to 390143 of the row test, window 380 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part380` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part380
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,
    1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,
    1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1147,1148,1149,1150,1151,1152,
    1153,1154,1155,1156,1520,1521,1522,1523],[380],[136,137,138,139,140,141,142,143,144,190],[13267,13270,13272,13273,
    13276,13277,13279,13280,13282,13283,13284,13285,13287,13290,13291,13293,13295,13297,13298,13299,13300,13301,13302,
    13304,13306,13308,13309,13310,13311,13312,13313,13314,13317,13318,13320,13321,13323,13324,13325,13326,13327,13328,
    13329,13330,13331,13333,13334,13336,13337,13338,13339,13340,13342,13343,13345,13347,13350,13351,13353,13354,13355,
    13357,13358,13360,13361,13362,13363,13364,13365,13367,13368,13369,13370,13371,13373,13374,13376,13378,13381,13382,
    13385,13386,13387,13388,13390,13391,13392,13394,13396,13397,13399,13401,13404,13405,13406,13408,13410,13412,13415,
    13417,13419,13422,13423,13424,13428,13429,13431,13432,13433,13436,13437,13441,13442,13444,13446,13447,13448,13449,
    13450,13451,13453,13454,13455,13457,13458,13460,13461,13463,13464,13466,13467,13469,13471,13474,13475,13477,13478,
    13479,13481,13482,13484,13485,13487,13488,13489,13491,13493,13494,13495,13497,13498,13500,13502,13505,13506,13508,
    13509,13511,13512,13514,13515,13516,13517,13518,13520,13521,13523,13525,13528,13529,13530,13531,13532,13533,13534,
    13536,13539,13541,13543,13546,13548,13552,13553,13554,13555,13556,13557,13560,13561,13562,13564,13565,13567,13568,
    13570,13571,13572,13574,13575,13576,13577,13578,13580,13581,13583,13585,13588,13589,13591,13592,13594,13595,13597,
    13598,13599,13600,13601,13603,13604,13606,13608,13611,13612,13613,13614,13615,13617,13619,13622,13624,13626,13629,
    13630,13631,13635,13636,13637,13638,13639,13640,13643,13644,13645,13646,13647,13648,13650,13653,13655,13657,13659,
    13662,13664,13665,13666,13668,13670,13675,13677,13679,13680,13681,13683,13685,13687,13690,13692,13696,13698,13700,
    13703,13705,13714,13715,13716,13717,13718,13719,13720,13722,13723,13724,13726,13727,13728,13730,13731,13735,13736,
    13737,13738,13739,13740,13742,13744,13745,13746,13748,13749,13750,13752,13754,13755,13756,13757,13759,13761,13762,
    13763,13765,13767,13768,13769,13770,13773,13775,13776,13778,13779,13780,13781,13783,13785,13786,13787,13788,13789,
    13791,13792,13793,13794,13795,13796,13797,13798,13800,13802,13804,13805,13806,13807,13808,13809,16212,16213,16214,
    16215,16216,16217,16218,16219,16220,16221,16222,16223,16224,16225,16226,16227,16228,16229,16230,16231,16232,16233,
    16234,16235,16236,16237,16238,16239,16240,16241,16242,16243,16244,16245,16246,16247,16248,16249,16250,16251,16252,
    16253,16254,16255,16256,16257,16258,16259,16260,16261,16262,16263,16264,16265,16266,16267],[136,137,138,139,190],
    [899,900,901,903,909,915,916],[78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,
    104],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1127 (.fork 1111 (.fork 1103 (.fork 1099 (.fork 1097 (.fork 1096 (.fork 1095
    (.one 1095 Edges.chunk01095) (.one 1096 Edges.chunk01096)) (.one 1097 Edges.chunk01097)) (.fork 1098 (.one 1098
    Edges.chunk01098) (.one 1099 Edges.chunk01099))) (.fork 1101 (.fork 1100 (.one 1100 Edges.chunk01100) (.one 1101
    Edges.chunk01101)) (.fork 1102 (.one 1102 Edges.chunk01102) (.one 1103 Edges.chunk01103)))) (.fork 1107
    (.fork 1105 (.fork 1104 (.one 1104 Edges.chunk01104) (.one 1105 Edges.chunk01105)) (.fork 1106 (.one 1106
    Edges.chunk01106) (.one 1107 Edges.chunk01107))) (.fork 1109 (.fork 1108 (.one 1108 Edges.chunk01108) (.one 1109
    Edges.chunk01109)) (.fork 1110 (.one 1110 Edges.chunk01110) (.one 1111 Edges.chunk01111))))) (.fork 1119
    (.fork 1115 (.fork 1113 (.fork 1112 (.one 1112 Edges.chunk01112) (.one 1113 Edges.chunk01113)) (.fork 1114
    (.one 1114 Edges.chunk01114) (.one 1115 Edges.chunk01115))) (.fork 1117 (.fork 1116 (.one 1116 Edges.chunk01116)
    (.one 1117 Edges.chunk01117)) (.fork 1118 (.one 1118 Edges.chunk01118) (.one 1119 Edges.chunk01119))))
    (.fork 1123 (.fork 1121 (.fork 1120 (.one 1120 Edges.chunk01120) (.one 1121 Edges.chunk01121)) (.fork 1122
    (.one 1122 Edges.chunk01122) (.one 1123 Edges.chunk01123))) (.fork 1125 (.fork 1124 (.one 1124 Edges.chunk01124)
    (.one 1125 Edges.chunk01125)) (.fork 1126 (.one 1126 Edges.chunk01126) (.one 1127 Edges.chunk01127))))))
    (.fork 1143 (.fork 1135 (.fork 1131 (.fork 1129 (.fork 1128 (.one 1128 Edges.chunk01128) (.one 1129
    Edges.chunk01129)) (.fork 1130 (.one 1130 Edges.chunk01130) (.one 1131 Edges.chunk01131))) (.fork 1133
    (.fork 1132 (.one 1132 Edges.chunk01132) (.one 1133 Edges.chunk01133)) (.fork 1134 (.one 1134 Edges.chunk01134)
    (.one 1135 Edges.chunk01135)))) (.fork 1139 (.fork 1137 (.fork 1136 (.one 1136 Edges.chunk01136) (.one 1137
    Edges.chunk01137)) (.fork 1138 (.one 1138 Edges.chunk01138) (.one 1139 Edges.chunk01139))) (.fork 1141
    (.fork 1140 (.one 1140 Edges.chunk01140) (.one 1141 Edges.chunk01141)) (.fork 1142 (.one 1142 Edges.chunk01142)
    (.one 1143 Edges.chunk01143))))) (.fork 1152 (.fork 1148 (.fork 1145 (.fork 1144 (.one 1144 Edges.chunk01144)
    (.one 1145 Edges.chunk01145)) (.fork 1147 (.one 1147 Edges.chunk01147) (.one 1148 Edges.chunk01148))) (.fork 1150
    (.fork 1149 (.one 1149 Edges.chunk01149) (.one 1150 Edges.chunk01150)) (.fork 1151 (.one 1151 Edges.chunk01151)
    (.one 1152 Edges.chunk01152)))) (.fork 1156 (.fork 1154 (.fork 1153 (.one 1153 Edges.chunk01153) (.one 1154
    Edges.chunk01154)) (.fork 1155 (.one 1155 Edges.chunk01155) (.one 1156 Edges.chunk01156))) (.fork 1521
    (.fork 1520 (.one 1520 Edges.chunk01520) (.one 1521 Edges.chunk01521)) (.fork 1522 (.one 1522 Edges.chunk01522)
    (.one 1523 Edges.chunk01523)))))))
  gauge := ChunkTree.get (.one 380 Gauges.chunk00380)
  start := ChunkTree.get (.fork 140 (.fork 138 (.fork 137 (.fork 136 (.one 136 OutputStarts.chunk00136) (.one 137
    OutputStarts.chunk00137)) (.one 138 OutputStarts.chunk00138)) (.fork 139 (.one 139 OutputStarts.chunk00139)
    (.one 140 OutputStarts.chunk00140))) (.fork 143 (.fork 142 (.fork 141 (.one 141 OutputStarts.chunk00141)
    (.one 142 OutputStarts.chunk00142)) (.one 143 OutputStarts.chunk00143)) (.fork 144 (.one 144
    OutputStarts.chunk00144) (.one 190 OutputStarts.chunk00190))))
  out := ChunkTree.get (.fork 13576 (.fork 13417 (.fork 13338 (.fork 13306 (.fork 13287 (.fork 13279 (.fork 13273
    (.fork 13270 (.fork 13267 (.one 13267 Outputs.chunk13267) (.one 13270 Outputs.chunk13270)) (.fork 13272
    (.one 13272 Outputs.chunk13272) (.one 13273 Outputs.chunk13273))) (.fork 13277 (.fork 13276 (.one 13276
    Outputs.chunk13276) (.one 13277 Outputs.chunk13277)) (.one 13279 Outputs.chunk13279))) (.fork 13283 (.fork 13282
    (.fork 13280 (.one 13280 Outputs.chunk13280) (.one 13282 Outputs.chunk13282)) (.one 13283 Outputs.chunk13283))
    (.fork 13285 (.fork 13284 (.one 13284 Outputs.chunk13284) (.one 13285 Outputs.chunk13285)) (.one 13287
    Outputs.chunk13287)))) (.fork 13298 (.fork 13293 (.fork 13291 (.fork 13290 (.one 13290 Outputs.chunk13290)
    (.one 13291 Outputs.chunk13291)) (.one 13293 Outputs.chunk13293)) (.fork 13297 (.fork 13295 (.one 13295
    Outputs.chunk13295) (.one 13297 Outputs.chunk13297)) (.one 13298 Outputs.chunk13298))) (.fork 13301 (.fork 13300
    (.fork 13299 (.one 13299 Outputs.chunk13299) (.one 13300 Outputs.chunk13300)) (.one 13301 Outputs.chunk13301))
    (.fork 13304 (.fork 13302 (.one 13302 Outputs.chunk13302) (.one 13304 Outputs.chunk13304)) (.one 13306
    Outputs.chunk13306))))) (.fork 13324 (.fork 13314 (.fork 13311 (.fork 13309 (.fork 13308 (.one 13308
    Outputs.chunk13308) (.one 13309 Outputs.chunk13309)) (.fork 13310 (.one 13310 Outputs.chunk13310) (.one 13311
    Outputs.chunk13311))) (.fork 13313 (.fork 13312 (.one 13312 Outputs.chunk13312) (.one 13313 Outputs.chunk13313))
    (.one 13314 Outputs.chunk13314))) (.fork 13320 (.fork 13318 (.fork 13317 (.one 13317 Outputs.chunk13317)
    (.one 13318 Outputs.chunk13318)) (.one 13320 Outputs.chunk13320)) (.fork 13323 (.fork 13321 (.one 13321
    Outputs.chunk13321) (.one 13323 Outputs.chunk13323)) (.one 13324 Outputs.chunk13324)))) (.fork 13330 (.fork 13327
    (.fork 13326 (.fork 13325 (.one 13325 Outputs.chunk13325) (.one 13326 Outputs.chunk13326)) (.one 13327
    Outputs.chunk13327)) (.fork 13329 (.fork 13328 (.one 13328 Outputs.chunk13328) (.one 13329 Outputs.chunk13329))
    (.one 13330 Outputs.chunk13330))) (.fork 13334 (.fork 13333 (.fork 13331 (.one 13331 Outputs.chunk13331)
    (.one 13333 Outputs.chunk13333)) (.one 13334 Outputs.chunk13334)) (.fork 13337 (.fork 13336 (.one 13336
    Outputs.chunk13336) (.one 13337 Outputs.chunk13337)) (.one 13338 Outputs.chunk13338)))))) (.fork 13373
    (.fork 13358 (.fork 13350 (.fork 13343 (.fork 13340 (.fork 13339 (.one 13339 Outputs.chunk13339) (.one 13340
    Outputs.chunk13340)) (.fork 13342 (.one 13342 Outputs.chunk13342) (.one 13343 Outputs.chunk13343))) (.fork 13347
    (.fork 13345 (.one 13345 Outputs.chunk13345) (.one 13347 Outputs.chunk13347)) (.one 13350 Outputs.chunk13350)))
    (.fork 13354 (.fork 13353 (.fork 13351 (.one 13351 Outputs.chunk13351) (.one 13353 Outputs.chunk13353))
    (.one 13354 Outputs.chunk13354)) (.fork 13357 (.fork 13355 (.one 13355 Outputs.chunk13355) (.one 13357
    Outputs.chunk13357)) (.one 13358 Outputs.chunk13358)))) (.fork 13365 (.fork 13362 (.fork 13361 (.fork 13360
    (.one 13360 Outputs.chunk13360) (.one 13361 Outputs.chunk13361)) (.one 13362 Outputs.chunk13362)) (.fork 13364
    (.fork 13363 (.one 13363 Outputs.chunk13363) (.one 13364 Outputs.chunk13364)) (.one 13365 Outputs.chunk13365)))
    (.fork 13369 (.fork 13368 (.fork 13367 (.one 13367 Outputs.chunk13367) (.one 13368 Outputs.chunk13368))
    (.one 13369 Outputs.chunk13369)) (.fork 13371 (.fork 13370 (.one 13370 Outputs.chunk13370) (.one 13371
    Outputs.chunk13371)) (.one 13373 Outputs.chunk13373))))) (.fork 13394 (.fork 13386 (.fork 13381 (.fork 13376
    (.fork 13374 (.one 13374 Outputs.chunk13374) (.one 13376 Outputs.chunk13376)) (.fork 13378 (.one 13378
    Outputs.chunk13378) (.one 13381 Outputs.chunk13381))) (.fork 13385 (.fork 13382 (.one 13382 Outputs.chunk13382)
    (.one 13385 Outputs.chunk13385)) (.one 13386 Outputs.chunk13386))) (.fork 13390 (.fork 13388 (.fork 13387
    (.one 13387 Outputs.chunk13387) (.one 13388 Outputs.chunk13388)) (.one 13390 Outputs.chunk13390)) (.fork 13392
    (.fork 13391 (.one 13391 Outputs.chunk13391) (.one 13392 Outputs.chunk13392)) (.one 13394 Outputs.chunk13394))))
    (.fork 13405 (.fork 13399 (.fork 13397 (.fork 13396 (.one 13396 Outputs.chunk13396) (.one 13397
    Outputs.chunk13397)) (.one 13399 Outputs.chunk13399)) (.fork 13404 (.fork 13401 (.one 13401 Outputs.chunk13401)
    (.one 13404 Outputs.chunk13404)) (.one 13405 Outputs.chunk13405))) (.fork 13410 (.fork 13408 (.fork 13406
    (.one 13406 Outputs.chunk13406) (.one 13408 Outputs.chunk13408)) (.one 13410 Outputs.chunk13410)) (.fork 13415
    (.fork 13412 (.one 13412 Outputs.chunk13412) (.one 13415 Outputs.chunk13415)) (.one 13417
    Outputs.chunk13417))))))) (.fork 13497 (.fork 13458 (.fork 13442 (.fork 13431 (.fork 13424 (.fork 13422
    (.fork 13419 (.one 13419 Outputs.chunk13419) (.one 13422 Outputs.chunk13422)) (.fork 13423 (.one 13423
    Outputs.chunk13423) (.one 13424 Outputs.chunk13424))) (.fork 13429 (.fork 13428 (.one 13428 Outputs.chunk13428)
    (.one 13429 Outputs.chunk13429)) (.one 13431 Outputs.chunk13431))) (.fork 13436 (.fork 13433 (.fork 13432
    (.one 13432 Outputs.chunk13432) (.one 13433 Outputs.chunk13433)) (.one 13436 Outputs.chunk13436)) (.fork 13441
    (.fork 13437 (.one 13437 Outputs.chunk13437) (.one 13441 Outputs.chunk13441)) (.one 13442 Outputs.chunk13442))))
    (.fork 13450 (.fork 13447 (.fork 13446 (.fork 13444 (.one 13444 Outputs.chunk13444) (.one 13446
    Outputs.chunk13446)) (.one 13447 Outputs.chunk13447)) (.fork 13449 (.fork 13448 (.one 13448 Outputs.chunk13448)
    (.one 13449 Outputs.chunk13449)) (.one 13450 Outputs.chunk13450))) (.fork 13454 (.fork 13453 (.fork 13451
    (.one 13451 Outputs.chunk13451) (.one 13453 Outputs.chunk13453)) (.one 13454 Outputs.chunk13454)) (.fork 13457
    (.fork 13455 (.one 13455 Outputs.chunk13455) (.one 13457 Outputs.chunk13457)) (.one 13458 Outputs.chunk13458)))))
    (.fork 13479 (.fork 13469 (.fork 13464 (.fork 13461 (.fork 13460 (.one 13460 Outputs.chunk13460) (.one 13461
    Outputs.chunk13461)) (.fork 13463 (.one 13463 Outputs.chunk13463) (.one 13464 Outputs.chunk13464))) (.fork 13467
    (.fork 13466 (.one 13466 Outputs.chunk13466) (.one 13467 Outputs.chunk13467)) (.one 13469 Outputs.chunk13469)))
    (.fork 13475 (.fork 13474 (.fork 13471 (.one 13471 Outputs.chunk13471) (.one 13474 Outputs.chunk13474))
    (.one 13475 Outputs.chunk13475)) (.fork 13478 (.fork 13477 (.one 13477 Outputs.chunk13477) (.one 13478
    Outputs.chunk13478)) (.one 13479 Outputs.chunk13479)))) (.fork 13488 (.fork 13484 (.fork 13482 (.fork 13481
    (.one 13481 Outputs.chunk13481) (.one 13482 Outputs.chunk13482)) (.one 13484 Outputs.chunk13484)) (.fork 13487
    (.fork 13485 (.one 13485 Outputs.chunk13485) (.one 13487 Outputs.chunk13487)) (.one 13488 Outputs.chunk13488)))
    (.fork 13493 (.fork 13491 (.fork 13489 (.one 13489 Outputs.chunk13489) (.one 13491 Outputs.chunk13491))
    (.one 13493 Outputs.chunk13493)) (.fork 13495 (.fork 13494 (.one 13494 Outputs.chunk13494) (.one 13495
    Outputs.chunk13495)) (.one 13497 Outputs.chunk13497)))))) (.fork 13534 (.fork 13517 (.fork 13509 (.fork 13505
    (.fork 13500 (.fork 13498 (.one 13498 Outputs.chunk13498) (.one 13500 Outputs.chunk13500)) (.fork 13502
    (.one 13502 Outputs.chunk13502) (.one 13505 Outputs.chunk13505))) (.fork 13508 (.fork 13506 (.one 13506
    Outputs.chunk13506) (.one 13508 Outputs.chunk13508)) (.one 13509 Outputs.chunk13509))) (.fork 13514 (.fork 13512
    (.fork 13511 (.one 13511 Outputs.chunk13511) (.one 13512 Outputs.chunk13512)) (.one 13514 Outputs.chunk13514))
    (.fork 13516 (.fork 13515 (.one 13515 Outputs.chunk13515) (.one 13516 Outputs.chunk13516)) (.one 13517
    Outputs.chunk13517)))) (.fork 13528 (.fork 13521 (.fork 13520 (.fork 13518 (.one 13518 Outputs.chunk13518)
    (.one 13520 Outputs.chunk13520)) (.one 13521 Outputs.chunk13521)) (.fork 13525 (.fork 13523 (.one 13523
    Outputs.chunk13523) (.one 13525 Outputs.chunk13525)) (.one 13528 Outputs.chunk13528))) (.fork 13531 (.fork 13530
    (.fork 13529 (.one 13529 Outputs.chunk13529) (.one 13530 Outputs.chunk13530)) (.one 13531 Outputs.chunk13531))
    (.fork 13533 (.fork 13532 (.one 13532 Outputs.chunk13532) (.one 13533 Outputs.chunk13533)) (.one 13534
    Outputs.chunk13534))))) (.fork 13560 (.fork 13552 (.fork 13543 (.fork 13539 (.fork 13536 (.one 13536
    Outputs.chunk13536) (.one 13539 Outputs.chunk13539)) (.fork 13541 (.one 13541 Outputs.chunk13541) (.one 13543
    Outputs.chunk13543))) (.fork 13548 (.fork 13546 (.one 13546 Outputs.chunk13546) (.one 13548 Outputs.chunk13548))
    (.one 13552 Outputs.chunk13552))) (.fork 13555 (.fork 13554 (.fork 13553 (.one 13553 Outputs.chunk13553)
    (.one 13554 Outputs.chunk13554)) (.one 13555 Outputs.chunk13555)) (.fork 13557 (.fork 13556 (.one 13556
    Outputs.chunk13556) (.one 13557 Outputs.chunk13557)) (.one 13560 Outputs.chunk13560)))) (.fork 13568 (.fork 13564
    (.fork 13562 (.fork 13561 (.one 13561 Outputs.chunk13561) (.one 13562 Outputs.chunk13562)) (.one 13564
    Outputs.chunk13564)) (.fork 13567 (.fork 13565 (.one 13565 Outputs.chunk13565) (.one 13567 Outputs.chunk13567))
    (.one 13568 Outputs.chunk13568))) (.fork 13572 (.fork 13571 (.fork 13570 (.one 13570 Outputs.chunk13570)
    (.one 13571 Outputs.chunk13571)) (.one 13572 Outputs.chunk13572)) (.fork 13575 (.fork 13574 (.one 13574
    Outputs.chunk13574) (.one 13575 Outputs.chunk13575)) (.one 13576 Outputs.chunk13576)))))))) (.fork 13750
    (.fork 13657 (.fork 13614 (.fork 13597 (.fork 13588 (.fork 13581 (.fork 13578 (.fork 13577 (.one 13577
    Outputs.chunk13577) (.one 13578 Outputs.chunk13578)) (.fork 13580 (.one 13580 Outputs.chunk13580) (.one 13581
    Outputs.chunk13581))) (.fork 13585 (.fork 13583 (.one 13583 Outputs.chunk13583) (.one 13585 Outputs.chunk13585))
    (.one 13588 Outputs.chunk13588))) (.fork 13592 (.fork 13591 (.fork 13589 (.one 13589 Outputs.chunk13589)
    (.one 13591 Outputs.chunk13591)) (.one 13592 Outputs.chunk13592)) (.fork 13595 (.fork 13594 (.one 13594
    Outputs.chunk13594) (.one 13595 Outputs.chunk13595)) (.one 13597 Outputs.chunk13597)))) (.fork 13604 (.fork 13600
    (.fork 13599 (.fork 13598 (.one 13598 Outputs.chunk13598) (.one 13599 Outputs.chunk13599)) (.one 13600
    Outputs.chunk13600)) (.fork 13603 (.fork 13601 (.one 13601 Outputs.chunk13601) (.one 13603 Outputs.chunk13603))
    (.one 13604 Outputs.chunk13604))) (.fork 13611 (.fork 13608 (.fork 13606 (.one 13606 Outputs.chunk13606)
    (.one 13608 Outputs.chunk13608)) (.one 13611 Outputs.chunk13611)) (.fork 13613 (.fork 13612 (.one 13612
    Outputs.chunk13612) (.one 13613 Outputs.chunk13613)) (.one 13614 Outputs.chunk13614))))) (.fork 13638
    (.fork 13629 (.fork 13622 (.fork 13617 (.fork 13615 (.one 13615 Outputs.chunk13615) (.one 13617
    Outputs.chunk13617)) (.fork 13619 (.one 13619 Outputs.chunk13619) (.one 13622 Outputs.chunk13622))) (.fork 13626
    (.fork 13624 (.one 13624 Outputs.chunk13624) (.one 13626 Outputs.chunk13626)) (.one 13629 Outputs.chunk13629)))
    (.fork 13635 (.fork 13631 (.fork 13630 (.one 13630 Outputs.chunk13630) (.one 13631 Outputs.chunk13631))
    (.one 13635 Outputs.chunk13635)) (.fork 13637 (.fork 13636 (.one 13636 Outputs.chunk13636) (.one 13637
    Outputs.chunk13637)) (.one 13638 Outputs.chunk13638)))) (.fork 13646 (.fork 13643 (.fork 13640 (.fork 13639
    (.one 13639 Outputs.chunk13639) (.one 13640 Outputs.chunk13640)) (.one 13643 Outputs.chunk13643)) (.fork 13645
    (.fork 13644 (.one 13644 Outputs.chunk13644) (.one 13645 Outputs.chunk13645)) (.one 13646 Outputs.chunk13646)))
    (.fork 13650 (.fork 13648 (.fork 13647 (.one 13647 Outputs.chunk13647) (.one 13648 Outputs.chunk13648))
    (.one 13650 Outputs.chunk13650)) (.fork 13655 (.fork 13653 (.one 13653 Outputs.chunk13653) (.one 13655
    Outputs.chunk13655)) (.one 13657 Outputs.chunk13657)))))) (.fork 13716 (.fork 13683 (.fork 13670 (.fork 13665
    (.fork 13662 (.fork 13659 (.one 13659 Outputs.chunk13659) (.one 13662 Outputs.chunk13662)) (.fork 13664
    (.one 13664 Outputs.chunk13664) (.one 13665 Outputs.chunk13665))) (.fork 13668 (.fork 13666 (.one 13666
    Outputs.chunk13666) (.one 13668 Outputs.chunk13668)) (.one 13670 Outputs.chunk13670))) (.fork 13679 (.fork 13677
    (.fork 13675 (.one 13675 Outputs.chunk13675) (.one 13677 Outputs.chunk13677)) (.one 13679 Outputs.chunk13679))
    (.fork 13681 (.fork 13680 (.one 13680 Outputs.chunk13680) (.one 13681 Outputs.chunk13681)) (.one 13683
    Outputs.chunk13683)))) (.fork 13698 (.fork 13690 (.fork 13687 (.fork 13685 (.one 13685 Outputs.chunk13685)
    (.one 13687 Outputs.chunk13687)) (.one 13690 Outputs.chunk13690)) (.fork 13696 (.fork 13692 (.one 13692
    Outputs.chunk13692) (.one 13696 Outputs.chunk13696)) (.one 13698 Outputs.chunk13698))) (.fork 13705 (.fork 13703
    (.fork 13700 (.one 13700 Outputs.chunk13700) (.one 13703 Outputs.chunk13703)) (.one 13705 Outputs.chunk13705))
    (.fork 13715 (.fork 13714 (.one 13714 Outputs.chunk13714) (.one 13715 Outputs.chunk13715)) (.one 13716
    Outputs.chunk13716))))) (.fork 13735 (.fork 13724 (.fork 13720 (.fork 13718 (.fork 13717 (.one 13717
    Outputs.chunk13717) (.one 13718 Outputs.chunk13718)) (.fork 13719 (.one 13719 Outputs.chunk13719) (.one 13720
    Outputs.chunk13720))) (.fork 13723 (.fork 13722 (.one 13722 Outputs.chunk13722) (.one 13723 Outputs.chunk13723))
    (.one 13724 Outputs.chunk13724))) (.fork 13728 (.fork 13727 (.fork 13726 (.one 13726 Outputs.chunk13726)
    (.one 13727 Outputs.chunk13727)) (.one 13728 Outputs.chunk13728)) (.fork 13731 (.fork 13730 (.one 13730
    Outputs.chunk13730) (.one 13731 Outputs.chunk13731)) (.one 13735 Outputs.chunk13735)))) (.fork 13742 (.fork 13738
    (.fork 13737 (.fork 13736 (.one 13736 Outputs.chunk13736) (.one 13737 Outputs.chunk13737)) (.one 13738
    Outputs.chunk13738)) (.fork 13740 (.fork 13739 (.one 13739 Outputs.chunk13739) (.one 13740 Outputs.chunk13740))
    (.one 13742 Outputs.chunk13742))) (.fork 13746 (.fork 13745 (.fork 13744 (.one 13744 Outputs.chunk13744)
    (.one 13745 Outputs.chunk13745)) (.one 13746 Outputs.chunk13746)) (.fork 13749 (.fork 13748 (.one 13748
    Outputs.chunk13748) (.one 13749 Outputs.chunk13749)) (.one 13750 Outputs.chunk13750))))))) (.fork 16218
    (.fork 13787 (.fork 13769 (.fork 13761 (.fork 13756 (.fork 13754 (.fork 13752 (.one 13752 Outputs.chunk13752)
    (.one 13754 Outputs.chunk13754)) (.fork 13755 (.one 13755 Outputs.chunk13755) (.one 13756 Outputs.chunk13756)))
    (.fork 13759 (.fork 13757 (.one 13757 Outputs.chunk13757) (.one 13759 Outputs.chunk13759)) (.one 13761
    Outputs.chunk13761))) (.fork 13765 (.fork 13763 (.fork 13762 (.one 13762 Outputs.chunk13762) (.one 13763
    Outputs.chunk13763)) (.one 13765 Outputs.chunk13765)) (.fork 13768 (.fork 13767 (.one 13767 Outputs.chunk13767)
    (.one 13768 Outputs.chunk13768)) (.one 13769 Outputs.chunk13769)))) (.fork 13779 (.fork 13775 (.fork 13773
    (.fork 13770 (.one 13770 Outputs.chunk13770) (.one 13773 Outputs.chunk13773)) (.one 13775 Outputs.chunk13775))
    (.fork 13778 (.fork 13776 (.one 13776 Outputs.chunk13776) (.one 13778 Outputs.chunk13778)) (.one 13779
    Outputs.chunk13779))) (.fork 13783 (.fork 13781 (.fork 13780 (.one 13780 Outputs.chunk13780) (.one 13781
    Outputs.chunk13781)) (.one 13783 Outputs.chunk13783)) (.fork 13786 (.fork 13785 (.one 13785 Outputs.chunk13785)
    (.one 13786 Outputs.chunk13786)) (.one 13787 Outputs.chunk13787))))) (.fork 13804 (.fork 13795 (.fork 13792
    (.fork 13789 (.fork 13788 (.one 13788 Outputs.chunk13788) (.one 13789 Outputs.chunk13789)) (.fork 13791
    (.one 13791 Outputs.chunk13791) (.one 13792 Outputs.chunk13792))) (.fork 13794 (.fork 13793 (.one 13793
    Outputs.chunk13793) (.one 13794 Outputs.chunk13794)) (.one 13795 Outputs.chunk13795))) (.fork 13798 (.fork 13797
    (.fork 13796 (.one 13796 Outputs.chunk13796) (.one 13797 Outputs.chunk13797)) (.one 13798 Outputs.chunk13798))
    (.fork 13802 (.fork 13800 (.one 13800 Outputs.chunk13800) (.one 13802 Outputs.chunk13802)) (.one 13804
    Outputs.chunk13804)))) (.fork 16212 (.fork 13807 (.fork 13806 (.fork 13805 (.one 13805 Outputs.chunk13805)
    (.one 13806 Outputs.chunk13806)) (.one 13807 Outputs.chunk13807)) (.fork 13809 (.fork 13808 (.one 13808
    Outputs.chunk13808) (.one 13809 Outputs.chunk13809)) (.one 16212 Outputs.chunk16212))) (.fork 16215 (.fork 16214
    (.fork 16213 (.one 16213 Outputs.chunk16213) (.one 16214 Outputs.chunk16214)) (.one 16215 Outputs.chunk16215))
    (.fork 16217 (.fork 16216 (.one 16216 Outputs.chunk16216) (.one 16217 Outputs.chunk16217)) (.one 16218
    Outputs.chunk16218)))))) (.fork 16243 (.fork 16231 (.fork 16225 (.fork 16222 (.fork 16220 (.fork 16219
    (.one 16219 Outputs.chunk16219) (.one 16220 Outputs.chunk16220)) (.fork 16221 (.one 16221 Outputs.chunk16221)
    (.one 16222 Outputs.chunk16222))) (.fork 16224 (.fork 16223 (.one 16223 Outputs.chunk16223) (.one 16224
    Outputs.chunk16224)) (.one 16225 Outputs.chunk16225))) (.fork 16228 (.fork 16227 (.fork 16226 (.one 16226
    Outputs.chunk16226) (.one 16227 Outputs.chunk16227)) (.one 16228 Outputs.chunk16228)) (.fork 16230 (.fork 16229
    (.one 16229 Outputs.chunk16229) (.one 16230 Outputs.chunk16230)) (.one 16231 Outputs.chunk16231)))) (.fork 16237
    (.fork 16234 (.fork 16233 (.fork 16232 (.one 16232 Outputs.chunk16232) (.one 16233 Outputs.chunk16233))
    (.one 16234 Outputs.chunk16234)) (.fork 16236 (.fork 16235 (.one 16235 Outputs.chunk16235) (.one 16236
    Outputs.chunk16236)) (.one 16237 Outputs.chunk16237))) (.fork 16240 (.fork 16239 (.fork 16238 (.one 16238
    Outputs.chunk16238) (.one 16239 Outputs.chunk16239)) (.one 16240 Outputs.chunk16240)) (.fork 16242 (.fork 16241
    (.one 16241 Outputs.chunk16241) (.one 16242 Outputs.chunk16242)) (.one 16243 Outputs.chunk16243))))) (.fork 16255
    (.fork 16249 (.fork 16246 (.fork 16245 (.fork 16244 (.one 16244 Outputs.chunk16244) (.one 16245
    Outputs.chunk16245)) (.one 16246 Outputs.chunk16246)) (.fork 16248 (.fork 16247 (.one 16247 Outputs.chunk16247)
    (.one 16248 Outputs.chunk16248)) (.one 16249 Outputs.chunk16249))) (.fork 16252 (.fork 16251 (.fork 16250
    (.one 16250 Outputs.chunk16250) (.one 16251 Outputs.chunk16251)) (.one 16252 Outputs.chunk16252)) (.fork 16254
    (.fork 16253 (.one 16253 Outputs.chunk16253) (.one 16254 Outputs.chunk16254)) (.one 16255 Outputs.chunk16255))))
    (.fork 16261 (.fork 16258 (.fork 16257 (.fork 16256 (.one 16256 Outputs.chunk16256) (.one 16257
    Outputs.chunk16257)) (.one 16258 Outputs.chunk16258)) (.fork 16260 (.fork 16259 (.one 16259 Outputs.chunk16259)
    (.one 16260 Outputs.chunk16260)) (.one 16261 Outputs.chunk16261))) (.fork 16264 (.fork 16263 (.fork 16262
    (.one 16262 Outputs.chunk16262) (.one 16263 Outputs.chunk16263)) (.one 16264 Outputs.chunk16264)) (.fork 16266
    (.fork 16265 (.one 16265 Outputs.chunk16265) (.one 16266 Outputs.chunk16266)) (.one 16267
    Outputs.chunk16267)))))))))
  cstart := ChunkTree.get (.fork 138 (.fork 137 (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 137
    CopyStarts.chunk00137)) (.one 138 CopyStarts.chunk00138)) (.fork 139 (.one 139 CopyStarts.chunk00139) (.one 190
    CopyStarts.chunk00190)))
  copy := ChunkTree.get (.fork 903 (.fork 900 (.fork 899 (.one 899 Copies.chunk00899) (.one 900 Copies.chunk00900))
    (.fork 901 (.one 901 Copies.chunk00901) (.one 903 Copies.chunk00903))) (.fork 915 (.fork 909 (.one 909
    Copies.chunk00909) (.one 915 Copies.chunk00915)) (.one 916 Copies.chunk00916)))
  label := ChunkTree.get (.fork 91 (.fork 84 (.fork 81 (.fork 79 (.fork 78 (.one 78 Labels.chunk00078) (.one 79
    Labels.chunk00079)) (.fork 80 (.one 80 Labels.chunk00080) (.one 81 Labels.chunk00081))) (.fork 83 (.fork 82
    (.one 82 Labels.chunk00082) (.one 83 Labels.chunk00083)) (.one 84 Labels.chunk00084))) (.fork 88 (.fork 86
    (.fork 85 (.one 85 Labels.chunk00085) (.one 86 Labels.chunk00086)) (.fork 87 (.one 87 Labels.chunk00087) (.one 88
    Labels.chunk00088))) (.fork 90 (.fork 89 (.one 89 Labels.chunk00089) (.one 90 Labels.chunk00090)) (.one 91
    Labels.chunk00091)))) (.fork 98 (.fork 95 (.fork 93 (.fork 92 (.one 92 Labels.chunk00092) (.one 93
    Labels.chunk00093)) (.fork 94 (.one 94 Labels.chunk00094) (.one 95 Labels.chunk00095))) (.fork 97 (.fork 96
    (.one 96 Labels.chunk00096) (.one 97 Labels.chunk00097)) (.one 98 Labels.chunk00098))) (.fork 101 (.fork 100
    (.fork 99 (.one 99 Labels.chunk00099) (.one 100 Labels.chunk00100)) (.one 101 Labels.chunk00101)) (.fork 103
    (.fork 102 (.one 102 Labels.chunk00102) (.one 103 Labels.chunk00103)) (.one 104 Labels.chunk00104)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 389120 to 389127. -/
theorem rows000 : run test 389120 8 = true := by decide +kernel
/-- Rows 389128 to 389135. -/
theorem rows001 : run test 389128 8 = true := by decide +kernel
/-- Rows 389136 to 389143. -/
theorem rows002 : run test 389136 8 = true := by decide +kernel
/-- Rows 389144 to 389151. -/
theorem rows003 : run test 389144 8 = true := by decide +kernel
/-- Rows 389152 to 389159. -/
theorem rows004 : run test 389152 8 = true := by decide +kernel
/-- Rows 389160 to 389167. -/
theorem rows005 : run test 389160 8 = true := by decide +kernel
/-- Rows 389168 to 389175. -/
theorem rows006 : run test 389168 8 = true := by decide +kernel
/-- Rows 389176 to 389183. -/
theorem rows007 : run test 389176 8 = true := by decide +kernel
/-- Rows 389184 to 389191. -/
theorem rows008 : run test 389184 8 = true := by decide +kernel
/-- Rows 389192 to 389199. -/
theorem rows009 : run test 389192 8 = true := by decide +kernel
/-- Rows 389200 to 389207. -/
theorem rows010 : run test 389200 8 = true := by decide +kernel
/-- Rows 389208 to 389215. -/
theorem rows011 : run test 389208 8 = true := by decide +kernel
/-- Rows 389216 to 389223. -/
theorem rows012 : run test 389216 8 = true := by decide +kernel
/-- Rows 389224 to 389231. -/
theorem rows013 : run test 389224 8 = true := by decide +kernel
/-- Rows 389232 to 389239. -/
theorem rows014 : run test 389232 8 = true := by decide +kernel
/-- Rows 389240 to 389247. -/
theorem rows015 : run test 389240 8 = true := by decide +kernel
/-- Rows 389248 to 389255. -/
theorem rows016 : run test 389248 8 = true := by decide +kernel
/-- Rows 389256 to 389263. -/
theorem rows017 : run test 389256 8 = true := by decide +kernel
/-- Rows 389264 to 389271. -/
theorem rows018 : run test 389264 8 = true := by decide +kernel
/-- Rows 389272 to 389279. -/
theorem rows019 : run test 389272 8 = true := by decide +kernel
/-- Rows 389280 to 389287. -/
theorem rows020 : run test 389280 8 = true := by decide +kernel
/-- Rows 389288 to 389295. -/
theorem rows021 : run test 389288 8 = true := by decide +kernel
/-- Rows 389296 to 389303. -/
theorem rows022 : run test 389296 8 = true := by decide +kernel
/-- Rows 389304 to 389311. -/
theorem rows023 : run test 389304 8 = true := by decide +kernel
/-- Rows 389312 to 389319. -/
theorem rows024 : run test 389312 8 = true := by decide +kernel
/-- Rows 389320 to 389327. -/
theorem rows025 : run test 389320 8 = true := by decide +kernel
/-- Rows 389328 to 389335. -/
theorem rows026 : run test 389328 8 = true := by decide +kernel
/-- Rows 389336 to 389343. -/
theorem rows027 : run test 389336 8 = true := by decide +kernel
/-- Rows 389344 to 389351. -/
theorem rows028 : run test 389344 8 = true := by decide +kernel
/-- Rows 389352 to 389359. -/
theorem rows029 : run test 389352 8 = true := by decide +kernel
/-- Rows 389360 to 389367. -/
theorem rows030 : run test 389360 8 = true := by decide +kernel
/-- Rows 389368 to 389375. -/
theorem rows031 : run test 389368 8 = true := by decide +kernel
/-- Rows 389376 to 389383. -/
theorem rows032 : run test 389376 8 = true := by decide +kernel
/-- Rows 389384 to 389391. -/
theorem rows033 : run test 389384 8 = true := by decide +kernel
/-- Rows 389392 to 389399. -/
theorem rows034 : run test 389392 8 = true := by decide +kernel
/-- Rows 389400 to 389407. -/
theorem rows035 : run test 389400 8 = true := by decide +kernel
/-- Rows 389408 to 389415. -/
theorem rows036 : run test 389408 8 = true := by decide +kernel
/-- Rows 389416 to 389423. -/
theorem rows037 : run test 389416 8 = true := by decide +kernel
/-- Rows 389424 to 389431. -/
theorem rows038 : run test 389424 8 = true := by decide +kernel
/-- Rows 389432 to 389439. -/
theorem rows039 : run test 389432 8 = true := by decide +kernel
/-- Rows 389440 to 389447. -/
theorem rows040 : run test 389440 8 = true := by decide +kernel
/-- Rows 389448 to 389455. -/
theorem rows041 : run test 389448 8 = true := by decide +kernel
/-- Rows 389456 to 389463. -/
theorem rows042 : run test 389456 8 = true := by decide +kernel
/-- Rows 389464 to 389471. -/
theorem rows043 : run test 389464 8 = true := by decide +kernel
/-- Rows 389472 to 389479. -/
theorem rows044 : run test 389472 8 = true := by decide +kernel
/-- Rows 389480 to 389487. -/
theorem rows045 : run test 389480 8 = true := by decide +kernel
/-- Rows 389488 to 389495. -/
theorem rows046 : run test 389488 8 = true := by decide +kernel
/-- Rows 389496 to 389503. -/
theorem rows047 : run test 389496 8 = true := by decide +kernel
/-- Rows 389504 to 389511. -/
theorem rows048 : run test 389504 8 = true := by decide +kernel
/-- Rows 389512 to 389519. -/
theorem rows049 : run test 389512 8 = true := by decide +kernel
/-- Rows 389520 to 389527. -/
theorem rows050 : run test 389520 8 = true := by decide +kernel
/-- Rows 389528 to 389535. -/
theorem rows051 : run test 389528 8 = true := by decide +kernel
/-- Rows 389536 to 389543. -/
theorem rows052 : run test 389536 8 = true := by decide +kernel
/-- Rows 389544 to 389551. -/
theorem rows053 : run test 389544 8 = true := by decide +kernel
/-- Rows 389552 to 389559. -/
theorem rows054 : run test 389552 8 = true := by decide +kernel
/-- Rows 389560 to 389567. -/
theorem rows055 : run test 389560 8 = true := by decide +kernel
/-- Rows 389568 to 389575. -/
theorem rows056 : run test 389568 8 = true := by decide +kernel
/-- Rows 389576 to 389583. -/
theorem rows057 : run test 389576 8 = true := by decide +kernel
/-- Rows 389584 to 389591. -/
theorem rows058 : run test 389584 8 = true := by decide +kernel
/-- Rows 389592 to 389599. -/
theorem rows059 : run test 389592 8 = true := by decide +kernel
/-- Rows 389600 to 389607. -/
theorem rows060 : run test 389600 8 = true := by decide +kernel
/-- Rows 389608 to 389615. -/
theorem rows061 : run test 389608 8 = true := by decide +kernel
/-- Rows 389616 to 389623. -/
theorem rows062 : run test 389616 8 = true := by decide +kernel
/-- Rows 389624 to 389631. -/
theorem rows063 : run test 389624 8 = true := by decide +kernel
/-- Rows 389632 to 389639. -/
theorem rows064 : run test 389632 8 = true := by decide +kernel
/-- Rows 389640 to 389647. -/
theorem rows065 : run test 389640 8 = true := by decide +kernel
/-- Rows 389648 to 389655. -/
theorem rows066 : run test 389648 8 = true := by decide +kernel
/-- Rows 389656 to 389663. -/
theorem rows067 : run test 389656 8 = true := by decide +kernel
/-- Rows 389664 to 389671. -/
theorem rows068 : run test 389664 8 = true := by decide +kernel
/-- Rows 389672 to 389679. -/
theorem rows069 : run test 389672 8 = true := by decide +kernel
/-- Rows 389680 to 389687. -/
theorem rows070 : run test 389680 8 = true := by decide +kernel
/-- Rows 389688 to 389695. -/
theorem rows071 : run test 389688 8 = true := by decide +kernel
/-- Rows 389696 to 389703. -/
theorem rows072 : run test 389696 8 = true := by decide +kernel
/-- Rows 389704 to 389711. -/
theorem rows073 : run test 389704 8 = true := by decide +kernel
/-- Rows 389712 to 389719. -/
theorem rows074 : run test 389712 8 = true := by decide +kernel
/-- Rows 389720 to 389727. -/
theorem rows075 : run test 389720 8 = true := by decide +kernel
/-- Rows 389728 to 389735. -/
theorem rows076 : run test 389728 8 = true := by decide +kernel
/-- Rows 389736 to 389743. -/
theorem rows077 : run test 389736 8 = true := by decide +kernel
/-- Rows 389744 to 389751. -/
theorem rows078 : run test 389744 8 = true := by decide +kernel
/-- Rows 389752 to 389759. -/
theorem rows079 : run test 389752 8 = true := by decide +kernel
/-- Rows 389760 to 389767. -/
theorem rows080 : run test 389760 8 = true := by decide +kernel
/-- Rows 389768 to 389775. -/
theorem rows081 : run test 389768 8 = true := by decide +kernel
/-- Rows 389776 to 389783. -/
theorem rows082 : run test 389776 8 = true := by decide +kernel
/-- Rows 389784 to 389791. -/
theorem rows083 : run test 389784 8 = true := by decide +kernel
/-- Rows 389792 to 389799. -/
theorem rows084 : run test 389792 8 = true := by decide +kernel
/-- Rows 389800 to 389807. -/
theorem rows085 : run test 389800 8 = true := by decide +kernel
/-- Rows 389808 to 389815. -/
theorem rows086 : run test 389808 8 = true := by decide +kernel
/-- Rows 389816 to 389823. -/
theorem rows087 : run test 389816 8 = true := by decide +kernel
/-- Rows 389824 to 389831. -/
theorem rows088 : run test 389824 8 = true := by decide +kernel
/-- Rows 389832 to 389839. -/
theorem rows089 : run test 389832 8 = true := by decide +kernel
/-- Rows 389840 to 389847. -/
theorem rows090 : run test 389840 8 = true := by decide +kernel
/-- Rows 389848 to 389855. -/
theorem rows091 : run test 389848 8 = true := by decide +kernel
/-- Rows 389856 to 389863. -/
theorem rows092 : run test 389856 8 = true := by decide +kernel
/-- Rows 389864 to 389871. -/
theorem rows093 : run test 389864 8 = true := by decide +kernel
/-- Rows 389872 to 389879. -/
theorem rows094 : run test 389872 8 = true := by decide +kernel
/-- Rows 389880 to 389887. -/
theorem rows095 : run test 389880 8 = true := by decide +kernel
/-- Rows 389888 to 389895. -/
theorem rows096 : run test 389888 8 = true := by decide +kernel
/-- Rows 389896 to 389903. -/
theorem rows097 : run test 389896 8 = true := by decide +kernel
/-- Rows 389904 to 389911. -/
theorem rows098 : run test 389904 8 = true := by decide +kernel
/-- Rows 389912 to 389919. -/
theorem rows099 : run test 389912 8 = true := by decide +kernel
/-- Rows 389920 to 389927. -/
theorem rows100 : run test 389920 8 = true := by decide +kernel
/-- Rows 389928 to 389935. -/
theorem rows101 : run test 389928 8 = true := by decide +kernel
/-- Rows 389936 to 389943. -/
theorem rows102 : run test 389936 8 = true := by decide +kernel
/-- Rows 389944 to 389951. -/
theorem rows103 : run test 389944 8 = true := by decide +kernel
/-- Rows 389952 to 389959. -/
theorem rows104 : run test 389952 8 = true := by decide +kernel
/-- Rows 389960 to 389967. -/
theorem rows105 : run test 389960 8 = true := by decide +kernel
/-- Rows 389968 to 389975. -/
theorem rows106 : run test 389968 8 = true := by decide +kernel
/-- Rows 389976 to 389983. -/
theorem rows107 : run test 389976 8 = true := by decide +kernel
/-- Rows 389984 to 389991. -/
theorem rows108 : run test 389984 8 = true := by decide +kernel
/-- Rows 389992 to 389999. -/
theorem rows109 : run test 389992 8 = true := by decide +kernel
/-- Rows 390000 to 390007. -/
theorem rows110 : run test 390000 8 = true := by decide +kernel
/-- Rows 390008 to 390015. -/
theorem rows111 : run test 390008 8 = true := by decide +kernel
/-- Rows 390016 to 390023. -/
theorem rows112 : run test 390016 8 = true := by decide +kernel
/-- Rows 390024 to 390031. -/
theorem rows113 : run test 390024 8 = true := by decide +kernel
/-- Rows 390032 to 390039. -/
theorem rows114 : run test 390032 8 = true := by decide +kernel
/-- Rows 390040 to 390047. -/
theorem rows115 : run test 390040 8 = true := by decide +kernel
/-- Rows 390048 to 390055. -/
theorem rows116 : run test 390048 8 = true := by decide +kernel
/-- Rows 390056 to 390063. -/
theorem rows117 : run test 390056 8 = true := by decide +kernel
/-- Rows 390064 to 390071. -/
theorem rows118 : run test 390064 8 = true := by decide +kernel
/-- Rows 390072 to 390079. -/
theorem rows119 : run test 390072 8 = true := by decide +kernel
/-- Rows 390080 to 390087. -/
theorem rows120 : run test 390080 8 = true := by decide +kernel
/-- Rows 390088 to 390095. -/
theorem rows121 : run test 390088 8 = true := by decide +kernel
/-- Rows 390096 to 390103. -/
theorem rows122 : run test 390096 8 = true := by decide +kernel
/-- Rows 390104 to 390111. -/
theorem rows123 : run test 390104 8 = true := by decide +kernel
/-- Rows 390112 to 390119. -/
theorem rows124 : run test 390112 8 = true := by decide +kernel
/-- Rows 390120 to 390127. -/
theorem rows125 : run test 390120 8 = true := by decide +kernel
/-- Rows 390128 to 390135. -/
theorem rows126 : run test 390128 8 = true := by decide +kernel
/-- Rows 390136 to 390143. -/
theorem rows127 : run test 390136 8 = true := by decide +kernel

/-- Rows 389120 to 389247 pass. -/
theorem upto0016 : Upto test 389120 128 :=
  Upto.nil (p := test) (a := 389120) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 389120 to 389375 pass. -/
theorem upto0032 : Upto test 389120 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 389120 to 389503 pass. -/
theorem upto0048 : Upto test 389120 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 389120 to 389631 pass. -/
theorem upto0064 : Upto test 389120 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 389120 to 389759 pass. -/
theorem upto0080 : Upto test 389120 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 389120 to 389887 pass. -/
theorem upto0096 : Upto test 389120 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 389120 to 390015 pass. -/
theorem upto0112 : Upto test 389120 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 389120 to 390143 pass. -/
theorem rows : Upto test 389120 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part380
