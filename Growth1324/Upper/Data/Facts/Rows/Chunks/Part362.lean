import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part184
import Growth1324.Upper.Data.Rows.Outputs.Part185
import Growth1324.Upper.Data.Rows.Outputs.Part186
import Growth1324.Upper.Data.Rows.Outputs.Part194
import Growth1324.Upper.Data.Rows.Outputs.Part195
import Growth1324.Upper.Data.Rows.Outputs.Part196
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201

/-! Rows 370688 to 371711 of the row test, window 362 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part362` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part362
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,
    1248,1249,1250,1251,1252,1253,1254,1255,1256,1258,1372,1373,1374,1375,1376,1377,1378,1426,1427,1428,1429,1447,
    1448,1449,1450,1451],[362],[154,155,156,157,171,172,178,180,181],[14367,14368,14369,14370,14371,14372,14374,14375,
    14376,14377,14378,14379,14380,14381,14383,14384,14385,14387,14389,14390,14391,14392,14396,14397,14398,14400,14402,
    14404,14405,14406,14408,14409,14410,14411,14412,14413,14414,14415,14416,14417,14419,14420,14421,14422,14423,14425,
    14427,14428,14430,14431,14432,14434,14435,14436,14437,14440,14441,14442,14443,14444,14445,14446,14447,14448,14449,
    14451,14452,14453,14454,14455,14456,14457,14458,14460,14462,14464,14466,14467,14468,14469,14473,14474,14475,14477,
    14479,14481,14482,14483,14484,14485,14486,14488,14489,14490,14491,14494,14495,14496,14497,14498,14499,14501,14502,
    14503,14504,14512,14513,14514,14515,15208,15209,15210,15211,15212,15213,15214,15215,15216,15217,15219,15220,15221,
    15222,15223,15224,15225,15226,15227,15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,
    15241,15242,15243,15244,15245,15246,15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15260,
    15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,15278,15279,
    15283,15284,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,15297,15585,15586,15587,15588,
    15589,15590,15591,15592,15593,15594,15595,15596,15597,15598,15599,15600,15601,15602,15603,15604,15605,15606,15708,
    15709,15710,15711,15712,15713,15714,15715,15716,15717,15718,15719,15720,15721,15722,15723,15724,15725,15726,15727,
    15728,15729,15730],[154,155,156,157,171,172,181],[1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1093,1094,
    1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1254 (.fork 1244 (.fork 1239 (.fork 1237 (.fork 1236 (.fork 1235 (.one 1235
    Edges.chunk01235) (.one 1236 Edges.chunk01236)) (.one 1237 Edges.chunk01237)) (.fork 1238 (.one 1238
    Edges.chunk01238) (.one 1239 Edges.chunk01239))) (.fork 1242 (.fork 1241 (.fork 1240 (.one 1240 Edges.chunk01240)
    (.one 1241 Edges.chunk01241)) (.one 1242 Edges.chunk01242)) (.fork 1243 (.one 1243 Edges.chunk01243) (.one 1244
    Edges.chunk01244)))) (.fork 1249 (.fork 1247 (.fork 1246 (.fork 1245 (.one 1245 Edges.chunk01245) (.one 1246
    Edges.chunk01246)) (.one 1247 Edges.chunk01247)) (.fork 1248 (.one 1248 Edges.chunk01248) (.one 1249
    Edges.chunk01249))) (.fork 1252 (.fork 1251 (.fork 1250 (.one 1250 Edges.chunk01250) (.one 1251
    Edges.chunk01251)) (.one 1252 Edges.chunk01252)) (.fork 1253 (.one 1253 Edges.chunk01253) (.one 1254
    Edges.chunk01254))))) (.fork 1378 (.fork 1373 (.fork 1258 (.fork 1256 (.fork 1255 (.one 1255 Edges.chunk01255)
    (.one 1256 Edges.chunk01256)) (.one 1258 Edges.chunk01258)) (.fork 1372 (.one 1372 Edges.chunk01372) (.one 1373
    Edges.chunk01373))) (.fork 1376 (.fork 1375 (.fork 1374 (.one 1374 Edges.chunk01374) (.one 1375
    Edges.chunk01375)) (.one 1376 Edges.chunk01376)) (.fork 1377 (.one 1377 Edges.chunk01377) (.one 1378
    Edges.chunk01378)))) (.fork 1447 (.fork 1428 (.fork 1427 (.fork 1426 (.one 1426 Edges.chunk01426) (.one 1427
    Edges.chunk01427)) (.one 1428 Edges.chunk01428)) (.fork 1429 (.one 1429 Edges.chunk01429) (.one 1447
    Edges.chunk01447))) (.fork 1449 (.fork 1448 (.one 1448 Edges.chunk01448) (.one 1449 Edges.chunk01449))
    (.fork 1450 (.one 1450 Edges.chunk01450) (.one 1451 Edges.chunk01451))))))
  gauge := ChunkTree.get (.one 362 Gauges.chunk00362)
  start := ChunkTree.get (.fork 171 (.fork 156 (.fork 155 (.fork 154 (.one 154 OutputStarts.chunk00154) (.one 155
    OutputStarts.chunk00155)) (.one 156 OutputStarts.chunk00156)) (.fork 157 (.one 157 OutputStarts.chunk00157)
    (.one 171 OutputStarts.chunk00171))) (.fork 178 (.fork 172 (.one 172 OutputStarts.chunk00172) (.one 178
    OutputStarts.chunk00178)) (.fork 180 (.one 180 OutputStarts.chunk00180) (.one 181 OutputStarts.chunk00181))))
  out := ChunkTree.get (.fork 15219 (.fork 14444 (.fork 14406 (.fork 14383 (.fork 14375 (.fork 14370 (.fork 14368
    (.fork 14367 (.one 14367 Outputs.chunk14367) (.one 14368 Outputs.chunk14368)) (.fork 14369 (.one 14369
    Outputs.chunk14369) (.one 14370 Outputs.chunk14370))) (.fork 14372 (.fork 14371 (.one 14371 Outputs.chunk14371)
    (.one 14372 Outputs.chunk14372)) (.fork 14374 (.one 14374 Outputs.chunk14374) (.one 14375 Outputs.chunk14375))))
    (.fork 14379 (.fork 14377 (.fork 14376 (.one 14376 Outputs.chunk14376) (.one 14377 Outputs.chunk14377))
    (.fork 14378 (.one 14378 Outputs.chunk14378) (.one 14379 Outputs.chunk14379))) (.fork 14381 (.fork 14380
    (.one 14380 Outputs.chunk14380) (.one 14381 Outputs.chunk14381)) (.one 14383 Outputs.chunk14383)))) (.fork 14396
    (.fork 14389 (.fork 14385 (.fork 14384 (.one 14384 Outputs.chunk14384) (.one 14385 Outputs.chunk14385))
    (.fork 14387 (.one 14387 Outputs.chunk14387) (.one 14389 Outputs.chunk14389))) (.fork 14391 (.fork 14390
    (.one 14390 Outputs.chunk14390) (.one 14391 Outputs.chunk14391)) (.fork 14392 (.one 14392 Outputs.chunk14392)
    (.one 14396 Outputs.chunk14396)))) (.fork 14402 (.fork 14398 (.fork 14397 (.one 14397 Outputs.chunk14397)
    (.one 14398 Outputs.chunk14398)) (.fork 14400 (.one 14400 Outputs.chunk14400) (.one 14402 Outputs.chunk14402)))
    (.fork 14405 (.fork 14404 (.one 14404 Outputs.chunk14404) (.one 14405 Outputs.chunk14405)) (.one 14406
    Outputs.chunk14406))))) (.fork 14423 (.fork 14415 (.fork 14411 (.fork 14409 (.fork 14408 (.one 14408
    Outputs.chunk14408) (.one 14409 Outputs.chunk14409)) (.fork 14410 (.one 14410 Outputs.chunk14410) (.one 14411
    Outputs.chunk14411))) (.fork 14413 (.fork 14412 (.one 14412 Outputs.chunk14412) (.one 14413 Outputs.chunk14413))
    (.fork 14414 (.one 14414 Outputs.chunk14414) (.one 14415 Outputs.chunk14415)))) (.fork 14420 (.fork 14417
    (.fork 14416 (.one 14416 Outputs.chunk14416) (.one 14417 Outputs.chunk14417)) (.fork 14419 (.one 14419
    Outputs.chunk14419) (.one 14420 Outputs.chunk14420))) (.fork 14422 (.fork 14421 (.one 14421 Outputs.chunk14421)
    (.one 14422 Outputs.chunk14422)) (.one 14423 Outputs.chunk14423)))) (.fork 14435 (.fork 14430 (.fork 14427
    (.fork 14425 (.one 14425 Outputs.chunk14425) (.one 14427 Outputs.chunk14427)) (.fork 14428 (.one 14428
    Outputs.chunk14428) (.one 14430 Outputs.chunk14430))) (.fork 14432 (.fork 14431 (.one 14431 Outputs.chunk14431)
    (.one 14432 Outputs.chunk14432)) (.fork 14434 (.one 14434 Outputs.chunk14434) (.one 14435 Outputs.chunk14435))))
    (.fork 14441 (.fork 14437 (.fork 14436 (.one 14436 Outputs.chunk14436) (.one 14437 Outputs.chunk14437))
    (.fork 14440 (.one 14440 Outputs.chunk14440) (.one 14441 Outputs.chunk14441))) (.fork 14443 (.fork 14442
    (.one 14442 Outputs.chunk14442) (.one 14443 Outputs.chunk14443)) (.one 14444 Outputs.chunk14444))))))
    (.fork 14485 (.fork 14462 (.fork 14453 (.fork 14448 (.fork 14446 (.fork 14445 (.one 14445 Outputs.chunk14445)
    (.one 14446 Outputs.chunk14446)) (.fork 14447 (.one 14447 Outputs.chunk14447) (.one 14448 Outputs.chunk14448)))
    (.fork 14451 (.fork 14449 (.one 14449 Outputs.chunk14449) (.one 14451 Outputs.chunk14451)) (.fork 14452
    (.one 14452 Outputs.chunk14452) (.one 14453 Outputs.chunk14453)))) (.fork 14457 (.fork 14455 (.fork 14454
    (.one 14454 Outputs.chunk14454) (.one 14455 Outputs.chunk14455)) (.fork 14456 (.one 14456 Outputs.chunk14456)
    (.one 14457 Outputs.chunk14457))) (.fork 14460 (.fork 14458 (.one 14458 Outputs.chunk14458) (.one 14460
    Outputs.chunk14460)) (.one 14462 Outputs.chunk14462)))) (.fork 14475 (.fork 14468 (.fork 14466 (.fork 14464
    (.one 14464 Outputs.chunk14464) (.one 14466 Outputs.chunk14466)) (.fork 14467 (.one 14467 Outputs.chunk14467)
    (.one 14468 Outputs.chunk14468))) (.fork 14473 (.fork 14469 (.one 14469 Outputs.chunk14469) (.one 14473
    Outputs.chunk14473)) (.fork 14474 (.one 14474 Outputs.chunk14474) (.one 14475 Outputs.chunk14475)))) (.fork 14482
    (.fork 14479 (.fork 14477 (.one 14477 Outputs.chunk14477) (.one 14479 Outputs.chunk14479)) (.fork 14481
    (.one 14481 Outputs.chunk14481) (.one 14482 Outputs.chunk14482))) (.fork 14484 (.fork 14483 (.one 14483
    Outputs.chunk14483) (.one 14484 Outputs.chunk14484)) (.one 14485 Outputs.chunk14485))))) (.fork 14504
    (.fork 14496 (.fork 14490 (.fork 14488 (.fork 14486 (.one 14486 Outputs.chunk14486) (.one 14488
    Outputs.chunk14488)) (.fork 14489 (.one 14489 Outputs.chunk14489) (.one 14490 Outputs.chunk14490))) (.fork 14494
    (.fork 14491 (.one 14491 Outputs.chunk14491) (.one 14494 Outputs.chunk14494)) (.fork 14495 (.one 14495
    Outputs.chunk14495) (.one 14496 Outputs.chunk14496)))) (.fork 14501 (.fork 14498 (.fork 14497 (.one 14497
    Outputs.chunk14497) (.one 14498 Outputs.chunk14498)) (.fork 14499 (.one 14499 Outputs.chunk14499) (.one 14501
    Outputs.chunk14501))) (.fork 14503 (.fork 14502 (.one 14502 Outputs.chunk14502) (.one 14503 Outputs.chunk14503))
    (.one 14504 Outputs.chunk14504)))) (.fork 15211 (.fork 14515 (.fork 14513 (.fork 14512 (.one 14512
    Outputs.chunk14512) (.one 14513 Outputs.chunk14513)) (.fork 14514 (.one 14514 Outputs.chunk14514) (.one 14515
    Outputs.chunk14515))) (.fork 15209 (.fork 15208 (.one 15208 Outputs.chunk15208) (.one 15209 Outputs.chunk15209))
    (.fork 15210 (.one 15210 Outputs.chunk15210) (.one 15211 Outputs.chunk15211)))) (.fork 15215 (.fork 15213
    (.fork 15212 (.one 15212 Outputs.chunk15212) (.one 15213 Outputs.chunk15213)) (.fork 15214 (.one 15214
    Outputs.chunk15214) (.one 15215 Outputs.chunk15215))) (.fork 15217 (.fork 15216 (.one 15216 Outputs.chunk15216)
    (.one 15217 Outputs.chunk15217)) (.one 15219 Outputs.chunk15219))))))) (.fork 15283 (.fork 15249 (.fork 15234
    (.fork 15227 (.fork 15223 (.fork 15221 (.fork 15220 (.one 15220 Outputs.chunk15220) (.one 15221
    Outputs.chunk15221)) (.fork 15222 (.one 15222 Outputs.chunk15222) (.one 15223 Outputs.chunk15223))) (.fork 15225
    (.fork 15224 (.one 15224 Outputs.chunk15224) (.one 15225 Outputs.chunk15225)) (.fork 15226 (.one 15226
    Outputs.chunk15226) (.one 15227 Outputs.chunk15227)))) (.fork 15231 (.fork 15229 (.fork 15228 (.one 15228
    Outputs.chunk15228) (.one 15229 Outputs.chunk15229)) (.fork 15230 (.one 15230 Outputs.chunk15230) (.one 15231
    Outputs.chunk15231))) (.fork 15233 (.fork 15232 (.one 15232 Outputs.chunk15232) (.one 15233 Outputs.chunk15233))
    (.one 15234 Outputs.chunk15234)))) (.fork 15242 (.fork 15238 (.fork 15236 (.fork 15235 (.one 15235
    Outputs.chunk15235) (.one 15236 Outputs.chunk15236)) (.fork 15237 (.one 15237 Outputs.chunk15237) (.one 15238
    Outputs.chunk15238))) (.fork 15240 (.fork 15239 (.one 15239 Outputs.chunk15239) (.one 15240 Outputs.chunk15240))
    (.fork 15241 (.one 15241 Outputs.chunk15241) (.one 15242 Outputs.chunk15242)))) (.fork 15246 (.fork 15244
    (.fork 15243 (.one 15243 Outputs.chunk15243) (.one 15244 Outputs.chunk15244)) (.fork 15245 (.one 15245
    Outputs.chunk15245) (.one 15246 Outputs.chunk15246))) (.fork 15248 (.fork 15247 (.one 15247 Outputs.chunk15247)
    (.one 15248 Outputs.chunk15248)) (.one 15249 Outputs.chunk15249))))) (.fork 15265 (.fork 15257 (.fork 15253
    (.fork 15251 (.fork 15250 (.one 15250 Outputs.chunk15250) (.one 15251 Outputs.chunk15251)) (.fork 15252
    (.one 15252 Outputs.chunk15252) (.one 15253 Outputs.chunk15253))) (.fork 15255 (.fork 15254 (.one 15254
    Outputs.chunk15254) (.one 15255 Outputs.chunk15255)) (.fork 15256 (.one 15256 Outputs.chunk15256) (.one 15257
    Outputs.chunk15257)))) (.fork 15262 (.fork 15260 (.fork 15258 (.one 15258 Outputs.chunk15258) (.one 15260
    Outputs.chunk15260)) (.fork 15261 (.one 15261 Outputs.chunk15261) (.one 15262 Outputs.chunk15262))) (.fork 15264
    (.fork 15263 (.one 15263 Outputs.chunk15263) (.one 15264 Outputs.chunk15264)) (.one 15265 Outputs.chunk15265))))
    (.fork 15273 (.fork 15269 (.fork 15267 (.fork 15266 (.one 15266 Outputs.chunk15266) (.one 15267
    Outputs.chunk15267)) (.fork 15268 (.one 15268 Outputs.chunk15268) (.one 15269 Outputs.chunk15269))) (.fork 15271
    (.fork 15270 (.one 15270 Outputs.chunk15270) (.one 15271 Outputs.chunk15271)) (.fork 15272 (.one 15272
    Outputs.chunk15272) (.one 15273 Outputs.chunk15273)))) (.fork 15277 (.fork 15275 (.fork 15274 (.one 15274
    Outputs.chunk15274) (.one 15275 Outputs.chunk15275)) (.fork 15276 (.one 15276 Outputs.chunk15276) (.one 15277
    Outputs.chunk15277))) (.fork 15279 (.fork 15278 (.one 15278 Outputs.chunk15278) (.one 15279 Outputs.chunk15279))
    (.one 15283 Outputs.chunk15283)))))) (.fork 15600 (.fork 15585 (.fork 15291 (.fork 15287 (.fork 15285
    (.fork 15284 (.one 15284 Outputs.chunk15284) (.one 15285 Outputs.chunk15285)) (.fork 15286 (.one 15286
    Outputs.chunk15286) (.one 15287 Outputs.chunk15287))) (.fork 15289 (.fork 15288 (.one 15288 Outputs.chunk15288)
    (.one 15289 Outputs.chunk15289)) (.fork 15290 (.one 15290 Outputs.chunk15290) (.one 15291 Outputs.chunk15291))))
    (.fork 15295 (.fork 15293 (.fork 15292 (.one 15292 Outputs.chunk15292) (.one 15293 Outputs.chunk15293))
    (.fork 15294 (.one 15294 Outputs.chunk15294) (.one 15295 Outputs.chunk15295))) (.fork 15297 (.fork 15296
    (.one 15296 Outputs.chunk15296) (.one 15297 Outputs.chunk15297)) (.one 15585 Outputs.chunk15585)))) (.fork 15593
    (.fork 15589 (.fork 15587 (.fork 15586 (.one 15586 Outputs.chunk15586) (.one 15587 Outputs.chunk15587))
    (.fork 15588 (.one 15588 Outputs.chunk15588) (.one 15589 Outputs.chunk15589))) (.fork 15591 (.fork 15590
    (.one 15590 Outputs.chunk15590) (.one 15591 Outputs.chunk15591)) (.fork 15592 (.one 15592 Outputs.chunk15592)
    (.one 15593 Outputs.chunk15593)))) (.fork 15597 (.fork 15595 (.fork 15594 (.one 15594 Outputs.chunk15594)
    (.one 15595 Outputs.chunk15595)) (.fork 15596 (.one 15596 Outputs.chunk15596) (.one 15597 Outputs.chunk15597)))
    (.fork 15599 (.fork 15598 (.one 15598 Outputs.chunk15598) (.one 15599 Outputs.chunk15599)) (.one 15600
    Outputs.chunk15600))))) (.fork 15716 (.fork 15709 (.fork 15604 (.fork 15602 (.fork 15601 (.one 15601
    Outputs.chunk15601) (.one 15602 Outputs.chunk15602)) (.fork 15603 (.one 15603 Outputs.chunk15603) (.one 15604
    Outputs.chunk15604))) (.fork 15606 (.fork 15605 (.one 15605 Outputs.chunk15605) (.one 15606 Outputs.chunk15606))
    (.fork 15708 (.one 15708 Outputs.chunk15708) (.one 15709 Outputs.chunk15709)))) (.fork 15713 (.fork 15711
    (.fork 15710 (.one 15710 Outputs.chunk15710) (.one 15711 Outputs.chunk15711)) (.fork 15712 (.one 15712
    Outputs.chunk15712) (.one 15713 Outputs.chunk15713))) (.fork 15715 (.fork 15714 (.one 15714 Outputs.chunk15714)
    (.one 15715 Outputs.chunk15715)) (.one 15716 Outputs.chunk15716)))) (.fork 15723 (.fork 15720 (.fork 15718
    (.fork 15717 (.one 15717 Outputs.chunk15717) (.one 15718 Outputs.chunk15718)) (.fork 15719 (.one 15719
    Outputs.chunk15719) (.one 15720 Outputs.chunk15720))) (.fork 15722 (.fork 15721 (.one 15721 Outputs.chunk15721)
    (.one 15722 Outputs.chunk15722)) (.one 15723 Outputs.chunk15723))) (.fork 15727 (.fork 15725 (.fork 15724
    (.one 15724 Outputs.chunk15724) (.one 15725 Outputs.chunk15725)) (.fork 15726 (.one 15726 Outputs.chunk15726)
    (.one 15727 Outputs.chunk15727))) (.fork 15729 (.fork 15728 (.one 15728 Outputs.chunk15728) (.one 15729
    Outputs.chunk15729)) (.one 15730 Outputs.chunk15730))))))))
  cstart := ChunkTree.get (.fork 157 (.fork 155 (.fork 154 (.one 154 CopyStarts.chunk00154) (.one 155
    CopyStarts.chunk00155)) (.fork 156 (.one 156 CopyStarts.chunk00156) (.one 157 CopyStarts.chunk00157))) (.fork 172
    (.fork 171 (.one 171 CopyStarts.chunk00171) (.one 172 CopyStarts.chunk00172)) (.one 181 CopyStarts.chunk00181)))
  copy := ChunkTree.get (.fork 1096 (.fork 1022 (.fork 1019 (.fork 1017 (.fork 1016 (.one 1016 Copies.chunk01016)
    (.one 1017 Copies.chunk01017)) (.fork 1018 (.one 1018 Copies.chunk01018) (.one 1019 Copies.chunk01019)))
    (.fork 1021 (.fork 1020 (.one 1020 Copies.chunk01020) (.one 1021 Copies.chunk01021)) (.one 1022
    Copies.chunk01022))) (.fork 1093 (.fork 1024 (.fork 1023 (.one 1023 Copies.chunk01023) (.one 1024
    Copies.chunk01024)) (.fork 1025 (.one 1025 Copies.chunk01025) (.one 1093 Copies.chunk01093))) (.fork 1095
    (.fork 1094 (.one 1094 Copies.chunk01094) (.one 1095 Copies.chunk01095)) (.one 1096 Copies.chunk01096))))
    (.fork 1103 (.fork 1100 (.fork 1098 (.fork 1097 (.one 1097 Copies.chunk01097) (.one 1098 Copies.chunk01098))
    (.fork 1099 (.one 1099 Copies.chunk01099) (.one 1100 Copies.chunk01100))) (.fork 1102 (.fork 1101 (.one 1101
    Copies.chunk01101) (.one 1102 Copies.chunk01102)) (.one 1103 Copies.chunk01103))) (.fork 1107 (.fork 1105
    (.fork 1104 (.one 1104 Copies.chunk01104) (.one 1105 Copies.chunk01105)) (.fork 1106 (.one 1106
    Copies.chunk01106) (.one 1107 Copies.chunk01107))) (.fork 1109 (.fork 1108 (.one 1108 Copies.chunk01108)
    (.one 1109 Copies.chunk01109)) (.one 1110 Copies.chunk01110)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 370688 to 370695. -/
theorem rows000 : run test 370688 8 = true := by decide +kernel
/-- Rows 370696 to 370703. -/
theorem rows001 : run test 370696 8 = true := by decide +kernel
/-- Rows 370704 to 370711. -/
theorem rows002 : run test 370704 8 = true := by decide +kernel
/-- Rows 370712 to 370719. -/
theorem rows003 : run test 370712 8 = true := by decide +kernel
/-- Rows 370720 to 370727. -/
theorem rows004 : run test 370720 8 = true := by decide +kernel
/-- Rows 370728 to 370735. -/
theorem rows005 : run test 370728 8 = true := by decide +kernel
/-- Rows 370736 to 370743. -/
theorem rows006 : run test 370736 8 = true := by decide +kernel
/-- Rows 370744 to 370751. -/
theorem rows007 : run test 370744 8 = true := by decide +kernel
/-- Rows 370752 to 370759. -/
theorem rows008 : run test 370752 8 = true := by decide +kernel
/-- Rows 370760 to 370767. -/
theorem rows009 : run test 370760 8 = true := by decide +kernel
/-- Rows 370768 to 370775. -/
theorem rows010 : run test 370768 8 = true := by decide +kernel
/-- Rows 370776 to 370783. -/
theorem rows011 : run test 370776 8 = true := by decide +kernel
/-- Rows 370784 to 370791. -/
theorem rows012 : run test 370784 8 = true := by decide +kernel
/-- Rows 370792 to 370799. -/
theorem rows013 : run test 370792 8 = true := by decide +kernel
/-- Rows 370800 to 370807. -/
theorem rows014 : run test 370800 8 = true := by decide +kernel
/-- Rows 370808 to 370815. -/
theorem rows015 : run test 370808 8 = true := by decide +kernel
/-- Rows 370816 to 370823. -/
theorem rows016 : run test 370816 8 = true := by decide +kernel
/-- Rows 370824 to 370831. -/
theorem rows017 : run test 370824 8 = true := by decide +kernel
/-- Rows 370832 to 370839. -/
theorem rows018 : run test 370832 8 = true := by decide +kernel
/-- Rows 370840 to 370847. -/
theorem rows019 : run test 370840 8 = true := by decide +kernel
/-- Rows 370848 to 370855. -/
theorem rows020 : run test 370848 8 = true := by decide +kernel
/-- Rows 370856 to 370863. -/
theorem rows021 : run test 370856 8 = true := by decide +kernel
/-- Rows 370864 to 370871. -/
theorem rows022 : run test 370864 8 = true := by decide +kernel
/-- Rows 370872 to 370879. -/
theorem rows023 : run test 370872 8 = true := by decide +kernel
/-- Rows 370880 to 370887. -/
theorem rows024 : run test 370880 8 = true := by decide +kernel
/-- Rows 370888 to 370895. -/
theorem rows025 : run test 370888 8 = true := by decide +kernel
/-- Rows 370896 to 370903. -/
theorem rows026 : run test 370896 8 = true := by decide +kernel
/-- Rows 370904 to 370911. -/
theorem rows027 : run test 370904 8 = true := by decide +kernel
/-- Rows 370912 to 370919. -/
theorem rows028 : run test 370912 8 = true := by decide +kernel
/-- Rows 370920 to 370927. -/
theorem rows029 : run test 370920 8 = true := by decide +kernel
/-- Rows 370928 to 370935. -/
theorem rows030 : run test 370928 8 = true := by decide +kernel
/-- Rows 370936 to 370943. -/
theorem rows031 : run test 370936 8 = true := by decide +kernel
/-- Rows 370944 to 370951. -/
theorem rows032 : run test 370944 8 = true := by decide +kernel
/-- Rows 370952 to 370959. -/
theorem rows033 : run test 370952 8 = true := by decide +kernel
/-- Rows 370960 to 370967. -/
theorem rows034 : run test 370960 8 = true := by decide +kernel
/-- Rows 370968 to 370975. -/
theorem rows035 : run test 370968 8 = true := by decide +kernel
/-- Rows 370976 to 370983. -/
theorem rows036 : run test 370976 8 = true := by decide +kernel
/-- Rows 370984 to 370991. -/
theorem rows037 : run test 370984 8 = true := by decide +kernel
/-- Rows 370992 to 370999. -/
theorem rows038 : run test 370992 8 = true := by decide +kernel
/-- Rows 371000 to 371007. -/
theorem rows039 : run test 371000 8 = true := by decide +kernel
/-- Rows 371008 to 371015. -/
theorem rows040 : run test 371008 8 = true := by decide +kernel
/-- Rows 371016 to 371023. -/
theorem rows041 : run test 371016 8 = true := by decide +kernel
/-- Rows 371024 to 371031. -/
theorem rows042 : run test 371024 8 = true := by decide +kernel
/-- Rows 371032 to 371039. -/
theorem rows043 : run test 371032 8 = true := by decide +kernel
/-- Rows 371040 to 371047. -/
theorem rows044 : run test 371040 8 = true := by decide +kernel
/-- Rows 371048 to 371055. -/
theorem rows045 : run test 371048 8 = true := by decide +kernel
/-- Rows 371056 to 371063. -/
theorem rows046 : run test 371056 8 = true := by decide +kernel
/-- Rows 371064 to 371071. -/
theorem rows047 : run test 371064 8 = true := by decide +kernel
/-- Rows 371072 to 371079. -/
theorem rows048 : run test 371072 8 = true := by decide +kernel
/-- Rows 371080 to 371087. -/
theorem rows049 : run test 371080 8 = true := by decide +kernel
/-- Rows 371088 to 371095. -/
theorem rows050 : run test 371088 8 = true := by decide +kernel
/-- Rows 371096 to 371103. -/
theorem rows051 : run test 371096 8 = true := by decide +kernel
/-- Rows 371104 to 371111. -/
theorem rows052 : run test 371104 8 = true := by decide +kernel
/-- Rows 371112 to 371119. -/
theorem rows053 : run test 371112 8 = true := by decide +kernel
/-- Rows 371120 to 371127. -/
theorem rows054 : run test 371120 8 = true := by decide +kernel
/-- Rows 371128 to 371135. -/
theorem rows055 : run test 371128 8 = true := by decide +kernel
/-- Rows 371136 to 371143. -/
theorem rows056 : run test 371136 8 = true := by decide +kernel
/-- Rows 371144 to 371151. -/
theorem rows057 : run test 371144 8 = true := by decide +kernel
/-- Rows 371152 to 371159. -/
theorem rows058 : run test 371152 8 = true := by decide +kernel
/-- Rows 371160 to 371167. -/
theorem rows059 : run test 371160 8 = true := by decide +kernel
/-- Rows 371168 to 371175. -/
theorem rows060 : run test 371168 8 = true := by decide +kernel
/-- Rows 371176 to 371183. -/
theorem rows061 : run test 371176 8 = true := by decide +kernel
/-- Rows 371184 to 371191. -/
theorem rows062 : run test 371184 8 = true := by decide +kernel
/-- Rows 371192 to 371199. -/
theorem rows063 : run test 371192 8 = true := by decide +kernel
/-- Rows 371200 to 371207. -/
theorem rows064 : run test 371200 8 = true := by decide +kernel
/-- Rows 371208 to 371215. -/
theorem rows065 : run test 371208 8 = true := by decide +kernel
/-- Rows 371216 to 371223. -/
theorem rows066 : run test 371216 8 = true := by decide +kernel
/-- Rows 371224 to 371231. -/
theorem rows067 : run test 371224 8 = true := by decide +kernel
/-- Rows 371232 to 371239. -/
theorem rows068 : run test 371232 8 = true := by decide +kernel
/-- Rows 371240 to 371247. -/
theorem rows069 : run test 371240 8 = true := by decide +kernel
/-- Rows 371248 to 371255. -/
theorem rows070 : run test 371248 8 = true := by decide +kernel
/-- Rows 371256 to 371263. -/
theorem rows071 : run test 371256 8 = true := by decide +kernel
/-- Rows 371264 to 371271. -/
theorem rows072 : run test 371264 8 = true := by decide +kernel
/-- Rows 371272 to 371279. -/
theorem rows073 : run test 371272 8 = true := by decide +kernel
/-- Rows 371280 to 371287. -/
theorem rows074 : run test 371280 8 = true := by decide +kernel
/-- Rows 371288 to 371295. -/
theorem rows075 : run test 371288 8 = true := by decide +kernel
/-- Rows 371296 to 371303. -/
theorem rows076 : run test 371296 8 = true := by decide +kernel
/-- Rows 371304 to 371311. -/
theorem rows077 : run test 371304 8 = true := by decide +kernel
/-- Rows 371312 to 371319. -/
theorem rows078 : run test 371312 8 = true := by decide +kernel
/-- Rows 371320 to 371327. -/
theorem rows079 : run test 371320 8 = true := by decide +kernel
/-- Rows 371328 to 371335. -/
theorem rows080 : run test 371328 8 = true := by decide +kernel
/-- Rows 371336 to 371343. -/
theorem rows081 : run test 371336 8 = true := by decide +kernel
/-- Rows 371344 to 371351. -/
theorem rows082 : run test 371344 8 = true := by decide +kernel
/-- Rows 371352 to 371359. -/
theorem rows083 : run test 371352 8 = true := by decide +kernel
/-- Rows 371360 to 371367. -/
theorem rows084 : run test 371360 8 = true := by decide +kernel
/-- Rows 371368 to 371375. -/
theorem rows085 : run test 371368 8 = true := by decide +kernel
/-- Rows 371376 to 371383. -/
theorem rows086 : run test 371376 8 = true := by decide +kernel
/-- Rows 371384 to 371391. -/
theorem rows087 : run test 371384 8 = true := by decide +kernel
/-- Rows 371392 to 371399. -/
theorem rows088 : run test 371392 8 = true := by decide +kernel
/-- Rows 371400 to 371407. -/
theorem rows089 : run test 371400 8 = true := by decide +kernel
/-- Rows 371408 to 371415. -/
theorem rows090 : run test 371408 8 = true := by decide +kernel
/-- Rows 371416 to 371423. -/
theorem rows091 : run test 371416 8 = true := by decide +kernel
/-- Rows 371424 to 371431. -/
theorem rows092 : run test 371424 8 = true := by decide +kernel
/-- Rows 371432 to 371439. -/
theorem rows093 : run test 371432 8 = true := by decide +kernel
/-- Rows 371440 to 371447. -/
theorem rows094 : run test 371440 8 = true := by decide +kernel
/-- Rows 371448 to 371455. -/
theorem rows095 : run test 371448 8 = true := by decide +kernel
/-- Rows 371456 to 371463. -/
theorem rows096 : run test 371456 8 = true := by decide +kernel
/-- Rows 371464 to 371471. -/
theorem rows097 : run test 371464 8 = true := by decide +kernel
/-- Rows 371472 to 371479. -/
theorem rows098 : run test 371472 8 = true := by decide +kernel
/-- Rows 371480 to 371487. -/
theorem rows099 : run test 371480 8 = true := by decide +kernel
/-- Rows 371488 to 371495. -/
theorem rows100 : run test 371488 8 = true := by decide +kernel
/-- Rows 371496 to 371503. -/
theorem rows101 : run test 371496 8 = true := by decide +kernel
/-- Rows 371504 to 371511. -/
theorem rows102 : run test 371504 8 = true := by decide +kernel
/-- Rows 371512 to 371519. -/
theorem rows103 : run test 371512 8 = true := by decide +kernel
/-- Rows 371520 to 371527. -/
theorem rows104 : run test 371520 8 = true := by decide +kernel
/-- Rows 371528 to 371535. -/
theorem rows105 : run test 371528 8 = true := by decide +kernel
/-- Rows 371536 to 371543. -/
theorem rows106 : run test 371536 8 = true := by decide +kernel
/-- Rows 371544 to 371551. -/
theorem rows107 : run test 371544 8 = true := by decide +kernel
/-- Rows 371552 to 371559. -/
theorem rows108 : run test 371552 8 = true := by decide +kernel
/-- Rows 371560 to 371567. -/
theorem rows109 : run test 371560 8 = true := by decide +kernel
/-- Rows 371568 to 371575. -/
theorem rows110 : run test 371568 8 = true := by decide +kernel
/-- Rows 371576 to 371583. -/
theorem rows111 : run test 371576 8 = true := by decide +kernel
/-- Rows 371584 to 371591. -/
theorem rows112 : run test 371584 8 = true := by decide +kernel
/-- Rows 371592 to 371599. -/
theorem rows113 : run test 371592 8 = true := by decide +kernel
/-- Rows 371600 to 371607. -/
theorem rows114 : run test 371600 8 = true := by decide +kernel
/-- Rows 371608 to 371615. -/
theorem rows115 : run test 371608 8 = true := by decide +kernel
/-- Rows 371616 to 371623. -/
theorem rows116 : run test 371616 8 = true := by decide +kernel
/-- Rows 371624 to 371631. -/
theorem rows117 : run test 371624 8 = true := by decide +kernel
/-- Rows 371632 to 371639. -/
theorem rows118 : run test 371632 8 = true := by decide +kernel
/-- Rows 371640 to 371647. -/
theorem rows119 : run test 371640 8 = true := by decide +kernel
/-- Rows 371648 to 371655. -/
theorem rows120 : run test 371648 8 = true := by decide +kernel
/-- Rows 371656 to 371663. -/
theorem rows121 : run test 371656 8 = true := by decide +kernel
/-- Rows 371664 to 371671. -/
theorem rows122 : run test 371664 8 = true := by decide +kernel
/-- Rows 371672 to 371679. -/
theorem rows123 : run test 371672 8 = true := by decide +kernel
/-- Rows 371680 to 371687. -/
theorem rows124 : run test 371680 8 = true := by decide +kernel
/-- Rows 371688 to 371695. -/
theorem rows125 : run test 371688 8 = true := by decide +kernel
/-- Rows 371696 to 371703. -/
theorem rows126 : run test 371696 8 = true := by decide +kernel
/-- Rows 371704 to 371711. -/
theorem rows127 : run test 371704 8 = true := by decide +kernel

/-- Rows 370688 to 370815 pass. -/
theorem upto0016 : Upto test 370688 128 :=
  Upto.nil (p := test) (a := 370688) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 370688 to 370943 pass. -/
theorem upto0032 : Upto test 370688 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 370688 to 371071 pass. -/
theorem upto0048 : Upto test 370688 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 370688 to 371199 pass. -/
theorem upto0064 : Upto test 370688 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 370688 to 371327 pass. -/
theorem upto0080 : Upto test 370688 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 370688 to 371455 pass. -/
theorem upto0096 : Upto test 370688 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 370688 to 371583 pass. -/
theorem upto0112 : Upto test 370688 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 370688 to 371711 pass. -/
theorem rows : Upto test 370688 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part362
