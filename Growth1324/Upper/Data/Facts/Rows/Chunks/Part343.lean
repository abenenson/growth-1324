import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part184
import Growth1324.Upper.Data.Rows.Outputs.Part194
import Growth1324.Upper.Data.Rows.Outputs.Part195

/-! Rows 351232 to 352255 of the row test, window 343 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part343` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part343
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1371,
    1372,1373,1374,1375],[343],[154,155,171,172],[14357,14358,14359,14360,14361,14363,14364,14365,14366,14367,14368,
    14369,14370,14371,14372,14374,14375,14376,14377,14378,14379,14380,14381,14383,14384,14385,14387,14389,14390,14391,
    14392,14396,14397,14398,14400,14402,14404,14405,14406,14408,14409,14410,14411,14412,14413,14414,14415,14416,14417,
    14419,14420,14421,14422,14423,14425,15196,15197,15198,15199,15200,15201,15202,15203,15204,15205,15206,15207,15208,
    15209,15210,15211,15212,15213,15214,15215,15216,15217,15218,15219,15220,15221,15222,15223,15224,15225,15226,15227,
    15228,15229,15230,15231,15232,15233,15234,15235,15236,15237,15238,15239,15240,15241,15242,15243,15244,15245,15246,
    15247,15248,15249,15250,15251,15252,15253,15254,15255,15256,15257,15258,15259],[154,155,171,172],[1016,1017,1018,
    1019,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103],[33,34,35,36,37,38,39,40,41,42,43,46,
    47,48,49,51,52,53,54,55,56,58,59,60,61,62,63,64,65],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1241 (.fork 1237 (.fork 1235 (.fork 1234 (.fork 1233 (.one 1233 Edges.chunk01233)
    (.one 1234 Edges.chunk01234)) (.one 1235 Edges.chunk01235)) (.fork 1236 (.one 1236 Edges.chunk01236) (.one 1237
    Edges.chunk01237))) (.fork 1239 (.fork 1238 (.one 1238 Edges.chunk01238) (.one 1239 Edges.chunk01239))
    (.fork 1240 (.one 1240 Edges.chunk01240) (.one 1241 Edges.chunk01241)))) (.fork 1371 (.fork 1243 (.fork 1242
    (.one 1242 Edges.chunk01242) (.one 1243 Edges.chunk01243)) (.fork 1244 (.one 1244 Edges.chunk01244) (.one 1371
    Edges.chunk01371))) (.fork 1373 (.fork 1372 (.one 1372 Edges.chunk01372) (.one 1373 Edges.chunk01373))
    (.fork 1374 (.one 1374 Edges.chunk01374) (.one 1375 Edges.chunk01375)))))
  gauge := ChunkTree.get (.one 343 Gauges.chunk00343)
  start := ChunkTree.get (.fork 155 (.fork 154 (.one 154 OutputStarts.chunk00154) (.one 155 OutputStarts.chunk00155))
    (.fork 171 (.one 171 OutputStarts.chunk00171) (.one 172 OutputStarts.chunk00172)))
  out := ChunkTree.get (.fork 15200 (.fork 14391 (.fork 14372 (.fork 14365 (.fork 14360 (.fork 14358 (.fork 14357
    (.one 14357 Outputs.chunk14357) (.one 14358 Outputs.chunk14358)) (.fork 14359 (.one 14359 Outputs.chunk14359)
    (.one 14360 Outputs.chunk14360))) (.fork 14363 (.fork 14361 (.one 14361 Outputs.chunk14361) (.one 14363
    Outputs.chunk14363)) (.fork 14364 (.one 14364 Outputs.chunk14364) (.one 14365 Outputs.chunk14365)))) (.fork 14369
    (.fork 14367 (.fork 14366 (.one 14366 Outputs.chunk14366) (.one 14367 Outputs.chunk14367)) (.fork 14368
    (.one 14368 Outputs.chunk14368) (.one 14369 Outputs.chunk14369))) (.fork 14371 (.fork 14370 (.one 14370
    Outputs.chunk14370) (.one 14371 Outputs.chunk14371)) (.one 14372 Outputs.chunk14372)))) (.fork 14381 (.fork 14377
    (.fork 14375 (.fork 14374 (.one 14374 Outputs.chunk14374) (.one 14375 Outputs.chunk14375)) (.fork 14376
    (.one 14376 Outputs.chunk14376) (.one 14377 Outputs.chunk14377))) (.fork 14379 (.fork 14378 (.one 14378
    Outputs.chunk14378) (.one 14379 Outputs.chunk14379)) (.fork 14380 (.one 14380 Outputs.chunk14380) (.one 14381
    Outputs.chunk14381)))) (.fork 14387 (.fork 14384 (.fork 14383 (.one 14383 Outputs.chunk14383) (.one 14384
    Outputs.chunk14384)) (.fork 14385 (.one 14385 Outputs.chunk14385) (.one 14387 Outputs.chunk14387))) (.fork 14390
    (.fork 14389 (.one 14389 Outputs.chunk14389) (.one 14390 Outputs.chunk14390)) (.one 14391 Outputs.chunk14391)))))
    (.fork 14413 (.fork 14405 (.fork 14398 (.fork 14396 (.fork 14392 (.one 14392 Outputs.chunk14392) (.one 14396
    Outputs.chunk14396)) (.fork 14397 (.one 14397 Outputs.chunk14397) (.one 14398 Outputs.chunk14398))) (.fork 14402
    (.fork 14400 (.one 14400 Outputs.chunk14400) (.one 14402 Outputs.chunk14402)) (.fork 14404 (.one 14404
    Outputs.chunk14404) (.one 14405 Outputs.chunk14405)))) (.fork 14410 (.fork 14408 (.fork 14406 (.one 14406
    Outputs.chunk14406) (.one 14408 Outputs.chunk14408)) (.fork 14409 (.one 14409 Outputs.chunk14409) (.one 14410
    Outputs.chunk14410))) (.fork 14412 (.fork 14411 (.one 14411 Outputs.chunk14411) (.one 14412 Outputs.chunk14412))
    (.one 14413 Outputs.chunk14413)))) (.fork 14422 (.fork 14417 (.fork 14415 (.fork 14414 (.one 14414
    Outputs.chunk14414) (.one 14415 Outputs.chunk14415)) (.fork 14416 (.one 14416 Outputs.chunk14416) (.one 14417
    Outputs.chunk14417))) (.fork 14420 (.fork 14419 (.one 14419 Outputs.chunk14419) (.one 14420 Outputs.chunk14420))
    (.fork 14421 (.one 14421 Outputs.chunk14421) (.one 14422 Outputs.chunk14422)))) (.fork 15197 (.fork 14425
    (.fork 14423 (.one 14423 Outputs.chunk14423) (.one 14425 Outputs.chunk14425)) (.fork 15196 (.one 15196
    Outputs.chunk15196) (.one 15197 Outputs.chunk15197))) (.fork 15199 (.fork 15198 (.one 15198 Outputs.chunk15198)
    (.one 15199 Outputs.chunk15199)) (.one 15200 Outputs.chunk15200)))))) (.fork 15230 (.fork 15215 (.fork 15208
    (.fork 15204 (.fork 15202 (.fork 15201 (.one 15201 Outputs.chunk15201) (.one 15202 Outputs.chunk15202))
    (.fork 15203 (.one 15203 Outputs.chunk15203) (.one 15204 Outputs.chunk15204))) (.fork 15206 (.fork 15205
    (.one 15205 Outputs.chunk15205) (.one 15206 Outputs.chunk15206)) (.fork 15207 (.one 15207 Outputs.chunk15207)
    (.one 15208 Outputs.chunk15208)))) (.fork 15212 (.fork 15210 (.fork 15209 (.one 15209 Outputs.chunk15209)
    (.one 15210 Outputs.chunk15210)) (.fork 15211 (.one 15211 Outputs.chunk15211) (.one 15212 Outputs.chunk15212)))
    (.fork 15214 (.fork 15213 (.one 15213 Outputs.chunk15213) (.one 15214 Outputs.chunk15214)) (.one 15215
    Outputs.chunk15215)))) (.fork 15223 (.fork 15219 (.fork 15217 (.fork 15216 (.one 15216 Outputs.chunk15216)
    (.one 15217 Outputs.chunk15217)) (.fork 15218 (.one 15218 Outputs.chunk15218) (.one 15219 Outputs.chunk15219)))
    (.fork 15221 (.fork 15220 (.one 15220 Outputs.chunk15220) (.one 15221 Outputs.chunk15221)) (.fork 15222
    (.one 15222 Outputs.chunk15222) (.one 15223 Outputs.chunk15223)))) (.fork 15227 (.fork 15225 (.fork 15224
    (.one 15224 Outputs.chunk15224) (.one 15225 Outputs.chunk15225)) (.fork 15226 (.one 15226 Outputs.chunk15226)
    (.one 15227 Outputs.chunk15227))) (.fork 15229 (.fork 15228 (.one 15228 Outputs.chunk15228) (.one 15229
    Outputs.chunk15229)) (.one 15230 Outputs.chunk15230))))) (.fork 15245 (.fork 15238 (.fork 15234 (.fork 15232
    (.fork 15231 (.one 15231 Outputs.chunk15231) (.one 15232 Outputs.chunk15232)) (.fork 15233 (.one 15233
    Outputs.chunk15233) (.one 15234 Outputs.chunk15234))) (.fork 15236 (.fork 15235 (.one 15235 Outputs.chunk15235)
    (.one 15236 Outputs.chunk15236)) (.fork 15237 (.one 15237 Outputs.chunk15237) (.one 15238 Outputs.chunk15238))))
    (.fork 15242 (.fork 15240 (.fork 15239 (.one 15239 Outputs.chunk15239) (.one 15240 Outputs.chunk15240))
    (.fork 15241 (.one 15241 Outputs.chunk15241) (.one 15242 Outputs.chunk15242))) (.fork 15244 (.fork 15243
    (.one 15243 Outputs.chunk15243) (.one 15244 Outputs.chunk15244)) (.one 15245 Outputs.chunk15245)))) (.fork 15252
    (.fork 15249 (.fork 15247 (.fork 15246 (.one 15246 Outputs.chunk15246) (.one 15247 Outputs.chunk15247))
    (.fork 15248 (.one 15248 Outputs.chunk15248) (.one 15249 Outputs.chunk15249))) (.fork 15251 (.fork 15250
    (.one 15250 Outputs.chunk15250) (.one 15251 Outputs.chunk15251)) (.one 15252 Outputs.chunk15252))) (.fork 15256
    (.fork 15254 (.fork 15253 (.one 15253 Outputs.chunk15253) (.one 15254 Outputs.chunk15254)) (.fork 15255
    (.one 15255 Outputs.chunk15255) (.one 15256 Outputs.chunk15256))) (.fork 15258 (.fork 15257 (.one 15257
    Outputs.chunk15257) (.one 15258 Outputs.chunk15258)) (.one 15259 Outputs.chunk15259)))))))
  cstart := ChunkTree.get (.fork 155 (.fork 154 (.one 154 CopyStarts.chunk00154) (.one 155 CopyStarts.chunk00155))
    (.fork 171 (.one 171 CopyStarts.chunk00171) (.one 172 CopyStarts.chunk00172)))
  copy := ChunkTree.get (.fork 1094 (.fork 1090 (.fork 1018 (.fork 1017 (.fork 1016 (.one 1016 Copies.chunk01016)
    (.one 1017 Copies.chunk01017)) (.one 1018 Copies.chunk01018)) (.fork 1019 (.one 1019 Copies.chunk01019)
    (.one 1090 Copies.chunk01090))) (.fork 1092 (.fork 1091 (.one 1091 Copies.chunk01091) (.one 1092
    Copies.chunk01092)) (.fork 1093 (.one 1093 Copies.chunk01093) (.one 1094 Copies.chunk01094)))) (.fork 1099
    (.fork 1097 (.fork 1096 (.fork 1095 (.one 1095 Copies.chunk01095) (.one 1096 Copies.chunk01096)) (.one 1097
    Copies.chunk01097)) (.fork 1098 (.one 1098 Copies.chunk01098) (.one 1099 Copies.chunk01099))) (.fork 1101
    (.fork 1100 (.one 1100 Copies.chunk01100) (.one 1101 Copies.chunk01101)) (.fork 1102 (.one 1102
    Copies.chunk01102) (.one 1103 Copies.chunk01103)))))
  label := ChunkTree.get (.fork 49 (.fork 40 (.fork 36 (.fork 34 (.fork 33 (.one 33 Labels.chunk00033) (.one 34
    Labels.chunk00034)) (.fork 35 (.one 35 Labels.chunk00035) (.one 36 Labels.chunk00036))) (.fork 38 (.fork 37
    (.one 37 Labels.chunk00037) (.one 38 Labels.chunk00038)) (.fork 39 (.one 39 Labels.chunk00039) (.one 40
    Labels.chunk00040)))) (.fork 46 (.fork 42 (.fork 41 (.one 41 Labels.chunk00041) (.one 42 Labels.chunk00042))
    (.fork 43 (.one 43 Labels.chunk00043) (.one 46 Labels.chunk00046))) (.fork 48 (.fork 47 (.one 47
    Labels.chunk00047) (.one 48 Labels.chunk00048)) (.one 49 Labels.chunk00049)))) (.fork 58 (.fork 54 (.fork 52
    (.fork 51 (.one 51 Labels.chunk00051) (.one 52 Labels.chunk00052)) (.fork 53 (.one 53 Labels.chunk00053) (.one 54
    Labels.chunk00054))) (.fork 56 (.fork 55 (.one 55 Labels.chunk00055) (.one 56 Labels.chunk00056)) (.one 58
    Labels.chunk00058))) (.fork 62 (.fork 60 (.fork 59 (.one 59 Labels.chunk00059) (.one 60 Labels.chunk00060))
    (.fork 61 (.one 61 Labels.chunk00061) (.one 62 Labels.chunk00062))) (.fork 64 (.fork 63 (.one 63
    Labels.chunk00063) (.one 64 Labels.chunk00064)) (.one 65 Labels.chunk00065)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 351232 to 351239. -/
theorem rows000 : run test 351232 8 = true := by decide +kernel
/-- Rows 351240 to 351247. -/
theorem rows001 : run test 351240 8 = true := by decide +kernel
/-- Rows 351248 to 351255. -/
theorem rows002 : run test 351248 8 = true := by decide +kernel
/-- Rows 351256 to 351263. -/
theorem rows003 : run test 351256 8 = true := by decide +kernel
/-- Rows 351264 to 351271. -/
theorem rows004 : run test 351264 8 = true := by decide +kernel
/-- Rows 351272 to 351279. -/
theorem rows005 : run test 351272 8 = true := by decide +kernel
/-- Rows 351280 to 351287. -/
theorem rows006 : run test 351280 8 = true := by decide +kernel
/-- Rows 351288 to 351295. -/
theorem rows007 : run test 351288 8 = true := by decide +kernel
/-- Rows 351296 to 351303. -/
theorem rows008 : run test 351296 8 = true := by decide +kernel
/-- Rows 351304 to 351311. -/
theorem rows009 : run test 351304 8 = true := by decide +kernel
/-- Rows 351312 to 351319. -/
theorem rows010 : run test 351312 8 = true := by decide +kernel
/-- Rows 351320 to 351327. -/
theorem rows011 : run test 351320 8 = true := by decide +kernel
/-- Rows 351328 to 351335. -/
theorem rows012 : run test 351328 8 = true := by decide +kernel
/-- Rows 351336 to 351343. -/
theorem rows013 : run test 351336 8 = true := by decide +kernel
/-- Rows 351344 to 351351. -/
theorem rows014 : run test 351344 8 = true := by decide +kernel
/-- Rows 351352 to 351359. -/
theorem rows015 : run test 351352 8 = true := by decide +kernel
/-- Rows 351360 to 351367. -/
theorem rows016 : run test 351360 8 = true := by decide +kernel
/-- Rows 351368 to 351375. -/
theorem rows017 : run test 351368 8 = true := by decide +kernel
/-- Rows 351376 to 351383. -/
theorem rows018 : run test 351376 8 = true := by decide +kernel
/-- Rows 351384 to 351391. -/
theorem rows019 : run test 351384 8 = true := by decide +kernel
/-- Rows 351392 to 351399. -/
theorem rows020 : run test 351392 8 = true := by decide +kernel
/-- Rows 351400 to 351407. -/
theorem rows021 : run test 351400 8 = true := by decide +kernel
/-- Rows 351408 to 351415. -/
theorem rows022 : run test 351408 8 = true := by decide +kernel
/-- Rows 351416 to 351423. -/
theorem rows023 : run test 351416 8 = true := by decide +kernel
/-- Rows 351424 to 351431. -/
theorem rows024 : run test 351424 8 = true := by decide +kernel
/-- Rows 351432 to 351439. -/
theorem rows025 : run test 351432 8 = true := by decide +kernel
/-- Rows 351440 to 351447. -/
theorem rows026 : run test 351440 8 = true := by decide +kernel
/-- Rows 351448 to 351455. -/
theorem rows027 : run test 351448 8 = true := by decide +kernel
/-- Rows 351456 to 351463. -/
theorem rows028 : run test 351456 8 = true := by decide +kernel
/-- Rows 351464 to 351471. -/
theorem rows029 : run test 351464 8 = true := by decide +kernel
/-- Rows 351472 to 351479. -/
theorem rows030 : run test 351472 8 = true := by decide +kernel
/-- Rows 351480 to 351487. -/
theorem rows031 : run test 351480 8 = true := by decide +kernel
/-- Rows 351488 to 351495. -/
theorem rows032 : run test 351488 8 = true := by decide +kernel
/-- Rows 351496 to 351503. -/
theorem rows033 : run test 351496 8 = true := by decide +kernel
/-- Rows 351504 to 351511. -/
theorem rows034 : run test 351504 8 = true := by decide +kernel
/-- Rows 351512 to 351519. -/
theorem rows035 : run test 351512 8 = true := by decide +kernel
/-- Rows 351520 to 351527. -/
theorem rows036 : run test 351520 8 = true := by decide +kernel
/-- Rows 351528 to 351535. -/
theorem rows037 : run test 351528 8 = true := by decide +kernel
/-- Rows 351536 to 351543. -/
theorem rows038 : run test 351536 8 = true := by decide +kernel
/-- Rows 351544 to 351551. -/
theorem rows039 : run test 351544 8 = true := by decide +kernel
/-- Rows 351552 to 351559. -/
theorem rows040 : run test 351552 8 = true := by decide +kernel
/-- Rows 351560 to 351567. -/
theorem rows041 : run test 351560 8 = true := by decide +kernel
/-- Rows 351568 to 351575. -/
theorem rows042 : run test 351568 8 = true := by decide +kernel
/-- Rows 351576 to 351583. -/
theorem rows043 : run test 351576 8 = true := by decide +kernel
/-- Rows 351584 to 351591. -/
theorem rows044 : run test 351584 8 = true := by decide +kernel
/-- Rows 351592 to 351599. -/
theorem rows045 : run test 351592 8 = true := by decide +kernel
/-- Rows 351600 to 351607. -/
theorem rows046 : run test 351600 8 = true := by decide +kernel
/-- Rows 351608 to 351615. -/
theorem rows047 : run test 351608 8 = true := by decide +kernel
/-- Rows 351616 to 351623. -/
theorem rows048 : run test 351616 8 = true := by decide +kernel
/-- Rows 351624 to 351631. -/
theorem rows049 : run test 351624 8 = true := by decide +kernel
/-- Rows 351632 to 351639. -/
theorem rows050 : run test 351632 8 = true := by decide +kernel
/-- Rows 351640 to 351647. -/
theorem rows051 : run test 351640 8 = true := by decide +kernel
/-- Rows 351648 to 351655. -/
theorem rows052 : run test 351648 8 = true := by decide +kernel
/-- Rows 351656 to 351663. -/
theorem rows053 : run test 351656 8 = true := by decide +kernel
/-- Rows 351664 to 351671. -/
theorem rows054 : run test 351664 8 = true := by decide +kernel
/-- Rows 351672 to 351679. -/
theorem rows055 : run test 351672 8 = true := by decide +kernel
/-- Rows 351680 to 351687. -/
theorem rows056 : run test 351680 8 = true := by decide +kernel
/-- Rows 351688 to 351695. -/
theorem rows057 : run test 351688 8 = true := by decide +kernel
/-- Rows 351696 to 351703. -/
theorem rows058 : run test 351696 8 = true := by decide +kernel
/-- Rows 351704 to 351711. -/
theorem rows059 : run test 351704 8 = true := by decide +kernel
/-- Rows 351712 to 351719. -/
theorem rows060 : run test 351712 8 = true := by decide +kernel
/-- Rows 351720 to 351727. -/
theorem rows061 : run test 351720 8 = true := by decide +kernel
/-- Rows 351728 to 351735. -/
theorem rows062 : run test 351728 8 = true := by decide +kernel
/-- Rows 351736 to 351743. -/
theorem rows063 : run test 351736 8 = true := by decide +kernel
/-- Rows 351744 to 351751. -/
theorem rows064 : run test 351744 8 = true := by decide +kernel
/-- Rows 351752 to 351759. -/
theorem rows065 : run test 351752 8 = true := by decide +kernel
/-- Rows 351760 to 351767. -/
theorem rows066 : run test 351760 8 = true := by decide +kernel
/-- Rows 351768 to 351775. -/
theorem rows067 : run test 351768 8 = true := by decide +kernel
/-- Rows 351776 to 351783. -/
theorem rows068 : run test 351776 8 = true := by decide +kernel
/-- Rows 351784 to 351791. -/
theorem rows069 : run test 351784 8 = true := by decide +kernel
/-- Rows 351792 to 351799. -/
theorem rows070 : run test 351792 8 = true := by decide +kernel
/-- Rows 351800 to 351807. -/
theorem rows071 : run test 351800 8 = true := by decide +kernel
/-- Rows 351808 to 351815. -/
theorem rows072 : run test 351808 8 = true := by decide +kernel
/-- Rows 351816 to 351823. -/
theorem rows073 : run test 351816 8 = true := by decide +kernel
/-- Rows 351824 to 351831. -/
theorem rows074 : run test 351824 8 = true := by decide +kernel
/-- Rows 351832 to 351839. -/
theorem rows075 : run test 351832 8 = true := by decide +kernel
/-- Rows 351840 to 351847. -/
theorem rows076 : run test 351840 8 = true := by decide +kernel
/-- Rows 351848 to 351855. -/
theorem rows077 : run test 351848 8 = true := by decide +kernel
/-- Rows 351856 to 351863. -/
theorem rows078 : run test 351856 8 = true := by decide +kernel
/-- Rows 351864 to 351871. -/
theorem rows079 : run test 351864 8 = true := by decide +kernel
/-- Rows 351872 to 351879. -/
theorem rows080 : run test 351872 8 = true := by decide +kernel
/-- Rows 351880 to 351887. -/
theorem rows081 : run test 351880 8 = true := by decide +kernel
/-- Rows 351888 to 351895. -/
theorem rows082 : run test 351888 8 = true := by decide +kernel
/-- Rows 351896 to 351903. -/
theorem rows083 : run test 351896 8 = true := by decide +kernel
/-- Rows 351904 to 351911. -/
theorem rows084 : run test 351904 8 = true := by decide +kernel
/-- Rows 351912 to 351919. -/
theorem rows085 : run test 351912 8 = true := by decide +kernel
/-- Rows 351920 to 351927. -/
theorem rows086 : run test 351920 8 = true := by decide +kernel
/-- Rows 351928 to 351935. -/
theorem rows087 : run test 351928 8 = true := by decide +kernel
/-- Rows 351936 to 351943. -/
theorem rows088 : run test 351936 8 = true := by decide +kernel
/-- Rows 351944 to 351951. -/
theorem rows089 : run test 351944 8 = true := by decide +kernel
/-- Rows 351952 to 351959. -/
theorem rows090 : run test 351952 8 = true := by decide +kernel
/-- Rows 351960 to 351967. -/
theorem rows091 : run test 351960 8 = true := by decide +kernel
/-- Rows 351968 to 351975. -/
theorem rows092 : run test 351968 8 = true := by decide +kernel
/-- Rows 351976 to 351983. -/
theorem rows093 : run test 351976 8 = true := by decide +kernel
/-- Rows 351984 to 351991. -/
theorem rows094 : run test 351984 8 = true := by decide +kernel
/-- Rows 351992 to 351999. -/
theorem rows095 : run test 351992 8 = true := by decide +kernel
/-- Rows 352000 to 352007. -/
theorem rows096 : run test 352000 8 = true := by decide +kernel
/-- Rows 352008 to 352015. -/
theorem rows097 : run test 352008 8 = true := by decide +kernel
/-- Rows 352016 to 352023. -/
theorem rows098 : run test 352016 8 = true := by decide +kernel
/-- Rows 352024 to 352031. -/
theorem rows099 : run test 352024 8 = true := by decide +kernel
/-- Rows 352032 to 352039. -/
theorem rows100 : run test 352032 8 = true := by decide +kernel
/-- Rows 352040 to 352047. -/
theorem rows101 : run test 352040 8 = true := by decide +kernel
/-- Rows 352048 to 352055. -/
theorem rows102 : run test 352048 8 = true := by decide +kernel
/-- Rows 352056 to 352063. -/
theorem rows103 : run test 352056 8 = true := by decide +kernel
/-- Rows 352064 to 352071. -/
theorem rows104 : run test 352064 8 = true := by decide +kernel
/-- Rows 352072 to 352079. -/
theorem rows105 : run test 352072 8 = true := by decide +kernel
/-- Rows 352080 to 352087. -/
theorem rows106 : run test 352080 8 = true := by decide +kernel
/-- Rows 352088 to 352095. -/
theorem rows107 : run test 352088 8 = true := by decide +kernel
/-- Rows 352096 to 352103. -/
theorem rows108 : run test 352096 8 = true := by decide +kernel
/-- Rows 352104 to 352111. -/
theorem rows109 : run test 352104 8 = true := by decide +kernel
/-- Rows 352112 to 352119. -/
theorem rows110 : run test 352112 8 = true := by decide +kernel
/-- Rows 352120 to 352127. -/
theorem rows111 : run test 352120 8 = true := by decide +kernel
/-- Rows 352128 to 352135. -/
theorem rows112 : run test 352128 8 = true := by decide +kernel
/-- Rows 352136 to 352143. -/
theorem rows113 : run test 352136 8 = true := by decide +kernel
/-- Rows 352144 to 352151. -/
theorem rows114 : run test 352144 8 = true := by decide +kernel
/-- Rows 352152 to 352159. -/
theorem rows115 : run test 352152 8 = true := by decide +kernel
/-- Rows 352160 to 352167. -/
theorem rows116 : run test 352160 8 = true := by decide +kernel
/-- Rows 352168 to 352175. -/
theorem rows117 : run test 352168 8 = true := by decide +kernel
/-- Rows 352176 to 352183. -/
theorem rows118 : run test 352176 8 = true := by decide +kernel
/-- Rows 352184 to 352191. -/
theorem rows119 : run test 352184 8 = true := by decide +kernel
/-- Rows 352192 to 352199. -/
theorem rows120 : run test 352192 8 = true := by decide +kernel
/-- Rows 352200 to 352207. -/
theorem rows121 : run test 352200 8 = true := by decide +kernel
/-- Rows 352208 to 352215. -/
theorem rows122 : run test 352208 8 = true := by decide +kernel
/-- Rows 352216 to 352223. -/
theorem rows123 : run test 352216 8 = true := by decide +kernel
/-- Rows 352224 to 352231. -/
theorem rows124 : run test 352224 8 = true := by decide +kernel
/-- Rows 352232 to 352239. -/
theorem rows125 : run test 352232 8 = true := by decide +kernel
/-- Rows 352240 to 352247. -/
theorem rows126 : run test 352240 8 = true := by decide +kernel
/-- Rows 352248 to 352255. -/
theorem rows127 : run test 352248 8 = true := by decide +kernel

/-- Rows 351232 to 351359 pass. -/
theorem upto0016 : Upto test 351232 128 :=
  Upto.nil (p := test) (a := 351232) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 351232 to 351487 pass. -/
theorem upto0032 : Upto test 351232 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 351232 to 351615 pass. -/
theorem upto0048 : Upto test 351232 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 351232 to 351743 pass. -/
theorem upto0064 : Upto test 351232 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 351232 to 351871 pass. -/
theorem upto0080 : Upto test 351232 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 351232 to 351999 pass. -/
theorem upto0096 : Upto test 351232 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 351232 to 352127 pass. -/
theorem upto0112 : Upto test 351232 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 351232 to 352255 pass. -/
theorem rows : Upto test 351232 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part343
