import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part184
import Growth1324.Upper.Data.Rows.Outputs.Part185
import Growth1324.Upper.Data.Rows.Outputs.Part186
import Growth1324.Upper.Data.Rows.Outputs.Part195
import Growth1324.Upper.Data.Rows.Outputs.Part196

/-! Rows 352256 to 353279 of the row test, window 344 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part344` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part344
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,
    1256,1258,1259,1260,1261,1375,1376,1377,1378,1379],[344],[155,156,157,171,172],[14423,14427,14428,14430,14431,
    14432,14434,14435,14436,14437,14440,14441,14442,14443,14444,14445,14446,14447,14448,14449,14451,14452,14453,14454,
    14455,14456,14457,14458,14460,14462,14464,14466,14467,14468,14469,14473,14474,14475,14477,14479,14481,14482,14483,
    14484,14485,14486,14488,14489,14490,14491,14494,14495,14496,14497,14498,14499,14501,14502,14503,14504,14512,14513,
    14514,14515,14516,14517,14518,14519,14520,14521,14522,14524,14525,14526,14527,14528,14529,14530,14531,14532,14533,
    15259,15260,15261,15262,15263,15264,15265,15266,15267,15268,15269,15270,15271,15272,15273,15274,15275,15276,15277,
    15278,15279,15280,15281,15282,15283,15284,15285,15286,15287,15288,15289,15290,15291,15292,15293,15294,15295,15296,
    15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,15309,15310,15311,15312,15313,15314,
    15315],[155,156,157,172],[1019,1020,1021,1022,1023,1024,1025,1026,1103,1104,1105,1106,1107,1108,1109,1110,1111,
    1112,1113,1114],[66,67,68,69,70,71,72,74,75,76,78,79,80,81,83,84,85,86,87,88,90,91,92,93,94],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1254 (.fork 1248 (.fork 1245 (.fork 1244 (.fork 1243 (.one 1243 Edges.chunk01243)
    (.one 1244 Edges.chunk01244)) (.one 1245 Edges.chunk01245)) (.fork 1247 (.fork 1246 (.one 1246 Edges.chunk01246)
    (.one 1247 Edges.chunk01247)) (.one 1248 Edges.chunk01248))) (.fork 1251 (.fork 1250 (.fork 1249 (.one 1249
    Edges.chunk01249) (.one 1250 Edges.chunk01250)) (.one 1251 Edges.chunk01251)) (.fork 1253 (.fork 1252 (.one 1252
    Edges.chunk01252) (.one 1253 Edges.chunk01253)) (.one 1254 Edges.chunk01254)))) (.fork 1261 (.fork 1258
    (.fork 1256 (.fork 1255 (.one 1255 Edges.chunk01255) (.one 1256 Edges.chunk01256)) (.one 1258 Edges.chunk01258))
    (.fork 1260 (.fork 1259 (.one 1259 Edges.chunk01259) (.one 1260 Edges.chunk01260)) (.one 1261 Edges.chunk01261)))
    (.fork 1377 (.fork 1376 (.fork 1375 (.one 1375 Edges.chunk01375) (.one 1376 Edges.chunk01376)) (.one 1377
    Edges.chunk01377)) (.fork 1378 (.one 1378 Edges.chunk01378) (.one 1379 Edges.chunk01379)))))
  gauge := ChunkTree.get (.one 344 Gauges.chunk00344)
  start := ChunkTree.get (.fork 157 (.fork 156 (.fork 155 (.one 155 OutputStarts.chunk00155) (.one 156
    OutputStarts.chunk00156)) (.one 157 OutputStarts.chunk00157)) (.fork 171 (.one 171 OutputStarts.chunk00171)
    (.one 172 OutputStarts.chunk00172)))
  out := ChunkTree.get (.fork 14520 (.fork 14469 (.fork 14447 (.fork 14436 (.fork 14431 (.fork 14428 (.fork 14427
    (.fork 14423 (.one 14423 Outputs.chunk14423) (.one 14427 Outputs.chunk14427)) (.one 14428 Outputs.chunk14428))
    (.fork 14430 (.one 14430 Outputs.chunk14430) (.one 14431 Outputs.chunk14431))) (.fork 14434 (.fork 14432
    (.one 14432 Outputs.chunk14432) (.one 14434 Outputs.chunk14434)) (.fork 14435 (.one 14435 Outputs.chunk14435)
    (.one 14436 Outputs.chunk14436)))) (.fork 14443 (.fork 14441 (.fork 14440 (.fork 14437 (.one 14437
    Outputs.chunk14437) (.one 14440 Outputs.chunk14440)) (.one 14441 Outputs.chunk14441)) (.fork 14442 (.one 14442
    Outputs.chunk14442) (.one 14443 Outputs.chunk14443))) (.fork 14445 (.fork 14444 (.one 14444 Outputs.chunk14444)
    (.one 14445 Outputs.chunk14445)) (.fork 14446 (.one 14446 Outputs.chunk14446) (.one 14447 Outputs.chunk14447)))))
    (.fork 14457 (.fork 14453 (.fork 14451 (.fork 14449 (.fork 14448 (.one 14448 Outputs.chunk14448) (.one 14449
    Outputs.chunk14449)) (.one 14451 Outputs.chunk14451)) (.fork 14452 (.one 14452 Outputs.chunk14452) (.one 14453
    Outputs.chunk14453))) (.fork 14455 (.fork 14454 (.one 14454 Outputs.chunk14454) (.one 14455 Outputs.chunk14455))
    (.fork 14456 (.one 14456 Outputs.chunk14456) (.one 14457 Outputs.chunk14457)))) (.fork 14464 (.fork 14460
    (.fork 14458 (.one 14458 Outputs.chunk14458) (.one 14460 Outputs.chunk14460)) (.fork 14462 (.one 14462
    Outputs.chunk14462) (.one 14464 Outputs.chunk14464))) (.fork 14467 (.fork 14466 (.one 14466 Outputs.chunk14466)
    (.one 14467 Outputs.chunk14467)) (.fork 14468 (.one 14468 Outputs.chunk14468) (.one 14469
    Outputs.chunk14469)))))) (.fork 14495 (.fork 14484 (.fork 14479 (.fork 14475 (.fork 14474 (.fork 14473
    (.one 14473 Outputs.chunk14473) (.one 14474 Outputs.chunk14474)) (.one 14475 Outputs.chunk14475)) (.fork 14477
    (.one 14477 Outputs.chunk14477) (.one 14479 Outputs.chunk14479))) (.fork 14482 (.fork 14481 (.one 14481
    Outputs.chunk14481) (.one 14482 Outputs.chunk14482)) (.fork 14483 (.one 14483 Outputs.chunk14483) (.one 14484
    Outputs.chunk14484)))) (.fork 14489 (.fork 14486 (.fork 14485 (.one 14485 Outputs.chunk14485) (.one 14486
    Outputs.chunk14486)) (.fork 14488 (.one 14488 Outputs.chunk14488) (.one 14489 Outputs.chunk14489))) (.fork 14491
    (.fork 14490 (.one 14490 Outputs.chunk14490) (.one 14491 Outputs.chunk14491)) (.fork 14494 (.one 14494
    Outputs.chunk14494) (.one 14495 Outputs.chunk14495))))) (.fork 14512 (.fork 14501 (.fork 14498 (.fork 14497
    (.fork 14496 (.one 14496 Outputs.chunk14496) (.one 14497 Outputs.chunk14497)) (.one 14498 Outputs.chunk14498))
    (.fork 14499 (.one 14499 Outputs.chunk14499) (.one 14501 Outputs.chunk14501))) (.fork 14503 (.fork 14502
    (.one 14502 Outputs.chunk14502) (.one 14503 Outputs.chunk14503)) (.fork 14504 (.one 14504 Outputs.chunk14504)
    (.one 14512 Outputs.chunk14512)))) (.fork 14516 (.fork 14514 (.fork 14513 (.one 14513 Outputs.chunk14513)
    (.one 14514 Outputs.chunk14514)) (.fork 14515 (.one 14515 Outputs.chunk14515) (.one 14516 Outputs.chunk14516)))
    (.fork 14518 (.fork 14517 (.one 14517 Outputs.chunk14517) (.one 14518 Outputs.chunk14518)) (.fork 14519
    (.one 14519 Outputs.chunk14519) (.one 14520 Outputs.chunk14520))))))) (.fork 15281 (.fork 15264 (.fork 14530
    (.fork 14526 (.fork 14524 (.fork 14522 (.fork 14521 (.one 14521 Outputs.chunk14521) (.one 14522
    Outputs.chunk14522)) (.one 14524 Outputs.chunk14524)) (.fork 14525 (.one 14525 Outputs.chunk14525) (.one 14526
    Outputs.chunk14526))) (.fork 14528 (.fork 14527 (.one 14527 Outputs.chunk14527) (.one 14528 Outputs.chunk14528))
    (.fork 14529 (.one 14529 Outputs.chunk14529) (.one 14530 Outputs.chunk14530)))) (.fork 15260 (.fork 14533
    (.fork 14532 (.fork 14531 (.one 14531 Outputs.chunk14531) (.one 14532 Outputs.chunk14532)) (.one 14533
    Outputs.chunk14533)) (.fork 15259 (.one 15259 Outputs.chunk15259) (.one 15260 Outputs.chunk15260))) (.fork 15262
    (.fork 15261 (.one 15261 Outputs.chunk15261) (.one 15262 Outputs.chunk15262)) (.fork 15263 (.one 15263
    Outputs.chunk15263) (.one 15264 Outputs.chunk15264))))) (.fork 15273 (.fork 15269 (.fork 15267 (.fork 15266
    (.fork 15265 (.one 15265 Outputs.chunk15265) (.one 15266 Outputs.chunk15266)) (.one 15267 Outputs.chunk15267))
    (.fork 15268 (.one 15268 Outputs.chunk15268) (.one 15269 Outputs.chunk15269))) (.fork 15271 (.fork 15270
    (.one 15270 Outputs.chunk15270) (.one 15271 Outputs.chunk15271)) (.fork 15272 (.one 15272 Outputs.chunk15272)
    (.one 15273 Outputs.chunk15273)))) (.fork 15277 (.fork 15275 (.fork 15274 (.one 15274 Outputs.chunk15274)
    (.one 15275 Outputs.chunk15275)) (.fork 15276 (.one 15276 Outputs.chunk15276) (.one 15277 Outputs.chunk15277)))
    (.fork 15279 (.fork 15278 (.one 15278 Outputs.chunk15278) (.one 15279 Outputs.chunk15279)) (.fork 15280
    (.one 15280 Outputs.chunk15280) (.one 15281 Outputs.chunk15281)))))) (.fork 15298 (.fork 15290 (.fork 15286
    (.fork 15284 (.fork 15283 (.fork 15282 (.one 15282 Outputs.chunk15282) (.one 15283 Outputs.chunk15283))
    (.one 15284 Outputs.chunk15284)) (.fork 15285 (.one 15285 Outputs.chunk15285) (.one 15286 Outputs.chunk15286)))
    (.fork 15288 (.fork 15287 (.one 15287 Outputs.chunk15287) (.one 15288 Outputs.chunk15288)) (.fork 15289
    (.one 15289 Outputs.chunk15289) (.one 15290 Outputs.chunk15290)))) (.fork 15294 (.fork 15292 (.fork 15291
    (.one 15291 Outputs.chunk15291) (.one 15292 Outputs.chunk15292)) (.fork 15293 (.one 15293 Outputs.chunk15293)
    (.one 15294 Outputs.chunk15294))) (.fork 15296 (.fork 15295 (.one 15295 Outputs.chunk15295) (.one 15296
    Outputs.chunk15296)) (.fork 15297 (.one 15297 Outputs.chunk15297) (.one 15298 Outputs.chunk15298)))))
    (.fork 15307 (.fork 15303 (.fork 15301 (.fork 15300 (.fork 15299 (.one 15299 Outputs.chunk15299) (.one 15300
    Outputs.chunk15300)) (.one 15301 Outputs.chunk15301)) (.fork 15302 (.one 15302 Outputs.chunk15302) (.one 15303
    Outputs.chunk15303))) (.fork 15305 (.fork 15304 (.one 15304 Outputs.chunk15304) (.one 15305 Outputs.chunk15305))
    (.fork 15306 (.one 15306 Outputs.chunk15306) (.one 15307 Outputs.chunk15307)))) (.fork 15311 (.fork 15309
    (.fork 15308 (.one 15308 Outputs.chunk15308) (.one 15309 Outputs.chunk15309)) (.fork 15310 (.one 15310
    Outputs.chunk15310) (.one 15311 Outputs.chunk15311))) (.fork 15313 (.fork 15312 (.one 15312 Outputs.chunk15312)
    (.one 15313 Outputs.chunk15313)) (.fork 15314 (.one 15314 Outputs.chunk15314) (.one 15315
    Outputs.chunk15315))))))))
  cstart := ChunkTree.get (.fork 156 (.fork 155 (.one 155 CopyStarts.chunk00155) (.one 156 CopyStarts.chunk00156))
    (.fork 157 (.one 157 CopyStarts.chunk00157) (.one 172 CopyStarts.chunk00172)))
  copy := ChunkTree.get (.fork 1104 (.fork 1023 (.fork 1021 (.fork 1020 (.fork 1019 (.one 1019 Copies.chunk01019)
    (.one 1020 Copies.chunk01020)) (.one 1021 Copies.chunk01021)) (.fork 1022 (.one 1022 Copies.chunk01022)
    (.one 1023 Copies.chunk01023))) (.fork 1026 (.fork 1025 (.fork 1024 (.one 1024 Copies.chunk01024) (.one 1025
    Copies.chunk01025)) (.one 1026 Copies.chunk01026)) (.fork 1103 (.one 1103 Copies.chunk01103) (.one 1104
    Copies.chunk01104)))) (.fork 1109 (.fork 1107 (.fork 1106 (.fork 1105 (.one 1105 Copies.chunk01105) (.one 1106
    Copies.chunk01106)) (.one 1107 Copies.chunk01107)) (.fork 1108 (.one 1108 Copies.chunk01108) (.one 1109
    Copies.chunk01109))) (.fork 1112 (.fork 1111 (.fork 1110 (.one 1110 Copies.chunk01110) (.one 1111
    Copies.chunk01111)) (.one 1112 Copies.chunk01112)) (.fork 1113 (.one 1113 Copies.chunk01113) (.one 1114
    Copies.chunk01114)))))
  label := ChunkTree.get (.fork 80 (.fork 72 (.fork 69 (.fork 67 (.fork 66 (.one 66 Labels.chunk00066) (.one 67
    Labels.chunk00067)) (.fork 68 (.one 68 Labels.chunk00068) (.one 69 Labels.chunk00069))) (.fork 71 (.fork 70
    (.one 70 Labels.chunk00070) (.one 71 Labels.chunk00071)) (.one 72 Labels.chunk00072))) (.fork 76 (.fork 75
    (.fork 74 (.one 74 Labels.chunk00074) (.one 75 Labels.chunk00075)) (.one 76 Labels.chunk00076)) (.fork 79
    (.fork 78 (.one 78 Labels.chunk00078) (.one 79 Labels.chunk00079)) (.one 80 Labels.chunk00080)))) (.fork 87
    (.fork 84 (.fork 83 (.fork 81 (.one 81 Labels.chunk00081) (.one 83 Labels.chunk00083)) (.one 84
    Labels.chunk00084)) (.fork 86 (.fork 85 (.one 85 Labels.chunk00085) (.one 86 Labels.chunk00086)) (.one 87
    Labels.chunk00087))) (.fork 91 (.fork 90 (.fork 88 (.one 88 Labels.chunk00088) (.one 90 Labels.chunk00090))
    (.one 91 Labels.chunk00091)) (.fork 93 (.fork 92 (.one 92 Labels.chunk00092) (.one 93 Labels.chunk00093))
    (.one 94 Labels.chunk00094)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 352256 to 352263. -/
theorem rows000 : run test 352256 8 = true := by decide +kernel
/-- Rows 352264 to 352271. -/
theorem rows001 : run test 352264 8 = true := by decide +kernel
/-- Rows 352272 to 352279. -/
theorem rows002 : run test 352272 8 = true := by decide +kernel
/-- Rows 352280 to 352287. -/
theorem rows003 : run test 352280 8 = true := by decide +kernel
/-- Rows 352288 to 352295. -/
theorem rows004 : run test 352288 8 = true := by decide +kernel
/-- Rows 352296 to 352303. -/
theorem rows005 : run test 352296 8 = true := by decide +kernel
/-- Rows 352304 to 352311. -/
theorem rows006 : run test 352304 8 = true := by decide +kernel
/-- Rows 352312 to 352319. -/
theorem rows007 : run test 352312 8 = true := by decide +kernel
/-- Rows 352320 to 352327. -/
theorem rows008 : run test 352320 8 = true := by decide +kernel
/-- Rows 352328 to 352335. -/
theorem rows009 : run test 352328 8 = true := by decide +kernel
/-- Rows 352336 to 352343. -/
theorem rows010 : run test 352336 8 = true := by decide +kernel
/-- Rows 352344 to 352351. -/
theorem rows011 : run test 352344 8 = true := by decide +kernel
/-- Rows 352352 to 352359. -/
theorem rows012 : run test 352352 8 = true := by decide +kernel
/-- Rows 352360 to 352367. -/
theorem rows013 : run test 352360 8 = true := by decide +kernel
/-- Rows 352368 to 352375. -/
theorem rows014 : run test 352368 8 = true := by decide +kernel
/-- Rows 352376 to 352383. -/
theorem rows015 : run test 352376 8 = true := by decide +kernel
/-- Rows 352384 to 352391. -/
theorem rows016 : run test 352384 8 = true := by decide +kernel
/-- Rows 352392 to 352399. -/
theorem rows017 : run test 352392 8 = true := by decide +kernel
/-- Rows 352400 to 352407. -/
theorem rows018 : run test 352400 8 = true := by decide +kernel
/-- Rows 352408 to 352415. -/
theorem rows019 : run test 352408 8 = true := by decide +kernel
/-- Rows 352416 to 352423. -/
theorem rows020 : run test 352416 8 = true := by decide +kernel
/-- Rows 352424 to 352431. -/
theorem rows021 : run test 352424 8 = true := by decide +kernel
/-- Rows 352432 to 352439. -/
theorem rows022 : run test 352432 8 = true := by decide +kernel
/-- Rows 352440 to 352447. -/
theorem rows023 : run test 352440 8 = true := by decide +kernel
/-- Rows 352448 to 352455. -/
theorem rows024 : run test 352448 8 = true := by decide +kernel
/-- Rows 352456 to 352463. -/
theorem rows025 : run test 352456 8 = true := by decide +kernel
/-- Rows 352464 to 352471. -/
theorem rows026 : run test 352464 8 = true := by decide +kernel
/-- Rows 352472 to 352479. -/
theorem rows027 : run test 352472 8 = true := by decide +kernel
/-- Rows 352480 to 352487. -/
theorem rows028 : run test 352480 8 = true := by decide +kernel
/-- Rows 352488 to 352495. -/
theorem rows029 : run test 352488 8 = true := by decide +kernel
/-- Rows 352496 to 352503. -/
theorem rows030 : run test 352496 8 = true := by decide +kernel
/-- Rows 352504 to 352511. -/
theorem rows031 : run test 352504 8 = true := by decide +kernel
/-- Rows 352512 to 352519. -/
theorem rows032 : run test 352512 8 = true := by decide +kernel
/-- Rows 352520 to 352527. -/
theorem rows033 : run test 352520 8 = true := by decide +kernel
/-- Rows 352528 to 352535. -/
theorem rows034 : run test 352528 8 = true := by decide +kernel
/-- Rows 352536 to 352543. -/
theorem rows035 : run test 352536 8 = true := by decide +kernel
/-- Rows 352544 to 352551. -/
theorem rows036 : run test 352544 8 = true := by decide +kernel
/-- Rows 352552 to 352559. -/
theorem rows037 : run test 352552 8 = true := by decide +kernel
/-- Rows 352560 to 352567. -/
theorem rows038 : run test 352560 8 = true := by decide +kernel
/-- Rows 352568 to 352575. -/
theorem rows039 : run test 352568 8 = true := by decide +kernel
/-- Rows 352576 to 352583. -/
theorem rows040 : run test 352576 8 = true := by decide +kernel
/-- Rows 352584 to 352591. -/
theorem rows041 : run test 352584 8 = true := by decide +kernel
/-- Rows 352592 to 352599. -/
theorem rows042 : run test 352592 8 = true := by decide +kernel
/-- Rows 352600 to 352607. -/
theorem rows043 : run test 352600 8 = true := by decide +kernel
/-- Rows 352608 to 352615. -/
theorem rows044 : run test 352608 8 = true := by decide +kernel
/-- Rows 352616 to 352623. -/
theorem rows045 : run test 352616 8 = true := by decide +kernel
/-- Rows 352624 to 352631. -/
theorem rows046 : run test 352624 8 = true := by decide +kernel
/-- Rows 352632 to 352639. -/
theorem rows047 : run test 352632 8 = true := by decide +kernel
/-- Rows 352640 to 352647. -/
theorem rows048 : run test 352640 8 = true := by decide +kernel
/-- Rows 352648 to 352655. -/
theorem rows049 : run test 352648 8 = true := by decide +kernel
/-- Rows 352656 to 352663. -/
theorem rows050 : run test 352656 8 = true := by decide +kernel
/-- Rows 352664 to 352671. -/
theorem rows051 : run test 352664 8 = true := by decide +kernel
/-- Rows 352672 to 352679. -/
theorem rows052 : run test 352672 8 = true := by decide +kernel
/-- Rows 352680 to 352687. -/
theorem rows053 : run test 352680 8 = true := by decide +kernel
/-- Rows 352688 to 352695. -/
theorem rows054 : run test 352688 8 = true := by decide +kernel
/-- Rows 352696 to 352703. -/
theorem rows055 : run test 352696 8 = true := by decide +kernel
/-- Rows 352704 to 352711. -/
theorem rows056 : run test 352704 8 = true := by decide +kernel
/-- Rows 352712 to 352719. -/
theorem rows057 : run test 352712 8 = true := by decide +kernel
/-- Rows 352720 to 352727. -/
theorem rows058 : run test 352720 8 = true := by decide +kernel
/-- Rows 352728 to 352735. -/
theorem rows059 : run test 352728 8 = true := by decide +kernel
/-- Rows 352736 to 352743. -/
theorem rows060 : run test 352736 8 = true := by decide +kernel
/-- Rows 352744 to 352751. -/
theorem rows061 : run test 352744 8 = true := by decide +kernel
/-- Rows 352752 to 352759. -/
theorem rows062 : run test 352752 8 = true := by decide +kernel
/-- Rows 352760 to 352767. -/
theorem rows063 : run test 352760 8 = true := by decide +kernel
/-- Rows 352768 to 352775. -/
theorem rows064 : run test 352768 8 = true := by decide +kernel
/-- Rows 352776 to 352783. -/
theorem rows065 : run test 352776 8 = true := by decide +kernel
/-- Rows 352784 to 352791. -/
theorem rows066 : run test 352784 8 = true := by decide +kernel
/-- Rows 352792 to 352799. -/
theorem rows067 : run test 352792 8 = true := by decide +kernel
/-- Rows 352800 to 352807. -/
theorem rows068 : run test 352800 8 = true := by decide +kernel
/-- Rows 352808 to 352815. -/
theorem rows069 : run test 352808 8 = true := by decide +kernel
/-- Rows 352816 to 352823. -/
theorem rows070 : run test 352816 8 = true := by decide +kernel
/-- Rows 352824 to 352831. -/
theorem rows071 : run test 352824 8 = true := by decide +kernel
/-- Rows 352832 to 352839. -/
theorem rows072 : run test 352832 8 = true := by decide +kernel
/-- Rows 352840 to 352847. -/
theorem rows073 : run test 352840 8 = true := by decide +kernel
/-- Rows 352848 to 352855. -/
theorem rows074 : run test 352848 8 = true := by decide +kernel
/-- Rows 352856 to 352863. -/
theorem rows075 : run test 352856 8 = true := by decide +kernel
/-- Rows 352864 to 352871. -/
theorem rows076 : run test 352864 8 = true := by decide +kernel
/-- Rows 352872 to 352879. -/
theorem rows077 : run test 352872 8 = true := by decide +kernel
/-- Rows 352880 to 352887. -/
theorem rows078 : run test 352880 8 = true := by decide +kernel
/-- Rows 352888 to 352895. -/
theorem rows079 : run test 352888 8 = true := by decide +kernel
/-- Rows 352896 to 352903. -/
theorem rows080 : run test 352896 8 = true := by decide +kernel
/-- Rows 352904 to 352911. -/
theorem rows081 : run test 352904 8 = true := by decide +kernel
/-- Rows 352912 to 352919. -/
theorem rows082 : run test 352912 8 = true := by decide +kernel
/-- Rows 352920 to 352927. -/
theorem rows083 : run test 352920 8 = true := by decide +kernel
/-- Rows 352928 to 352935. -/
theorem rows084 : run test 352928 8 = true := by decide +kernel
/-- Rows 352936 to 352943. -/
theorem rows085 : run test 352936 8 = true := by decide +kernel
/-- Rows 352944 to 352951. -/
theorem rows086 : run test 352944 8 = true := by decide +kernel
/-- Rows 352952 to 352959. -/
theorem rows087 : run test 352952 8 = true := by decide +kernel
/-- Rows 352960 to 352967. -/
theorem rows088 : run test 352960 8 = true := by decide +kernel
/-- Rows 352968 to 352975. -/
theorem rows089 : run test 352968 8 = true := by decide +kernel
/-- Rows 352976 to 352983. -/
theorem rows090 : run test 352976 8 = true := by decide +kernel
/-- Rows 352984 to 352991. -/
theorem rows091 : run test 352984 8 = true := by decide +kernel
/-- Rows 352992 to 352999. -/
theorem rows092 : run test 352992 8 = true := by decide +kernel
/-- Rows 353000 to 353007. -/
theorem rows093 : run test 353000 8 = true := by decide +kernel
/-- Rows 353008 to 353015. -/
theorem rows094 : run test 353008 8 = true := by decide +kernel
/-- Rows 353016 to 353023. -/
theorem rows095 : run test 353016 8 = true := by decide +kernel
/-- Rows 353024 to 353031. -/
theorem rows096 : run test 353024 8 = true := by decide +kernel
/-- Rows 353032 to 353039. -/
theorem rows097 : run test 353032 8 = true := by decide +kernel
/-- Rows 353040 to 353047. -/
theorem rows098 : run test 353040 8 = true := by decide +kernel
/-- Rows 353048 to 353055. -/
theorem rows099 : run test 353048 8 = true := by decide +kernel
/-- Rows 353056 to 353063. -/
theorem rows100 : run test 353056 8 = true := by decide +kernel
/-- Rows 353064 to 353071. -/
theorem rows101 : run test 353064 8 = true := by decide +kernel
/-- Rows 353072 to 353079. -/
theorem rows102 : run test 353072 8 = true := by decide +kernel
/-- Rows 353080 to 353087. -/
theorem rows103 : run test 353080 8 = true := by decide +kernel
/-- Rows 353088 to 353095. -/
theorem rows104 : run test 353088 8 = true := by decide +kernel
/-- Rows 353096 to 353103. -/
theorem rows105 : run test 353096 8 = true := by decide +kernel
/-- Rows 353104 to 353111. -/
theorem rows106 : run test 353104 8 = true := by decide +kernel
/-- Rows 353112 to 353119. -/
theorem rows107 : run test 353112 8 = true := by decide +kernel
/-- Rows 353120 to 353127. -/
theorem rows108 : run test 353120 8 = true := by decide +kernel
/-- Rows 353128 to 353135. -/
theorem rows109 : run test 353128 8 = true := by decide +kernel
/-- Rows 353136 to 353143. -/
theorem rows110 : run test 353136 8 = true := by decide +kernel
/-- Rows 353144 to 353151. -/
theorem rows111 : run test 353144 8 = true := by decide +kernel
/-- Rows 353152 to 353159. -/
theorem rows112 : run test 353152 8 = true := by decide +kernel
/-- Rows 353160 to 353167. -/
theorem rows113 : run test 353160 8 = true := by decide +kernel
/-- Rows 353168 to 353175. -/
theorem rows114 : run test 353168 8 = true := by decide +kernel
/-- Rows 353176 to 353183. -/
theorem rows115 : run test 353176 8 = true := by decide +kernel
/-- Rows 353184 to 353191. -/
theorem rows116 : run test 353184 8 = true := by decide +kernel
/-- Rows 353192 to 353199. -/
theorem rows117 : run test 353192 8 = true := by decide +kernel
/-- Rows 353200 to 353207. -/
theorem rows118 : run test 353200 8 = true := by decide +kernel
/-- Rows 353208 to 353215. -/
theorem rows119 : run test 353208 8 = true := by decide +kernel
/-- Rows 353216 to 353223. -/
theorem rows120 : run test 353216 8 = true := by decide +kernel
/-- Rows 353224 to 353231. -/
theorem rows121 : run test 353224 8 = true := by decide +kernel
/-- Rows 353232 to 353239. -/
theorem rows122 : run test 353232 8 = true := by decide +kernel
/-- Rows 353240 to 353247. -/
theorem rows123 : run test 353240 8 = true := by decide +kernel
/-- Rows 353248 to 353255. -/
theorem rows124 : run test 353248 8 = true := by decide +kernel
/-- Rows 353256 to 353263. -/
theorem rows125 : run test 353256 8 = true := by decide +kernel
/-- Rows 353264 to 353271. -/
theorem rows126 : run test 353264 8 = true := by decide +kernel
/-- Rows 353272 to 353279. -/
theorem rows127 : run test 353272 8 = true := by decide +kernel

/-- Rows 352256 to 352383 pass. -/
theorem upto0016 : Upto test 352256 128 :=
  Upto.nil (p := test) (a := 352256) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 352256 to 352511 pass. -/
theorem upto0032 : Upto test 352256 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 352256 to 352639 pass. -/
theorem upto0048 : Upto test 352256 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 352256 to 352767 pass. -/
theorem upto0064 : Upto test 352256 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 352256 to 352895 pass. -/
theorem upto0080 : Upto test 352256 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 352256 to 353023 pass. -/
theorem upto0096 : Upto test 352256 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 352256 to 353151 pass. -/
theorem upto0112 : Upto test 352256 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 352256 to 353279 pass. -/
theorem rows : Upto test 352256 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part344
