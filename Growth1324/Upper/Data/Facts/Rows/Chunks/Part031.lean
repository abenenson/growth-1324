import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part031

/-! Rows 31744 to 32767 of the row test, window 31 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part031` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part031
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,38,43,44,45,46,47,123,124,125,126,127],[31],[0,4,5,15,16],[132,133,
    134,135,136,1226,1227,1228,1229,1230,1379,1380,1381,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,
    1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407,1408,1409,1410,1411,1412,1413,1414,1415,
    1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,
    1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,
    1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,
    1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1501,1502,1509,
    1516,2445,2446,2447,2448,2449,2450,2451,2452,2453,2454,2455,2456,2457,2458,2459,2460,2461],[5,15,16],[187,188,
    189],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 46 (.fork 43 (.fork 38 (.fork 4 (.one 4 Edges.chunk00004) (.one 38 Edges.chunk00038))
    (.one 43 Edges.chunk00043)) (.fork 45 (.fork 44 (.one 44 Edges.chunk00044) (.one 45 Edges.chunk00045)) (.one 46
    Edges.chunk00046))) (.fork 124 (.fork 123 (.fork 47 (.one 47 Edges.chunk00047) (.one 123 Edges.chunk00123))
    (.one 124 Edges.chunk00124)) (.fork 126 (.fork 125 (.one 125 Edges.chunk00125) (.one 126 Edges.chunk00126))
    (.one 127 Edges.chunk00127))))
  gauge := ChunkTree.get (.one 31 Gauges.chunk00031)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 15 (.one 15 OutputStarts.chunk00015) (.one 16
    OutputStarts.chunk00016)))
  out := ChunkTree.get (.fork 1445 (.fork 1407 (.fork 1388 (.fork 1230 (.fork 136 (.fork 134 (.fork 133 (.fork 132
    (.one 132 Outputs.chunk00132) (.one 133 Outputs.chunk00133)) (.one 134 Outputs.chunk00134)) (.fork 135 (.one 135
    Outputs.chunk00135) (.one 136 Outputs.chunk00136))) (.fork 1228 (.fork 1227 (.fork 1226 (.one 1226
    Outputs.chunk01226) (.one 1227 Outputs.chunk01227)) (.one 1228 Outputs.chunk01228)) (.fork 1229 (.one 1229
    Outputs.chunk01229) (.one 1230 Outputs.chunk01230)))) (.fork 1383 (.fork 1381 (.fork 1380 (.fork 1379 (.one 1379
    Outputs.chunk01379) (.one 1380 Outputs.chunk01380)) (.one 1381 Outputs.chunk01381)) (.fork 1382 (.one 1382
    Outputs.chunk01382) (.one 1383 Outputs.chunk01383))) (.fork 1386 (.fork 1385 (.fork 1384 (.one 1384
    Outputs.chunk01384) (.one 1385 Outputs.chunk01385)) (.one 1386 Outputs.chunk01386)) (.fork 1387 (.one 1387
    Outputs.chunk01387) (.one 1388 Outputs.chunk01388))))) (.fork 1398 (.fork 1393 (.fork 1391 (.fork 1390
    (.fork 1389 (.one 1389 Outputs.chunk01389) (.one 1390 Outputs.chunk01390)) (.one 1391 Outputs.chunk01391))
    (.fork 1392 (.one 1392 Outputs.chunk01392) (.one 1393 Outputs.chunk01393))) (.fork 1396 (.fork 1395 (.fork 1394
    (.one 1394 Outputs.chunk01394) (.one 1395 Outputs.chunk01395)) (.one 1396 Outputs.chunk01396)) (.fork 1397
    (.one 1397 Outputs.chunk01397) (.one 1398 Outputs.chunk01398)))) (.fork 1403 (.fork 1401 (.fork 1400 (.fork 1399
    (.one 1399 Outputs.chunk01399) (.one 1400 Outputs.chunk01400)) (.one 1401 Outputs.chunk01401)) (.fork 1402
    (.one 1402 Outputs.chunk01402) (.one 1403 Outputs.chunk01403))) (.fork 1405 (.fork 1404 (.one 1404
    Outputs.chunk01404) (.one 1405 Outputs.chunk01405)) (.fork 1406 (.one 1406 Outputs.chunk01406) (.one 1407
    Outputs.chunk01407)))))) (.fork 1426 (.fork 1417 (.fork 1412 (.fork 1410 (.fork 1409 (.fork 1408 (.one 1408
    Outputs.chunk01408) (.one 1409 Outputs.chunk01409)) (.one 1410 Outputs.chunk01410)) (.fork 1411 (.one 1411
    Outputs.chunk01411) (.one 1412 Outputs.chunk01412))) (.fork 1415 (.fork 1414 (.fork 1413 (.one 1413
    Outputs.chunk01413) (.one 1414 Outputs.chunk01414)) (.one 1415 Outputs.chunk01415)) (.fork 1416 (.one 1416
    Outputs.chunk01416) (.one 1417 Outputs.chunk01417)))) (.fork 1422 (.fork 1420 (.fork 1419 (.fork 1418 (.one 1418
    Outputs.chunk01418) (.one 1419 Outputs.chunk01419)) (.one 1420 Outputs.chunk01420)) (.fork 1421 (.one 1421
    Outputs.chunk01421) (.one 1422 Outputs.chunk01422))) (.fork 1424 (.fork 1423 (.one 1423 Outputs.chunk01423)
    (.one 1424 Outputs.chunk01424)) (.fork 1425 (.one 1425 Outputs.chunk01425) (.one 1426 Outputs.chunk01426)))))
    (.fork 1436 (.fork 1431 (.fork 1429 (.fork 1428 (.fork 1427 (.one 1427 Outputs.chunk01427) (.one 1428
    Outputs.chunk01428)) (.one 1429 Outputs.chunk01429)) (.fork 1430 (.one 1430 Outputs.chunk01430) (.one 1431
    Outputs.chunk01431))) (.fork 1434 (.fork 1433 (.fork 1432 (.one 1432 Outputs.chunk01432) (.one 1433
    Outputs.chunk01433)) (.one 1434 Outputs.chunk01434)) (.fork 1435 (.one 1435 Outputs.chunk01435) (.one 1436
    Outputs.chunk01436)))) (.fork 1441 (.fork 1439 (.fork 1438 (.fork 1437 (.one 1437 Outputs.chunk01437) (.one 1438
    Outputs.chunk01438)) (.one 1439 Outputs.chunk01439)) (.fork 1440 (.one 1440 Outputs.chunk01440) (.one 1441
    Outputs.chunk01441))) (.fork 1443 (.fork 1442 (.one 1442 Outputs.chunk01442) (.one 1443 Outputs.chunk01443))
    (.fork 1444 (.one 1444 Outputs.chunk01444) (.one 1445 Outputs.chunk01445))))))) (.fork 1483 (.fork 1464
    (.fork 1455 (.fork 1450 (.fork 1448 (.fork 1447 (.fork 1446 (.one 1446 Outputs.chunk01446) (.one 1447
    Outputs.chunk01447)) (.one 1448 Outputs.chunk01448)) (.fork 1449 (.one 1449 Outputs.chunk01449) (.one 1450
    Outputs.chunk01450))) (.fork 1453 (.fork 1452 (.fork 1451 (.one 1451 Outputs.chunk01451) (.one 1452
    Outputs.chunk01452)) (.one 1453 Outputs.chunk01453)) (.fork 1454 (.one 1454 Outputs.chunk01454) (.one 1455
    Outputs.chunk01455)))) (.fork 1460 (.fork 1458 (.fork 1457 (.fork 1456 (.one 1456 Outputs.chunk01456) (.one 1457
    Outputs.chunk01457)) (.one 1458 Outputs.chunk01458)) (.fork 1459 (.one 1459 Outputs.chunk01459) (.one 1460
    Outputs.chunk01460))) (.fork 1462 (.fork 1461 (.one 1461 Outputs.chunk01461) (.one 1462 Outputs.chunk01462))
    (.fork 1463 (.one 1463 Outputs.chunk01463) (.one 1464 Outputs.chunk01464))))) (.fork 1474 (.fork 1469 (.fork 1467
    (.fork 1466 (.fork 1465 (.one 1465 Outputs.chunk01465) (.one 1466 Outputs.chunk01466)) (.one 1467
    Outputs.chunk01467)) (.fork 1468 (.one 1468 Outputs.chunk01468) (.one 1469 Outputs.chunk01469))) (.fork 1472
    (.fork 1471 (.fork 1470 (.one 1470 Outputs.chunk01470) (.one 1471 Outputs.chunk01471)) (.one 1472
    Outputs.chunk01472)) (.fork 1473 (.one 1473 Outputs.chunk01473) (.one 1474 Outputs.chunk01474)))) (.fork 1479
    (.fork 1477 (.fork 1476 (.fork 1475 (.one 1475 Outputs.chunk01475) (.one 1476 Outputs.chunk01476)) (.one 1477
    Outputs.chunk01477)) (.fork 1478 (.one 1478 Outputs.chunk01478) (.one 1479 Outputs.chunk01479))) (.fork 1481
    (.fork 1480 (.one 1480 Outputs.chunk01480) (.one 1481 Outputs.chunk01481)) (.fork 1482 (.one 1482
    Outputs.chunk01482) (.one 1483 Outputs.chunk01483)))))) (.fork 1502 (.fork 1493 (.fork 1488 (.fork 1486
    (.fork 1485 (.fork 1484 (.one 1484 Outputs.chunk01484) (.one 1485 Outputs.chunk01485)) (.one 1486
    Outputs.chunk01486)) (.fork 1487 (.one 1487 Outputs.chunk01487) (.one 1488 Outputs.chunk01488))) (.fork 1491
    (.fork 1490 (.fork 1489 (.one 1489 Outputs.chunk01489) (.one 1490 Outputs.chunk01490)) (.one 1491
    Outputs.chunk01491)) (.fork 1492 (.one 1492 Outputs.chunk01492) (.one 1493 Outputs.chunk01493)))) (.fork 1498
    (.fork 1496 (.fork 1495 (.fork 1494 (.one 1494 Outputs.chunk01494) (.one 1495 Outputs.chunk01495)) (.one 1496
    Outputs.chunk01496)) (.fork 1497 (.one 1497 Outputs.chunk01497) (.one 1498 Outputs.chunk01498))) (.fork 1500
    (.fork 1499 (.one 1499 Outputs.chunk01499) (.one 1500 Outputs.chunk01500)) (.fork 1501 (.one 1501
    Outputs.chunk01501) (.one 1502 Outputs.chunk01502))))) (.fork 2452 (.fork 2447 (.fork 2445 (.fork 1516
    (.fork 1509 (.one 1509 Outputs.chunk01509) (.one 1516 Outputs.chunk01516)) (.one 2445 Outputs.chunk02445))
    (.fork 2446 (.one 2446 Outputs.chunk02446) (.one 2447 Outputs.chunk02447))) (.fork 2450 (.fork 2449 (.fork 2448
    (.one 2448 Outputs.chunk02448) (.one 2449 Outputs.chunk02449)) (.one 2450 Outputs.chunk02450)) (.fork 2451
    (.one 2451 Outputs.chunk02451) (.one 2452 Outputs.chunk02452)))) (.fork 2457 (.fork 2455 (.fork 2454 (.fork 2453
    (.one 2453 Outputs.chunk02453) (.one 2454 Outputs.chunk02454)) (.one 2455 Outputs.chunk02455)) (.fork 2456
    (.one 2456 Outputs.chunk02456) (.one 2457 Outputs.chunk02457))) (.fork 2459 (.fork 2458 (.one 2458
    Outputs.chunk02458) (.one 2459 Outputs.chunk02459)) (.fork 2460 (.one 2460 Outputs.chunk02460) (.one 2461
    Outputs.chunk02461))))))))
  cstart := ChunkTree.get (.fork 15 (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 15 CopyStarts.chunk00015)) (.one 16
    CopyStarts.chunk00016))
  copy := ChunkTree.get (.fork 188 (.fork 187 (.one 187 Copies.chunk00187) (.one 188 Copies.chunk00188)) (.one 189
    Copies.chunk00189))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 31744 to 31751. -/
theorem rows000 : run test 31744 8 = true := by decide +kernel
/-- Rows 31752 to 31759. -/
theorem rows001 : run test 31752 8 = true := by decide +kernel
/-- Rows 31760 to 31767. -/
theorem rows002 : run test 31760 8 = true := by decide +kernel
/-- Rows 31768 to 31775. -/
theorem rows003 : run test 31768 8 = true := by decide +kernel
/-- Rows 31776 to 31783. -/
theorem rows004 : run test 31776 8 = true := by decide +kernel
/-- Rows 31784 to 31791. -/
theorem rows005 : run test 31784 8 = true := by decide +kernel
/-- Rows 31792 to 31799. -/
theorem rows006 : run test 31792 8 = true := by decide +kernel
/-- Rows 31800 to 31807. -/
theorem rows007 : run test 31800 8 = true := by decide +kernel
/-- Rows 31808 to 31815. -/
theorem rows008 : run test 31808 8 = true := by decide +kernel
/-- Rows 31816 to 31823. -/
theorem rows009 : run test 31816 8 = true := by decide +kernel
/-- Rows 31824 to 31831. -/
theorem rows010 : run test 31824 8 = true := by decide +kernel
/-- Rows 31832 to 31839. -/
theorem rows011 : run test 31832 8 = true := by decide +kernel
/-- Rows 31840 to 31847. -/
theorem rows012 : run test 31840 8 = true := by decide +kernel
/-- Rows 31848 to 31855. -/
theorem rows013 : run test 31848 8 = true := by decide +kernel
/-- Rows 31856 to 31863. -/
theorem rows014 : run test 31856 8 = true := by decide +kernel
/-- Rows 31864 to 31871. -/
theorem rows015 : run test 31864 8 = true := by decide +kernel
/-- Rows 31872 to 31879. -/
theorem rows016 : run test 31872 8 = true := by decide +kernel
/-- Rows 31880 to 31887. -/
theorem rows017 : run test 31880 8 = true := by decide +kernel
/-- Rows 31888 to 31895. -/
theorem rows018 : run test 31888 8 = true := by decide +kernel
/-- Rows 31896 to 31903. -/
theorem rows019 : run test 31896 8 = true := by decide +kernel
/-- Rows 31904 to 31911. -/
theorem rows020 : run test 31904 8 = true := by decide +kernel
/-- Rows 31912 to 31919. -/
theorem rows021 : run test 31912 8 = true := by decide +kernel
/-- Rows 31920 to 31927. -/
theorem rows022 : run test 31920 8 = true := by decide +kernel
/-- Rows 31928 to 31935. -/
theorem rows023 : run test 31928 8 = true := by decide +kernel
/-- Rows 31936 to 31943. -/
theorem rows024 : run test 31936 8 = true := by decide +kernel
/-- Rows 31944 to 31951. -/
theorem rows025 : run test 31944 8 = true := by decide +kernel
/-- Rows 31952 to 31959. -/
theorem rows026 : run test 31952 8 = true := by decide +kernel
/-- Rows 31960 to 31967. -/
theorem rows027 : run test 31960 8 = true := by decide +kernel
/-- Rows 31968 to 31975. -/
theorem rows028 : run test 31968 8 = true := by decide +kernel
/-- Rows 31976 to 31983. -/
theorem rows029 : run test 31976 8 = true := by decide +kernel
/-- Rows 31984 to 31991. -/
theorem rows030 : run test 31984 8 = true := by decide +kernel
/-- Rows 31992 to 31999. -/
theorem rows031 : run test 31992 8 = true := by decide +kernel
/-- Rows 32000 to 32007. -/
theorem rows032 : run test 32000 8 = true := by decide +kernel
/-- Rows 32008 to 32015. -/
theorem rows033 : run test 32008 8 = true := by decide +kernel
/-- Rows 32016 to 32023. -/
theorem rows034 : run test 32016 8 = true := by decide +kernel
/-- Rows 32024 to 32031. -/
theorem rows035 : run test 32024 8 = true := by decide +kernel
/-- Rows 32032 to 32039. -/
theorem rows036 : run test 32032 8 = true := by decide +kernel
/-- Rows 32040 to 32047. -/
theorem rows037 : run test 32040 8 = true := by decide +kernel
/-- Rows 32048 to 32055. -/
theorem rows038 : run test 32048 8 = true := by decide +kernel
/-- Rows 32056 to 32063. -/
theorem rows039 : run test 32056 8 = true := by decide +kernel
/-- Rows 32064 to 32071. -/
theorem rows040 : run test 32064 8 = true := by decide +kernel
/-- Rows 32072 to 32079. -/
theorem rows041 : run test 32072 8 = true := by decide +kernel
/-- Rows 32080 to 32087. -/
theorem rows042 : run test 32080 8 = true := by decide +kernel
/-- Rows 32088 to 32095. -/
theorem rows043 : run test 32088 8 = true := by decide +kernel
/-- Rows 32096 to 32103. -/
theorem rows044 : run test 32096 8 = true := by decide +kernel
/-- Rows 32104 to 32111. -/
theorem rows045 : run test 32104 8 = true := by decide +kernel
/-- Rows 32112 to 32119. -/
theorem rows046 : run test 32112 8 = true := by decide +kernel
/-- Rows 32120 to 32127. -/
theorem rows047 : run test 32120 8 = true := by decide +kernel
/-- Rows 32128 to 32135. -/
theorem rows048 : run test 32128 8 = true := by decide +kernel
/-- Rows 32136 to 32143. -/
theorem rows049 : run test 32136 8 = true := by decide +kernel
/-- Rows 32144 to 32151. -/
theorem rows050 : run test 32144 8 = true := by decide +kernel
/-- Rows 32152 to 32159. -/
theorem rows051 : run test 32152 8 = true := by decide +kernel
/-- Rows 32160 to 32167. -/
theorem rows052 : run test 32160 8 = true := by decide +kernel
/-- Rows 32168 to 32175. -/
theorem rows053 : run test 32168 8 = true := by decide +kernel
/-- Rows 32176 to 32183. -/
theorem rows054 : run test 32176 8 = true := by decide +kernel
/-- Rows 32184 to 32191. -/
theorem rows055 : run test 32184 8 = true := by decide +kernel
/-- Rows 32192 to 32199. -/
theorem rows056 : run test 32192 8 = true := by decide +kernel
/-- Rows 32200 to 32207. -/
theorem rows057 : run test 32200 8 = true := by decide +kernel
/-- Rows 32208 to 32215. -/
theorem rows058 : run test 32208 8 = true := by decide +kernel
/-- Rows 32216 to 32223. -/
theorem rows059 : run test 32216 8 = true := by decide +kernel
/-- Rows 32224 to 32231. -/
theorem rows060 : run test 32224 8 = true := by decide +kernel
/-- Rows 32232 to 32239. -/
theorem rows061 : run test 32232 8 = true := by decide +kernel
/-- Rows 32240 to 32247. -/
theorem rows062 : run test 32240 8 = true := by decide +kernel
/-- Rows 32248 to 32255. -/
theorem rows063 : run test 32248 8 = true := by decide +kernel
/-- Rows 32256 to 32263. -/
theorem rows064 : run test 32256 8 = true := by decide +kernel
/-- Rows 32264 to 32271. -/
theorem rows065 : run test 32264 8 = true := by decide +kernel
/-- Rows 32272 to 32279. -/
theorem rows066 : run test 32272 8 = true := by decide +kernel
/-- Rows 32280 to 32287. -/
theorem rows067 : run test 32280 8 = true := by decide +kernel
/-- Rows 32288 to 32295. -/
theorem rows068 : run test 32288 8 = true := by decide +kernel
/-- Rows 32296 to 32303. -/
theorem rows069 : run test 32296 8 = true := by decide +kernel
/-- Rows 32304 to 32311. -/
theorem rows070 : run test 32304 8 = true := by decide +kernel
/-- Rows 32312 to 32319. -/
theorem rows071 : run test 32312 8 = true := by decide +kernel
/-- Rows 32320 to 32327. -/
theorem rows072 : run test 32320 8 = true := by decide +kernel
/-- Rows 32328 to 32335. -/
theorem rows073 : run test 32328 8 = true := by decide +kernel
/-- Rows 32336 to 32343. -/
theorem rows074 : run test 32336 8 = true := by decide +kernel
/-- Rows 32344 to 32351. -/
theorem rows075 : run test 32344 8 = true := by decide +kernel
/-- Rows 32352 to 32359. -/
theorem rows076 : run test 32352 8 = true := by decide +kernel
/-- Rows 32360 to 32367. -/
theorem rows077 : run test 32360 8 = true := by decide +kernel
/-- Rows 32368 to 32375. -/
theorem rows078 : run test 32368 8 = true := by decide +kernel
/-- Rows 32376 to 32383. -/
theorem rows079 : run test 32376 8 = true := by decide +kernel
/-- Rows 32384 to 32391. -/
theorem rows080 : run test 32384 8 = true := by decide +kernel
/-- Rows 32392 to 32399. -/
theorem rows081 : run test 32392 8 = true := by decide +kernel
/-- Rows 32400 to 32407. -/
theorem rows082 : run test 32400 8 = true := by decide +kernel
/-- Rows 32408 to 32415. -/
theorem rows083 : run test 32408 8 = true := by decide +kernel
/-- Rows 32416 to 32423. -/
theorem rows084 : run test 32416 8 = true := by decide +kernel
/-- Rows 32424 to 32431. -/
theorem rows085 : run test 32424 8 = true := by decide +kernel
/-- Rows 32432 to 32439. -/
theorem rows086 : run test 32432 8 = true := by decide +kernel
/-- Rows 32440 to 32447. -/
theorem rows087 : run test 32440 8 = true := by decide +kernel
/-- Rows 32448 to 32455. -/
theorem rows088 : run test 32448 8 = true := by decide +kernel
/-- Rows 32456 to 32463. -/
theorem rows089 : run test 32456 8 = true := by decide +kernel
/-- Rows 32464 to 32471. -/
theorem rows090 : run test 32464 8 = true := by decide +kernel
/-- Rows 32472 to 32479. -/
theorem rows091 : run test 32472 8 = true := by decide +kernel
/-- Rows 32480 to 32487. -/
theorem rows092 : run test 32480 8 = true := by decide +kernel
/-- Rows 32488 to 32495. -/
theorem rows093 : run test 32488 8 = true := by decide +kernel
/-- Rows 32496 to 32503. -/
theorem rows094 : run test 32496 8 = true := by decide +kernel
/-- Rows 32504 to 32511. -/
theorem rows095 : run test 32504 8 = true := by decide +kernel
/-- Rows 32512 to 32519. -/
theorem rows096 : run test 32512 8 = true := by decide +kernel
/-- Rows 32520 to 32527. -/
theorem rows097 : run test 32520 8 = true := by decide +kernel
/-- Rows 32528 to 32535. -/
theorem rows098 : run test 32528 8 = true := by decide +kernel
/-- Rows 32536 to 32543. -/
theorem rows099 : run test 32536 8 = true := by decide +kernel
/-- Rows 32544 to 32551. -/
theorem rows100 : run test 32544 8 = true := by decide +kernel
/-- Rows 32552 to 32559. -/
theorem rows101 : run test 32552 8 = true := by decide +kernel
/-- Rows 32560 to 32567. -/
theorem rows102 : run test 32560 8 = true := by decide +kernel
/-- Rows 32568 to 32575. -/
theorem rows103 : run test 32568 8 = true := by decide +kernel
/-- Rows 32576 to 32583. -/
theorem rows104 : run test 32576 8 = true := by decide +kernel
/-- Rows 32584 to 32591. -/
theorem rows105 : run test 32584 8 = true := by decide +kernel
/-- Rows 32592 to 32599. -/
theorem rows106 : run test 32592 8 = true := by decide +kernel
/-- Rows 32600 to 32607. -/
theorem rows107 : run test 32600 8 = true := by decide +kernel
/-- Rows 32608 to 32615. -/
theorem rows108 : run test 32608 8 = true := by decide +kernel
/-- Rows 32616 to 32623. -/
theorem rows109 : run test 32616 8 = true := by decide +kernel
/-- Rows 32624 to 32631. -/
theorem rows110 : run test 32624 8 = true := by decide +kernel
/-- Rows 32632 to 32639. -/
theorem rows111 : run test 32632 8 = true := by decide +kernel
/-- Rows 32640 to 32647. -/
theorem rows112 : run test 32640 8 = true := by decide +kernel
/-- Rows 32648 to 32655. -/
theorem rows113 : run test 32648 8 = true := by decide +kernel
/-- Rows 32656 to 32663. -/
theorem rows114 : run test 32656 8 = true := by decide +kernel
/-- Rows 32664 to 32671. -/
theorem rows115 : run test 32664 8 = true := by decide +kernel
/-- Rows 32672 to 32679. -/
theorem rows116 : run test 32672 8 = true := by decide +kernel
/-- Rows 32680 to 32687. -/
theorem rows117 : run test 32680 8 = true := by decide +kernel
/-- Rows 32688 to 32695. -/
theorem rows118 : run test 32688 8 = true := by decide +kernel
/-- Rows 32696 to 32703. -/
theorem rows119 : run test 32696 8 = true := by decide +kernel
/-- Rows 32704 to 32711. -/
theorem rows120 : run test 32704 8 = true := by decide +kernel
/-- Rows 32712 to 32719. -/
theorem rows121 : run test 32712 8 = true := by decide +kernel
/-- Rows 32720 to 32727. -/
theorem rows122 : run test 32720 8 = true := by decide +kernel
/-- Rows 32728 to 32735. -/
theorem rows123 : run test 32728 8 = true := by decide +kernel
/-- Rows 32736 to 32743. -/
theorem rows124 : run test 32736 8 = true := by decide +kernel
/-- Rows 32744 to 32751. -/
theorem rows125 : run test 32744 8 = true := by decide +kernel
/-- Rows 32752 to 32759. -/
theorem rows126 : run test 32752 8 = true := by decide +kernel
/-- Rows 32760 to 32767. -/
theorem rows127 : run test 32760 8 = true := by decide +kernel

/-- Rows 31744 to 31871 pass. -/
theorem upto0016 : Upto test 31744 128 :=
  Upto.nil (p := test) (a := 31744) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 31744 to 31999 pass. -/
theorem upto0032 : Upto test 31744 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 31744 to 32127 pass. -/
theorem upto0048 : Upto test 31744 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 31744 to 32255 pass. -/
theorem upto0064 : Upto test 31744 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 31744 to 32383 pass. -/
theorem upto0080 : Upto test 31744 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 31744 to 32511 pass. -/
theorem upto0096 : Upto test 31744 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 31744 to 32639 pass. -/
theorem upto0112 : Upto test 31744 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 31744 to 32767 pass. -/
theorem rows : Upto test 31744 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part031
