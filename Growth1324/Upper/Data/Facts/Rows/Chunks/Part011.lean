import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part019

/-! Rows 11264 to 12287 of the row test, window 11 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part011` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part011
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,11,12,13,14,15,44,45,46,47],[11],[0,1,5,6],[32,33,34,40,41,43,44,
    45,47,52,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,
    382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,421,423,424,
    425,426,427,428,429,430,431,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,
    473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,1408,1409,1410,
    1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,
    1433,1434,1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,
    1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1471,1472,1473,1474,1475,1476,
    1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,
    1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,
    1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531,1532,1533,1534,1535],[0,1,5,6],[18,19,20,21,22,23,24,25,26,
    27,98,101,109,110,111,112,113,114,115,125,126,127,128,129,130,131,132,133,134,135],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 14 (.fork 11 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001))
    (.one 11 Edges.chunk00011)) (.fork 13 (.fork 12 (.one 12 Edges.chunk00012) (.one 13 Edges.chunk00013)) (.one 14
    Edges.chunk00014))) (.fork 45 (.fork 44 (.fork 15 (.one 15 Edges.chunk00015) (.one 44 Edges.chunk00044)) (.one 45
    Edges.chunk00045)) (.fork 46 (.one 46 Edges.chunk00046) (.one 47 Edges.chunk00047))))
  gauge := ChunkTree.get (.one 11 Gauges.chunk00011)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 5 (.one 5 OutputStarts.chunk00005) (.one 6 OutputStarts.chunk00006)))
  out := ChunkTree.get (.fork 1413 (.fork 406 (.fork 376 (.fork 361 (.fork 45 (.fork 40 (.fork 33 (.fork 32 (.one 32
    Outputs.chunk00032) (.one 33 Outputs.chunk00033)) (.fork 34 (.one 34 Outputs.chunk00034) (.one 40
    Outputs.chunk00040))) (.fork 43 (.fork 41 (.one 41 Outputs.chunk00041) (.one 43 Outputs.chunk00043)) (.fork 44
    (.one 44 Outputs.chunk00044) (.one 45 Outputs.chunk00045)))) (.fork 357 (.fork 52 (.fork 47 (.one 47
    Outputs.chunk00047) (.one 52 Outputs.chunk00052)) (.fork 356 (.one 356 Outputs.chunk00356) (.one 357
    Outputs.chunk00357))) (.fork 359 (.fork 358 (.one 358 Outputs.chunk00358) (.one 359 Outputs.chunk00359))
    (.fork 360 (.one 360 Outputs.chunk00360) (.one 361 Outputs.chunk00361))))) (.fork 369 (.fork 365 (.fork 363
    (.fork 362 (.one 362 Outputs.chunk00362) (.one 363 Outputs.chunk00363)) (.fork 364 (.one 364 Outputs.chunk00364)
    (.one 365 Outputs.chunk00365))) (.fork 367 (.fork 366 (.one 366 Outputs.chunk00366) (.one 367
    Outputs.chunk00367)) (.fork 368 (.one 368 Outputs.chunk00368) (.one 369 Outputs.chunk00369)))) (.fork 373
    (.fork 371 (.fork 370 (.one 370 Outputs.chunk00370) (.one 371 Outputs.chunk00371)) (.fork 372 (.one 372
    Outputs.chunk00372) (.one 373 Outputs.chunk00373))) (.fork 375 (.fork 374 (.one 374 Outputs.chunk00374) (.one 375
    Outputs.chunk00375)) (.one 376 Outputs.chunk00376))))) (.fork 391 (.fork 384 (.fork 380 (.fork 378 (.fork 377
    (.one 377 Outputs.chunk00377) (.one 378 Outputs.chunk00378)) (.fork 379 (.one 379 Outputs.chunk00379) (.one 380
    Outputs.chunk00380))) (.fork 382 (.fork 381 (.one 381 Outputs.chunk00381) (.one 382 Outputs.chunk00382))
    (.fork 383 (.one 383 Outputs.chunk00383) (.one 384 Outputs.chunk00384)))) (.fork 388 (.fork 386 (.fork 385
    (.one 385 Outputs.chunk00385) (.one 386 Outputs.chunk00386)) (.fork 387 (.one 387 Outputs.chunk00387) (.one 388
    Outputs.chunk00388))) (.fork 390 (.fork 389 (.one 389 Outputs.chunk00389) (.one 390 Outputs.chunk00390))
    (.one 391 Outputs.chunk00391)))) (.fork 399 (.fork 395 (.fork 393 (.fork 392 (.one 392 Outputs.chunk00392)
    (.one 393 Outputs.chunk00393)) (.fork 394 (.one 394 Outputs.chunk00394) (.one 395 Outputs.chunk00395)))
    (.fork 397 (.fork 396 (.one 396 Outputs.chunk00396) (.one 397 Outputs.chunk00397)) (.fork 398 (.one 398
    Outputs.chunk00398) (.one 399 Outputs.chunk00399)))) (.fork 403 (.fork 401 (.fork 400 (.one 400
    Outputs.chunk00400) (.one 401 Outputs.chunk00401)) (.fork 402 (.one 402 Outputs.chunk00402) (.one 403
    Outputs.chunk00403))) (.fork 405 (.fork 404 (.one 404 Outputs.chunk00404) (.one 405 Outputs.chunk00405))
    (.one 406 Outputs.chunk00406)))))) (.fork 472 (.fork 457 (.fork 429 (.fork 425 (.fork 423 (.fork 421 (.one 421
    Outputs.chunk00421) (.one 423 Outputs.chunk00423)) (.fork 424 (.one 424 Outputs.chunk00424) (.one 425
    Outputs.chunk00425))) (.fork 427 (.fork 426 (.one 426 Outputs.chunk00426) (.one 427 Outputs.chunk00427))
    (.fork 428 (.one 428 Outputs.chunk00428) (.one 429 Outputs.chunk00429)))) (.fork 453 (.fork 431 (.fork 430
    (.one 430 Outputs.chunk00430) (.one 431 Outputs.chunk00431)) (.fork 452 (.one 452 Outputs.chunk00452) (.one 453
    Outputs.chunk00453))) (.fork 455 (.fork 454 (.one 454 Outputs.chunk00454) (.one 455 Outputs.chunk00455))
    (.fork 456 (.one 456 Outputs.chunk00456) (.one 457 Outputs.chunk00457))))) (.fork 465 (.fork 461 (.fork 459
    (.fork 458 (.one 458 Outputs.chunk00458) (.one 459 Outputs.chunk00459)) (.fork 460 (.one 460 Outputs.chunk00460)
    (.one 461 Outputs.chunk00461))) (.fork 463 (.fork 462 (.one 462 Outputs.chunk00462) (.one 463
    Outputs.chunk00463)) (.fork 464 (.one 464 Outputs.chunk00464) (.one 465 Outputs.chunk00465)))) (.fork 469
    (.fork 467 (.fork 466 (.one 466 Outputs.chunk00466) (.one 467 Outputs.chunk00467)) (.fork 468 (.one 468
    Outputs.chunk00468) (.one 469 Outputs.chunk00469))) (.fork 471 (.fork 470 (.one 470 Outputs.chunk00470) (.one 471
    Outputs.chunk00471)) (.one 472 Outputs.chunk00472))))) (.fork 487 (.fork 480 (.fork 476 (.fork 474 (.fork 473
    (.one 473 Outputs.chunk00473) (.one 474 Outputs.chunk00474)) (.fork 475 (.one 475 Outputs.chunk00475) (.one 476
    Outputs.chunk00476))) (.fork 478 (.fork 477 (.one 477 Outputs.chunk00477) (.one 478 Outputs.chunk00478))
    (.fork 479 (.one 479 Outputs.chunk00479) (.one 480 Outputs.chunk00480)))) (.fork 484 (.fork 482 (.fork 481
    (.one 481 Outputs.chunk00481) (.one 482 Outputs.chunk00482)) (.fork 483 (.one 483 Outputs.chunk00483) (.one 484
    Outputs.chunk00484))) (.fork 486 (.fork 485 (.one 485 Outputs.chunk00485) (.one 486 Outputs.chunk00486))
    (.one 487 Outputs.chunk00487)))) (.fork 495 (.fork 491 (.fork 489 (.fork 488 (.one 488 Outputs.chunk00488)
    (.one 489 Outputs.chunk00489)) (.fork 490 (.one 490 Outputs.chunk00490) (.one 491 Outputs.chunk00491)))
    (.fork 493 (.fork 492 (.one 492 Outputs.chunk00492) (.one 493 Outputs.chunk00493)) (.fork 494 (.one 494
    Outputs.chunk00494) (.one 495 Outputs.chunk00495)))) (.fork 1410 (.fork 1408 (.fork 496 (.one 496
    Outputs.chunk00496) (.one 1408 Outputs.chunk01408)) (.fork 1409 (.one 1409 Outputs.chunk01409) (.one 1410
    Outputs.chunk01410))) (.fork 1412 (.fork 1411 (.one 1411 Outputs.chunk01411) (.one 1412 Outputs.chunk01412))
    (.one 1413 Outputs.chunk01413))))))) (.fork 1474 (.fork 1444 (.fork 1429 (.fork 1421 (.fork 1417 (.fork 1415
    (.fork 1414 (.one 1414 Outputs.chunk01414) (.one 1415 Outputs.chunk01415)) (.fork 1416 (.one 1416
    Outputs.chunk01416) (.one 1417 Outputs.chunk01417))) (.fork 1419 (.fork 1418 (.one 1418 Outputs.chunk01418)
    (.one 1419 Outputs.chunk01419)) (.fork 1420 (.one 1420 Outputs.chunk01420) (.one 1421 Outputs.chunk01421))))
    (.fork 1425 (.fork 1423 (.fork 1422 (.one 1422 Outputs.chunk01422) (.one 1423 Outputs.chunk01423)) (.fork 1424
    (.one 1424 Outputs.chunk01424) (.one 1425 Outputs.chunk01425))) (.fork 1427 (.fork 1426 (.one 1426
    Outputs.chunk01426) (.one 1427 Outputs.chunk01427)) (.fork 1428 (.one 1428 Outputs.chunk01428) (.one 1429
    Outputs.chunk01429))))) (.fork 1437 (.fork 1433 (.fork 1431 (.fork 1430 (.one 1430 Outputs.chunk01430) (.one 1431
    Outputs.chunk01431)) (.fork 1432 (.one 1432 Outputs.chunk01432) (.one 1433 Outputs.chunk01433))) (.fork 1435
    (.fork 1434 (.one 1434 Outputs.chunk01434) (.one 1435 Outputs.chunk01435)) (.fork 1436 (.one 1436
    Outputs.chunk01436) (.one 1437 Outputs.chunk01437)))) (.fork 1441 (.fork 1439 (.fork 1438 (.one 1438
    Outputs.chunk01438) (.one 1439 Outputs.chunk01439)) (.fork 1440 (.one 1440 Outputs.chunk01440) (.one 1441
    Outputs.chunk01441))) (.fork 1443 (.fork 1442 (.one 1442 Outputs.chunk01442) (.one 1443 Outputs.chunk01443))
    (.one 1444 Outputs.chunk01444))))) (.fork 1459 (.fork 1452 (.fork 1448 (.fork 1446 (.fork 1445 (.one 1445
    Outputs.chunk01445) (.one 1446 Outputs.chunk01446)) (.fork 1447 (.one 1447 Outputs.chunk01447) (.one 1448
    Outputs.chunk01448))) (.fork 1450 (.fork 1449 (.one 1449 Outputs.chunk01449) (.one 1450 Outputs.chunk01450))
    (.fork 1451 (.one 1451 Outputs.chunk01451) (.one 1452 Outputs.chunk01452)))) (.fork 1456 (.fork 1454 (.fork 1453
    (.one 1453 Outputs.chunk01453) (.one 1454 Outputs.chunk01454)) (.fork 1455 (.one 1455 Outputs.chunk01455)
    (.one 1456 Outputs.chunk01456))) (.fork 1458 (.fork 1457 (.one 1457 Outputs.chunk01457) (.one 1458
    Outputs.chunk01458)) (.one 1459 Outputs.chunk01459)))) (.fork 1467 (.fork 1463 (.fork 1461 (.fork 1460 (.one 1460
    Outputs.chunk01460) (.one 1461 Outputs.chunk01461)) (.fork 1462 (.one 1462 Outputs.chunk01462) (.one 1463
    Outputs.chunk01463))) (.fork 1465 (.fork 1464 (.one 1464 Outputs.chunk01464) (.one 1465 Outputs.chunk01465))
    (.fork 1466 (.one 1466 Outputs.chunk01466) (.one 1467 Outputs.chunk01467)))) (.fork 1471 (.fork 1469 (.fork 1468
    (.one 1468 Outputs.chunk01468) (.one 1469 Outputs.chunk01469)) (.fork 1470 (.one 1470 Outputs.chunk01470)
    (.one 1471 Outputs.chunk01471))) (.fork 1473 (.fork 1472 (.one 1472 Outputs.chunk01472) (.one 1473
    Outputs.chunk01473)) (.one 1474 Outputs.chunk01474)))))) (.fork 1505 (.fork 1490 (.fork 1482 (.fork 1478
    (.fork 1476 (.fork 1475 (.one 1475 Outputs.chunk01475) (.one 1476 Outputs.chunk01476)) (.fork 1477 (.one 1477
    Outputs.chunk01477) (.one 1478 Outputs.chunk01478))) (.fork 1480 (.fork 1479 (.one 1479 Outputs.chunk01479)
    (.one 1480 Outputs.chunk01480)) (.fork 1481 (.one 1481 Outputs.chunk01481) (.one 1482 Outputs.chunk01482))))
    (.fork 1486 (.fork 1484 (.fork 1483 (.one 1483 Outputs.chunk01483) (.one 1484 Outputs.chunk01484)) (.fork 1485
    (.one 1485 Outputs.chunk01485) (.one 1486 Outputs.chunk01486))) (.fork 1488 (.fork 1487 (.one 1487
    Outputs.chunk01487) (.one 1488 Outputs.chunk01488)) (.fork 1489 (.one 1489 Outputs.chunk01489) (.one 1490
    Outputs.chunk01490))))) (.fork 1498 (.fork 1494 (.fork 1492 (.fork 1491 (.one 1491 Outputs.chunk01491) (.one 1492
    Outputs.chunk01492)) (.fork 1493 (.one 1493 Outputs.chunk01493) (.one 1494 Outputs.chunk01494))) (.fork 1496
    (.fork 1495 (.one 1495 Outputs.chunk01495) (.one 1496 Outputs.chunk01496)) (.fork 1497 (.one 1497
    Outputs.chunk01497) (.one 1498 Outputs.chunk01498)))) (.fork 1502 (.fork 1500 (.fork 1499 (.one 1499
    Outputs.chunk01499) (.one 1500 Outputs.chunk01500)) (.fork 1501 (.one 1501 Outputs.chunk01501) (.one 1502
    Outputs.chunk01502))) (.fork 1504 (.fork 1503 (.one 1503 Outputs.chunk01503) (.one 1504 Outputs.chunk01504))
    (.one 1505 Outputs.chunk01505))))) (.fork 1520 (.fork 1513 (.fork 1509 (.fork 1507 (.fork 1506 (.one 1506
    Outputs.chunk01506) (.one 1507 Outputs.chunk01507)) (.fork 1508 (.one 1508 Outputs.chunk01508) (.one 1509
    Outputs.chunk01509))) (.fork 1511 (.fork 1510 (.one 1510 Outputs.chunk01510) (.one 1511 Outputs.chunk01511))
    (.fork 1512 (.one 1512 Outputs.chunk01512) (.one 1513 Outputs.chunk01513)))) (.fork 1517 (.fork 1515 (.fork 1514
    (.one 1514 Outputs.chunk01514) (.one 1515 Outputs.chunk01515)) (.fork 1516 (.one 1516 Outputs.chunk01516)
    (.one 1517 Outputs.chunk01517))) (.fork 1519 (.fork 1518 (.one 1518 Outputs.chunk01518) (.one 1519
    Outputs.chunk01519)) (.one 1520 Outputs.chunk01520)))) (.fork 1528 (.fork 1524 (.fork 1522 (.fork 1521 (.one 1521
    Outputs.chunk01521) (.one 1522 Outputs.chunk01522)) (.fork 1523 (.one 1523 Outputs.chunk01523) (.one 1524
    Outputs.chunk01524))) (.fork 1526 (.fork 1525 (.one 1525 Outputs.chunk01525) (.one 1526 Outputs.chunk01526))
    (.fork 1527 (.one 1527 Outputs.chunk01527) (.one 1528 Outputs.chunk01528)))) (.fork 1532 (.fork 1530 (.fork 1529
    (.one 1529 Outputs.chunk01529) (.one 1530 Outputs.chunk01530)) (.fork 1531 (.one 1531 Outputs.chunk01531)
    (.one 1532 Outputs.chunk01532))) (.fork 1534 (.fork 1533 (.one 1533 Outputs.chunk01533) (.one 1534
    Outputs.chunk01534)) (.one 1535 Outputs.chunk01535))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.fork 5
    (.one 5 CopyStarts.chunk00005) (.one 6 CopyStarts.chunk00006)))
  copy := ChunkTree.get (.fork 111 (.fork 25 (.fork 21 (.fork 19 (.fork 18 (.one 18 Copies.chunk00018) (.one 19
    Copies.chunk00019)) (.fork 20 (.one 20 Copies.chunk00020) (.one 21 Copies.chunk00021))) (.fork 23 (.fork 22
    (.one 22 Copies.chunk00022) (.one 23 Copies.chunk00023)) (.fork 24 (.one 24 Copies.chunk00024) (.one 25
    Copies.chunk00025)))) (.fork 101 (.fork 27 (.fork 26 (.one 26 Copies.chunk00026) (.one 27 Copies.chunk00027))
    (.fork 98 (.one 98 Copies.chunk00098) (.one 101 Copies.chunk00101))) (.fork 110 (.fork 109 (.one 109
    Copies.chunk00109) (.one 110 Copies.chunk00110)) (.one 111 Copies.chunk00111)))) (.fork 128 (.fork 115 (.fork 113
    (.fork 112 (.one 112 Copies.chunk00112) (.one 113 Copies.chunk00113)) (.fork 114 (.one 114 Copies.chunk00114)
    (.one 115 Copies.chunk00115))) (.fork 126 (.fork 125 (.one 125 Copies.chunk00125) (.one 126 Copies.chunk00126))
    (.fork 127 (.one 127 Copies.chunk00127) (.one 128 Copies.chunk00128)))) (.fork 132 (.fork 130 (.fork 129
    (.one 129 Copies.chunk00129) (.one 130 Copies.chunk00130)) (.fork 131 (.one 131 Copies.chunk00131) (.one 132
    Copies.chunk00132))) (.fork 134 (.fork 133 (.one 133 Copies.chunk00133) (.one 134 Copies.chunk00134)) (.one 135
    Copies.chunk00135)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 11264 to 11271. -/
theorem rows000 : run test 11264 8 = true := by decide +kernel
/-- Rows 11272 to 11279. -/
theorem rows001 : run test 11272 8 = true := by decide +kernel
/-- Rows 11280 to 11287. -/
theorem rows002 : run test 11280 8 = true := by decide +kernel
/-- Rows 11288 to 11295. -/
theorem rows003 : run test 11288 8 = true := by decide +kernel
/-- Rows 11296 to 11303. -/
theorem rows004 : run test 11296 8 = true := by decide +kernel
/-- Rows 11304 to 11311. -/
theorem rows005 : run test 11304 8 = true := by decide +kernel
/-- Rows 11312 to 11319. -/
theorem rows006 : run test 11312 8 = true := by decide +kernel
/-- Rows 11320 to 11327. -/
theorem rows007 : run test 11320 8 = true := by decide +kernel
/-- Rows 11328 to 11335. -/
theorem rows008 : run test 11328 8 = true := by decide +kernel
/-- Rows 11336 to 11343. -/
theorem rows009 : run test 11336 8 = true := by decide +kernel
/-- Rows 11344 to 11351. -/
theorem rows010 : run test 11344 8 = true := by decide +kernel
/-- Rows 11352 to 11359. -/
theorem rows011 : run test 11352 8 = true := by decide +kernel
/-- Rows 11360 to 11367. -/
theorem rows012 : run test 11360 8 = true := by decide +kernel
/-- Rows 11368 to 11375. -/
theorem rows013 : run test 11368 8 = true := by decide +kernel
/-- Rows 11376 to 11383. -/
theorem rows014 : run test 11376 8 = true := by decide +kernel
/-- Rows 11384 to 11391. -/
theorem rows015 : run test 11384 8 = true := by decide +kernel
/-- Rows 11392 to 11399. -/
theorem rows016 : run test 11392 8 = true := by decide +kernel
/-- Rows 11400 to 11407. -/
theorem rows017 : run test 11400 8 = true := by decide +kernel
/-- Rows 11408 to 11415. -/
theorem rows018 : run test 11408 8 = true := by decide +kernel
/-- Rows 11416 to 11423. -/
theorem rows019 : run test 11416 8 = true := by decide +kernel
/-- Rows 11424 to 11431. -/
theorem rows020 : run test 11424 8 = true := by decide +kernel
/-- Rows 11432 to 11439. -/
theorem rows021 : run test 11432 8 = true := by decide +kernel
/-- Rows 11440 to 11447. -/
theorem rows022 : run test 11440 8 = true := by decide +kernel
/-- Rows 11448 to 11455. -/
theorem rows023 : run test 11448 8 = true := by decide +kernel
/-- Rows 11456 to 11463. -/
theorem rows024 : run test 11456 8 = true := by decide +kernel
/-- Rows 11464 to 11471. -/
theorem rows025 : run test 11464 8 = true := by decide +kernel
/-- Rows 11472 to 11479. -/
theorem rows026 : run test 11472 8 = true := by decide +kernel
/-- Rows 11480 to 11487. -/
theorem rows027 : run test 11480 8 = true := by decide +kernel
/-- Rows 11488 to 11495. -/
theorem rows028 : run test 11488 8 = true := by decide +kernel
/-- Rows 11496 to 11503. -/
theorem rows029 : run test 11496 8 = true := by decide +kernel
/-- Rows 11504 to 11511. -/
theorem rows030 : run test 11504 8 = true := by decide +kernel
/-- Rows 11512 to 11519. -/
theorem rows031 : run test 11512 8 = true := by decide +kernel
/-- Rows 11520 to 11527. -/
theorem rows032 : run test 11520 8 = true := by decide +kernel
/-- Rows 11528 to 11535. -/
theorem rows033 : run test 11528 8 = true := by decide +kernel
/-- Rows 11536 to 11543. -/
theorem rows034 : run test 11536 8 = true := by decide +kernel
/-- Rows 11544 to 11551. -/
theorem rows035 : run test 11544 8 = true := by decide +kernel
/-- Rows 11552 to 11559. -/
theorem rows036 : run test 11552 8 = true := by decide +kernel
/-- Rows 11560 to 11567. -/
theorem rows037 : run test 11560 8 = true := by decide +kernel
/-- Rows 11568 to 11575. -/
theorem rows038 : run test 11568 8 = true := by decide +kernel
/-- Rows 11576 to 11583. -/
theorem rows039 : run test 11576 8 = true := by decide +kernel
/-- Rows 11584 to 11591. -/
theorem rows040 : run test 11584 8 = true := by decide +kernel
/-- Rows 11592 to 11599. -/
theorem rows041 : run test 11592 8 = true := by decide +kernel
/-- Rows 11600 to 11607. -/
theorem rows042 : run test 11600 8 = true := by decide +kernel
/-- Rows 11608 to 11615. -/
theorem rows043 : run test 11608 8 = true := by decide +kernel
/-- Rows 11616 to 11623. -/
theorem rows044 : run test 11616 8 = true := by decide +kernel
/-- Rows 11624 to 11631. -/
theorem rows045 : run test 11624 8 = true := by decide +kernel
/-- Rows 11632 to 11639. -/
theorem rows046 : run test 11632 8 = true := by decide +kernel
/-- Rows 11640 to 11647. -/
theorem rows047 : run test 11640 8 = true := by decide +kernel
/-- Rows 11648 to 11655. -/
theorem rows048 : run test 11648 8 = true := by decide +kernel
/-- Rows 11656 to 11663. -/
theorem rows049 : run test 11656 8 = true := by decide +kernel
/-- Rows 11664 to 11671. -/
theorem rows050 : run test 11664 8 = true := by decide +kernel
/-- Rows 11672 to 11679. -/
theorem rows051 : run test 11672 8 = true := by decide +kernel
/-- Rows 11680 to 11687. -/
theorem rows052 : run test 11680 8 = true := by decide +kernel
/-- Rows 11688 to 11695. -/
theorem rows053 : run test 11688 8 = true := by decide +kernel
/-- Rows 11696 to 11703. -/
theorem rows054 : run test 11696 8 = true := by decide +kernel
/-- Rows 11704 to 11711. -/
theorem rows055 : run test 11704 8 = true := by decide +kernel
/-- Rows 11712 to 11719. -/
theorem rows056 : run test 11712 8 = true := by decide +kernel
/-- Rows 11720 to 11727. -/
theorem rows057 : run test 11720 8 = true := by decide +kernel
/-- Rows 11728 to 11735. -/
theorem rows058 : run test 11728 8 = true := by decide +kernel
/-- Rows 11736 to 11743. -/
theorem rows059 : run test 11736 8 = true := by decide +kernel
/-- Rows 11744 to 11751. -/
theorem rows060 : run test 11744 8 = true := by decide +kernel
/-- Rows 11752 to 11759. -/
theorem rows061 : run test 11752 8 = true := by decide +kernel
/-- Rows 11760 to 11767. -/
theorem rows062 : run test 11760 8 = true := by decide +kernel
/-- Rows 11768 to 11775. -/
theorem rows063 : run test 11768 8 = true := by decide +kernel
/-- Rows 11776 to 11783. -/
theorem rows064 : run test 11776 8 = true := by decide +kernel
/-- Rows 11784 to 11791. -/
theorem rows065 : run test 11784 8 = true := by decide +kernel
/-- Rows 11792 to 11799. -/
theorem rows066 : run test 11792 8 = true := by decide +kernel
/-- Rows 11800 to 11807. -/
theorem rows067 : run test 11800 8 = true := by decide +kernel
/-- Rows 11808 to 11815. -/
theorem rows068 : run test 11808 8 = true := by decide +kernel
/-- Rows 11816 to 11823. -/
theorem rows069 : run test 11816 8 = true := by decide +kernel
/-- Rows 11824 to 11831. -/
theorem rows070 : run test 11824 8 = true := by decide +kernel
/-- Rows 11832 to 11839. -/
theorem rows071 : run test 11832 8 = true := by decide +kernel
/-- Rows 11840 to 11847. -/
theorem rows072 : run test 11840 8 = true := by decide +kernel
/-- Rows 11848 to 11855. -/
theorem rows073 : run test 11848 8 = true := by decide +kernel
/-- Rows 11856 to 11863. -/
theorem rows074 : run test 11856 8 = true := by decide +kernel
/-- Rows 11864 to 11871. -/
theorem rows075 : run test 11864 8 = true := by decide +kernel
/-- Rows 11872 to 11879. -/
theorem rows076 : run test 11872 8 = true := by decide +kernel
/-- Rows 11880 to 11887. -/
theorem rows077 : run test 11880 8 = true := by decide +kernel
/-- Rows 11888 to 11895. -/
theorem rows078 : run test 11888 8 = true := by decide +kernel
/-- Rows 11896 to 11903. -/
theorem rows079 : run test 11896 8 = true := by decide +kernel
/-- Rows 11904 to 11911. -/
theorem rows080 : run test 11904 8 = true := by decide +kernel
/-- Rows 11912 to 11919. -/
theorem rows081 : run test 11912 8 = true := by decide +kernel
/-- Rows 11920 to 11927. -/
theorem rows082 : run test 11920 8 = true := by decide +kernel
/-- Rows 11928 to 11935. -/
theorem rows083 : run test 11928 8 = true := by decide +kernel
/-- Rows 11936 to 11943. -/
theorem rows084 : run test 11936 8 = true := by decide +kernel
/-- Rows 11944 to 11951. -/
theorem rows085 : run test 11944 8 = true := by decide +kernel
/-- Rows 11952 to 11959. -/
theorem rows086 : run test 11952 8 = true := by decide +kernel
/-- Rows 11960 to 11967. -/
theorem rows087 : run test 11960 8 = true := by decide +kernel
/-- Rows 11968 to 11975. -/
theorem rows088 : run test 11968 8 = true := by decide +kernel
/-- Rows 11976 to 11983. -/
theorem rows089 : run test 11976 8 = true := by decide +kernel
/-- Rows 11984 to 11991. -/
theorem rows090 : run test 11984 8 = true := by decide +kernel
/-- Rows 11992 to 11999. -/
theorem rows091 : run test 11992 8 = true := by decide +kernel
/-- Rows 12000 to 12007. -/
theorem rows092 : run test 12000 8 = true := by decide +kernel
/-- Rows 12008 to 12015. -/
theorem rows093 : run test 12008 8 = true := by decide +kernel
/-- Rows 12016 to 12023. -/
theorem rows094 : run test 12016 8 = true := by decide +kernel
/-- Rows 12024 to 12031. -/
theorem rows095 : run test 12024 8 = true := by decide +kernel
/-- Rows 12032 to 12039. -/
theorem rows096 : run test 12032 8 = true := by decide +kernel
/-- Rows 12040 to 12047. -/
theorem rows097 : run test 12040 8 = true := by decide +kernel
/-- Rows 12048 to 12055. -/
theorem rows098 : run test 12048 8 = true := by decide +kernel
/-- Rows 12056 to 12063. -/
theorem rows099 : run test 12056 8 = true := by decide +kernel
/-- Rows 12064 to 12071. -/
theorem rows100 : run test 12064 8 = true := by decide +kernel
/-- Rows 12072 to 12079. -/
theorem rows101 : run test 12072 8 = true := by decide +kernel
/-- Rows 12080 to 12087. -/
theorem rows102 : run test 12080 8 = true := by decide +kernel
/-- Rows 12088 to 12095. -/
theorem rows103 : run test 12088 8 = true := by decide +kernel
/-- Rows 12096 to 12103. -/
theorem rows104 : run test 12096 8 = true := by decide +kernel
/-- Rows 12104 to 12111. -/
theorem rows105 : run test 12104 8 = true := by decide +kernel
/-- Rows 12112 to 12119. -/
theorem rows106 : run test 12112 8 = true := by decide +kernel
/-- Rows 12120 to 12127. -/
theorem rows107 : run test 12120 8 = true := by decide +kernel
/-- Rows 12128 to 12135. -/
theorem rows108 : run test 12128 8 = true := by decide +kernel
/-- Rows 12136 to 12143. -/
theorem rows109 : run test 12136 8 = true := by decide +kernel
/-- Rows 12144 to 12151. -/
theorem rows110 : run test 12144 8 = true := by decide +kernel
/-- Rows 12152 to 12159. -/
theorem rows111 : run test 12152 8 = true := by decide +kernel
/-- Rows 12160 to 12167. -/
theorem rows112 : run test 12160 8 = true := by decide +kernel
/-- Rows 12168 to 12175. -/
theorem rows113 : run test 12168 8 = true := by decide +kernel
/-- Rows 12176 to 12183. -/
theorem rows114 : run test 12176 8 = true := by decide +kernel
/-- Rows 12184 to 12191. -/
theorem rows115 : run test 12184 8 = true := by decide +kernel
/-- Rows 12192 to 12199. -/
theorem rows116 : run test 12192 8 = true := by decide +kernel
/-- Rows 12200 to 12207. -/
theorem rows117 : run test 12200 8 = true := by decide +kernel
/-- Rows 12208 to 12215. -/
theorem rows118 : run test 12208 8 = true := by decide +kernel
/-- Rows 12216 to 12223. -/
theorem rows119 : run test 12216 8 = true := by decide +kernel
/-- Rows 12224 to 12231. -/
theorem rows120 : run test 12224 8 = true := by decide +kernel
/-- Rows 12232 to 12239. -/
theorem rows121 : run test 12232 8 = true := by decide +kernel
/-- Rows 12240 to 12247. -/
theorem rows122 : run test 12240 8 = true := by decide +kernel
/-- Rows 12248 to 12255. -/
theorem rows123 : run test 12248 8 = true := by decide +kernel
/-- Rows 12256 to 12263. -/
theorem rows124 : run test 12256 8 = true := by decide +kernel
/-- Rows 12264 to 12271. -/
theorem rows125 : run test 12264 8 = true := by decide +kernel
/-- Rows 12272 to 12279. -/
theorem rows126 : run test 12272 8 = true := by decide +kernel
/-- Rows 12280 to 12287. -/
theorem rows127 : run test 12280 8 = true := by decide +kernel

/-- Rows 11264 to 11391 pass. -/
theorem upto0016 : Upto test 11264 128 :=
  Upto.nil (p := test) (a := 11264) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 11264 to 11519 pass. -/
theorem upto0032 : Upto test 11264 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 11264 to 11647 pass. -/
theorem upto0048 : Upto test 11264 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 11264 to 11775 pass. -/
theorem upto0064 : Upto test 11264 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 11264 to 11903 pass. -/
theorem upto0080 : Upto test 11264 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 11264 to 12031 pass. -/
theorem upto0096 : Upto test 11264 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 11264 to 12159 pass. -/
theorem upto0112 : Upto test 11264 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 11264 to 12287 pass. -/
theorem rows : Upto test 11264 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part011
