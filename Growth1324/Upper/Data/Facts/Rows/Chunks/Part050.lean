import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part035

/-! Rows 51200 to 52223 of the row test, window 50 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part050` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part050
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[44,45,46,47,48,60,61,62,63,199,200,201,202,203],[50],[5,6,7,24,25],
    [1416,1417,1418,1419,1420,1421,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,1437,
    1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1472,1473,
    1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,1495,
    1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,
    1518,1519,1520,1521,1522,1523,1524,1525,1526,1527,1528,1529,1530,1531,1532,1533,1534,1535,1536,1537,1538,1539,
    1540,1541,1542,1543,1544,1948,1949,1950,1951,1952,1953,1954,1955,1956,1957,1958,1959,1980,1981,1982,1983,1984,
    1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001,2002,2003,2004,2005,2006,
    2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,2021,2022,2749,2750,2751,2752,2753,2754,
    2755,2756,2757,2758,2759,2760,2761,2762,2763,2764,2765],[7,25],[207,209,210,211,213,214],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 61 (.fork 47 (.fork 45 (.fork 44 (.one 44 Edges.chunk00044) (.one 45
    Edges.chunk00045)) (.fork 46 (.one 46 Edges.chunk00046) (.one 47 Edges.chunk00047))) (.fork 60 (.fork 48 (.one 48
    Edges.chunk00048) (.one 60 Edges.chunk00060)) (.one 61 Edges.chunk00061))) (.fork 200 (.fork 63 (.fork 62
    (.one 62 Edges.chunk00062) (.one 63 Edges.chunk00063)) (.fork 199 (.one 199 Edges.chunk00199) (.one 200
    Edges.chunk00200))) (.fork 202 (.fork 201 (.one 201 Edges.chunk00201) (.one 202 Edges.chunk00202)) (.one 203
    Edges.chunk00203))))
  gauge := ChunkTree.get (.one 50 Gauges.chunk00050)
  start := ChunkTree.get (.fork 7 (.fork 6 (.fork 5 (.one 5 OutputStarts.chunk00005) (.one 6
    OutputStarts.chunk00006)) (.one 7 OutputStarts.chunk00007)) (.fork 24 (.one 24 OutputStarts.chunk00024) (.one 25
    OutputStarts.chunk00025)))
  out := ChunkTree.get (.fork 1523 (.fork 1476 (.fork 1439 (.fork 1427 (.fork 1421 (.fork 1418 (.fork 1417
    (.fork 1416 (.one 1416 Outputs.chunk01416) (.one 1417 Outputs.chunk01417)) (.one 1418 Outputs.chunk01418))
    (.fork 1420 (.fork 1419 (.one 1419 Outputs.chunk01419) (.one 1420 Outputs.chunk01420)) (.one 1421
    Outputs.chunk01421))) (.fork 1424 (.fork 1423 (.fork 1422 (.one 1422 Outputs.chunk01422) (.one 1423
    Outputs.chunk01423)) (.one 1424 Outputs.chunk01424)) (.fork 1426 (.fork 1425 (.one 1425 Outputs.chunk01425)
    (.one 1426 Outputs.chunk01426)) (.one 1427 Outputs.chunk01427)))) (.fork 1433 (.fork 1430 (.fork 1429 (.fork 1428
    (.one 1428 Outputs.chunk01428) (.one 1429 Outputs.chunk01429)) (.one 1430 Outputs.chunk01430)) (.fork 1432
    (.fork 1431 (.one 1431 Outputs.chunk01431) (.one 1432 Outputs.chunk01432)) (.one 1433 Outputs.chunk01433)))
    (.fork 1436 (.fork 1435 (.fork 1434 (.one 1434 Outputs.chunk01434) (.one 1435 Outputs.chunk01435)) (.one 1436
    Outputs.chunk01436)) (.fork 1438 (.fork 1437 (.one 1437 Outputs.chunk01437) (.one 1438 Outputs.chunk01438))
    (.one 1439 Outputs.chunk01439))))) (.fork 1451 (.fork 1445 (.fork 1442 (.fork 1441 (.fork 1440 (.one 1440
    Outputs.chunk01440) (.one 1441 Outputs.chunk01441)) (.one 1442 Outputs.chunk01442)) (.fork 1444 (.fork 1443
    (.one 1443 Outputs.chunk01443) (.one 1444 Outputs.chunk01444)) (.one 1445 Outputs.chunk01445))) (.fork 1448
    (.fork 1447 (.fork 1446 (.one 1446 Outputs.chunk01446) (.one 1447 Outputs.chunk01447)) (.one 1448
    Outputs.chunk01448)) (.fork 1450 (.fork 1449 (.one 1449 Outputs.chunk01449) (.one 1450 Outputs.chunk01450))
    (.one 1451 Outputs.chunk01451)))) (.fork 1457 (.fork 1454 (.fork 1453 (.fork 1452 (.one 1452 Outputs.chunk01452)
    (.one 1453 Outputs.chunk01453)) (.one 1454 Outputs.chunk01454)) (.fork 1456 (.fork 1455 (.one 1455
    Outputs.chunk01455) (.one 1456 Outputs.chunk01456)) (.one 1457 Outputs.chunk01457))) (.fork 1474 (.fork 1473
    (.fork 1472 (.one 1472 Outputs.chunk01472) (.one 1473 Outputs.chunk01473)) (.one 1474 Outputs.chunk01474))
    (.fork 1475 (.one 1475 Outputs.chunk01475) (.one 1476 Outputs.chunk01476)))))) (.fork 1500 (.fork 1488
    (.fork 1482 (.fork 1479 (.fork 1478 (.fork 1477 (.one 1477 Outputs.chunk01477) (.one 1478 Outputs.chunk01478))
    (.one 1479 Outputs.chunk01479)) (.fork 1481 (.fork 1480 (.one 1480 Outputs.chunk01480) (.one 1481
    Outputs.chunk01481)) (.one 1482 Outputs.chunk01482))) (.fork 1485 (.fork 1484 (.fork 1483 (.one 1483
    Outputs.chunk01483) (.one 1484 Outputs.chunk01484)) (.one 1485 Outputs.chunk01485)) (.fork 1487 (.fork 1486
    (.one 1486 Outputs.chunk01486) (.one 1487 Outputs.chunk01487)) (.one 1488 Outputs.chunk01488)))) (.fork 1494
    (.fork 1491 (.fork 1490 (.fork 1489 (.one 1489 Outputs.chunk01489) (.one 1490 Outputs.chunk01490)) (.one 1491
    Outputs.chunk01491)) (.fork 1493 (.fork 1492 (.one 1492 Outputs.chunk01492) (.one 1493 Outputs.chunk01493))
    (.one 1494 Outputs.chunk01494))) (.fork 1497 (.fork 1496 (.fork 1495 (.one 1495 Outputs.chunk01495) (.one 1496
    Outputs.chunk01496)) (.one 1497 Outputs.chunk01497)) (.fork 1499 (.fork 1498 (.one 1498 Outputs.chunk01498)
    (.one 1499 Outputs.chunk01499)) (.one 1500 Outputs.chunk01500))))) (.fork 1512 (.fork 1506 (.fork 1503
    (.fork 1502 (.fork 1501 (.one 1501 Outputs.chunk01501) (.one 1502 Outputs.chunk01502)) (.one 1503
    Outputs.chunk01503)) (.fork 1505 (.fork 1504 (.one 1504 Outputs.chunk01504) (.one 1505 Outputs.chunk01505))
    (.one 1506 Outputs.chunk01506))) (.fork 1509 (.fork 1508 (.fork 1507 (.one 1507 Outputs.chunk01507) (.one 1508
    Outputs.chunk01508)) (.one 1509 Outputs.chunk01509)) (.fork 1511 (.fork 1510 (.one 1510 Outputs.chunk01510)
    (.one 1511 Outputs.chunk01511)) (.one 1512 Outputs.chunk01512)))) (.fork 1518 (.fork 1515 (.fork 1514 (.fork 1513
    (.one 1513 Outputs.chunk01513) (.one 1514 Outputs.chunk01514)) (.one 1515 Outputs.chunk01515)) (.fork 1517
    (.fork 1516 (.one 1516 Outputs.chunk01516) (.one 1517 Outputs.chunk01517)) (.one 1518 Outputs.chunk01518)))
    (.fork 1521 (.fork 1520 (.fork 1519 (.one 1519 Outputs.chunk01519) (.one 1520 Outputs.chunk01520)) (.one 1521
    Outputs.chunk01521)) (.fork 1522 (.one 1522 Outputs.chunk01522) (.one 1523 Outputs.chunk01523))))))) (.fork 1993
    (.fork 1950 (.fork 1535 (.fork 1529 (.fork 1526 (.fork 1525 (.fork 1524 (.one 1524 Outputs.chunk01524) (.one 1525
    Outputs.chunk01525)) (.one 1526 Outputs.chunk01526)) (.fork 1528 (.fork 1527 (.one 1527 Outputs.chunk01527)
    (.one 1528 Outputs.chunk01528)) (.one 1529 Outputs.chunk01529))) (.fork 1532 (.fork 1531 (.fork 1530 (.one 1530
    Outputs.chunk01530) (.one 1531 Outputs.chunk01531)) (.one 1532 Outputs.chunk01532)) (.fork 1534 (.fork 1533
    (.one 1533 Outputs.chunk01533) (.one 1534 Outputs.chunk01534)) (.one 1535 Outputs.chunk01535)))) (.fork 1541
    (.fork 1538 (.fork 1537 (.fork 1536 (.one 1536 Outputs.chunk01536) (.one 1537 Outputs.chunk01537)) (.one 1538
    Outputs.chunk01538)) (.fork 1540 (.fork 1539 (.one 1539 Outputs.chunk01539) (.one 1540 Outputs.chunk01540))
    (.one 1541 Outputs.chunk01541))) (.fork 1544 (.fork 1543 (.fork 1542 (.one 1542 Outputs.chunk01542) (.one 1543
    Outputs.chunk01543)) (.one 1544 Outputs.chunk01544)) (.fork 1949 (.fork 1948 (.one 1948 Outputs.chunk01948)
    (.one 1949 Outputs.chunk01949)) (.one 1950 Outputs.chunk01950))))) (.fork 1982 (.fork 1956 (.fork 1953
    (.fork 1952 (.fork 1951 (.one 1951 Outputs.chunk01951) (.one 1952 Outputs.chunk01952)) (.one 1953
    Outputs.chunk01953)) (.fork 1955 (.fork 1954 (.one 1954 Outputs.chunk01954) (.one 1955 Outputs.chunk01955))
    (.one 1956 Outputs.chunk01956))) (.fork 1959 (.fork 1958 (.fork 1957 (.one 1957 Outputs.chunk01957) (.one 1958
    Outputs.chunk01958)) (.one 1959 Outputs.chunk01959)) (.fork 1981 (.fork 1980 (.one 1980 Outputs.chunk01980)
    (.one 1981 Outputs.chunk01981)) (.one 1982 Outputs.chunk01982)))) (.fork 1988 (.fork 1985 (.fork 1984 (.fork 1983
    (.one 1983 Outputs.chunk01983) (.one 1984 Outputs.chunk01984)) (.one 1985 Outputs.chunk01985)) (.fork 1987
    (.fork 1986 (.one 1986 Outputs.chunk01986) (.one 1987 Outputs.chunk01987)) (.one 1988 Outputs.chunk01988)))
    (.fork 1991 (.fork 1990 (.fork 1989 (.one 1989 Outputs.chunk01989) (.one 1990 Outputs.chunk01990)) (.one 1991
    Outputs.chunk01991)) (.fork 1992 (.one 1992 Outputs.chunk01992) (.one 1993 Outputs.chunk01993)))))) (.fork 2016
    (.fork 2005 (.fork 1999 (.fork 1996 (.fork 1995 (.fork 1994 (.one 1994 Outputs.chunk01994) (.one 1995
    Outputs.chunk01995)) (.one 1996 Outputs.chunk01996)) (.fork 1998 (.fork 1997 (.one 1997 Outputs.chunk01997)
    (.one 1998 Outputs.chunk01998)) (.one 1999 Outputs.chunk01999))) (.fork 2002 (.fork 2001 (.fork 2000 (.one 2000
    Outputs.chunk02000) (.one 2001 Outputs.chunk02001)) (.one 2002 Outputs.chunk02002)) (.fork 2004 (.fork 2003
    (.one 2003 Outputs.chunk02003) (.one 2004 Outputs.chunk02004)) (.one 2005 Outputs.chunk02005)))) (.fork 2011
    (.fork 2008 (.fork 2007 (.fork 2006 (.one 2006 Outputs.chunk02006) (.one 2007 Outputs.chunk02007)) (.one 2008
    Outputs.chunk02008)) (.fork 2010 (.fork 2009 (.one 2009 Outputs.chunk02009) (.one 2010 Outputs.chunk02010))
    (.one 2011 Outputs.chunk02011))) (.fork 2014 (.fork 2013 (.fork 2012 (.one 2012 Outputs.chunk02012) (.one 2013
    Outputs.chunk02013)) (.one 2014 Outputs.chunk02014)) (.fork 2015 (.one 2015 Outputs.chunk02015) (.one 2016
    Outputs.chunk02016))))) (.fork 2754 (.fork 2022 (.fork 2019 (.fork 2018 (.fork 2017 (.one 2017
    Outputs.chunk02017) (.one 2018 Outputs.chunk02018)) (.one 2019 Outputs.chunk02019)) (.fork 2021 (.fork 2020
    (.one 2020 Outputs.chunk02020) (.one 2021 Outputs.chunk02021)) (.one 2022 Outputs.chunk02022))) (.fork 2751
    (.fork 2750 (.fork 2749 (.one 2749 Outputs.chunk02749) (.one 2750 Outputs.chunk02750)) (.one 2751
    Outputs.chunk02751)) (.fork 2753 (.fork 2752 (.one 2752 Outputs.chunk02752) (.one 2753 Outputs.chunk02753))
    (.one 2754 Outputs.chunk02754)))) (.fork 2760 (.fork 2757 (.fork 2756 (.fork 2755 (.one 2755 Outputs.chunk02755)
    (.one 2756 Outputs.chunk02756)) (.one 2757 Outputs.chunk02757)) (.fork 2759 (.fork 2758 (.one 2758
    Outputs.chunk02758) (.one 2759 Outputs.chunk02759)) (.one 2760 Outputs.chunk02760))) (.fork 2763 (.fork 2762
    (.fork 2761 (.one 2761 Outputs.chunk02761) (.one 2762 Outputs.chunk02762)) (.one 2763 Outputs.chunk02763))
    (.fork 2764 (.one 2764 Outputs.chunk02764) (.one 2765 Outputs.chunk02765))))))))
  cstart := ChunkTree.get (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 25 CopyStarts.chunk00025))
  copy := ChunkTree.get (.fork 210 (.fork 209 (.fork 207 (.one 207 Copies.chunk00207) (.one 209 Copies.chunk00209))
    (.one 210 Copies.chunk00210)) (.fork 213 (.fork 211 (.one 211 Copies.chunk00211) (.one 213 Copies.chunk00213))
    (.one 214 Copies.chunk00214)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 51200 to 51207. -/
theorem rows000 : run test 51200 8 = true := by decide +kernel
/-- Rows 51208 to 51215. -/
theorem rows001 : run test 51208 8 = true := by decide +kernel
/-- Rows 51216 to 51223. -/
theorem rows002 : run test 51216 8 = true := by decide +kernel
/-- Rows 51224 to 51231. -/
theorem rows003 : run test 51224 8 = true := by decide +kernel
/-- Rows 51232 to 51239. -/
theorem rows004 : run test 51232 8 = true := by decide +kernel
/-- Rows 51240 to 51247. -/
theorem rows005 : run test 51240 8 = true := by decide +kernel
/-- Rows 51248 to 51255. -/
theorem rows006 : run test 51248 8 = true := by decide +kernel
/-- Rows 51256 to 51263. -/
theorem rows007 : run test 51256 8 = true := by decide +kernel
/-- Rows 51264 to 51271. -/
theorem rows008 : run test 51264 8 = true := by decide +kernel
/-- Rows 51272 to 51279. -/
theorem rows009 : run test 51272 8 = true := by decide +kernel
/-- Rows 51280 to 51287. -/
theorem rows010 : run test 51280 8 = true := by decide +kernel
/-- Rows 51288 to 51295. -/
theorem rows011 : run test 51288 8 = true := by decide +kernel
/-- Rows 51296 to 51303. -/
theorem rows012 : run test 51296 8 = true := by decide +kernel
/-- Rows 51304 to 51311. -/
theorem rows013 : run test 51304 8 = true := by decide +kernel
/-- Rows 51312 to 51319. -/
theorem rows014 : run test 51312 8 = true := by decide +kernel
/-- Rows 51320 to 51327. -/
theorem rows015 : run test 51320 8 = true := by decide +kernel
/-- Rows 51328 to 51335. -/
theorem rows016 : run test 51328 8 = true := by decide +kernel
/-- Rows 51336 to 51343. -/
theorem rows017 : run test 51336 8 = true := by decide +kernel
/-- Rows 51344 to 51351. -/
theorem rows018 : run test 51344 8 = true := by decide +kernel
/-- Rows 51352 to 51359. -/
theorem rows019 : run test 51352 8 = true := by decide +kernel
/-- Rows 51360 to 51367. -/
theorem rows020 : run test 51360 8 = true := by decide +kernel
/-- Rows 51368 to 51375. -/
theorem rows021 : run test 51368 8 = true := by decide +kernel
/-- Rows 51376 to 51383. -/
theorem rows022 : run test 51376 8 = true := by decide +kernel
/-- Rows 51384 to 51391. -/
theorem rows023 : run test 51384 8 = true := by decide +kernel
/-- Rows 51392 to 51399. -/
theorem rows024 : run test 51392 8 = true := by decide +kernel
/-- Rows 51400 to 51407. -/
theorem rows025 : run test 51400 8 = true := by decide +kernel
/-- Rows 51408 to 51415. -/
theorem rows026 : run test 51408 8 = true := by decide +kernel
/-- Rows 51416 to 51423. -/
theorem rows027 : run test 51416 8 = true := by decide +kernel
/-- Rows 51424 to 51431. -/
theorem rows028 : run test 51424 8 = true := by decide +kernel
/-- Rows 51432 to 51439. -/
theorem rows029 : run test 51432 8 = true := by decide +kernel
/-- Rows 51440 to 51447. -/
theorem rows030 : run test 51440 8 = true := by decide +kernel
/-- Rows 51448 to 51455. -/
theorem rows031 : run test 51448 8 = true := by decide +kernel
/-- Rows 51456 to 51463. -/
theorem rows032 : run test 51456 8 = true := by decide +kernel
/-- Rows 51464 to 51471. -/
theorem rows033 : run test 51464 8 = true := by decide +kernel
/-- Rows 51472 to 51479. -/
theorem rows034 : run test 51472 8 = true := by decide +kernel
/-- Rows 51480 to 51487. -/
theorem rows035 : run test 51480 8 = true := by decide +kernel
/-- Rows 51488 to 51495. -/
theorem rows036 : run test 51488 8 = true := by decide +kernel
/-- Rows 51496 to 51503. -/
theorem rows037 : run test 51496 8 = true := by decide +kernel
/-- Rows 51504 to 51511. -/
theorem rows038 : run test 51504 8 = true := by decide +kernel
/-- Rows 51512 to 51519. -/
theorem rows039 : run test 51512 8 = true := by decide +kernel
/-- Rows 51520 to 51527. -/
theorem rows040 : run test 51520 8 = true := by decide +kernel
/-- Rows 51528 to 51535. -/
theorem rows041 : run test 51528 8 = true := by decide +kernel
/-- Rows 51536 to 51543. -/
theorem rows042 : run test 51536 8 = true := by decide +kernel
/-- Rows 51544 to 51551. -/
theorem rows043 : run test 51544 8 = true := by decide +kernel
/-- Rows 51552 to 51559. -/
theorem rows044 : run test 51552 8 = true := by decide +kernel
/-- Rows 51560 to 51567. -/
theorem rows045 : run test 51560 8 = true := by decide +kernel
/-- Rows 51568 to 51575. -/
theorem rows046 : run test 51568 8 = true := by decide +kernel
/-- Rows 51576 to 51583. -/
theorem rows047 : run test 51576 8 = true := by decide +kernel
/-- Rows 51584 to 51591. -/
theorem rows048 : run test 51584 8 = true := by decide +kernel
/-- Rows 51592 to 51599. -/
theorem rows049 : run test 51592 8 = true := by decide +kernel
/-- Rows 51600 to 51607. -/
theorem rows050 : run test 51600 8 = true := by decide +kernel
/-- Rows 51608 to 51615. -/
theorem rows051 : run test 51608 8 = true := by decide +kernel
/-- Rows 51616 to 51623. -/
theorem rows052 : run test 51616 8 = true := by decide +kernel
/-- Rows 51624 to 51631. -/
theorem rows053 : run test 51624 8 = true := by decide +kernel
/-- Rows 51632 to 51639. -/
theorem rows054 : run test 51632 8 = true := by decide +kernel
/-- Rows 51640 to 51647. -/
theorem rows055 : run test 51640 8 = true := by decide +kernel
/-- Rows 51648 to 51655. -/
theorem rows056 : run test 51648 8 = true := by decide +kernel
/-- Rows 51656 to 51663. -/
theorem rows057 : run test 51656 8 = true := by decide +kernel
/-- Rows 51664 to 51671. -/
theorem rows058 : run test 51664 8 = true := by decide +kernel
/-- Rows 51672 to 51679. -/
theorem rows059 : run test 51672 8 = true := by decide +kernel
/-- Rows 51680 to 51687. -/
theorem rows060 : run test 51680 8 = true := by decide +kernel
/-- Rows 51688 to 51695. -/
theorem rows061 : run test 51688 8 = true := by decide +kernel
/-- Rows 51696 to 51703. -/
theorem rows062 : run test 51696 8 = true := by decide +kernel
/-- Rows 51704 to 51711. -/
theorem rows063 : run test 51704 8 = true := by decide +kernel
/-- Rows 51712 to 51719. -/
theorem rows064 : run test 51712 8 = true := by decide +kernel
/-- Rows 51720 to 51727. -/
theorem rows065 : run test 51720 8 = true := by decide +kernel
/-- Rows 51728 to 51735. -/
theorem rows066 : run test 51728 8 = true := by decide +kernel
/-- Rows 51736 to 51743. -/
theorem rows067 : run test 51736 8 = true := by decide +kernel
/-- Rows 51744 to 51751. -/
theorem rows068 : run test 51744 8 = true := by decide +kernel
/-- Rows 51752 to 51759. -/
theorem rows069 : run test 51752 8 = true := by decide +kernel
/-- Rows 51760 to 51767. -/
theorem rows070 : run test 51760 8 = true := by decide +kernel
/-- Rows 51768 to 51775. -/
theorem rows071 : run test 51768 8 = true := by decide +kernel
/-- Rows 51776 to 51783. -/
theorem rows072 : run test 51776 8 = true := by decide +kernel
/-- Rows 51784 to 51791. -/
theorem rows073 : run test 51784 8 = true := by decide +kernel
/-- Rows 51792 to 51799. -/
theorem rows074 : run test 51792 8 = true := by decide +kernel
/-- Rows 51800 to 51807. -/
theorem rows075 : run test 51800 8 = true := by decide +kernel
/-- Rows 51808 to 51815. -/
theorem rows076 : run test 51808 8 = true := by decide +kernel
/-- Rows 51816 to 51823. -/
theorem rows077 : run test 51816 8 = true := by decide +kernel
/-- Rows 51824 to 51831. -/
theorem rows078 : run test 51824 8 = true := by decide +kernel
/-- Rows 51832 to 51839. -/
theorem rows079 : run test 51832 8 = true := by decide +kernel
/-- Rows 51840 to 51847. -/
theorem rows080 : run test 51840 8 = true := by decide +kernel
/-- Rows 51848 to 51855. -/
theorem rows081 : run test 51848 8 = true := by decide +kernel
/-- Rows 51856 to 51863. -/
theorem rows082 : run test 51856 8 = true := by decide +kernel
/-- Rows 51864 to 51871. -/
theorem rows083 : run test 51864 8 = true := by decide +kernel
/-- Rows 51872 to 51879. -/
theorem rows084 : run test 51872 8 = true := by decide +kernel
/-- Rows 51880 to 51887. -/
theorem rows085 : run test 51880 8 = true := by decide +kernel
/-- Rows 51888 to 51895. -/
theorem rows086 : run test 51888 8 = true := by decide +kernel
/-- Rows 51896 to 51903. -/
theorem rows087 : run test 51896 8 = true := by decide +kernel
/-- Rows 51904 to 51911. -/
theorem rows088 : run test 51904 8 = true := by decide +kernel
/-- Rows 51912 to 51919. -/
theorem rows089 : run test 51912 8 = true := by decide +kernel
/-- Rows 51920 to 51927. -/
theorem rows090 : run test 51920 8 = true := by decide +kernel
/-- Rows 51928 to 51935. -/
theorem rows091 : run test 51928 8 = true := by decide +kernel
/-- Rows 51936 to 51943. -/
theorem rows092 : run test 51936 8 = true := by decide +kernel
/-- Rows 51944 to 51951. -/
theorem rows093 : run test 51944 8 = true := by decide +kernel
/-- Rows 51952 to 51959. -/
theorem rows094 : run test 51952 8 = true := by decide +kernel
/-- Rows 51960 to 51967. -/
theorem rows095 : run test 51960 8 = true := by decide +kernel
/-- Rows 51968 to 51975. -/
theorem rows096 : run test 51968 8 = true := by decide +kernel
/-- Rows 51976 to 51983. -/
theorem rows097 : run test 51976 8 = true := by decide +kernel
/-- Rows 51984 to 51991. -/
theorem rows098 : run test 51984 8 = true := by decide +kernel
/-- Rows 51992 to 51999. -/
theorem rows099 : run test 51992 8 = true := by decide +kernel
/-- Rows 52000 to 52007. -/
theorem rows100 : run test 52000 8 = true := by decide +kernel
/-- Rows 52008 to 52015. -/
theorem rows101 : run test 52008 8 = true := by decide +kernel
/-- Rows 52016 to 52023. -/
theorem rows102 : run test 52016 8 = true := by decide +kernel
/-- Rows 52024 to 52031. -/
theorem rows103 : run test 52024 8 = true := by decide +kernel
/-- Rows 52032 to 52039. -/
theorem rows104 : run test 52032 8 = true := by decide +kernel
/-- Rows 52040 to 52047. -/
theorem rows105 : run test 52040 8 = true := by decide +kernel
/-- Rows 52048 to 52055. -/
theorem rows106 : run test 52048 8 = true := by decide +kernel
/-- Rows 52056 to 52063. -/
theorem rows107 : run test 52056 8 = true := by decide +kernel
/-- Rows 52064 to 52071. -/
theorem rows108 : run test 52064 8 = true := by decide +kernel
/-- Rows 52072 to 52079. -/
theorem rows109 : run test 52072 8 = true := by decide +kernel
/-- Rows 52080 to 52087. -/
theorem rows110 : run test 52080 8 = true := by decide +kernel
/-- Rows 52088 to 52095. -/
theorem rows111 : run test 52088 8 = true := by decide +kernel
/-- Rows 52096 to 52103. -/
theorem rows112 : run test 52096 8 = true := by decide +kernel
/-- Rows 52104 to 52111. -/
theorem rows113 : run test 52104 8 = true := by decide +kernel
/-- Rows 52112 to 52119. -/
theorem rows114 : run test 52112 8 = true := by decide +kernel
/-- Rows 52120 to 52127. -/
theorem rows115 : run test 52120 8 = true := by decide +kernel
/-- Rows 52128 to 52135. -/
theorem rows116 : run test 52128 8 = true := by decide +kernel
/-- Rows 52136 to 52143. -/
theorem rows117 : run test 52136 8 = true := by decide +kernel
/-- Rows 52144 to 52151. -/
theorem rows118 : run test 52144 8 = true := by decide +kernel
/-- Rows 52152 to 52159. -/
theorem rows119 : run test 52152 8 = true := by decide +kernel
/-- Rows 52160 to 52167. -/
theorem rows120 : run test 52160 8 = true := by decide +kernel
/-- Rows 52168 to 52175. -/
theorem rows121 : run test 52168 8 = true := by decide +kernel
/-- Rows 52176 to 52183. -/
theorem rows122 : run test 52176 8 = true := by decide +kernel
/-- Rows 52184 to 52191. -/
theorem rows123 : run test 52184 8 = true := by decide +kernel
/-- Rows 52192 to 52199. -/
theorem rows124 : run test 52192 8 = true := by decide +kernel
/-- Rows 52200 to 52207. -/
theorem rows125 : run test 52200 8 = true := by decide +kernel
/-- Rows 52208 to 52215. -/
theorem rows126 : run test 52208 8 = true := by decide +kernel
/-- Rows 52216 to 52223. -/
theorem rows127 : run test 52216 8 = true := by decide +kernel

/-- Rows 51200 to 51327 pass. -/
theorem upto0016 : Upto test 51200 128 :=
  Upto.nil (p := test) (a := 51200) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 51200 to 51455 pass. -/
theorem upto0032 : Upto test 51200 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 51200 to 51583 pass. -/
theorem upto0048 : Upto test 51200 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 51200 to 51711 pass. -/
theorem upto0064 : Upto test 51200 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 51200 to 51839 pass. -/
theorem upto0080 : Upto test 51200 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 51200 to 51967 pass. -/
theorem upto0096 : Upto test 51200 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 51200 to 52095 pass. -/
theorem upto0112 : Upto test 51200 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 51200 to 52223 pass. -/
theorem rows : Upto test 51200 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part050
