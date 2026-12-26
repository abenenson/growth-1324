import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021

/-! Rows 12288 to 13311 of the row test, window 12 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part012` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part012
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1,2,3,13,14,15,16,47,48,49,50,51],[12],[0,1,2,5,6],[52,53,55,56,62,
    63,69,70,77,84,86,87,88,89,90,92,93,94,95,96,98,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,
    447,448,449,450,451,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,1532,1533,
    1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,1551,1552,1553,1554,1555,
    1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,
    1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1597,1598,1599,
    1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,
    1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,
    1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,1655,1656,1657,1658,1659,1660,1661,1662,1663],[0,1,2,6],
    [27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,115,116,117,118,119,120,121,122,123,124,125,159],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 15 (.fork 3 (.fork 2 (.fork 1 (.one 1 Edges.chunk00001) (.one 2 Edges.chunk00002))
    (.one 3 Edges.chunk00003)) (.fork 14 (.fork 13 (.one 13 Edges.chunk00013) (.one 14 Edges.chunk00014)) (.one 15
    Edges.chunk00015))) (.fork 48 (.fork 47 (.fork 16 (.one 16 Edges.chunk00016) (.one 47 Edges.chunk00047)) (.one 48
    Edges.chunk00048)) (.fork 50 (.fork 49 (.one 49 Edges.chunk00049) (.one 50 Edges.chunk00050)) (.one 51
    Edges.chunk00051))))
  gauge := ChunkTree.get (.one 12 Gauges.chunk00012)
  start := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 2 OutputStarts.chunk00002)) (.fork 5 (.one 5 OutputStarts.chunk00005) (.one 6
    OutputStarts.chunk00006)))
  out := ChunkTree.get (.fork 1566 (.fork 501 (.fork 434 (.fork 88 (.fork 69 (.fork 56 (.fork 53 (.fork 52 (.one 52
    Outputs.chunk00052) (.one 53 Outputs.chunk00053)) (.fork 55 (.one 55 Outputs.chunk00055) (.one 56
    Outputs.chunk00056))) (.fork 63 (.fork 62 (.one 62 Outputs.chunk00062) (.one 63 Outputs.chunk00063)) (.one 69
    Outputs.chunk00069))) (.fork 84 (.fork 77 (.fork 70 (.one 70 Outputs.chunk00070) (.one 77 Outputs.chunk00077))
    (.one 84 Outputs.chunk00084)) (.fork 87 (.fork 86 (.one 86 Outputs.chunk00086) (.one 87 Outputs.chunk00087))
    (.one 88 Outputs.chunk00088)))) (.fork 95 (.fork 92 (.fork 90 (.fork 89 (.one 89 Outputs.chunk00089) (.one 90
    Outputs.chunk00090)) (.one 92 Outputs.chunk00092)) (.fork 94 (.fork 93 (.one 93 Outputs.chunk00093) (.one 94
    Outputs.chunk00094)) (.one 95 Outputs.chunk00095))) (.fork 431 (.fork 98 (.fork 96 (.one 96 Outputs.chunk00096)
    (.one 98 Outputs.chunk00098)) (.one 431 Outputs.chunk00431)) (.fork 433 (.fork 432 (.one 432 Outputs.chunk00432)
    (.one 433 Outputs.chunk00433)) (.one 434 Outputs.chunk00434))))) (.fork 446 (.fork 440 (.fork 437 (.fork 436
    (.fork 435 (.one 435 Outputs.chunk00435) (.one 436 Outputs.chunk00436)) (.one 437 Outputs.chunk00437)) (.fork 439
    (.fork 438 (.one 438 Outputs.chunk00438) (.one 439 Outputs.chunk00439)) (.one 440 Outputs.chunk00440)))
    (.fork 443 (.fork 442 (.fork 441 (.one 441 Outputs.chunk00441) (.one 442 Outputs.chunk00442)) (.one 443
    Outputs.chunk00443)) (.fork 445 (.fork 444 (.one 444 Outputs.chunk00444) (.one 445 Outputs.chunk00445)) (.one 446
    Outputs.chunk00446)))) (.fork 495 (.fork 449 (.fork 448 (.fork 447 (.one 447 Outputs.chunk00447) (.one 448
    Outputs.chunk00448)) (.one 449 Outputs.chunk00449)) (.fork 451 (.fork 450 (.one 450 Outputs.chunk00450) (.one 451
    Outputs.chunk00451)) (.one 495 Outputs.chunk00495))) (.fork 498 (.fork 497 (.fork 496 (.one 496
    Outputs.chunk00496) (.one 497 Outputs.chunk00497)) (.one 498 Outputs.chunk00498)) (.fork 500 (.fork 499 (.one 499
    Outputs.chunk00499) (.one 500 Outputs.chunk00500)) (.one 501 Outputs.chunk00501)))))) (.fork 1542 (.fork 513
    (.fork 507 (.fork 504 (.fork 503 (.fork 502 (.one 502 Outputs.chunk00502) (.one 503 Outputs.chunk00503))
    (.one 504 Outputs.chunk00504)) (.fork 506 (.fork 505 (.one 505 Outputs.chunk00505) (.one 506 Outputs.chunk00506))
    (.one 507 Outputs.chunk00507))) (.fork 510 (.fork 509 (.fork 508 (.one 508 Outputs.chunk00508) (.one 509
    Outputs.chunk00509)) (.one 510 Outputs.chunk00510)) (.fork 512 (.fork 511 (.one 511 Outputs.chunk00511) (.one 512
    Outputs.chunk00512)) (.one 513 Outputs.chunk00513)))) (.fork 1536 (.fork 1533 (.fork 1532 (.fork 514 (.one 514
    Outputs.chunk00514) (.one 1532 Outputs.chunk01532)) (.one 1533 Outputs.chunk01533)) (.fork 1535 (.fork 1534
    (.one 1534 Outputs.chunk01534) (.one 1535 Outputs.chunk01535)) (.one 1536 Outputs.chunk01536))) (.fork 1539
    (.fork 1538 (.fork 1537 (.one 1537 Outputs.chunk01537) (.one 1538 Outputs.chunk01538)) (.one 1539
    Outputs.chunk01539)) (.fork 1541 (.fork 1540 (.one 1540 Outputs.chunk01540) (.one 1541 Outputs.chunk01541))
    (.one 1542 Outputs.chunk01542))))) (.fork 1554 (.fork 1548 (.fork 1545 (.fork 1544 (.fork 1543 (.one 1543
    Outputs.chunk01543) (.one 1544 Outputs.chunk01544)) (.one 1545 Outputs.chunk01545)) (.fork 1547 (.fork 1546
    (.one 1546 Outputs.chunk01546) (.one 1547 Outputs.chunk01547)) (.one 1548 Outputs.chunk01548))) (.fork 1551
    (.fork 1550 (.fork 1549 (.one 1549 Outputs.chunk01549) (.one 1550 Outputs.chunk01550)) (.one 1551
    Outputs.chunk01551)) (.fork 1553 (.fork 1552 (.one 1552 Outputs.chunk01552) (.one 1553 Outputs.chunk01553))
    (.one 1554 Outputs.chunk01554)))) (.fork 1560 (.fork 1557 (.fork 1556 (.fork 1555 (.one 1555 Outputs.chunk01555)
    (.one 1556 Outputs.chunk01556)) (.one 1557 Outputs.chunk01557)) (.fork 1559 (.fork 1558 (.one 1558
    Outputs.chunk01558) (.one 1559 Outputs.chunk01559)) (.one 1560 Outputs.chunk01560))) (.fork 1563 (.fork 1562
    (.fork 1561 (.one 1561 Outputs.chunk01561) (.one 1562 Outputs.chunk01562)) (.one 1563 Outputs.chunk01563))
    (.fork 1565 (.fork 1564 (.one 1564 Outputs.chunk01564) (.one 1565 Outputs.chunk01565)) (.one 1566
    Outputs.chunk01566))))))) (.fork 1615 (.fork 1591 (.fork 1579 (.fork 1573 (.fork 1570 (.fork 1568 (.fork 1567
    (.one 1567 Outputs.chunk01567) (.one 1568 Outputs.chunk01568)) (.fork 1569 (.one 1569 Outputs.chunk01569)
    (.one 1570 Outputs.chunk01570))) (.fork 1572 (.fork 1571 (.one 1571 Outputs.chunk01571) (.one 1572
    Outputs.chunk01572)) (.one 1573 Outputs.chunk01573))) (.fork 1576 (.fork 1575 (.fork 1574 (.one 1574
    Outputs.chunk01574) (.one 1575 Outputs.chunk01575)) (.one 1576 Outputs.chunk01576)) (.fork 1578 (.fork 1577
    (.one 1577 Outputs.chunk01577) (.one 1578 Outputs.chunk01578)) (.one 1579 Outputs.chunk01579)))) (.fork 1585
    (.fork 1582 (.fork 1581 (.fork 1580 (.one 1580 Outputs.chunk01580) (.one 1581 Outputs.chunk01581)) (.one 1582
    Outputs.chunk01582)) (.fork 1584 (.fork 1583 (.one 1583 Outputs.chunk01583) (.one 1584 Outputs.chunk01584))
    (.one 1585 Outputs.chunk01585))) (.fork 1588 (.fork 1587 (.fork 1586 (.one 1586 Outputs.chunk01586) (.one 1587
    Outputs.chunk01587)) (.one 1588 Outputs.chunk01588)) (.fork 1590 (.fork 1589 (.one 1589 Outputs.chunk01589)
    (.one 1590 Outputs.chunk01590)) (.one 1591 Outputs.chunk01591))))) (.fork 1603 (.fork 1597 (.fork 1594
    (.fork 1593 (.fork 1592 (.one 1592 Outputs.chunk01592) (.one 1593 Outputs.chunk01593)) (.one 1594
    Outputs.chunk01594)) (.fork 1596 (.fork 1595 (.one 1595 Outputs.chunk01595) (.one 1596 Outputs.chunk01596))
    (.one 1597 Outputs.chunk01597))) (.fork 1600 (.fork 1599 (.fork 1598 (.one 1598 Outputs.chunk01598) (.one 1599
    Outputs.chunk01599)) (.one 1600 Outputs.chunk01600)) (.fork 1602 (.fork 1601 (.one 1601 Outputs.chunk01601)
    (.one 1602 Outputs.chunk01602)) (.one 1603 Outputs.chunk01603)))) (.fork 1609 (.fork 1606 (.fork 1605 (.fork 1604
    (.one 1604 Outputs.chunk01604) (.one 1605 Outputs.chunk01605)) (.one 1606 Outputs.chunk01606)) (.fork 1608
    (.fork 1607 (.one 1607 Outputs.chunk01607) (.one 1608 Outputs.chunk01608)) (.one 1609 Outputs.chunk01609)))
    (.fork 1612 (.fork 1611 (.fork 1610 (.one 1610 Outputs.chunk01610) (.one 1611 Outputs.chunk01611)) (.one 1612
    Outputs.chunk01612)) (.fork 1614 (.fork 1613 (.one 1613 Outputs.chunk01613) (.one 1614 Outputs.chunk01614))
    (.one 1615 Outputs.chunk01615)))))) (.fork 1639 (.fork 1627 (.fork 1621 (.fork 1618 (.fork 1617 (.fork 1616
    (.one 1616 Outputs.chunk01616) (.one 1617 Outputs.chunk01617)) (.one 1618 Outputs.chunk01618)) (.fork 1620
    (.fork 1619 (.one 1619 Outputs.chunk01619) (.one 1620 Outputs.chunk01620)) (.one 1621 Outputs.chunk01621)))
    (.fork 1624 (.fork 1623 (.fork 1622 (.one 1622 Outputs.chunk01622) (.one 1623 Outputs.chunk01623)) (.one 1624
    Outputs.chunk01624)) (.fork 1626 (.fork 1625 (.one 1625 Outputs.chunk01625) (.one 1626 Outputs.chunk01626))
    (.one 1627 Outputs.chunk01627)))) (.fork 1633 (.fork 1630 (.fork 1629 (.fork 1628 (.one 1628 Outputs.chunk01628)
    (.one 1629 Outputs.chunk01629)) (.one 1630 Outputs.chunk01630)) (.fork 1632 (.fork 1631 (.one 1631
    Outputs.chunk01631) (.one 1632 Outputs.chunk01632)) (.one 1633 Outputs.chunk01633))) (.fork 1636 (.fork 1635
    (.fork 1634 (.one 1634 Outputs.chunk01634) (.one 1635 Outputs.chunk01635)) (.one 1636 Outputs.chunk01636))
    (.fork 1638 (.fork 1637 (.one 1637 Outputs.chunk01637) (.one 1638 Outputs.chunk01638)) (.one 1639
    Outputs.chunk01639))))) (.fork 1651 (.fork 1645 (.fork 1642 (.fork 1641 (.fork 1640 (.one 1640
    Outputs.chunk01640) (.one 1641 Outputs.chunk01641)) (.one 1642 Outputs.chunk01642)) (.fork 1644 (.fork 1643
    (.one 1643 Outputs.chunk01643) (.one 1644 Outputs.chunk01644)) (.one 1645 Outputs.chunk01645))) (.fork 1648
    (.fork 1647 (.fork 1646 (.one 1646 Outputs.chunk01646) (.one 1647 Outputs.chunk01647)) (.one 1648
    Outputs.chunk01648)) (.fork 1650 (.fork 1649 (.one 1649 Outputs.chunk01649) (.one 1650 Outputs.chunk01650))
    (.one 1651 Outputs.chunk01651)))) (.fork 1657 (.fork 1654 (.fork 1653 (.fork 1652 (.one 1652 Outputs.chunk01652)
    (.one 1653 Outputs.chunk01653)) (.one 1654 Outputs.chunk01654)) (.fork 1656 (.fork 1655 (.one 1655
    Outputs.chunk01655) (.one 1656 Outputs.chunk01656)) (.one 1657 Outputs.chunk01657))) (.fork 1660 (.fork 1659
    (.fork 1658 (.one 1658 Outputs.chunk01658) (.one 1659 Outputs.chunk01659)) (.one 1660 Outputs.chunk01660))
    (.fork 1662 (.fork 1661 (.one 1661 Outputs.chunk01661) (.one 1662 Outputs.chunk01662)) (.one 1663
    Outputs.chunk01663))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.fork 2
    (.one 2 CopyStarts.chunk00002) (.one 6 CopyStarts.chunk00006)))
  copy := ChunkTree.get (.fork 42 (.fork 34 (.fork 30 (.fork 28 (.fork 27 (.one 27 Copies.chunk00027) (.one 28
    Copies.chunk00028)) (.fork 29 (.one 29 Copies.chunk00029) (.one 30 Copies.chunk00030))) (.fork 32 (.fork 31
    (.one 31 Copies.chunk00031) (.one 32 Copies.chunk00032)) (.fork 33 (.one 33 Copies.chunk00033) (.one 34
    Copies.chunk00034)))) (.fork 38 (.fork 36 (.fork 35 (.one 35 Copies.chunk00035) (.one 36 Copies.chunk00036))
    (.fork 37 (.one 37 Copies.chunk00037) (.one 38 Copies.chunk00038))) (.fork 40 (.fork 39 (.one 39
    Copies.chunk00039) (.one 40 Copies.chunk00040)) (.fork 41 (.one 41 Copies.chunk00041) (.one 42
    Copies.chunk00042))))) (.fork 119 (.fork 115 (.fork 44 (.fork 43 (.one 43 Copies.chunk00043) (.one 44
    Copies.chunk00044)) (.fork 45 (.one 45 Copies.chunk00045) (.one 115 Copies.chunk00115))) (.fork 117 (.fork 116
    (.one 116 Copies.chunk00116) (.one 117 Copies.chunk00117)) (.fork 118 (.one 118 Copies.chunk00118) (.one 119
    Copies.chunk00119)))) (.fork 123 (.fork 121 (.fork 120 (.one 120 Copies.chunk00120) (.one 121 Copies.chunk00121))
    (.fork 122 (.one 122 Copies.chunk00122) (.one 123 Copies.chunk00123))) (.fork 125 (.fork 124 (.one 124
    Copies.chunk00124) (.one 125 Copies.chunk00125)) (.one 159 Copies.chunk00159)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 12288 to 12295. -/
theorem rows000 : run test 12288 8 = true := by decide +kernel
/-- Rows 12296 to 12303. -/
theorem rows001 : run test 12296 8 = true := by decide +kernel
/-- Rows 12304 to 12311. -/
theorem rows002 : run test 12304 8 = true := by decide +kernel
/-- Rows 12312 to 12319. -/
theorem rows003 : run test 12312 8 = true := by decide +kernel
/-- Rows 12320 to 12327. -/
theorem rows004 : run test 12320 8 = true := by decide +kernel
/-- Rows 12328 to 12335. -/
theorem rows005 : run test 12328 8 = true := by decide +kernel
/-- Rows 12336 to 12343. -/
theorem rows006 : run test 12336 8 = true := by decide +kernel
/-- Rows 12344 to 12351. -/
theorem rows007 : run test 12344 8 = true := by decide +kernel
/-- Rows 12352 to 12359. -/
theorem rows008 : run test 12352 8 = true := by decide +kernel
/-- Rows 12360 to 12367. -/
theorem rows009 : run test 12360 8 = true := by decide +kernel
/-- Rows 12368 to 12375. -/
theorem rows010 : run test 12368 8 = true := by decide +kernel
/-- Rows 12376 to 12383. -/
theorem rows011 : run test 12376 8 = true := by decide +kernel
/-- Rows 12384 to 12391. -/
theorem rows012 : run test 12384 8 = true := by decide +kernel
/-- Rows 12392 to 12399. -/
theorem rows013 : run test 12392 8 = true := by decide +kernel
/-- Rows 12400 to 12407. -/
theorem rows014 : run test 12400 8 = true := by decide +kernel
/-- Rows 12408 to 12415. -/
theorem rows015 : run test 12408 8 = true := by decide +kernel
/-- Rows 12416 to 12423. -/
theorem rows016 : run test 12416 8 = true := by decide +kernel
/-- Rows 12424 to 12431. -/
theorem rows017 : run test 12424 8 = true := by decide +kernel
/-- Rows 12432 to 12439. -/
theorem rows018 : run test 12432 8 = true := by decide +kernel
/-- Rows 12440 to 12447. -/
theorem rows019 : run test 12440 8 = true := by decide +kernel
/-- Rows 12448 to 12455. -/
theorem rows020 : run test 12448 8 = true := by decide +kernel
/-- Rows 12456 to 12463. -/
theorem rows021 : run test 12456 8 = true := by decide +kernel
/-- Rows 12464 to 12471. -/
theorem rows022 : run test 12464 8 = true := by decide +kernel
/-- Rows 12472 to 12479. -/
theorem rows023 : run test 12472 8 = true := by decide +kernel
/-- Rows 12480 to 12487. -/
theorem rows024 : run test 12480 8 = true := by decide +kernel
/-- Rows 12488 to 12495. -/
theorem rows025 : run test 12488 8 = true := by decide +kernel
/-- Rows 12496 to 12503. -/
theorem rows026 : run test 12496 8 = true := by decide +kernel
/-- Rows 12504 to 12511. -/
theorem rows027 : run test 12504 8 = true := by decide +kernel
/-- Rows 12512 to 12519. -/
theorem rows028 : run test 12512 8 = true := by decide +kernel
/-- Rows 12520 to 12527. -/
theorem rows029 : run test 12520 8 = true := by decide +kernel
/-- Rows 12528 to 12535. -/
theorem rows030 : run test 12528 8 = true := by decide +kernel
/-- Rows 12536 to 12543. -/
theorem rows031 : run test 12536 8 = true := by decide +kernel
/-- Rows 12544 to 12551. -/
theorem rows032 : run test 12544 8 = true := by decide +kernel
/-- Rows 12552 to 12559. -/
theorem rows033 : run test 12552 8 = true := by decide +kernel
/-- Rows 12560 to 12567. -/
theorem rows034 : run test 12560 8 = true := by decide +kernel
/-- Rows 12568 to 12575. -/
theorem rows035 : run test 12568 8 = true := by decide +kernel
/-- Rows 12576 to 12583. -/
theorem rows036 : run test 12576 8 = true := by decide +kernel
/-- Rows 12584 to 12591. -/
theorem rows037 : run test 12584 8 = true := by decide +kernel
/-- Rows 12592 to 12599. -/
theorem rows038 : run test 12592 8 = true := by decide +kernel
/-- Rows 12600 to 12607. -/
theorem rows039 : run test 12600 8 = true := by decide +kernel
/-- Rows 12608 to 12615. -/
theorem rows040 : run test 12608 8 = true := by decide +kernel
/-- Rows 12616 to 12623. -/
theorem rows041 : run test 12616 8 = true := by decide +kernel
/-- Rows 12624 to 12631. -/
theorem rows042 : run test 12624 8 = true := by decide +kernel
/-- Rows 12632 to 12639. -/
theorem rows043 : run test 12632 8 = true := by decide +kernel
/-- Rows 12640 to 12647. -/
theorem rows044 : run test 12640 8 = true := by decide +kernel
/-- Rows 12648 to 12655. -/
theorem rows045 : run test 12648 8 = true := by decide +kernel
/-- Rows 12656 to 12663. -/
theorem rows046 : run test 12656 8 = true := by decide +kernel
/-- Rows 12664 to 12671. -/
theorem rows047 : run test 12664 8 = true := by decide +kernel
/-- Rows 12672 to 12679. -/
theorem rows048 : run test 12672 8 = true := by decide +kernel
/-- Rows 12680 to 12687. -/
theorem rows049 : run test 12680 8 = true := by decide +kernel
/-- Rows 12688 to 12695. -/
theorem rows050 : run test 12688 8 = true := by decide +kernel
/-- Rows 12696 to 12703. -/
theorem rows051 : run test 12696 8 = true := by decide +kernel
/-- Rows 12704 to 12711. -/
theorem rows052 : run test 12704 8 = true := by decide +kernel
/-- Rows 12712 to 12719. -/
theorem rows053 : run test 12712 8 = true := by decide +kernel
/-- Rows 12720 to 12727. -/
theorem rows054 : run test 12720 8 = true := by decide +kernel
/-- Rows 12728 to 12735. -/
theorem rows055 : run test 12728 8 = true := by decide +kernel
/-- Rows 12736 to 12743. -/
theorem rows056 : run test 12736 8 = true := by decide +kernel
/-- Rows 12744 to 12751. -/
theorem rows057 : run test 12744 8 = true := by decide +kernel
/-- Rows 12752 to 12759. -/
theorem rows058 : run test 12752 8 = true := by decide +kernel
/-- Rows 12760 to 12767. -/
theorem rows059 : run test 12760 8 = true := by decide +kernel
/-- Rows 12768 to 12775. -/
theorem rows060 : run test 12768 8 = true := by decide +kernel
/-- Rows 12776 to 12783. -/
theorem rows061 : run test 12776 8 = true := by decide +kernel
/-- Rows 12784 to 12791. -/
theorem rows062 : run test 12784 8 = true := by decide +kernel
/-- Rows 12792 to 12799. -/
theorem rows063 : run test 12792 8 = true := by decide +kernel
/-- Rows 12800 to 12807. -/
theorem rows064 : run test 12800 8 = true := by decide +kernel
/-- Rows 12808 to 12815. -/
theorem rows065 : run test 12808 8 = true := by decide +kernel
/-- Rows 12816 to 12823. -/
theorem rows066 : run test 12816 8 = true := by decide +kernel
/-- Rows 12824 to 12831. -/
theorem rows067 : run test 12824 8 = true := by decide +kernel
/-- Rows 12832 to 12839. -/
theorem rows068 : run test 12832 8 = true := by decide +kernel
/-- Rows 12840 to 12847. -/
theorem rows069 : run test 12840 8 = true := by decide +kernel
/-- Rows 12848 to 12855. -/
theorem rows070 : run test 12848 8 = true := by decide +kernel
/-- Rows 12856 to 12863. -/
theorem rows071 : run test 12856 8 = true := by decide +kernel
/-- Rows 12864 to 12871. -/
theorem rows072 : run test 12864 8 = true := by decide +kernel
/-- Rows 12872 to 12879. -/
theorem rows073 : run test 12872 8 = true := by decide +kernel
/-- Rows 12880 to 12887. -/
theorem rows074 : run test 12880 8 = true := by decide +kernel
/-- Rows 12888 to 12895. -/
theorem rows075 : run test 12888 8 = true := by decide +kernel
/-- Rows 12896 to 12903. -/
theorem rows076 : run test 12896 8 = true := by decide +kernel
/-- Rows 12904 to 12911. -/
theorem rows077 : run test 12904 8 = true := by decide +kernel
/-- Rows 12912 to 12919. -/
theorem rows078 : run test 12912 8 = true := by decide +kernel
/-- Rows 12920 to 12927. -/
theorem rows079 : run test 12920 8 = true := by decide +kernel
/-- Rows 12928 to 12935. -/
theorem rows080 : run test 12928 8 = true := by decide +kernel
/-- Rows 12936 to 12943. -/
theorem rows081 : run test 12936 8 = true := by decide +kernel
/-- Rows 12944 to 12951. -/
theorem rows082 : run test 12944 8 = true := by decide +kernel
/-- Rows 12952 to 12959. -/
theorem rows083 : run test 12952 8 = true := by decide +kernel
/-- Rows 12960 to 12967. -/
theorem rows084 : run test 12960 8 = true := by decide +kernel
/-- Rows 12968 to 12975. -/
theorem rows085 : run test 12968 8 = true := by decide +kernel
/-- Rows 12976 to 12983. -/
theorem rows086 : run test 12976 8 = true := by decide +kernel
/-- Rows 12984 to 12991. -/
theorem rows087 : run test 12984 8 = true := by decide +kernel
/-- Rows 12992 to 12999. -/
theorem rows088 : run test 12992 8 = true := by decide +kernel
/-- Rows 13000 to 13007. -/
theorem rows089 : run test 13000 8 = true := by decide +kernel
/-- Rows 13008 to 13015. -/
theorem rows090 : run test 13008 8 = true := by decide +kernel
/-- Rows 13016 to 13023. -/
theorem rows091 : run test 13016 8 = true := by decide +kernel
/-- Rows 13024 to 13031. -/
theorem rows092 : run test 13024 8 = true := by decide +kernel
/-- Rows 13032 to 13039. -/
theorem rows093 : run test 13032 8 = true := by decide +kernel
/-- Rows 13040 to 13047. -/
theorem rows094 : run test 13040 8 = true := by decide +kernel
/-- Rows 13048 to 13055. -/
theorem rows095 : run test 13048 8 = true := by decide +kernel
/-- Rows 13056 to 13063. -/
theorem rows096 : run test 13056 8 = true := by decide +kernel
/-- Rows 13064 to 13071. -/
theorem rows097 : run test 13064 8 = true := by decide +kernel
/-- Rows 13072 to 13079. -/
theorem rows098 : run test 13072 8 = true := by decide +kernel
/-- Rows 13080 to 13087. -/
theorem rows099 : run test 13080 8 = true := by decide +kernel
/-- Rows 13088 to 13095. -/
theorem rows100 : run test 13088 8 = true := by decide +kernel
/-- Rows 13096 to 13103. -/
theorem rows101 : run test 13096 8 = true := by decide +kernel
/-- Rows 13104 to 13111. -/
theorem rows102 : run test 13104 8 = true := by decide +kernel
/-- Rows 13112 to 13119. -/
theorem rows103 : run test 13112 8 = true := by decide +kernel
/-- Rows 13120 to 13127. -/
theorem rows104 : run test 13120 8 = true := by decide +kernel
/-- Rows 13128 to 13135. -/
theorem rows105 : run test 13128 8 = true := by decide +kernel
/-- Rows 13136 to 13143. -/
theorem rows106 : run test 13136 8 = true := by decide +kernel
/-- Rows 13144 to 13151. -/
theorem rows107 : run test 13144 8 = true := by decide +kernel
/-- Rows 13152 to 13159. -/
theorem rows108 : run test 13152 8 = true := by decide +kernel
/-- Rows 13160 to 13167. -/
theorem rows109 : run test 13160 8 = true := by decide +kernel
/-- Rows 13168 to 13175. -/
theorem rows110 : run test 13168 8 = true := by decide +kernel
/-- Rows 13176 to 13183. -/
theorem rows111 : run test 13176 8 = true := by decide +kernel
/-- Rows 13184 to 13191. -/
theorem rows112 : run test 13184 8 = true := by decide +kernel
/-- Rows 13192 to 13199. -/
theorem rows113 : run test 13192 8 = true := by decide +kernel
/-- Rows 13200 to 13207. -/
theorem rows114 : run test 13200 8 = true := by decide +kernel
/-- Rows 13208 to 13215. -/
theorem rows115 : run test 13208 8 = true := by decide +kernel
/-- Rows 13216 to 13223. -/
theorem rows116 : run test 13216 8 = true := by decide +kernel
/-- Rows 13224 to 13231. -/
theorem rows117 : run test 13224 8 = true := by decide +kernel
/-- Rows 13232 to 13239. -/
theorem rows118 : run test 13232 8 = true := by decide +kernel
/-- Rows 13240 to 13247. -/
theorem rows119 : run test 13240 8 = true := by decide +kernel
/-- Rows 13248 to 13255. -/
theorem rows120 : run test 13248 8 = true := by decide +kernel
/-- Rows 13256 to 13263. -/
theorem rows121 : run test 13256 8 = true := by decide +kernel
/-- Rows 13264 to 13271. -/
theorem rows122 : run test 13264 8 = true := by decide +kernel
/-- Rows 13272 to 13279. -/
theorem rows123 : run test 13272 8 = true := by decide +kernel
/-- Rows 13280 to 13287. -/
theorem rows124 : run test 13280 8 = true := by decide +kernel
/-- Rows 13288 to 13295. -/
theorem rows125 : run test 13288 8 = true := by decide +kernel
/-- Rows 13296 to 13303. -/
theorem rows126 : run test 13296 8 = true := by decide +kernel
/-- Rows 13304 to 13311. -/
theorem rows127 : run test 13304 8 = true := by decide +kernel

/-- Rows 12288 to 12415 pass. -/
theorem upto0016 : Upto test 12288 128 :=
  Upto.nil (p := test) (a := 12288) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 12288 to 12543 pass. -/
theorem upto0032 : Upto test 12288 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 12288 to 12671 pass. -/
theorem upto0048 : Upto test 12288 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 12288 to 12799 pass. -/
theorem upto0064 : Upto test 12288 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 12288 to 12927 pass. -/
theorem upto0080 : Upto test 12288 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 12288 to 13055 pass. -/
theorem upto0096 : Upto test 12288 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 12288 to 13183 pass. -/
theorem upto0112 : Upto test 12288 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 12288 to 13311 pass. -/
theorem rows : Upto test 12288 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part012
