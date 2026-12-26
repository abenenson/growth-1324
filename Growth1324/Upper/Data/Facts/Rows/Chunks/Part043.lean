import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part033
import Growth1324.Upper.Data.Rows.Outputs.Part034

/-! Rows 44032 to 45055 of the row test, window 43 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part043` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part043
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[47,48,49,50,51,57,58,171,172,173,174,175],[43],[5,6,7,21,22],[1506,
    1507,1508,1509,1510,1511,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1523,1524,1525,1526,1527,1528,
    1529,1530,1531,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1543,1544,1545,1546,1547,1548,1549,1550,
    1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,
    1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,
    1595,1596,1597,1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,1611,1612,1613,1614,1615,1616,
    1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1832,1833,1834,
    1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1845,1846,1847,1848,1849,1850,1851,1852,1853,1854,1855,2637,
    2638,2639,2640,2641,2642,2643,2644,2645,2646,2647,2648,2649,2650,2651,2652,2653],[5,6,7,21,22],[189,190,196,197,
    198],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 57 (.fork 49 (.fork 48 (.fork 47 (.one 47 Edges.chunk00047) (.one 48
    Edges.chunk00048)) (.one 49 Edges.chunk00049)) (.fork 51 (.fork 50 (.one 50 Edges.chunk00050) (.one 51
    Edges.chunk00051)) (.one 57 Edges.chunk00057))) (.fork 172 (.fork 171 (.fork 58 (.one 58 Edges.chunk00058)
    (.one 171 Edges.chunk00171)) (.one 172 Edges.chunk00172)) (.fork 174 (.fork 173 (.one 173 Edges.chunk00173)
    (.one 174 Edges.chunk00174)) (.one 175 Edges.chunk00175))))
  gauge := ChunkTree.get (.one 43 Gauges.chunk00043)
  start := ChunkTree.get (.fork 7 (.fork 6 (.fork 5 (.one 5 OutputStarts.chunk00005) (.one 6
    OutputStarts.chunk00006)) (.one 7 OutputStarts.chunk00007)) (.fork 21 (.one 21 OutputStarts.chunk00021) (.one 22
    OutputStarts.chunk00022)))
  out := ChunkTree.get (.fork 1591 (.fork 1548 (.fork 1527 (.fork 1516 (.fork 1511 (.fork 1508 (.fork 1507
    (.fork 1506 (.one 1506 Outputs.chunk01506) (.one 1507 Outputs.chunk01507)) (.one 1508 Outputs.chunk01508))
    (.fork 1510 (.fork 1509 (.one 1509 Outputs.chunk01509) (.one 1510 Outputs.chunk01510)) (.one 1511
    Outputs.chunk01511))) (.fork 1514 (.fork 1513 (.fork 1512 (.one 1512 Outputs.chunk01512) (.one 1513
    Outputs.chunk01513)) (.one 1514 Outputs.chunk01514)) (.fork 1515 (.one 1515 Outputs.chunk01515) (.one 1516
    Outputs.chunk01516)))) (.fork 1522 (.fork 1519 (.fork 1518 (.fork 1517 (.one 1517 Outputs.chunk01517) (.one 1518
    Outputs.chunk01518)) (.one 1519 Outputs.chunk01519)) (.fork 1521 (.fork 1520 (.one 1520 Outputs.chunk01520)
    (.one 1521 Outputs.chunk01521)) (.one 1522 Outputs.chunk01522))) (.fork 1525 (.fork 1524 (.fork 1523 (.one 1523
    Outputs.chunk01523) (.one 1524 Outputs.chunk01524)) (.one 1525 Outputs.chunk01525)) (.fork 1526 (.one 1526
    Outputs.chunk01526) (.one 1527 Outputs.chunk01527))))) (.fork 1538 (.fork 1533 (.fork 1530 (.fork 1529
    (.fork 1528 (.one 1528 Outputs.chunk01528) (.one 1529 Outputs.chunk01529)) (.one 1530 Outputs.chunk01530))
    (.fork 1532 (.fork 1531 (.one 1531 Outputs.chunk01531) (.one 1532 Outputs.chunk01532)) (.one 1533
    Outputs.chunk01533))) (.fork 1536 (.fork 1535 (.fork 1534 (.one 1534 Outputs.chunk01534) (.one 1535
    Outputs.chunk01535)) (.one 1536 Outputs.chunk01536)) (.fork 1537 (.one 1537 Outputs.chunk01537) (.one 1538
    Outputs.chunk01538)))) (.fork 1543 (.fork 1541 (.fork 1540 (.fork 1539 (.one 1539 Outputs.chunk01539) (.one 1540
    Outputs.chunk01540)) (.one 1541 Outputs.chunk01541)) (.fork 1542 (.one 1542 Outputs.chunk01542) (.one 1543
    Outputs.chunk01543))) (.fork 1546 (.fork 1545 (.fork 1544 (.one 1544 Outputs.chunk01544) (.one 1545
    Outputs.chunk01545)) (.one 1546 Outputs.chunk01546)) (.fork 1547 (.one 1547 Outputs.chunk01547) (.one 1548
    Outputs.chunk01548)))))) (.fork 1570 (.fork 1559 (.fork 1554 (.fork 1551 (.fork 1550 (.fork 1549 (.one 1549
    Outputs.chunk01549) (.one 1550 Outputs.chunk01550)) (.one 1551 Outputs.chunk01551)) (.fork 1553 (.fork 1552
    (.one 1552 Outputs.chunk01552) (.one 1553 Outputs.chunk01553)) (.one 1554 Outputs.chunk01554))) (.fork 1557
    (.fork 1556 (.fork 1555 (.one 1555 Outputs.chunk01555) (.one 1556 Outputs.chunk01556)) (.one 1557
    Outputs.chunk01557)) (.fork 1558 (.one 1558 Outputs.chunk01558) (.one 1559 Outputs.chunk01559)))) (.fork 1565
    (.fork 1562 (.fork 1561 (.fork 1560 (.one 1560 Outputs.chunk01560) (.one 1561 Outputs.chunk01561)) (.one 1562
    Outputs.chunk01562)) (.fork 1564 (.fork 1563 (.one 1563 Outputs.chunk01563) (.one 1564 Outputs.chunk01564))
    (.one 1565 Outputs.chunk01565))) (.fork 1568 (.fork 1567 (.fork 1566 (.one 1566 Outputs.chunk01566) (.one 1567
    Outputs.chunk01567)) (.one 1568 Outputs.chunk01568)) (.fork 1569 (.one 1569 Outputs.chunk01569) (.one 1570
    Outputs.chunk01570))))) (.fork 1581 (.fork 1576 (.fork 1573 (.fork 1572 (.fork 1571 (.one 1571
    Outputs.chunk01571) (.one 1572 Outputs.chunk01572)) (.one 1573 Outputs.chunk01573)) (.fork 1575 (.fork 1574
    (.one 1574 Outputs.chunk01574) (.one 1575 Outputs.chunk01575)) (.one 1576 Outputs.chunk01576))) (.fork 1579
    (.fork 1578 (.fork 1577 (.one 1577 Outputs.chunk01577) (.one 1578 Outputs.chunk01578)) (.one 1579
    Outputs.chunk01579)) (.fork 1580 (.one 1580 Outputs.chunk01580) (.one 1581 Outputs.chunk01581)))) (.fork 1586
    (.fork 1584 (.fork 1583 (.fork 1582 (.one 1582 Outputs.chunk01582) (.one 1583 Outputs.chunk01583)) (.one 1584
    Outputs.chunk01584)) (.fork 1585 (.one 1585 Outputs.chunk01585) (.one 1586 Outputs.chunk01586))) (.fork 1589
    (.fork 1588 (.fork 1587 (.one 1587 Outputs.chunk01587) (.one 1588 Outputs.chunk01588)) (.one 1589
    Outputs.chunk01589)) (.fork 1590 (.one 1590 Outputs.chunk01590) (.one 1591 Outputs.chunk01591))))))) (.fork 1634
    (.fork 1613 (.fork 1602 (.fork 1597 (.fork 1594 (.fork 1593 (.fork 1592 (.one 1592 Outputs.chunk01592) (.one 1593
    Outputs.chunk01593)) (.one 1594 Outputs.chunk01594)) (.fork 1596 (.fork 1595 (.one 1595 Outputs.chunk01595)
    (.one 1596 Outputs.chunk01596)) (.one 1597 Outputs.chunk01597))) (.fork 1600 (.fork 1599 (.fork 1598 (.one 1598
    Outputs.chunk01598) (.one 1599 Outputs.chunk01599)) (.one 1600 Outputs.chunk01600)) (.fork 1601 (.one 1601
    Outputs.chunk01601) (.one 1602 Outputs.chunk01602)))) (.fork 1608 (.fork 1605 (.fork 1604 (.fork 1603 (.one 1603
    Outputs.chunk01603) (.one 1604 Outputs.chunk01604)) (.one 1605 Outputs.chunk01605)) (.fork 1607 (.fork 1606
    (.one 1606 Outputs.chunk01606) (.one 1607 Outputs.chunk01607)) (.one 1608 Outputs.chunk01608))) (.fork 1611
    (.fork 1610 (.fork 1609 (.one 1609 Outputs.chunk01609) (.one 1610 Outputs.chunk01610)) (.one 1611
    Outputs.chunk01611)) (.fork 1612 (.one 1612 Outputs.chunk01612) (.one 1613 Outputs.chunk01613))))) (.fork 1624
    (.fork 1619 (.fork 1616 (.fork 1615 (.fork 1614 (.one 1614 Outputs.chunk01614) (.one 1615 Outputs.chunk01615))
    (.one 1616 Outputs.chunk01616)) (.fork 1618 (.fork 1617 (.one 1617 Outputs.chunk01617) (.one 1618
    Outputs.chunk01618)) (.one 1619 Outputs.chunk01619))) (.fork 1622 (.fork 1621 (.fork 1620 (.one 1620
    Outputs.chunk01620) (.one 1621 Outputs.chunk01621)) (.one 1622 Outputs.chunk01622)) (.fork 1623 (.one 1623
    Outputs.chunk01623) (.one 1624 Outputs.chunk01624)))) (.fork 1629 (.fork 1627 (.fork 1626 (.fork 1625 (.one 1625
    Outputs.chunk01625) (.one 1626 Outputs.chunk01626)) (.one 1627 Outputs.chunk01627)) (.fork 1628 (.one 1628
    Outputs.chunk01628) (.one 1629 Outputs.chunk01629))) (.fork 1632 (.fork 1631 (.fork 1630 (.one 1630
    Outputs.chunk01630) (.one 1631 Outputs.chunk01631)) (.one 1632 Outputs.chunk01632)) (.fork 1633 (.one 1633
    Outputs.chunk01633) (.one 1634 Outputs.chunk01634)))))) (.fork 1851 (.fork 1841 (.fork 1836 (.fork 1833
    (.fork 1832 (.fork 1635 (.one 1635 Outputs.chunk01635) (.one 1832 Outputs.chunk01832)) (.one 1833
    Outputs.chunk01833)) (.fork 1835 (.fork 1834 (.one 1834 Outputs.chunk01834) (.one 1835 Outputs.chunk01835))
    (.one 1836 Outputs.chunk01836))) (.fork 1839 (.fork 1838 (.fork 1837 (.one 1837 Outputs.chunk01837) (.one 1838
    Outputs.chunk01838)) (.one 1839 Outputs.chunk01839)) (.fork 1840 (.one 1840 Outputs.chunk01840) (.one 1841
    Outputs.chunk01841)))) (.fork 1846 (.fork 1844 (.fork 1843 (.fork 1842 (.one 1842 Outputs.chunk01842) (.one 1843
    Outputs.chunk01843)) (.one 1844 Outputs.chunk01844)) (.fork 1845 (.one 1845 Outputs.chunk01845) (.one 1846
    Outputs.chunk01846))) (.fork 1849 (.fork 1848 (.fork 1847 (.one 1847 Outputs.chunk01847) (.one 1848
    Outputs.chunk01848)) (.one 1849 Outputs.chunk01849)) (.fork 1850 (.one 1850 Outputs.chunk01850) (.one 1851
    Outputs.chunk01851))))) (.fork 2643 (.fork 2638 (.fork 1854 (.fork 1853 (.fork 1852 (.one 1852
    Outputs.chunk01852) (.one 1853 Outputs.chunk01853)) (.one 1854 Outputs.chunk01854)) (.fork 2637 (.fork 1855
    (.one 1855 Outputs.chunk01855) (.one 2637 Outputs.chunk02637)) (.one 2638 Outputs.chunk02638))) (.fork 2641
    (.fork 2640 (.fork 2639 (.one 2639 Outputs.chunk02639) (.one 2640 Outputs.chunk02640)) (.one 2641
    Outputs.chunk02641)) (.fork 2642 (.one 2642 Outputs.chunk02642) (.one 2643 Outputs.chunk02643)))) (.fork 2648
    (.fork 2646 (.fork 2645 (.fork 2644 (.one 2644 Outputs.chunk02644) (.one 2645 Outputs.chunk02645)) (.one 2646
    Outputs.chunk02646)) (.fork 2647 (.one 2647 Outputs.chunk02647) (.one 2648 Outputs.chunk02648))) (.fork 2651
    (.fork 2650 (.fork 2649 (.one 2649 Outputs.chunk02649) (.one 2650 Outputs.chunk02650)) (.one 2651
    Outputs.chunk02651)) (.fork 2652 (.one 2652 Outputs.chunk02652) (.one 2653 Outputs.chunk02653))))))))
  cstart := ChunkTree.get (.fork 7 (.fork 6 (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 6 CopyStarts.chunk00006))
    (.one 7 CopyStarts.chunk00007)) (.fork 21 (.one 21 CopyStarts.chunk00021) (.one 22 CopyStarts.chunk00022)))
  copy := ChunkTree.get (.fork 196 (.fork 190 (.fork 189 (.one 189 Copies.chunk00189) (.one 190 Copies.chunk00190))
    (.one 196 Copies.chunk00196)) (.fork 197 (.one 197 Copies.chunk00197) (.one 198 Copies.chunk00198)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 44032 to 44039. -/
theorem rows000 : run test 44032 8 = true := by decide +kernel
/-- Rows 44040 to 44047. -/
theorem rows001 : run test 44040 8 = true := by decide +kernel
/-- Rows 44048 to 44055. -/
theorem rows002 : run test 44048 8 = true := by decide +kernel
/-- Rows 44056 to 44063. -/
theorem rows003 : run test 44056 8 = true := by decide +kernel
/-- Rows 44064 to 44071. -/
theorem rows004 : run test 44064 8 = true := by decide +kernel
/-- Rows 44072 to 44079. -/
theorem rows005 : run test 44072 8 = true := by decide +kernel
/-- Rows 44080 to 44087. -/
theorem rows006 : run test 44080 8 = true := by decide +kernel
/-- Rows 44088 to 44095. -/
theorem rows007 : run test 44088 8 = true := by decide +kernel
/-- Rows 44096 to 44103. -/
theorem rows008 : run test 44096 8 = true := by decide +kernel
/-- Rows 44104 to 44111. -/
theorem rows009 : run test 44104 8 = true := by decide +kernel
/-- Rows 44112 to 44119. -/
theorem rows010 : run test 44112 8 = true := by decide +kernel
/-- Rows 44120 to 44127. -/
theorem rows011 : run test 44120 8 = true := by decide +kernel
/-- Rows 44128 to 44135. -/
theorem rows012 : run test 44128 8 = true := by decide +kernel
/-- Rows 44136 to 44143. -/
theorem rows013 : run test 44136 8 = true := by decide +kernel
/-- Rows 44144 to 44151. -/
theorem rows014 : run test 44144 8 = true := by decide +kernel
/-- Rows 44152 to 44159. -/
theorem rows015 : run test 44152 8 = true := by decide +kernel
/-- Rows 44160 to 44167. -/
theorem rows016 : run test 44160 8 = true := by decide +kernel
/-- Rows 44168 to 44175. -/
theorem rows017 : run test 44168 8 = true := by decide +kernel
/-- Rows 44176 to 44183. -/
theorem rows018 : run test 44176 8 = true := by decide +kernel
/-- Rows 44184 to 44191. -/
theorem rows019 : run test 44184 8 = true := by decide +kernel
/-- Rows 44192 to 44199. -/
theorem rows020 : run test 44192 8 = true := by decide +kernel
/-- Rows 44200 to 44207. -/
theorem rows021 : run test 44200 8 = true := by decide +kernel
/-- Rows 44208 to 44215. -/
theorem rows022 : run test 44208 8 = true := by decide +kernel
/-- Rows 44216 to 44223. -/
theorem rows023 : run test 44216 8 = true := by decide +kernel
/-- Rows 44224 to 44231. -/
theorem rows024 : run test 44224 8 = true := by decide +kernel
/-- Rows 44232 to 44239. -/
theorem rows025 : run test 44232 8 = true := by decide +kernel
/-- Rows 44240 to 44247. -/
theorem rows026 : run test 44240 8 = true := by decide +kernel
/-- Rows 44248 to 44255. -/
theorem rows027 : run test 44248 8 = true := by decide +kernel
/-- Rows 44256 to 44263. -/
theorem rows028 : run test 44256 8 = true := by decide +kernel
/-- Rows 44264 to 44271. -/
theorem rows029 : run test 44264 8 = true := by decide +kernel
/-- Rows 44272 to 44279. -/
theorem rows030 : run test 44272 8 = true := by decide +kernel
/-- Rows 44280 to 44287. -/
theorem rows031 : run test 44280 8 = true := by decide +kernel
/-- Rows 44288 to 44295. -/
theorem rows032 : run test 44288 8 = true := by decide +kernel
/-- Rows 44296 to 44303. -/
theorem rows033 : run test 44296 8 = true := by decide +kernel
/-- Rows 44304 to 44311. -/
theorem rows034 : run test 44304 8 = true := by decide +kernel
/-- Rows 44312 to 44319. -/
theorem rows035 : run test 44312 8 = true := by decide +kernel
/-- Rows 44320 to 44327. -/
theorem rows036 : run test 44320 8 = true := by decide +kernel
/-- Rows 44328 to 44335. -/
theorem rows037 : run test 44328 8 = true := by decide +kernel
/-- Rows 44336 to 44343. -/
theorem rows038 : run test 44336 8 = true := by decide +kernel
/-- Rows 44344 to 44351. -/
theorem rows039 : run test 44344 8 = true := by decide +kernel
/-- Rows 44352 to 44359. -/
theorem rows040 : run test 44352 8 = true := by decide +kernel
/-- Rows 44360 to 44367. -/
theorem rows041 : run test 44360 8 = true := by decide +kernel
/-- Rows 44368 to 44375. -/
theorem rows042 : run test 44368 8 = true := by decide +kernel
/-- Rows 44376 to 44383. -/
theorem rows043 : run test 44376 8 = true := by decide +kernel
/-- Rows 44384 to 44391. -/
theorem rows044 : run test 44384 8 = true := by decide +kernel
/-- Rows 44392 to 44399. -/
theorem rows045 : run test 44392 8 = true := by decide +kernel
/-- Rows 44400 to 44407. -/
theorem rows046 : run test 44400 8 = true := by decide +kernel
/-- Rows 44408 to 44415. -/
theorem rows047 : run test 44408 8 = true := by decide +kernel
/-- Rows 44416 to 44423. -/
theorem rows048 : run test 44416 8 = true := by decide +kernel
/-- Rows 44424 to 44431. -/
theorem rows049 : run test 44424 8 = true := by decide +kernel
/-- Rows 44432 to 44439. -/
theorem rows050 : run test 44432 8 = true := by decide +kernel
/-- Rows 44440 to 44447. -/
theorem rows051 : run test 44440 8 = true := by decide +kernel
/-- Rows 44448 to 44455. -/
theorem rows052 : run test 44448 8 = true := by decide +kernel
/-- Rows 44456 to 44463. -/
theorem rows053 : run test 44456 8 = true := by decide +kernel
/-- Rows 44464 to 44471. -/
theorem rows054 : run test 44464 8 = true := by decide +kernel
/-- Rows 44472 to 44479. -/
theorem rows055 : run test 44472 8 = true := by decide +kernel
/-- Rows 44480 to 44487. -/
theorem rows056 : run test 44480 8 = true := by decide +kernel
/-- Rows 44488 to 44495. -/
theorem rows057 : run test 44488 8 = true := by decide +kernel
/-- Rows 44496 to 44503. -/
theorem rows058 : run test 44496 8 = true := by decide +kernel
/-- Rows 44504 to 44511. -/
theorem rows059 : run test 44504 8 = true := by decide +kernel
/-- Rows 44512 to 44519. -/
theorem rows060 : run test 44512 8 = true := by decide +kernel
/-- Rows 44520 to 44527. -/
theorem rows061 : run test 44520 8 = true := by decide +kernel
/-- Rows 44528 to 44535. -/
theorem rows062 : run test 44528 8 = true := by decide +kernel
/-- Rows 44536 to 44543. -/
theorem rows063 : run test 44536 8 = true := by decide +kernel
/-- Rows 44544 to 44551. -/
theorem rows064 : run test 44544 8 = true := by decide +kernel
/-- Rows 44552 to 44559. -/
theorem rows065 : run test 44552 8 = true := by decide +kernel
/-- Rows 44560 to 44567. -/
theorem rows066 : run test 44560 8 = true := by decide +kernel
/-- Rows 44568 to 44575. -/
theorem rows067 : run test 44568 8 = true := by decide +kernel
/-- Rows 44576 to 44583. -/
theorem rows068 : run test 44576 8 = true := by decide +kernel
/-- Rows 44584 to 44591. -/
theorem rows069 : run test 44584 8 = true := by decide +kernel
/-- Rows 44592 to 44599. -/
theorem rows070 : run test 44592 8 = true := by decide +kernel
/-- Rows 44600 to 44607. -/
theorem rows071 : run test 44600 8 = true := by decide +kernel
/-- Rows 44608 to 44615. -/
theorem rows072 : run test 44608 8 = true := by decide +kernel
/-- Rows 44616 to 44623. -/
theorem rows073 : run test 44616 8 = true := by decide +kernel
/-- Rows 44624 to 44631. -/
theorem rows074 : run test 44624 8 = true := by decide +kernel
/-- Rows 44632 to 44639. -/
theorem rows075 : run test 44632 8 = true := by decide +kernel
/-- Rows 44640 to 44647. -/
theorem rows076 : run test 44640 8 = true := by decide +kernel
/-- Rows 44648 to 44655. -/
theorem rows077 : run test 44648 8 = true := by decide +kernel
/-- Rows 44656 to 44663. -/
theorem rows078 : run test 44656 8 = true := by decide +kernel
/-- Rows 44664 to 44671. -/
theorem rows079 : run test 44664 8 = true := by decide +kernel
/-- Rows 44672 to 44679. -/
theorem rows080 : run test 44672 8 = true := by decide +kernel
/-- Rows 44680 to 44687. -/
theorem rows081 : run test 44680 8 = true := by decide +kernel
/-- Rows 44688 to 44695. -/
theorem rows082 : run test 44688 8 = true := by decide +kernel
/-- Rows 44696 to 44703. -/
theorem rows083 : run test 44696 8 = true := by decide +kernel
/-- Rows 44704 to 44711. -/
theorem rows084 : run test 44704 8 = true := by decide +kernel
/-- Rows 44712 to 44719. -/
theorem rows085 : run test 44712 8 = true := by decide +kernel
/-- Rows 44720 to 44727. -/
theorem rows086 : run test 44720 8 = true := by decide +kernel
/-- Rows 44728 to 44735. -/
theorem rows087 : run test 44728 8 = true := by decide +kernel
/-- Rows 44736 to 44743. -/
theorem rows088 : run test 44736 8 = true := by decide +kernel
/-- Rows 44744 to 44751. -/
theorem rows089 : run test 44744 8 = true := by decide +kernel
/-- Rows 44752 to 44759. -/
theorem rows090 : run test 44752 8 = true := by decide +kernel
/-- Rows 44760 to 44767. -/
theorem rows091 : run test 44760 8 = true := by decide +kernel
/-- Rows 44768 to 44775. -/
theorem rows092 : run test 44768 8 = true := by decide +kernel
/-- Rows 44776 to 44783. -/
theorem rows093 : run test 44776 8 = true := by decide +kernel
/-- Rows 44784 to 44791. -/
theorem rows094 : run test 44784 8 = true := by decide +kernel
/-- Rows 44792 to 44799. -/
theorem rows095 : run test 44792 8 = true := by decide +kernel
/-- Rows 44800 to 44807. -/
theorem rows096 : run test 44800 8 = true := by decide +kernel
/-- Rows 44808 to 44815. -/
theorem rows097 : run test 44808 8 = true := by decide +kernel
/-- Rows 44816 to 44823. -/
theorem rows098 : run test 44816 8 = true := by decide +kernel
/-- Rows 44824 to 44831. -/
theorem rows099 : run test 44824 8 = true := by decide +kernel
/-- Rows 44832 to 44839. -/
theorem rows100 : run test 44832 8 = true := by decide +kernel
/-- Rows 44840 to 44847. -/
theorem rows101 : run test 44840 8 = true := by decide +kernel
/-- Rows 44848 to 44855. -/
theorem rows102 : run test 44848 8 = true := by decide +kernel
/-- Rows 44856 to 44863. -/
theorem rows103 : run test 44856 8 = true := by decide +kernel
/-- Rows 44864 to 44871. -/
theorem rows104 : run test 44864 8 = true := by decide +kernel
/-- Rows 44872 to 44879. -/
theorem rows105 : run test 44872 8 = true := by decide +kernel
/-- Rows 44880 to 44887. -/
theorem rows106 : run test 44880 8 = true := by decide +kernel
/-- Rows 44888 to 44895. -/
theorem rows107 : run test 44888 8 = true := by decide +kernel
/-- Rows 44896 to 44903. -/
theorem rows108 : run test 44896 8 = true := by decide +kernel
/-- Rows 44904 to 44911. -/
theorem rows109 : run test 44904 8 = true := by decide +kernel
/-- Rows 44912 to 44919. -/
theorem rows110 : run test 44912 8 = true := by decide +kernel
/-- Rows 44920 to 44927. -/
theorem rows111 : run test 44920 8 = true := by decide +kernel
/-- Rows 44928 to 44935. -/
theorem rows112 : run test 44928 8 = true := by decide +kernel
/-- Rows 44936 to 44943. -/
theorem rows113 : run test 44936 8 = true := by decide +kernel
/-- Rows 44944 to 44951. -/
theorem rows114 : run test 44944 8 = true := by decide +kernel
/-- Rows 44952 to 44959. -/
theorem rows115 : run test 44952 8 = true := by decide +kernel
/-- Rows 44960 to 44967. -/
theorem rows116 : run test 44960 8 = true := by decide +kernel
/-- Rows 44968 to 44975. -/
theorem rows117 : run test 44968 8 = true := by decide +kernel
/-- Rows 44976 to 44983. -/
theorem rows118 : run test 44976 8 = true := by decide +kernel
/-- Rows 44984 to 44991. -/
theorem rows119 : run test 44984 8 = true := by decide +kernel
/-- Rows 44992 to 44999. -/
theorem rows120 : run test 44992 8 = true := by decide +kernel
/-- Rows 45000 to 45007. -/
theorem rows121 : run test 45000 8 = true := by decide +kernel
/-- Rows 45008 to 45015. -/
theorem rows122 : run test 45008 8 = true := by decide +kernel
/-- Rows 45016 to 45023. -/
theorem rows123 : run test 45016 8 = true := by decide +kernel
/-- Rows 45024 to 45031. -/
theorem rows124 : run test 45024 8 = true := by decide +kernel
/-- Rows 45032 to 45039. -/
theorem rows125 : run test 45032 8 = true := by decide +kernel
/-- Rows 45040 to 45047. -/
theorem rows126 : run test 45040 8 = true := by decide +kernel
/-- Rows 45048 to 45055. -/
theorem rows127 : run test 45048 8 = true := by decide +kernel

/-- Rows 44032 to 44159 pass. -/
theorem upto0016 : Upto test 44032 128 :=
  Upto.nil (p := test) (a := 44032) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 44032 to 44287 pass. -/
theorem upto0032 : Upto test 44032 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 44032 to 44415 pass. -/
theorem upto0048 : Upto test 44032 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 44032 to 44543 pass. -/
theorem upto0064 : Upto test 44032 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 44032 to 44671 pass. -/
theorem upto0080 : Upto test 44032 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 44032 to 44799 pass. -/
theorem upto0096 : Upto test 44032 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 44032 to 44927 pass. -/
theorem upto0112 : Upto test 44032 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 44032 to 45055 pass. -/
theorem rows : Upto test 44032 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part043
