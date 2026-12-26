import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part020
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part035

/-! Rows 52224 to 53247 of the row test, window 51 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part051` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part051
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[48,49,50,51,52,61,63,203,204,205,206,207],[51],[6,7,25,26],[1544,
    1545,1546,1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562,1563,1564,1565,1566,
    1567,1568,1569,1570,1571,1572,1573,1574,1575,1576,1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,
    1589,1590,1591,1592,1593,1594,1595,1596,1597,1598,1599,1600,1601,1602,1603,1604,1605,1606,1607,1608,1609,1610,
    1611,1612,1613,1614,1615,1616,1617,1618,1619,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,
    1633,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,
    1655,1656,1657,1658,1659,1660,1661,1662,1663,1664,1665,1666,1667,1668,1669,1670,1671,1672,1959,1960,1961,1962,
    1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1973,1974,1975,1976,1977,1978,1979,2022,2024,2025,2026,2027,
    2028,2029,2030,2031,2032,2033,2036,2037,2765,2766,2767,2768,2769,2770,2771,2772,2773,2774,2775,2776,2777,2778,
    2779,2780,2781],[7,25,26],[208,209,214,215,216,217],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 61 (.fork 50 (.fork 49 (.fork 48 (.one 48 Edges.chunk00048) (.one 49
    Edges.chunk00049)) (.one 50 Edges.chunk00050)) (.fork 52 (.fork 51 (.one 51 Edges.chunk00051) (.one 52
    Edges.chunk00052)) (.one 61 Edges.chunk00061))) (.fork 204 (.fork 203 (.fork 63 (.one 63 Edges.chunk00063)
    (.one 203 Edges.chunk00203)) (.one 204 Edges.chunk00204)) (.fork 206 (.fork 205 (.one 205 Edges.chunk00205)
    (.one 206 Edges.chunk00206)) (.one 207 Edges.chunk00207))))
  gauge := ChunkTree.get (.one 51 Gauges.chunk00051)
  start := ChunkTree.get (.fork 7 (.fork 6 (.one 6 OutputStarts.chunk00006) (.one 7 OutputStarts.chunk00007))
    (.fork 25 (.one 25 OutputStarts.chunk00025) (.one 26 OutputStarts.chunk00026)))
  out := ChunkTree.get (.fork 1633 (.fork 1588 (.fork 1566 (.fork 1555 (.fork 1549 (.fork 1546 (.fork 1545
    (.fork 1544 (.one 1544 Outputs.chunk01544) (.one 1545 Outputs.chunk01545)) (.one 1546 Outputs.chunk01546))
    (.fork 1548 (.fork 1547 (.one 1547 Outputs.chunk01547) (.one 1548 Outputs.chunk01548)) (.one 1549
    Outputs.chunk01549))) (.fork 1552 (.fork 1551 (.fork 1550 (.one 1550 Outputs.chunk01550) (.one 1551
    Outputs.chunk01551)) (.one 1552 Outputs.chunk01552)) (.fork 1554 (.fork 1553 (.one 1553 Outputs.chunk01553)
    (.one 1554 Outputs.chunk01554)) (.one 1555 Outputs.chunk01555)))) (.fork 1561 (.fork 1558 (.fork 1557 (.fork 1556
    (.one 1556 Outputs.chunk01556) (.one 1557 Outputs.chunk01557)) (.one 1558 Outputs.chunk01558)) (.fork 1560
    (.fork 1559 (.one 1559 Outputs.chunk01559) (.one 1560 Outputs.chunk01560)) (.one 1561 Outputs.chunk01561)))
    (.fork 1564 (.fork 1563 (.fork 1562 (.one 1562 Outputs.chunk01562) (.one 1563 Outputs.chunk01563)) (.one 1564
    Outputs.chunk01564)) (.fork 1565 (.one 1565 Outputs.chunk01565) (.one 1566 Outputs.chunk01566))))) (.fork 1577
    (.fork 1572 (.fork 1569 (.fork 1568 (.fork 1567 (.one 1567 Outputs.chunk01567) (.one 1568 Outputs.chunk01568))
    (.one 1569 Outputs.chunk01569)) (.fork 1571 (.fork 1570 (.one 1570 Outputs.chunk01570) (.one 1571
    Outputs.chunk01571)) (.one 1572 Outputs.chunk01572))) (.fork 1575 (.fork 1574 (.fork 1573 (.one 1573
    Outputs.chunk01573) (.one 1574 Outputs.chunk01574)) (.one 1575 Outputs.chunk01575)) (.fork 1576 (.one 1576
    Outputs.chunk01576) (.one 1577 Outputs.chunk01577)))) (.fork 1583 (.fork 1580 (.fork 1579 (.fork 1578 (.one 1578
    Outputs.chunk01578) (.one 1579 Outputs.chunk01579)) (.one 1580 Outputs.chunk01580)) (.fork 1582 (.fork 1581
    (.one 1581 Outputs.chunk01581) (.one 1582 Outputs.chunk01582)) (.one 1583 Outputs.chunk01583))) (.fork 1586
    (.fork 1585 (.fork 1584 (.one 1584 Outputs.chunk01584) (.one 1585 Outputs.chunk01585)) (.one 1586
    Outputs.chunk01586)) (.fork 1587 (.one 1587 Outputs.chunk01587) (.one 1588 Outputs.chunk01588)))))) (.fork 1611
    (.fork 1600 (.fork 1594 (.fork 1591 (.fork 1590 (.fork 1589 (.one 1589 Outputs.chunk01589) (.one 1590
    Outputs.chunk01590)) (.one 1591 Outputs.chunk01591)) (.fork 1593 (.fork 1592 (.one 1592 Outputs.chunk01592)
    (.one 1593 Outputs.chunk01593)) (.one 1594 Outputs.chunk01594))) (.fork 1597 (.fork 1596 (.fork 1595 (.one 1595
    Outputs.chunk01595) (.one 1596 Outputs.chunk01596)) (.one 1597 Outputs.chunk01597)) (.fork 1599 (.fork 1598
    (.one 1598 Outputs.chunk01598) (.one 1599 Outputs.chunk01599)) (.one 1600 Outputs.chunk01600)))) (.fork 1606
    (.fork 1603 (.fork 1602 (.fork 1601 (.one 1601 Outputs.chunk01601) (.one 1602 Outputs.chunk01602)) (.one 1603
    Outputs.chunk01603)) (.fork 1605 (.fork 1604 (.one 1604 Outputs.chunk01604) (.one 1605 Outputs.chunk01605))
    (.one 1606 Outputs.chunk01606))) (.fork 1609 (.fork 1608 (.fork 1607 (.one 1607 Outputs.chunk01607) (.one 1608
    Outputs.chunk01608)) (.one 1609 Outputs.chunk01609)) (.fork 1610 (.one 1610 Outputs.chunk01610) (.one 1611
    Outputs.chunk01611))))) (.fork 1622 (.fork 1617 (.fork 1614 (.fork 1613 (.fork 1612 (.one 1612
    Outputs.chunk01612) (.one 1613 Outputs.chunk01613)) (.one 1614 Outputs.chunk01614)) (.fork 1616 (.fork 1615
    (.one 1615 Outputs.chunk01615) (.one 1616 Outputs.chunk01616)) (.one 1617 Outputs.chunk01617))) (.fork 1620
    (.fork 1619 (.fork 1618 (.one 1618 Outputs.chunk01618) (.one 1619 Outputs.chunk01619)) (.one 1620
    Outputs.chunk01620)) (.fork 1621 (.one 1621 Outputs.chunk01621) (.one 1622 Outputs.chunk01622)))) (.fork 1628
    (.fork 1625 (.fork 1624 (.fork 1623 (.one 1623 Outputs.chunk01623) (.one 1624 Outputs.chunk01624)) (.one 1625
    Outputs.chunk01625)) (.fork 1627 (.fork 1626 (.one 1626 Outputs.chunk01626) (.one 1627 Outputs.chunk01627))
    (.one 1628 Outputs.chunk01628))) (.fork 1631 (.fork 1630 (.fork 1629 (.one 1629 Outputs.chunk01629) (.one 1630
    Outputs.chunk01630)) (.one 1631 Outputs.chunk01631)) (.fork 1632 (.one 1632 Outputs.chunk01632) (.one 1633
    Outputs.chunk01633))))))) (.fork 1964 (.fork 1656 (.fork 1645 (.fork 1639 (.fork 1636 (.fork 1635 (.fork 1634
    (.one 1634 Outputs.chunk01634) (.one 1635 Outputs.chunk01635)) (.one 1636 Outputs.chunk01636)) (.fork 1638
    (.fork 1637 (.one 1637 Outputs.chunk01637) (.one 1638 Outputs.chunk01638)) (.one 1639 Outputs.chunk01639)))
    (.fork 1642 (.fork 1641 (.fork 1640 (.one 1640 Outputs.chunk01640) (.one 1641 Outputs.chunk01641)) (.one 1642
    Outputs.chunk01642)) (.fork 1644 (.fork 1643 (.one 1643 Outputs.chunk01643) (.one 1644 Outputs.chunk01644))
    (.one 1645 Outputs.chunk01645)))) (.fork 1651 (.fork 1648 (.fork 1647 (.fork 1646 (.one 1646 Outputs.chunk01646)
    (.one 1647 Outputs.chunk01647)) (.one 1648 Outputs.chunk01648)) (.fork 1650 (.fork 1649 (.one 1649
    Outputs.chunk01649) (.one 1650 Outputs.chunk01650)) (.one 1651 Outputs.chunk01651))) (.fork 1654 (.fork 1653
    (.fork 1652 (.one 1652 Outputs.chunk01652) (.one 1653 Outputs.chunk01653)) (.one 1654 Outputs.chunk01654))
    (.fork 1655 (.one 1655 Outputs.chunk01655) (.one 1656 Outputs.chunk01656))))) (.fork 1667 (.fork 1662 (.fork 1659
    (.fork 1658 (.fork 1657 (.one 1657 Outputs.chunk01657) (.one 1658 Outputs.chunk01658)) (.one 1659
    Outputs.chunk01659)) (.fork 1661 (.fork 1660 (.one 1660 Outputs.chunk01660) (.one 1661 Outputs.chunk01661))
    (.one 1662 Outputs.chunk01662))) (.fork 1665 (.fork 1664 (.fork 1663 (.one 1663 Outputs.chunk01663) (.one 1664
    Outputs.chunk01664)) (.one 1665 Outputs.chunk01665)) (.fork 1666 (.one 1666 Outputs.chunk01666) (.one 1667
    Outputs.chunk01667)))) (.fork 1959 (.fork 1670 (.fork 1669 (.fork 1668 (.one 1668 Outputs.chunk01668) (.one 1669
    Outputs.chunk01669)) (.one 1670 Outputs.chunk01670)) (.fork 1672 (.fork 1671 (.one 1671 Outputs.chunk01671)
    (.one 1672 Outputs.chunk01672)) (.one 1959 Outputs.chunk01959))) (.fork 1962 (.fork 1961 (.fork 1960 (.one 1960
    Outputs.chunk01960) (.one 1961 Outputs.chunk01961)) (.one 1962 Outputs.chunk01962)) (.fork 1963 (.one 1963
    Outputs.chunk01963) (.one 1964 Outputs.chunk01964)))))) (.fork 2030 (.fork 1976 (.fork 1970 (.fork 1967
    (.fork 1966 (.fork 1965 (.one 1965 Outputs.chunk01965) (.one 1966 Outputs.chunk01966)) (.one 1967
    Outputs.chunk01967)) (.fork 1969 (.fork 1968 (.one 1968 Outputs.chunk01968) (.one 1969 Outputs.chunk01969))
    (.one 1970 Outputs.chunk01970))) (.fork 1973 (.fork 1972 (.fork 1971 (.one 1971 Outputs.chunk01971) (.one 1972
    Outputs.chunk01972)) (.one 1973 Outputs.chunk01973)) (.fork 1975 (.fork 1974 (.one 1974 Outputs.chunk01974)
    (.one 1975 Outputs.chunk01975)) (.one 1976 Outputs.chunk01976)))) (.fork 2025 (.fork 1979 (.fork 1978 (.fork 1977
    (.one 1977 Outputs.chunk01977) (.one 1978 Outputs.chunk01978)) (.one 1979 Outputs.chunk01979)) (.fork 2024
    (.fork 2022 (.one 2022 Outputs.chunk02022) (.one 2024 Outputs.chunk02024)) (.one 2025 Outputs.chunk02025)))
    (.fork 2028 (.fork 2027 (.fork 2026 (.one 2026 Outputs.chunk02026) (.one 2027 Outputs.chunk02027)) (.one 2028
    Outputs.chunk02028)) (.fork 2029 (.one 2029 Outputs.chunk02029) (.one 2030 Outputs.chunk02030))))) (.fork 2770
    (.fork 2765 (.fork 2033 (.fork 2032 (.fork 2031 (.one 2031 Outputs.chunk02031) (.one 2032 Outputs.chunk02032))
    (.one 2033 Outputs.chunk02033)) (.fork 2037 (.fork 2036 (.one 2036 Outputs.chunk02036) (.one 2037
    Outputs.chunk02037)) (.one 2765 Outputs.chunk02765))) (.fork 2768 (.fork 2767 (.fork 2766 (.one 2766
    Outputs.chunk02766) (.one 2767 Outputs.chunk02767)) (.one 2768 Outputs.chunk02768)) (.fork 2769 (.one 2769
    Outputs.chunk02769) (.one 2770 Outputs.chunk02770)))) (.fork 2776 (.fork 2773 (.fork 2772 (.fork 2771 (.one 2771
    Outputs.chunk02771) (.one 2772 Outputs.chunk02772)) (.one 2773 Outputs.chunk02773)) (.fork 2775 (.fork 2774
    (.one 2774 Outputs.chunk02774) (.one 2775 Outputs.chunk02775)) (.one 2776 Outputs.chunk02776))) (.fork 2779
    (.fork 2778 (.fork 2777 (.one 2777 Outputs.chunk02777) (.one 2778 Outputs.chunk02778)) (.one 2779
    Outputs.chunk02779)) (.fork 2780 (.one 2780 Outputs.chunk02780) (.one 2781 Outputs.chunk02781))))))))
  cstart := ChunkTree.get (.fork 25 (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 25 CopyStarts.chunk00025)) (.one 26
    CopyStarts.chunk00026))
  copy := ChunkTree.get (.fork 214 (.fork 209 (.fork 208 (.one 208 Copies.chunk00208) (.one 209 Copies.chunk00209))
    (.one 214 Copies.chunk00214)) (.fork 216 (.fork 215 (.one 215 Copies.chunk00215) (.one 216 Copies.chunk00216))
    (.one 217 Copies.chunk00217)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 52224 to 52231. -/
theorem rows000 : run test 52224 8 = true := by decide +kernel
/-- Rows 52232 to 52239. -/
theorem rows001 : run test 52232 8 = true := by decide +kernel
/-- Rows 52240 to 52247. -/
theorem rows002 : run test 52240 8 = true := by decide +kernel
/-- Rows 52248 to 52255. -/
theorem rows003 : run test 52248 8 = true := by decide +kernel
/-- Rows 52256 to 52263. -/
theorem rows004 : run test 52256 8 = true := by decide +kernel
/-- Rows 52264 to 52271. -/
theorem rows005 : run test 52264 8 = true := by decide +kernel
/-- Rows 52272 to 52279. -/
theorem rows006 : run test 52272 8 = true := by decide +kernel
/-- Rows 52280 to 52287. -/
theorem rows007 : run test 52280 8 = true := by decide +kernel
/-- Rows 52288 to 52295. -/
theorem rows008 : run test 52288 8 = true := by decide +kernel
/-- Rows 52296 to 52303. -/
theorem rows009 : run test 52296 8 = true := by decide +kernel
/-- Rows 52304 to 52311. -/
theorem rows010 : run test 52304 8 = true := by decide +kernel
/-- Rows 52312 to 52319. -/
theorem rows011 : run test 52312 8 = true := by decide +kernel
/-- Rows 52320 to 52327. -/
theorem rows012 : run test 52320 8 = true := by decide +kernel
/-- Rows 52328 to 52335. -/
theorem rows013 : run test 52328 8 = true := by decide +kernel
/-- Rows 52336 to 52343. -/
theorem rows014 : run test 52336 8 = true := by decide +kernel
/-- Rows 52344 to 52351. -/
theorem rows015 : run test 52344 8 = true := by decide +kernel
/-- Rows 52352 to 52359. -/
theorem rows016 : run test 52352 8 = true := by decide +kernel
/-- Rows 52360 to 52367. -/
theorem rows017 : run test 52360 8 = true := by decide +kernel
/-- Rows 52368 to 52375. -/
theorem rows018 : run test 52368 8 = true := by decide +kernel
/-- Rows 52376 to 52383. -/
theorem rows019 : run test 52376 8 = true := by decide +kernel
/-- Rows 52384 to 52391. -/
theorem rows020 : run test 52384 8 = true := by decide +kernel
/-- Rows 52392 to 52399. -/
theorem rows021 : run test 52392 8 = true := by decide +kernel
/-- Rows 52400 to 52407. -/
theorem rows022 : run test 52400 8 = true := by decide +kernel
/-- Rows 52408 to 52415. -/
theorem rows023 : run test 52408 8 = true := by decide +kernel
/-- Rows 52416 to 52423. -/
theorem rows024 : run test 52416 8 = true := by decide +kernel
/-- Rows 52424 to 52431. -/
theorem rows025 : run test 52424 8 = true := by decide +kernel
/-- Rows 52432 to 52439. -/
theorem rows026 : run test 52432 8 = true := by decide +kernel
/-- Rows 52440 to 52447. -/
theorem rows027 : run test 52440 8 = true := by decide +kernel
/-- Rows 52448 to 52455. -/
theorem rows028 : run test 52448 8 = true := by decide +kernel
/-- Rows 52456 to 52463. -/
theorem rows029 : run test 52456 8 = true := by decide +kernel
/-- Rows 52464 to 52471. -/
theorem rows030 : run test 52464 8 = true := by decide +kernel
/-- Rows 52472 to 52479. -/
theorem rows031 : run test 52472 8 = true := by decide +kernel
/-- Rows 52480 to 52487. -/
theorem rows032 : run test 52480 8 = true := by decide +kernel
/-- Rows 52488 to 52495. -/
theorem rows033 : run test 52488 8 = true := by decide +kernel
/-- Rows 52496 to 52503. -/
theorem rows034 : run test 52496 8 = true := by decide +kernel
/-- Rows 52504 to 52511. -/
theorem rows035 : run test 52504 8 = true := by decide +kernel
/-- Rows 52512 to 52519. -/
theorem rows036 : run test 52512 8 = true := by decide +kernel
/-- Rows 52520 to 52527. -/
theorem rows037 : run test 52520 8 = true := by decide +kernel
/-- Rows 52528 to 52535. -/
theorem rows038 : run test 52528 8 = true := by decide +kernel
/-- Rows 52536 to 52543. -/
theorem rows039 : run test 52536 8 = true := by decide +kernel
/-- Rows 52544 to 52551. -/
theorem rows040 : run test 52544 8 = true := by decide +kernel
/-- Rows 52552 to 52559. -/
theorem rows041 : run test 52552 8 = true := by decide +kernel
/-- Rows 52560 to 52567. -/
theorem rows042 : run test 52560 8 = true := by decide +kernel
/-- Rows 52568 to 52575. -/
theorem rows043 : run test 52568 8 = true := by decide +kernel
/-- Rows 52576 to 52583. -/
theorem rows044 : run test 52576 8 = true := by decide +kernel
/-- Rows 52584 to 52591. -/
theorem rows045 : run test 52584 8 = true := by decide +kernel
/-- Rows 52592 to 52599. -/
theorem rows046 : run test 52592 8 = true := by decide +kernel
/-- Rows 52600 to 52607. -/
theorem rows047 : run test 52600 8 = true := by decide +kernel
/-- Rows 52608 to 52615. -/
theorem rows048 : run test 52608 8 = true := by decide +kernel
/-- Rows 52616 to 52623. -/
theorem rows049 : run test 52616 8 = true := by decide +kernel
/-- Rows 52624 to 52631. -/
theorem rows050 : run test 52624 8 = true := by decide +kernel
/-- Rows 52632 to 52639. -/
theorem rows051 : run test 52632 8 = true := by decide +kernel
/-- Rows 52640 to 52647. -/
theorem rows052 : run test 52640 8 = true := by decide +kernel
/-- Rows 52648 to 52655. -/
theorem rows053 : run test 52648 8 = true := by decide +kernel
/-- Rows 52656 to 52663. -/
theorem rows054 : run test 52656 8 = true := by decide +kernel
/-- Rows 52664 to 52671. -/
theorem rows055 : run test 52664 8 = true := by decide +kernel
/-- Rows 52672 to 52679. -/
theorem rows056 : run test 52672 8 = true := by decide +kernel
/-- Rows 52680 to 52687. -/
theorem rows057 : run test 52680 8 = true := by decide +kernel
/-- Rows 52688 to 52695. -/
theorem rows058 : run test 52688 8 = true := by decide +kernel
/-- Rows 52696 to 52703. -/
theorem rows059 : run test 52696 8 = true := by decide +kernel
/-- Rows 52704 to 52711. -/
theorem rows060 : run test 52704 8 = true := by decide +kernel
/-- Rows 52712 to 52719. -/
theorem rows061 : run test 52712 8 = true := by decide +kernel
/-- Rows 52720 to 52727. -/
theorem rows062 : run test 52720 8 = true := by decide +kernel
/-- Rows 52728 to 52735. -/
theorem rows063 : run test 52728 8 = true := by decide +kernel
/-- Rows 52736 to 52743. -/
theorem rows064 : run test 52736 8 = true := by decide +kernel
/-- Rows 52744 to 52751. -/
theorem rows065 : run test 52744 8 = true := by decide +kernel
/-- Rows 52752 to 52759. -/
theorem rows066 : run test 52752 8 = true := by decide +kernel
/-- Rows 52760 to 52767. -/
theorem rows067 : run test 52760 8 = true := by decide +kernel
/-- Rows 52768 to 52775. -/
theorem rows068 : run test 52768 8 = true := by decide +kernel
/-- Rows 52776 to 52783. -/
theorem rows069 : run test 52776 8 = true := by decide +kernel
/-- Rows 52784 to 52791. -/
theorem rows070 : run test 52784 8 = true := by decide +kernel
/-- Rows 52792 to 52799. -/
theorem rows071 : run test 52792 8 = true := by decide +kernel
/-- Rows 52800 to 52807. -/
theorem rows072 : run test 52800 8 = true := by decide +kernel
/-- Rows 52808 to 52815. -/
theorem rows073 : run test 52808 8 = true := by decide +kernel
/-- Rows 52816 to 52823. -/
theorem rows074 : run test 52816 8 = true := by decide +kernel
/-- Rows 52824 to 52831. -/
theorem rows075 : run test 52824 8 = true := by decide +kernel
/-- Rows 52832 to 52839. -/
theorem rows076 : run test 52832 8 = true := by decide +kernel
/-- Rows 52840 to 52847. -/
theorem rows077 : run test 52840 8 = true := by decide +kernel
/-- Rows 52848 to 52855. -/
theorem rows078 : run test 52848 8 = true := by decide +kernel
/-- Rows 52856 to 52863. -/
theorem rows079 : run test 52856 8 = true := by decide +kernel
/-- Rows 52864 to 52871. -/
theorem rows080 : run test 52864 8 = true := by decide +kernel
/-- Rows 52872 to 52879. -/
theorem rows081 : run test 52872 8 = true := by decide +kernel
/-- Rows 52880 to 52887. -/
theorem rows082 : run test 52880 8 = true := by decide +kernel
/-- Rows 52888 to 52895. -/
theorem rows083 : run test 52888 8 = true := by decide +kernel
/-- Rows 52896 to 52903. -/
theorem rows084 : run test 52896 8 = true := by decide +kernel
/-- Rows 52904 to 52911. -/
theorem rows085 : run test 52904 8 = true := by decide +kernel
/-- Rows 52912 to 52919. -/
theorem rows086 : run test 52912 8 = true := by decide +kernel
/-- Rows 52920 to 52927. -/
theorem rows087 : run test 52920 8 = true := by decide +kernel
/-- Rows 52928 to 52935. -/
theorem rows088 : run test 52928 8 = true := by decide +kernel
/-- Rows 52936 to 52943. -/
theorem rows089 : run test 52936 8 = true := by decide +kernel
/-- Rows 52944 to 52951. -/
theorem rows090 : run test 52944 8 = true := by decide +kernel
/-- Rows 52952 to 52959. -/
theorem rows091 : run test 52952 8 = true := by decide +kernel
/-- Rows 52960 to 52967. -/
theorem rows092 : run test 52960 8 = true := by decide +kernel
/-- Rows 52968 to 52975. -/
theorem rows093 : run test 52968 8 = true := by decide +kernel
/-- Rows 52976 to 52983. -/
theorem rows094 : run test 52976 8 = true := by decide +kernel
/-- Rows 52984 to 52991. -/
theorem rows095 : run test 52984 8 = true := by decide +kernel
/-- Rows 52992 to 52999. -/
theorem rows096 : run test 52992 8 = true := by decide +kernel
/-- Rows 53000 to 53007. -/
theorem rows097 : run test 53000 8 = true := by decide +kernel
/-- Rows 53008 to 53015. -/
theorem rows098 : run test 53008 8 = true := by decide +kernel
/-- Rows 53016 to 53023. -/
theorem rows099 : run test 53016 8 = true := by decide +kernel
/-- Rows 53024 to 53031. -/
theorem rows100 : run test 53024 8 = true := by decide +kernel
/-- Rows 53032 to 53039. -/
theorem rows101 : run test 53032 8 = true := by decide +kernel
/-- Rows 53040 to 53047. -/
theorem rows102 : run test 53040 8 = true := by decide +kernel
/-- Rows 53048 to 53055. -/
theorem rows103 : run test 53048 8 = true := by decide +kernel
/-- Rows 53056 to 53063. -/
theorem rows104 : run test 53056 8 = true := by decide +kernel
/-- Rows 53064 to 53071. -/
theorem rows105 : run test 53064 8 = true := by decide +kernel
/-- Rows 53072 to 53079. -/
theorem rows106 : run test 53072 8 = true := by decide +kernel
/-- Rows 53080 to 53087. -/
theorem rows107 : run test 53080 8 = true := by decide +kernel
/-- Rows 53088 to 53095. -/
theorem rows108 : run test 53088 8 = true := by decide +kernel
/-- Rows 53096 to 53103. -/
theorem rows109 : run test 53096 8 = true := by decide +kernel
/-- Rows 53104 to 53111. -/
theorem rows110 : run test 53104 8 = true := by decide +kernel
/-- Rows 53112 to 53119. -/
theorem rows111 : run test 53112 8 = true := by decide +kernel
/-- Rows 53120 to 53127. -/
theorem rows112 : run test 53120 8 = true := by decide +kernel
/-- Rows 53128 to 53135. -/
theorem rows113 : run test 53128 8 = true := by decide +kernel
/-- Rows 53136 to 53143. -/
theorem rows114 : run test 53136 8 = true := by decide +kernel
/-- Rows 53144 to 53151. -/
theorem rows115 : run test 53144 8 = true := by decide +kernel
/-- Rows 53152 to 53159. -/
theorem rows116 : run test 53152 8 = true := by decide +kernel
/-- Rows 53160 to 53167. -/
theorem rows117 : run test 53160 8 = true := by decide +kernel
/-- Rows 53168 to 53175. -/
theorem rows118 : run test 53168 8 = true := by decide +kernel
/-- Rows 53176 to 53183. -/
theorem rows119 : run test 53176 8 = true := by decide +kernel
/-- Rows 53184 to 53191. -/
theorem rows120 : run test 53184 8 = true := by decide +kernel
/-- Rows 53192 to 53199. -/
theorem rows121 : run test 53192 8 = true := by decide +kernel
/-- Rows 53200 to 53207. -/
theorem rows122 : run test 53200 8 = true := by decide +kernel
/-- Rows 53208 to 53215. -/
theorem rows123 : run test 53208 8 = true := by decide +kernel
/-- Rows 53216 to 53223. -/
theorem rows124 : run test 53216 8 = true := by decide +kernel
/-- Rows 53224 to 53231. -/
theorem rows125 : run test 53224 8 = true := by decide +kernel
/-- Rows 53232 to 53239. -/
theorem rows126 : run test 53232 8 = true := by decide +kernel
/-- Rows 53240 to 53247. -/
theorem rows127 : run test 53240 8 = true := by decide +kernel

/-- Rows 52224 to 52351 pass. -/
theorem upto0016 : Upto test 52224 128 :=
  Upto.nil (p := test) (a := 52224) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 52224 to 52479 pass. -/
theorem upto0032 : Upto test 52224 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 52224 to 52607 pass. -/
theorem upto0048 : Upto test 52224 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 52224 to 52735 pass. -/
theorem upto0064 : Upto test 52224 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 52224 to 52863 pass. -/
theorem upto0080 : Upto test 52224 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 52224 to 52991 pass. -/
theorem upto0096 : Upto test 52224 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 52224 to 53119 pass. -/
theorem upto0112 : Upto test 52224 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 52224 to 53247 pass. -/
theorem rows : Upto test 52224 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part051
