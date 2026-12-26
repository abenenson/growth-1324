import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part019
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part033

/-! Rows 43008 to 44031 of the row test, window 42 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part042` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part042
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[12,45,46,47,53,54,55,56,57,167,168,169,170,171],[42],[1,5,6,7,20,21],
    [395,396,397,398,399,400,401,402,403,404,405,406,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1472,
    1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,1488,1489,1490,1491,1492,1493,1494,
    1495,1496,1497,1498,1499,1500,1501,1502,1503,1504,1505,1506,1708,1709,1710,1711,1712,1713,1714,1715,1716,1717,
    1718,1719,1721,1722,1723,1724,1725,1726,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,1739,1740,1742,
    1743,1744,1745,1746,1747,1749,1750,1751,1752,1753,1754,1755,1756,1757,1758,1759,1760,1761,1763,1764,1765,1766,
    1767,1768,1769,1771,1772,1773,1774,1775,1776,1777,1778,1779,1780,1781,1782,1783,1785,1786,1787,1788,1789,1790,
    1792,1793,1794,1795,1796,1797,1798,1799,1800,1801,1802,1803,1804,1806,1807,1808,1809,1810,1811,1812,1813,1814,
    1815,1816,1817,1818,1819,1820,1821,1822,1823,1824,1825,1826,1827,1828,1829,1830,1831,1832,1833,2620,2621,2622,
    2623,2624,2625,2626,2627,2628,2629,2630,2631,2632,2633,2634,2635,2636,2637],[6,7,21],[192,193,194,195],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 55 (.fork 47 (.fork 45 (.fork 12 (.one 12 Edges.chunk00012) (.one 45
    Edges.chunk00045)) (.fork 46 (.one 46 Edges.chunk00046) (.one 47 Edges.chunk00047))) (.fork 54 (.fork 53 (.one 53
    Edges.chunk00053) (.one 54 Edges.chunk00054)) (.one 55 Edges.chunk00055))) (.fork 168 (.fork 57 (.fork 56
    (.one 56 Edges.chunk00056) (.one 57 Edges.chunk00057)) (.fork 167 (.one 167 Edges.chunk00167) (.one 168
    Edges.chunk00168))) (.fork 170 (.fork 169 (.one 169 Edges.chunk00169) (.one 170 Edges.chunk00170)) (.one 171
    Edges.chunk00171))))
  gauge := ChunkTree.get (.one 42 Gauges.chunk00042)
  start := ChunkTree.get (.fork 6 (.fork 5 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 5
    OutputStarts.chunk00005)) (.one 6 OutputStarts.chunk00006)) (.fork 20 (.fork 7 (.one 7 OutputStarts.chunk00007)
    (.one 20 OutputStarts.chunk00020)) (.one 21 OutputStarts.chunk00021)))
  out := ChunkTree.get (.fork 1749 (.fork 1496 (.fork 1472 (.fork 1446 (.fork 401 (.fork 398 (.fork 396 (.fork 395
    (.one 395 Outputs.chunk00395) (.one 396 Outputs.chunk00396)) (.fork 397 (.one 397 Outputs.chunk00397) (.one 398
    Outputs.chunk00398))) (.fork 400 (.fork 399 (.one 399 Outputs.chunk00399) (.one 400 Outputs.chunk00400))
    (.one 401 Outputs.chunk00401))) (.fork 404 (.fork 403 (.fork 402 (.one 402 Outputs.chunk00402) (.one 403
    Outputs.chunk00403)) (.one 404 Outputs.chunk00404)) (.fork 406 (.fork 405 (.one 405 Outputs.chunk00405) (.one 406
    Outputs.chunk00406)) (.one 1446 Outputs.chunk01446)))) (.fork 1452 (.fork 1449 (.fork 1448 (.fork 1447 (.one 1447
    Outputs.chunk01447) (.one 1448 Outputs.chunk01448)) (.one 1449 Outputs.chunk01449)) (.fork 1451 (.fork 1450
    (.one 1450 Outputs.chunk01450) (.one 1451 Outputs.chunk01451)) (.one 1452 Outputs.chunk01452))) (.fork 1455
    (.fork 1454 (.fork 1453 (.one 1453 Outputs.chunk01453) (.one 1454 Outputs.chunk01454)) (.one 1455
    Outputs.chunk01455)) (.fork 1457 (.fork 1456 (.one 1456 Outputs.chunk01456) (.one 1457 Outputs.chunk01457))
    (.one 1472 Outputs.chunk01472))))) (.fork 1484 (.fork 1478 (.fork 1475 (.fork 1474 (.fork 1473 (.one 1473
    Outputs.chunk01473) (.one 1474 Outputs.chunk01474)) (.one 1475 Outputs.chunk01475)) (.fork 1477 (.fork 1476
    (.one 1476 Outputs.chunk01476) (.one 1477 Outputs.chunk01477)) (.one 1478 Outputs.chunk01478))) (.fork 1481
    (.fork 1480 (.fork 1479 (.one 1479 Outputs.chunk01479) (.one 1480 Outputs.chunk01480)) (.one 1481
    Outputs.chunk01481)) (.fork 1483 (.fork 1482 (.one 1482 Outputs.chunk01482) (.one 1483 Outputs.chunk01483))
    (.one 1484 Outputs.chunk01484)))) (.fork 1490 (.fork 1487 (.fork 1486 (.fork 1485 (.one 1485 Outputs.chunk01485)
    (.one 1486 Outputs.chunk01486)) (.one 1487 Outputs.chunk01487)) (.fork 1489 (.fork 1488 (.one 1488
    Outputs.chunk01488) (.one 1489 Outputs.chunk01489)) (.one 1490 Outputs.chunk01490))) (.fork 1493 (.fork 1492
    (.fork 1491 (.one 1491 Outputs.chunk01491) (.one 1492 Outputs.chunk01492)) (.one 1493 Outputs.chunk01493))
    (.fork 1495 (.fork 1494 (.one 1494 Outputs.chunk01494) (.one 1495 Outputs.chunk01495)) (.one 1496
    Outputs.chunk01496)))))) (.fork 1722 (.fork 1709 (.fork 1502 (.fork 1499 (.fork 1498 (.fork 1497 (.one 1497
    Outputs.chunk01497) (.one 1498 Outputs.chunk01498)) (.one 1499 Outputs.chunk01499)) (.fork 1501 (.fork 1500
    (.one 1500 Outputs.chunk01500) (.one 1501 Outputs.chunk01501)) (.one 1502 Outputs.chunk01502))) (.fork 1505
    (.fork 1504 (.fork 1503 (.one 1503 Outputs.chunk01503) (.one 1504 Outputs.chunk01504)) (.one 1505
    Outputs.chunk01505)) (.fork 1708 (.fork 1506 (.one 1506 Outputs.chunk01506) (.one 1708 Outputs.chunk01708))
    (.one 1709 Outputs.chunk01709)))) (.fork 1715 (.fork 1712 (.fork 1711 (.fork 1710 (.one 1710 Outputs.chunk01710)
    (.one 1711 Outputs.chunk01711)) (.one 1712 Outputs.chunk01712)) (.fork 1714 (.fork 1713 (.one 1713
    Outputs.chunk01713) (.one 1714 Outputs.chunk01714)) (.one 1715 Outputs.chunk01715))) (.fork 1718 (.fork 1717
    (.fork 1716 (.one 1716 Outputs.chunk01716) (.one 1717 Outputs.chunk01717)) (.one 1718 Outputs.chunk01718))
    (.fork 1721 (.fork 1719 (.one 1719 Outputs.chunk01719) (.one 1721 Outputs.chunk01721)) (.one 1722
    Outputs.chunk01722))))) (.fork 1735 (.fork 1729 (.fork 1725 (.fork 1724 (.fork 1723 (.one 1723
    Outputs.chunk01723) (.one 1724 Outputs.chunk01724)) (.one 1725 Outputs.chunk01725)) (.fork 1728 (.fork 1726
    (.one 1726 Outputs.chunk01726) (.one 1728 Outputs.chunk01728)) (.one 1729 Outputs.chunk01729))) (.fork 1732
    (.fork 1731 (.fork 1730 (.one 1730 Outputs.chunk01730) (.one 1731 Outputs.chunk01731)) (.one 1732
    Outputs.chunk01732)) (.fork 1734 (.fork 1733 (.one 1733 Outputs.chunk01733) (.one 1734 Outputs.chunk01734))
    (.one 1735 Outputs.chunk01735)))) (.fork 1742 (.fork 1738 (.fork 1737 (.fork 1736 (.one 1736 Outputs.chunk01736)
    (.one 1737 Outputs.chunk01737)) (.one 1738 Outputs.chunk01738)) (.fork 1740 (.fork 1739 (.one 1739
    Outputs.chunk01739) (.one 1740 Outputs.chunk01740)) (.one 1742 Outputs.chunk01742))) (.fork 1745 (.fork 1744
    (.fork 1743 (.one 1743 Outputs.chunk01743) (.one 1744 Outputs.chunk01744)) (.one 1745 Outputs.chunk01745))
    (.fork 1747 (.fork 1746 (.one 1746 Outputs.chunk01746) (.one 1747 Outputs.chunk01747)) (.one 1749
    Outputs.chunk01749))))))) (.fork 1802 (.fork 1776 (.fork 1763 (.fork 1756 (.fork 1753 (.fork 1751 (.fork 1750
    (.one 1750 Outputs.chunk01750) (.one 1751 Outputs.chunk01751)) (.fork 1752 (.one 1752 Outputs.chunk01752)
    (.one 1753 Outputs.chunk01753))) (.fork 1755 (.fork 1754 (.one 1754 Outputs.chunk01754) (.one 1755
    Outputs.chunk01755)) (.one 1756 Outputs.chunk01756))) (.fork 1759 (.fork 1758 (.fork 1757 (.one 1757
    Outputs.chunk01757) (.one 1758 Outputs.chunk01758)) (.one 1759 Outputs.chunk01759)) (.fork 1761 (.fork 1760
    (.one 1760 Outputs.chunk01760) (.one 1761 Outputs.chunk01761)) (.one 1763 Outputs.chunk01763)))) (.fork 1769
    (.fork 1766 (.fork 1765 (.fork 1764 (.one 1764 Outputs.chunk01764) (.one 1765 Outputs.chunk01765)) (.one 1766
    Outputs.chunk01766)) (.fork 1768 (.fork 1767 (.one 1767 Outputs.chunk01767) (.one 1768 Outputs.chunk01768))
    (.one 1769 Outputs.chunk01769))) (.fork 1773 (.fork 1772 (.fork 1771 (.one 1771 Outputs.chunk01771) (.one 1772
    Outputs.chunk01772)) (.one 1773 Outputs.chunk01773)) (.fork 1775 (.fork 1774 (.one 1774 Outputs.chunk01774)
    (.one 1775 Outputs.chunk01775)) (.one 1776 Outputs.chunk01776))))) (.fork 1789 (.fork 1782 (.fork 1779
    (.fork 1778 (.fork 1777 (.one 1777 Outputs.chunk01777) (.one 1778 Outputs.chunk01778)) (.one 1779
    Outputs.chunk01779)) (.fork 1781 (.fork 1780 (.one 1780 Outputs.chunk01780) (.one 1781 Outputs.chunk01781))
    (.one 1782 Outputs.chunk01782))) (.fork 1786 (.fork 1785 (.fork 1783 (.one 1783 Outputs.chunk01783) (.one 1785
    Outputs.chunk01785)) (.one 1786 Outputs.chunk01786)) (.fork 1788 (.fork 1787 (.one 1787 Outputs.chunk01787)
    (.one 1788 Outputs.chunk01788)) (.one 1789 Outputs.chunk01789)))) (.fork 1796 (.fork 1793 (.fork 1792 (.fork 1790
    (.one 1790 Outputs.chunk01790) (.one 1792 Outputs.chunk01792)) (.one 1793 Outputs.chunk01793)) (.fork 1795
    (.fork 1794 (.one 1794 Outputs.chunk01794) (.one 1795 Outputs.chunk01795)) (.one 1796 Outputs.chunk01796)))
    (.fork 1799 (.fork 1798 (.fork 1797 (.one 1797 Outputs.chunk01797) (.one 1798 Outputs.chunk01798)) (.one 1799
    Outputs.chunk01799)) (.fork 1801 (.fork 1800 (.one 1800 Outputs.chunk01800) (.one 1801 Outputs.chunk01801))
    (.one 1802 Outputs.chunk01802)))))) (.fork 1827 (.fork 1815 (.fork 1809 (.fork 1806 (.fork 1804 (.fork 1803
    (.one 1803 Outputs.chunk01803) (.one 1804 Outputs.chunk01804)) (.one 1806 Outputs.chunk01806)) (.fork 1808
    (.fork 1807 (.one 1807 Outputs.chunk01807) (.one 1808 Outputs.chunk01808)) (.one 1809 Outputs.chunk01809)))
    (.fork 1812 (.fork 1811 (.fork 1810 (.one 1810 Outputs.chunk01810) (.one 1811 Outputs.chunk01811)) (.one 1812
    Outputs.chunk01812)) (.fork 1814 (.fork 1813 (.one 1813 Outputs.chunk01813) (.one 1814 Outputs.chunk01814))
    (.one 1815 Outputs.chunk01815)))) (.fork 1821 (.fork 1818 (.fork 1817 (.fork 1816 (.one 1816 Outputs.chunk01816)
    (.one 1817 Outputs.chunk01817)) (.one 1818 Outputs.chunk01818)) (.fork 1820 (.fork 1819 (.one 1819
    Outputs.chunk01819) (.one 1820 Outputs.chunk01820)) (.one 1821 Outputs.chunk01821))) (.fork 1824 (.fork 1823
    (.fork 1822 (.one 1822 Outputs.chunk01822) (.one 1823 Outputs.chunk01823)) (.one 1824 Outputs.chunk01824))
    (.fork 1826 (.fork 1825 (.one 1825 Outputs.chunk01825) (.one 1826 Outputs.chunk01826)) (.one 1827
    Outputs.chunk01827))))) (.fork 2625 (.fork 1833 (.fork 1830 (.fork 1829 (.fork 1828 (.one 1828
    Outputs.chunk01828) (.one 1829 Outputs.chunk01829)) (.one 1830 Outputs.chunk01830)) (.fork 1832 (.fork 1831
    (.one 1831 Outputs.chunk01831) (.one 1832 Outputs.chunk01832)) (.one 1833 Outputs.chunk01833))) (.fork 2622
    (.fork 2621 (.fork 2620 (.one 2620 Outputs.chunk02620) (.one 2621 Outputs.chunk02621)) (.one 2622
    Outputs.chunk02622)) (.fork 2624 (.fork 2623 (.one 2623 Outputs.chunk02623) (.one 2624 Outputs.chunk02624))
    (.one 2625 Outputs.chunk02625)))) (.fork 2631 (.fork 2628 (.fork 2627 (.fork 2626 (.one 2626 Outputs.chunk02626)
    (.one 2627 Outputs.chunk02627)) (.one 2628 Outputs.chunk02628)) (.fork 2630 (.fork 2629 (.one 2629
    Outputs.chunk02629) (.one 2630 Outputs.chunk02630)) (.one 2631 Outputs.chunk02631))) (.fork 2634 (.fork 2633
    (.fork 2632 (.one 2632 Outputs.chunk02632) (.one 2633 Outputs.chunk02633)) (.one 2634 Outputs.chunk02634))
    (.fork 2636 (.fork 2635 (.one 2635 Outputs.chunk02635) (.one 2636 Outputs.chunk02636)) (.one 2637
    Outputs.chunk02637))))))))
  cstart := ChunkTree.get (.fork 7 (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 7 CopyStarts.chunk00007)) (.one 21
    CopyStarts.chunk00021))
  copy := ChunkTree.get (.fork 193 (.fork 192 (.one 192 Copies.chunk00192) (.one 193 Copies.chunk00193)) (.fork 194
    (.one 194 Copies.chunk00194) (.one 195 Copies.chunk00195)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 43008 to 43015. -/
theorem rows000 : run test 43008 8 = true := by decide +kernel
/-- Rows 43016 to 43023. -/
theorem rows001 : run test 43016 8 = true := by decide +kernel
/-- Rows 43024 to 43031. -/
theorem rows002 : run test 43024 8 = true := by decide +kernel
/-- Rows 43032 to 43039. -/
theorem rows003 : run test 43032 8 = true := by decide +kernel
/-- Rows 43040 to 43047. -/
theorem rows004 : run test 43040 8 = true := by decide +kernel
/-- Rows 43048 to 43055. -/
theorem rows005 : run test 43048 8 = true := by decide +kernel
/-- Rows 43056 to 43063. -/
theorem rows006 : run test 43056 8 = true := by decide +kernel
/-- Rows 43064 to 43071. -/
theorem rows007 : run test 43064 8 = true := by decide +kernel
/-- Rows 43072 to 43079. -/
theorem rows008 : run test 43072 8 = true := by decide +kernel
/-- Rows 43080 to 43087. -/
theorem rows009 : run test 43080 8 = true := by decide +kernel
/-- Rows 43088 to 43095. -/
theorem rows010 : run test 43088 8 = true := by decide +kernel
/-- Rows 43096 to 43103. -/
theorem rows011 : run test 43096 8 = true := by decide +kernel
/-- Rows 43104 to 43111. -/
theorem rows012 : run test 43104 8 = true := by decide +kernel
/-- Rows 43112 to 43119. -/
theorem rows013 : run test 43112 8 = true := by decide +kernel
/-- Rows 43120 to 43127. -/
theorem rows014 : run test 43120 8 = true := by decide +kernel
/-- Rows 43128 to 43135. -/
theorem rows015 : run test 43128 8 = true := by decide +kernel
/-- Rows 43136 to 43143. -/
theorem rows016 : run test 43136 8 = true := by decide +kernel
/-- Rows 43144 to 43151. -/
theorem rows017 : run test 43144 8 = true := by decide +kernel
/-- Rows 43152 to 43159. -/
theorem rows018 : run test 43152 8 = true := by decide +kernel
/-- Rows 43160 to 43167. -/
theorem rows019 : run test 43160 8 = true := by decide +kernel
/-- Rows 43168 to 43175. -/
theorem rows020 : run test 43168 8 = true := by decide +kernel
/-- Rows 43176 to 43183. -/
theorem rows021 : run test 43176 8 = true := by decide +kernel
/-- Rows 43184 to 43191. -/
theorem rows022 : run test 43184 8 = true := by decide +kernel
/-- Rows 43192 to 43199. -/
theorem rows023 : run test 43192 8 = true := by decide +kernel
/-- Rows 43200 to 43207. -/
theorem rows024 : run test 43200 8 = true := by decide +kernel
/-- Rows 43208 to 43215. -/
theorem rows025 : run test 43208 8 = true := by decide +kernel
/-- Rows 43216 to 43223. -/
theorem rows026 : run test 43216 8 = true := by decide +kernel
/-- Rows 43224 to 43231. -/
theorem rows027 : run test 43224 8 = true := by decide +kernel
/-- Rows 43232 to 43239. -/
theorem rows028 : run test 43232 8 = true := by decide +kernel
/-- Rows 43240 to 43247. -/
theorem rows029 : run test 43240 8 = true := by decide +kernel
/-- Rows 43248 to 43255. -/
theorem rows030 : run test 43248 8 = true := by decide +kernel
/-- Rows 43256 to 43263. -/
theorem rows031 : run test 43256 8 = true := by decide +kernel
/-- Rows 43264 to 43271. -/
theorem rows032 : run test 43264 8 = true := by decide +kernel
/-- Rows 43272 to 43279. -/
theorem rows033 : run test 43272 8 = true := by decide +kernel
/-- Rows 43280 to 43287. -/
theorem rows034 : run test 43280 8 = true := by decide +kernel
/-- Rows 43288 to 43295. -/
theorem rows035 : run test 43288 8 = true := by decide +kernel
/-- Rows 43296 to 43303. -/
theorem rows036 : run test 43296 8 = true := by decide +kernel
/-- Rows 43304 to 43311. -/
theorem rows037 : run test 43304 8 = true := by decide +kernel
/-- Rows 43312 to 43319. -/
theorem rows038 : run test 43312 8 = true := by decide +kernel
/-- Rows 43320 to 43327. -/
theorem rows039 : run test 43320 8 = true := by decide +kernel
/-- Rows 43328 to 43335. -/
theorem rows040 : run test 43328 8 = true := by decide +kernel
/-- Rows 43336 to 43343. -/
theorem rows041 : run test 43336 8 = true := by decide +kernel
/-- Rows 43344 to 43351. -/
theorem rows042 : run test 43344 8 = true := by decide +kernel
/-- Rows 43352 to 43359. -/
theorem rows043 : run test 43352 8 = true := by decide +kernel
/-- Rows 43360 to 43367. -/
theorem rows044 : run test 43360 8 = true := by decide +kernel
/-- Rows 43368 to 43375. -/
theorem rows045 : run test 43368 8 = true := by decide +kernel
/-- Rows 43376 to 43383. -/
theorem rows046 : run test 43376 8 = true := by decide +kernel
/-- Rows 43384 to 43391. -/
theorem rows047 : run test 43384 8 = true := by decide +kernel
/-- Rows 43392 to 43399. -/
theorem rows048 : run test 43392 8 = true := by decide +kernel
/-- Rows 43400 to 43407. -/
theorem rows049 : run test 43400 8 = true := by decide +kernel
/-- Rows 43408 to 43415. -/
theorem rows050 : run test 43408 8 = true := by decide +kernel
/-- Rows 43416 to 43423. -/
theorem rows051 : run test 43416 8 = true := by decide +kernel
/-- Rows 43424 to 43431. -/
theorem rows052 : run test 43424 8 = true := by decide +kernel
/-- Rows 43432 to 43439. -/
theorem rows053 : run test 43432 8 = true := by decide +kernel
/-- Rows 43440 to 43447. -/
theorem rows054 : run test 43440 8 = true := by decide +kernel
/-- Rows 43448 to 43455. -/
theorem rows055 : run test 43448 8 = true := by decide +kernel
/-- Rows 43456 to 43463. -/
theorem rows056 : run test 43456 8 = true := by decide +kernel
/-- Rows 43464 to 43471. -/
theorem rows057 : run test 43464 8 = true := by decide +kernel
/-- Rows 43472 to 43479. -/
theorem rows058 : run test 43472 8 = true := by decide +kernel
/-- Rows 43480 to 43487. -/
theorem rows059 : run test 43480 8 = true := by decide +kernel
/-- Rows 43488 to 43495. -/
theorem rows060 : run test 43488 8 = true := by decide +kernel
/-- Rows 43496 to 43503. -/
theorem rows061 : run test 43496 8 = true := by decide +kernel
/-- Rows 43504 to 43511. -/
theorem rows062 : run test 43504 8 = true := by decide +kernel
/-- Rows 43512 to 43519. -/
theorem rows063 : run test 43512 8 = true := by decide +kernel
/-- Rows 43520 to 43527. -/
theorem rows064 : run test 43520 8 = true := by decide +kernel
/-- Rows 43528 to 43535. -/
theorem rows065 : run test 43528 8 = true := by decide +kernel
/-- Rows 43536 to 43543. -/
theorem rows066 : run test 43536 8 = true := by decide +kernel
/-- Rows 43544 to 43551. -/
theorem rows067 : run test 43544 8 = true := by decide +kernel
/-- Rows 43552 to 43559. -/
theorem rows068 : run test 43552 8 = true := by decide +kernel
/-- Rows 43560 to 43567. -/
theorem rows069 : run test 43560 8 = true := by decide +kernel
/-- Rows 43568 to 43575. -/
theorem rows070 : run test 43568 8 = true := by decide +kernel
/-- Rows 43576 to 43583. -/
theorem rows071 : run test 43576 8 = true := by decide +kernel
/-- Rows 43584 to 43591. -/
theorem rows072 : run test 43584 8 = true := by decide +kernel
/-- Rows 43592 to 43599. -/
theorem rows073 : run test 43592 8 = true := by decide +kernel
/-- Rows 43600 to 43607. -/
theorem rows074 : run test 43600 8 = true := by decide +kernel
/-- Rows 43608 to 43615. -/
theorem rows075 : run test 43608 8 = true := by decide +kernel
/-- Rows 43616 to 43623. -/
theorem rows076 : run test 43616 8 = true := by decide +kernel
/-- Rows 43624 to 43631. -/
theorem rows077 : run test 43624 8 = true := by decide +kernel
/-- Rows 43632 to 43639. -/
theorem rows078 : run test 43632 8 = true := by decide +kernel
/-- Rows 43640 to 43647. -/
theorem rows079 : run test 43640 8 = true := by decide +kernel
/-- Rows 43648 to 43655. -/
theorem rows080 : run test 43648 8 = true := by decide +kernel
/-- Rows 43656 to 43663. -/
theorem rows081 : run test 43656 8 = true := by decide +kernel
/-- Rows 43664 to 43671. -/
theorem rows082 : run test 43664 8 = true := by decide +kernel
/-- Rows 43672 to 43679. -/
theorem rows083 : run test 43672 8 = true := by decide +kernel
/-- Rows 43680 to 43687. -/
theorem rows084 : run test 43680 8 = true := by decide +kernel
/-- Rows 43688 to 43695. -/
theorem rows085 : run test 43688 8 = true := by decide +kernel
/-- Rows 43696 to 43703. -/
theorem rows086 : run test 43696 8 = true := by decide +kernel
/-- Rows 43704 to 43711. -/
theorem rows087 : run test 43704 8 = true := by decide +kernel
/-- Rows 43712 to 43719. -/
theorem rows088 : run test 43712 8 = true := by decide +kernel
/-- Rows 43720 to 43727. -/
theorem rows089 : run test 43720 8 = true := by decide +kernel
/-- Rows 43728 to 43735. -/
theorem rows090 : run test 43728 8 = true := by decide +kernel
/-- Rows 43736 to 43743. -/
theorem rows091 : run test 43736 8 = true := by decide +kernel
/-- Rows 43744 to 43751. -/
theorem rows092 : run test 43744 8 = true := by decide +kernel
/-- Rows 43752 to 43759. -/
theorem rows093 : run test 43752 8 = true := by decide +kernel
/-- Rows 43760 to 43767. -/
theorem rows094 : run test 43760 8 = true := by decide +kernel
/-- Rows 43768 to 43775. -/
theorem rows095 : run test 43768 8 = true := by decide +kernel
/-- Rows 43776 to 43783. -/
theorem rows096 : run test 43776 8 = true := by decide +kernel
/-- Rows 43784 to 43791. -/
theorem rows097 : run test 43784 8 = true := by decide +kernel
/-- Rows 43792 to 43799. -/
theorem rows098 : run test 43792 8 = true := by decide +kernel
/-- Rows 43800 to 43807. -/
theorem rows099 : run test 43800 8 = true := by decide +kernel
/-- Rows 43808 to 43815. -/
theorem rows100 : run test 43808 8 = true := by decide +kernel
/-- Rows 43816 to 43823. -/
theorem rows101 : run test 43816 8 = true := by decide +kernel
/-- Rows 43824 to 43831. -/
theorem rows102 : run test 43824 8 = true := by decide +kernel
/-- Rows 43832 to 43839. -/
theorem rows103 : run test 43832 8 = true := by decide +kernel
/-- Rows 43840 to 43847. -/
theorem rows104 : run test 43840 8 = true := by decide +kernel
/-- Rows 43848 to 43855. -/
theorem rows105 : run test 43848 8 = true := by decide +kernel
/-- Rows 43856 to 43863. -/
theorem rows106 : run test 43856 8 = true := by decide +kernel
/-- Rows 43864 to 43871. -/
theorem rows107 : run test 43864 8 = true := by decide +kernel
/-- Rows 43872 to 43879. -/
theorem rows108 : run test 43872 8 = true := by decide +kernel
/-- Rows 43880 to 43887. -/
theorem rows109 : run test 43880 8 = true := by decide +kernel
/-- Rows 43888 to 43895. -/
theorem rows110 : run test 43888 8 = true := by decide +kernel
/-- Rows 43896 to 43903. -/
theorem rows111 : run test 43896 8 = true := by decide +kernel
/-- Rows 43904 to 43911. -/
theorem rows112 : run test 43904 8 = true := by decide +kernel
/-- Rows 43912 to 43919. -/
theorem rows113 : run test 43912 8 = true := by decide +kernel
/-- Rows 43920 to 43927. -/
theorem rows114 : run test 43920 8 = true := by decide +kernel
/-- Rows 43928 to 43935. -/
theorem rows115 : run test 43928 8 = true := by decide +kernel
/-- Rows 43936 to 43943. -/
theorem rows116 : run test 43936 8 = true := by decide +kernel
/-- Rows 43944 to 43951. -/
theorem rows117 : run test 43944 8 = true := by decide +kernel
/-- Rows 43952 to 43959. -/
theorem rows118 : run test 43952 8 = true := by decide +kernel
/-- Rows 43960 to 43967. -/
theorem rows119 : run test 43960 8 = true := by decide +kernel
/-- Rows 43968 to 43975. -/
theorem rows120 : run test 43968 8 = true := by decide +kernel
/-- Rows 43976 to 43983. -/
theorem rows121 : run test 43976 8 = true := by decide +kernel
/-- Rows 43984 to 43991. -/
theorem rows122 : run test 43984 8 = true := by decide +kernel
/-- Rows 43992 to 43999. -/
theorem rows123 : run test 43992 8 = true := by decide +kernel
/-- Rows 44000 to 44007. -/
theorem rows124 : run test 44000 8 = true := by decide +kernel
/-- Rows 44008 to 44015. -/
theorem rows125 : run test 44008 8 = true := by decide +kernel
/-- Rows 44016 to 44023. -/
theorem rows126 : run test 44016 8 = true := by decide +kernel
/-- Rows 44024 to 44031. -/
theorem rows127 : run test 44024 8 = true := by decide +kernel

/-- Rows 43008 to 43135 pass. -/
theorem upto0016 : Upto test 43008 128 :=
  Upto.nil (p := test) (a := 43008) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 43008 to 43263 pass. -/
theorem upto0032 : Upto test 43008 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 43008 to 43391 pass. -/
theorem upto0048 : Upto test 43008 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 43008 to 43519 pass. -/
theorem upto0064 : Upto test 43008 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 43008 to 43647 pass. -/
theorem upto0080 : Upto test 43008 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 43008 to 43775 pass. -/
theorem upto0096 : Upto test 43008 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 43008 to 43903 pass. -/
theorem upto0112 : Upto test 43008 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 43008 to 44031 pass. -/
theorem rows : Upto test 43008 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part042
