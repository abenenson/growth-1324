import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022

/-! Rows 13312 to 14335 of the row test, window 13 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part013` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part013
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[3,14,15,16,51,52,53,54,55],[13],[0,1,2,6,7],[99,100,101,102,103,104,
    105,106,107,108,109,110,111,112,113,114,115,116,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,
    467,468,469,502,503,504,505,506,507,508,509,510,511,512,513,514,1663,1664,1665,1666,1667,1668,1669,1670,1671,1672,
    1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690,1691,1692,1693,1694,
    1695,1696,1697,1698,1699,1700,1701,1702,1703,1704,1705,1706,1707,1708,1709,1710,1711,1712,1713,1714,1715,1716,
    1717,1718,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,
    1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752,1753,1754,1755,1756,1757,1758,1759,1760,
    1761,1762,1763,1764,1765,1766,1767,1768,1769,1770,1771,1772,1773,1774,1775,1776,1777,1778,1779,1780,1781,1782,
    1783,1784,1785,1786,1787,1788,1789,1790,1791],[0,1,2,6,7],[45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,125,126,
    127,128,129,130,131,132,133,159],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 51 (.fork 15 (.fork 14 (.fork 3 (.one 3 Edges.chunk00003) (.one 14 Edges.chunk00014))
    (.one 15 Edges.chunk00015)) (.fork 16 (.one 16 Edges.chunk00016) (.one 51 Edges.chunk00051))) (.fork 53 (.fork 52
    (.one 52 Edges.chunk00052) (.one 53 Edges.chunk00053)) (.fork 54 (.one 54 Edges.chunk00054) (.one 55
    Edges.chunk00055))))
  gauge := ChunkTree.get (.one 13 Gauges.chunk00013)
  start := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 2 OutputStarts.chunk00002)) (.fork 6 (.one 6 OutputStarts.chunk00006) (.one 7
    OutputStarts.chunk00007)))
  out := ChunkTree.get (.fork 1702 (.fork 509 (.fork 455 (.fork 110 (.fork 104 (.fork 101 (.fork 100 (.fork 99
    (.one 99 Outputs.chunk00099) (.one 100 Outputs.chunk00100)) (.one 101 Outputs.chunk00101)) (.fork 103 (.fork 102
    (.one 102 Outputs.chunk00102) (.one 103 Outputs.chunk00103)) (.one 104 Outputs.chunk00104))) (.fork 107
    (.fork 106 (.fork 105 (.one 105 Outputs.chunk00105) (.one 106 Outputs.chunk00106)) (.one 107 Outputs.chunk00107))
    (.fork 109 (.fork 108 (.one 108 Outputs.chunk00108) (.one 109 Outputs.chunk00109)) (.one 110
    Outputs.chunk00110)))) (.fork 116 (.fork 113 (.fork 112 (.fork 111 (.one 111 Outputs.chunk00111) (.one 112
    Outputs.chunk00112)) (.one 113 Outputs.chunk00113)) (.fork 115 (.fork 114 (.one 114 Outputs.chunk00114) (.one 115
    Outputs.chunk00115)) (.one 116 Outputs.chunk00116))) (.fork 453 (.fork 452 (.fork 451 (.one 451
    Outputs.chunk00451) (.one 452 Outputs.chunk00452)) (.one 453 Outputs.chunk00453)) (.fork 454 (.one 454
    Outputs.chunk00454) (.one 455 Outputs.chunk00455))))) (.fork 466 (.fork 461 (.fork 458 (.fork 457 (.fork 456
    (.one 456 Outputs.chunk00456) (.one 457 Outputs.chunk00457)) (.one 458 Outputs.chunk00458)) (.fork 460 (.fork 459
    (.one 459 Outputs.chunk00459) (.one 460 Outputs.chunk00460)) (.one 461 Outputs.chunk00461))) (.fork 464
    (.fork 463 (.fork 462 (.one 462 Outputs.chunk00462) (.one 463 Outputs.chunk00463)) (.one 464 Outputs.chunk00464))
    (.fork 465 (.one 465 Outputs.chunk00465) (.one 466 Outputs.chunk00466)))) (.fork 504 (.fork 469 (.fork 468
    (.fork 467 (.one 467 Outputs.chunk00467) (.one 468 Outputs.chunk00468)) (.one 469 Outputs.chunk00469)) (.fork 503
    (.fork 502 (.one 502 Outputs.chunk00502) (.one 503 Outputs.chunk00503)) (.one 504 Outputs.chunk00504)))
    (.fork 507 (.fork 506 (.fork 505 (.one 505 Outputs.chunk00505) (.one 506 Outputs.chunk00506)) (.one 507
    Outputs.chunk00507)) (.fork 508 (.one 508 Outputs.chunk00508) (.one 509 Outputs.chunk00509)))))) (.fork 1680
    (.fork 1669 (.fork 1663 (.fork 512 (.fork 511 (.fork 510 (.one 510 Outputs.chunk00510) (.one 511
    Outputs.chunk00511)) (.one 512 Outputs.chunk00512)) (.fork 514 (.fork 513 (.one 513 Outputs.chunk00513) (.one 514
    Outputs.chunk00514)) (.one 1663 Outputs.chunk01663))) (.fork 1666 (.fork 1665 (.fork 1664 (.one 1664
    Outputs.chunk01664) (.one 1665 Outputs.chunk01665)) (.one 1666 Outputs.chunk01666)) (.fork 1668 (.fork 1667
    (.one 1667 Outputs.chunk01667) (.one 1668 Outputs.chunk01668)) (.one 1669 Outputs.chunk01669)))) (.fork 1675
    (.fork 1672 (.fork 1671 (.fork 1670 (.one 1670 Outputs.chunk01670) (.one 1671 Outputs.chunk01671)) (.one 1672
    Outputs.chunk01672)) (.fork 1674 (.fork 1673 (.one 1673 Outputs.chunk01673) (.one 1674 Outputs.chunk01674))
    (.one 1675 Outputs.chunk01675))) (.fork 1678 (.fork 1677 (.fork 1676 (.one 1676 Outputs.chunk01676) (.one 1677
    Outputs.chunk01677)) (.one 1678 Outputs.chunk01678)) (.fork 1679 (.one 1679 Outputs.chunk01679) (.one 1680
    Outputs.chunk01680))))) (.fork 1691 (.fork 1686 (.fork 1683 (.fork 1682 (.fork 1681 (.one 1681
    Outputs.chunk01681) (.one 1682 Outputs.chunk01682)) (.one 1683 Outputs.chunk01683)) (.fork 1685 (.fork 1684
    (.one 1684 Outputs.chunk01684) (.one 1685 Outputs.chunk01685)) (.one 1686 Outputs.chunk01686))) (.fork 1689
    (.fork 1688 (.fork 1687 (.one 1687 Outputs.chunk01687) (.one 1688 Outputs.chunk01688)) (.one 1689
    Outputs.chunk01689)) (.fork 1690 (.one 1690 Outputs.chunk01690) (.one 1691 Outputs.chunk01691)))) (.fork 1697
    (.fork 1694 (.fork 1693 (.fork 1692 (.one 1692 Outputs.chunk01692) (.one 1693 Outputs.chunk01693)) (.one 1694
    Outputs.chunk01694)) (.fork 1696 (.fork 1695 (.one 1695 Outputs.chunk01695) (.one 1696 Outputs.chunk01696))
    (.one 1697 Outputs.chunk01697))) (.fork 1700 (.fork 1699 (.fork 1698 (.one 1698 Outputs.chunk01698) (.one 1699
    Outputs.chunk01699)) (.one 1700 Outputs.chunk01700)) (.fork 1701 (.one 1701 Outputs.chunk01701) (.one 1702
    Outputs.chunk01702))))))) (.fork 1747 (.fork 1725 (.fork 1714 (.fork 1708 (.fork 1705 (.fork 1704 (.fork 1703
    (.one 1703 Outputs.chunk01703) (.one 1704 Outputs.chunk01704)) (.one 1705 Outputs.chunk01705)) (.fork 1707
    (.fork 1706 (.one 1706 Outputs.chunk01706) (.one 1707 Outputs.chunk01707)) (.one 1708 Outputs.chunk01708)))
    (.fork 1711 (.fork 1710 (.fork 1709 (.one 1709 Outputs.chunk01709) (.one 1710 Outputs.chunk01710)) (.one 1711
    Outputs.chunk01711)) (.fork 1713 (.fork 1712 (.one 1712 Outputs.chunk01712) (.one 1713 Outputs.chunk01713))
    (.one 1714 Outputs.chunk01714)))) (.fork 1720 (.fork 1717 (.fork 1716 (.fork 1715 (.one 1715 Outputs.chunk01715)
    (.one 1716 Outputs.chunk01716)) (.one 1717 Outputs.chunk01717)) (.fork 1719 (.fork 1718 (.one 1718
    Outputs.chunk01718) (.one 1719 Outputs.chunk01719)) (.one 1720 Outputs.chunk01720))) (.fork 1723 (.fork 1722
    (.fork 1721 (.one 1721 Outputs.chunk01721) (.one 1722 Outputs.chunk01722)) (.one 1723 Outputs.chunk01723))
    (.fork 1724 (.one 1724 Outputs.chunk01724) (.one 1725 Outputs.chunk01725))))) (.fork 1736 (.fork 1731 (.fork 1728
    (.fork 1727 (.fork 1726 (.one 1726 Outputs.chunk01726) (.one 1727 Outputs.chunk01727)) (.one 1728
    Outputs.chunk01728)) (.fork 1730 (.fork 1729 (.one 1729 Outputs.chunk01729) (.one 1730 Outputs.chunk01730))
    (.one 1731 Outputs.chunk01731))) (.fork 1734 (.fork 1733 (.fork 1732 (.one 1732 Outputs.chunk01732) (.one 1733
    Outputs.chunk01733)) (.one 1734 Outputs.chunk01734)) (.fork 1735 (.one 1735 Outputs.chunk01735) (.one 1736
    Outputs.chunk01736)))) (.fork 1742 (.fork 1739 (.fork 1738 (.fork 1737 (.one 1737 Outputs.chunk01737) (.one 1738
    Outputs.chunk01738)) (.one 1739 Outputs.chunk01739)) (.fork 1741 (.fork 1740 (.one 1740 Outputs.chunk01740)
    (.one 1741 Outputs.chunk01741)) (.one 1742 Outputs.chunk01742))) (.fork 1745 (.fork 1744 (.fork 1743 (.one 1743
    Outputs.chunk01743) (.one 1744 Outputs.chunk01744)) (.one 1745 Outputs.chunk01745)) (.fork 1746 (.one 1746
    Outputs.chunk01746) (.one 1747 Outputs.chunk01747)))))) (.fork 1769 (.fork 1758 (.fork 1753 (.fork 1750
    (.fork 1749 (.fork 1748 (.one 1748 Outputs.chunk01748) (.one 1749 Outputs.chunk01749)) (.one 1750
    Outputs.chunk01750)) (.fork 1752 (.fork 1751 (.one 1751 Outputs.chunk01751) (.one 1752 Outputs.chunk01752))
    (.one 1753 Outputs.chunk01753))) (.fork 1756 (.fork 1755 (.fork 1754 (.one 1754 Outputs.chunk01754) (.one 1755
    Outputs.chunk01755)) (.one 1756 Outputs.chunk01756)) (.fork 1757 (.one 1757 Outputs.chunk01757) (.one 1758
    Outputs.chunk01758)))) (.fork 1764 (.fork 1761 (.fork 1760 (.fork 1759 (.one 1759 Outputs.chunk01759) (.one 1760
    Outputs.chunk01760)) (.one 1761 Outputs.chunk01761)) (.fork 1763 (.fork 1762 (.one 1762 Outputs.chunk01762)
    (.one 1763 Outputs.chunk01763)) (.one 1764 Outputs.chunk01764))) (.fork 1767 (.fork 1766 (.fork 1765 (.one 1765
    Outputs.chunk01765) (.one 1766 Outputs.chunk01766)) (.one 1767 Outputs.chunk01767)) (.fork 1768 (.one 1768
    Outputs.chunk01768) (.one 1769 Outputs.chunk01769))))) (.fork 1780 (.fork 1775 (.fork 1772 (.fork 1771
    (.fork 1770 (.one 1770 Outputs.chunk01770) (.one 1771 Outputs.chunk01771)) (.one 1772 Outputs.chunk01772))
    (.fork 1774 (.fork 1773 (.one 1773 Outputs.chunk01773) (.one 1774 Outputs.chunk01774)) (.one 1775
    Outputs.chunk01775))) (.fork 1778 (.fork 1777 (.fork 1776 (.one 1776 Outputs.chunk01776) (.one 1777
    Outputs.chunk01777)) (.one 1778 Outputs.chunk01778)) (.fork 1779 (.one 1779 Outputs.chunk01779) (.one 1780
    Outputs.chunk01780)))) (.fork 1786 (.fork 1783 (.fork 1782 (.fork 1781 (.one 1781 Outputs.chunk01781) (.one 1782
    Outputs.chunk01782)) (.one 1783 Outputs.chunk01783)) (.fork 1785 (.fork 1784 (.one 1784 Outputs.chunk01784)
    (.one 1785 Outputs.chunk01785)) (.one 1786 Outputs.chunk01786))) (.fork 1789 (.fork 1788 (.fork 1787 (.one 1787
    Outputs.chunk01787) (.one 1788 Outputs.chunk01788)) (.one 1789 Outputs.chunk01789)) (.fork 1790 (.one 1790
    Outputs.chunk01790) (.one 1791 Outputs.chunk01791))))))))
  cstart := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
    (.one 2 CopyStarts.chunk00002)) (.fork 6 (.one 6 CopyStarts.chunk00006) (.one 7 CopyStarts.chunk00007)))
  copy := ChunkTree.get (.fork 57 (.fork 51 (.fork 48 (.fork 46 (.fork 45 (.one 45 Copies.chunk00045) (.one 46
    Copies.chunk00046)) (.fork 47 (.one 47 Copies.chunk00047) (.one 48 Copies.chunk00048))) (.fork 50 (.fork 49
    (.one 49 Copies.chunk00049) (.one 50 Copies.chunk00050)) (.one 51 Copies.chunk00051))) (.fork 54 (.fork 53
    (.fork 52 (.one 52 Copies.chunk00052) (.one 53 Copies.chunk00053)) (.one 54 Copies.chunk00054)) (.fork 56
    (.fork 55 (.one 55 Copies.chunk00055) (.one 56 Copies.chunk00056)) (.one 57 Copies.chunk00057)))) (.fork 128
    (.fork 125 (.fork 59 (.fork 58 (.one 58 Copies.chunk00058) (.one 59 Copies.chunk00059)) (.one 125
    Copies.chunk00125)) (.fork 127 (.fork 126 (.one 126 Copies.chunk00126) (.one 127 Copies.chunk00127)) (.one 128
    Copies.chunk00128))) (.fork 131 (.fork 130 (.fork 129 (.one 129 Copies.chunk00129) (.one 130 Copies.chunk00130))
    (.one 131 Copies.chunk00131)) (.fork 133 (.fork 132 (.one 132 Copies.chunk00132) (.one 133 Copies.chunk00133))
    (.one 159 Copies.chunk00159)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 13312 to 13319. -/
theorem rows000 : run test 13312 8 = true := by decide +kernel
/-- Rows 13320 to 13327. -/
theorem rows001 : run test 13320 8 = true := by decide +kernel
/-- Rows 13328 to 13335. -/
theorem rows002 : run test 13328 8 = true := by decide +kernel
/-- Rows 13336 to 13343. -/
theorem rows003 : run test 13336 8 = true := by decide +kernel
/-- Rows 13344 to 13351. -/
theorem rows004 : run test 13344 8 = true := by decide +kernel
/-- Rows 13352 to 13359. -/
theorem rows005 : run test 13352 8 = true := by decide +kernel
/-- Rows 13360 to 13367. -/
theorem rows006 : run test 13360 8 = true := by decide +kernel
/-- Rows 13368 to 13375. -/
theorem rows007 : run test 13368 8 = true := by decide +kernel
/-- Rows 13376 to 13383. -/
theorem rows008 : run test 13376 8 = true := by decide +kernel
/-- Rows 13384 to 13391. -/
theorem rows009 : run test 13384 8 = true := by decide +kernel
/-- Rows 13392 to 13399. -/
theorem rows010 : run test 13392 8 = true := by decide +kernel
/-- Rows 13400 to 13407. -/
theorem rows011 : run test 13400 8 = true := by decide +kernel
/-- Rows 13408 to 13415. -/
theorem rows012 : run test 13408 8 = true := by decide +kernel
/-- Rows 13416 to 13423. -/
theorem rows013 : run test 13416 8 = true := by decide +kernel
/-- Rows 13424 to 13431. -/
theorem rows014 : run test 13424 8 = true := by decide +kernel
/-- Rows 13432 to 13439. -/
theorem rows015 : run test 13432 8 = true := by decide +kernel
/-- Rows 13440 to 13447. -/
theorem rows016 : run test 13440 8 = true := by decide +kernel
/-- Rows 13448 to 13455. -/
theorem rows017 : run test 13448 8 = true := by decide +kernel
/-- Rows 13456 to 13463. -/
theorem rows018 : run test 13456 8 = true := by decide +kernel
/-- Rows 13464 to 13471. -/
theorem rows019 : run test 13464 8 = true := by decide +kernel
/-- Rows 13472 to 13479. -/
theorem rows020 : run test 13472 8 = true := by decide +kernel
/-- Rows 13480 to 13487. -/
theorem rows021 : run test 13480 8 = true := by decide +kernel
/-- Rows 13488 to 13495. -/
theorem rows022 : run test 13488 8 = true := by decide +kernel
/-- Rows 13496 to 13503. -/
theorem rows023 : run test 13496 8 = true := by decide +kernel
/-- Rows 13504 to 13511. -/
theorem rows024 : run test 13504 8 = true := by decide +kernel
/-- Rows 13512 to 13519. -/
theorem rows025 : run test 13512 8 = true := by decide +kernel
/-- Rows 13520 to 13527. -/
theorem rows026 : run test 13520 8 = true := by decide +kernel
/-- Rows 13528 to 13535. -/
theorem rows027 : run test 13528 8 = true := by decide +kernel
/-- Rows 13536 to 13543. -/
theorem rows028 : run test 13536 8 = true := by decide +kernel
/-- Rows 13544 to 13551. -/
theorem rows029 : run test 13544 8 = true := by decide +kernel
/-- Rows 13552 to 13559. -/
theorem rows030 : run test 13552 8 = true := by decide +kernel
/-- Rows 13560 to 13567. -/
theorem rows031 : run test 13560 8 = true := by decide +kernel
/-- Rows 13568 to 13575. -/
theorem rows032 : run test 13568 8 = true := by decide +kernel
/-- Rows 13576 to 13583. -/
theorem rows033 : run test 13576 8 = true := by decide +kernel
/-- Rows 13584 to 13591. -/
theorem rows034 : run test 13584 8 = true := by decide +kernel
/-- Rows 13592 to 13599. -/
theorem rows035 : run test 13592 8 = true := by decide +kernel
/-- Rows 13600 to 13607. -/
theorem rows036 : run test 13600 8 = true := by decide +kernel
/-- Rows 13608 to 13615. -/
theorem rows037 : run test 13608 8 = true := by decide +kernel
/-- Rows 13616 to 13623. -/
theorem rows038 : run test 13616 8 = true := by decide +kernel
/-- Rows 13624 to 13631. -/
theorem rows039 : run test 13624 8 = true := by decide +kernel
/-- Rows 13632 to 13639. -/
theorem rows040 : run test 13632 8 = true := by decide +kernel
/-- Rows 13640 to 13647. -/
theorem rows041 : run test 13640 8 = true := by decide +kernel
/-- Rows 13648 to 13655. -/
theorem rows042 : run test 13648 8 = true := by decide +kernel
/-- Rows 13656 to 13663. -/
theorem rows043 : run test 13656 8 = true := by decide +kernel
/-- Rows 13664 to 13671. -/
theorem rows044 : run test 13664 8 = true := by decide +kernel
/-- Rows 13672 to 13679. -/
theorem rows045 : run test 13672 8 = true := by decide +kernel
/-- Rows 13680 to 13687. -/
theorem rows046 : run test 13680 8 = true := by decide +kernel
/-- Rows 13688 to 13695. -/
theorem rows047 : run test 13688 8 = true := by decide +kernel
/-- Rows 13696 to 13703. -/
theorem rows048 : run test 13696 8 = true := by decide +kernel
/-- Rows 13704 to 13711. -/
theorem rows049 : run test 13704 8 = true := by decide +kernel
/-- Rows 13712 to 13719. -/
theorem rows050 : run test 13712 8 = true := by decide +kernel
/-- Rows 13720 to 13727. -/
theorem rows051 : run test 13720 8 = true := by decide +kernel
/-- Rows 13728 to 13735. -/
theorem rows052 : run test 13728 8 = true := by decide +kernel
/-- Rows 13736 to 13743. -/
theorem rows053 : run test 13736 8 = true := by decide +kernel
/-- Rows 13744 to 13751. -/
theorem rows054 : run test 13744 8 = true := by decide +kernel
/-- Rows 13752 to 13759. -/
theorem rows055 : run test 13752 8 = true := by decide +kernel
/-- Rows 13760 to 13767. -/
theorem rows056 : run test 13760 8 = true := by decide +kernel
/-- Rows 13768 to 13775. -/
theorem rows057 : run test 13768 8 = true := by decide +kernel
/-- Rows 13776 to 13783. -/
theorem rows058 : run test 13776 8 = true := by decide +kernel
/-- Rows 13784 to 13791. -/
theorem rows059 : run test 13784 8 = true := by decide +kernel
/-- Rows 13792 to 13799. -/
theorem rows060 : run test 13792 8 = true := by decide +kernel
/-- Rows 13800 to 13807. -/
theorem rows061 : run test 13800 8 = true := by decide +kernel
/-- Rows 13808 to 13815. -/
theorem rows062 : run test 13808 8 = true := by decide +kernel
/-- Rows 13816 to 13823. -/
theorem rows063 : run test 13816 8 = true := by decide +kernel
/-- Rows 13824 to 13831. -/
theorem rows064 : run test 13824 8 = true := by decide +kernel
/-- Rows 13832 to 13839. -/
theorem rows065 : run test 13832 8 = true := by decide +kernel
/-- Rows 13840 to 13847. -/
theorem rows066 : run test 13840 8 = true := by decide +kernel
/-- Rows 13848 to 13855. -/
theorem rows067 : run test 13848 8 = true := by decide +kernel
/-- Rows 13856 to 13863. -/
theorem rows068 : run test 13856 8 = true := by decide +kernel
/-- Rows 13864 to 13871. -/
theorem rows069 : run test 13864 8 = true := by decide +kernel
/-- Rows 13872 to 13879. -/
theorem rows070 : run test 13872 8 = true := by decide +kernel
/-- Rows 13880 to 13887. -/
theorem rows071 : run test 13880 8 = true := by decide +kernel
/-- Rows 13888 to 13895. -/
theorem rows072 : run test 13888 8 = true := by decide +kernel
/-- Rows 13896 to 13903. -/
theorem rows073 : run test 13896 8 = true := by decide +kernel
/-- Rows 13904 to 13911. -/
theorem rows074 : run test 13904 8 = true := by decide +kernel
/-- Rows 13912 to 13919. -/
theorem rows075 : run test 13912 8 = true := by decide +kernel
/-- Rows 13920 to 13927. -/
theorem rows076 : run test 13920 8 = true := by decide +kernel
/-- Rows 13928 to 13935. -/
theorem rows077 : run test 13928 8 = true := by decide +kernel
/-- Rows 13936 to 13943. -/
theorem rows078 : run test 13936 8 = true := by decide +kernel
/-- Rows 13944 to 13951. -/
theorem rows079 : run test 13944 8 = true := by decide +kernel
/-- Rows 13952 to 13959. -/
theorem rows080 : run test 13952 8 = true := by decide +kernel
/-- Rows 13960 to 13967. -/
theorem rows081 : run test 13960 8 = true := by decide +kernel
/-- Rows 13968 to 13975. -/
theorem rows082 : run test 13968 8 = true := by decide +kernel
/-- Rows 13976 to 13983. -/
theorem rows083 : run test 13976 8 = true := by decide +kernel
/-- Rows 13984 to 13991. -/
theorem rows084 : run test 13984 8 = true := by decide +kernel
/-- Rows 13992 to 13999. -/
theorem rows085 : run test 13992 8 = true := by decide +kernel
/-- Rows 14000 to 14007. -/
theorem rows086 : run test 14000 8 = true := by decide +kernel
/-- Rows 14008 to 14015. -/
theorem rows087 : run test 14008 8 = true := by decide +kernel
/-- Rows 14016 to 14023. -/
theorem rows088 : run test 14016 8 = true := by decide +kernel
/-- Rows 14024 to 14031. -/
theorem rows089 : run test 14024 8 = true := by decide +kernel
/-- Rows 14032 to 14039. -/
theorem rows090 : run test 14032 8 = true := by decide +kernel
/-- Rows 14040 to 14047. -/
theorem rows091 : run test 14040 8 = true := by decide +kernel
/-- Rows 14048 to 14055. -/
theorem rows092 : run test 14048 8 = true := by decide +kernel
/-- Rows 14056 to 14063. -/
theorem rows093 : run test 14056 8 = true := by decide +kernel
/-- Rows 14064 to 14071. -/
theorem rows094 : run test 14064 8 = true := by decide +kernel
/-- Rows 14072 to 14079. -/
theorem rows095 : run test 14072 8 = true := by decide +kernel
/-- Rows 14080 to 14087. -/
theorem rows096 : run test 14080 8 = true := by decide +kernel
/-- Rows 14088 to 14095. -/
theorem rows097 : run test 14088 8 = true := by decide +kernel
/-- Rows 14096 to 14103. -/
theorem rows098 : run test 14096 8 = true := by decide +kernel
/-- Rows 14104 to 14111. -/
theorem rows099 : run test 14104 8 = true := by decide +kernel
/-- Rows 14112 to 14119. -/
theorem rows100 : run test 14112 8 = true := by decide +kernel
/-- Rows 14120 to 14127. -/
theorem rows101 : run test 14120 8 = true := by decide +kernel
/-- Rows 14128 to 14135. -/
theorem rows102 : run test 14128 8 = true := by decide +kernel
/-- Rows 14136 to 14143. -/
theorem rows103 : run test 14136 8 = true := by decide +kernel
/-- Rows 14144 to 14151. -/
theorem rows104 : run test 14144 8 = true := by decide +kernel
/-- Rows 14152 to 14159. -/
theorem rows105 : run test 14152 8 = true := by decide +kernel
/-- Rows 14160 to 14167. -/
theorem rows106 : run test 14160 8 = true := by decide +kernel
/-- Rows 14168 to 14175. -/
theorem rows107 : run test 14168 8 = true := by decide +kernel
/-- Rows 14176 to 14183. -/
theorem rows108 : run test 14176 8 = true := by decide +kernel
/-- Rows 14184 to 14191. -/
theorem rows109 : run test 14184 8 = true := by decide +kernel
/-- Rows 14192 to 14199. -/
theorem rows110 : run test 14192 8 = true := by decide +kernel
/-- Rows 14200 to 14207. -/
theorem rows111 : run test 14200 8 = true := by decide +kernel
/-- Rows 14208 to 14215. -/
theorem rows112 : run test 14208 8 = true := by decide +kernel
/-- Rows 14216 to 14223. -/
theorem rows113 : run test 14216 8 = true := by decide +kernel
/-- Rows 14224 to 14231. -/
theorem rows114 : run test 14224 8 = true := by decide +kernel
/-- Rows 14232 to 14239. -/
theorem rows115 : run test 14232 8 = true := by decide +kernel
/-- Rows 14240 to 14247. -/
theorem rows116 : run test 14240 8 = true := by decide +kernel
/-- Rows 14248 to 14255. -/
theorem rows117 : run test 14248 8 = true := by decide +kernel
/-- Rows 14256 to 14263. -/
theorem rows118 : run test 14256 8 = true := by decide +kernel
/-- Rows 14264 to 14271. -/
theorem rows119 : run test 14264 8 = true := by decide +kernel
/-- Rows 14272 to 14279. -/
theorem rows120 : run test 14272 8 = true := by decide +kernel
/-- Rows 14280 to 14287. -/
theorem rows121 : run test 14280 8 = true := by decide +kernel
/-- Rows 14288 to 14295. -/
theorem rows122 : run test 14288 8 = true := by decide +kernel
/-- Rows 14296 to 14303. -/
theorem rows123 : run test 14296 8 = true := by decide +kernel
/-- Rows 14304 to 14311. -/
theorem rows124 : run test 14304 8 = true := by decide +kernel
/-- Rows 14312 to 14319. -/
theorem rows125 : run test 14312 8 = true := by decide +kernel
/-- Rows 14320 to 14327. -/
theorem rows126 : run test 14320 8 = true := by decide +kernel
/-- Rows 14328 to 14335. -/
theorem rows127 : run test 14328 8 = true := by decide +kernel

/-- Rows 13312 to 13439 pass. -/
theorem upto0016 : Upto test 13312 128 :=
  Upto.nil (p := test) (a := 13312) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 13312 to 13567 pass. -/
theorem upto0032 : Upto test 13312 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 13312 to 13695 pass. -/
theorem upto0048 : Upto test 13312 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 13312 to 13823 pass. -/
theorem upto0064 : Upto test 13312 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 13312 to 13951 pass. -/
theorem upto0080 : Upto test 13312 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 13312 to 14079 pass. -/
theorem upto0096 : Upto test 13312 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 13312 to 14207 pass. -/
theorem upto0112 : Upto test 13312 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 13312 to 14335 pass. -/
theorem rows : Upto test 13312 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part013
