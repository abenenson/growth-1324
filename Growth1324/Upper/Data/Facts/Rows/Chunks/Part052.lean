import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part021
import Growth1324.Upper.Data.Rows.Outputs.Part022
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part035

/-! Rows 53248 to 54271 of the row test, window 52 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part052` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part052
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[52,53,54,55,56,61,62,63,207,208,209,210,211],[52],[6,7,25,26],[1672,
    1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690,1691,1692,1693,1694,
    1695,1696,1697,1698,1699,1700,1701,1702,1703,1704,1705,1706,1707,1708,1709,1710,1711,1712,1713,1714,1715,1716,
    1717,1718,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738,
    1739,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,1750,1751,1752,1753,1754,1755,1756,1757,1758,1759,1760,
    1761,1762,1763,1764,1765,1766,1767,1768,1769,1770,1771,1772,1773,1774,1775,1776,1777,1778,1779,1780,1781,1782,
    1783,1784,1785,1786,1787,1788,1789,1790,1791,1792,1793,1794,1795,1796,1797,1798,1799,1800,1980,1981,1982,1983,
    1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,2029,2030,2031,2032,2033,2035,2036,2037,
    2038,2039,2040,2041,2781,2782,2783,2784,2785,2786,2787,2788,2789,2790,2791,2792,2793,2794,2795,2796,2797],[7,26],
    [209,210,215,217],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 62 (.fork 55 (.fork 53 (.fork 52 (.one 52 Edges.chunk00052) (.one 53
    Edges.chunk00053)) (.fork 54 (.one 54 Edges.chunk00054) (.one 55 Edges.chunk00055))) (.fork 61 (.fork 56 (.one 56
    Edges.chunk00056) (.one 61 Edges.chunk00061)) (.one 62 Edges.chunk00062))) (.fork 208 (.fork 207 (.fork 63
    (.one 63 Edges.chunk00063) (.one 207 Edges.chunk00207)) (.one 208 Edges.chunk00208)) (.fork 210 (.fork 209
    (.one 209 Edges.chunk00209) (.one 210 Edges.chunk00210)) (.one 211 Edges.chunk00211))))
  gauge := ChunkTree.get (.one 52 Gauges.chunk00052)
  start := ChunkTree.get (.fork 7 (.fork 6 (.one 6 OutputStarts.chunk00006) (.one 7 OutputStarts.chunk00007))
    (.fork 25 (.one 25 OutputStarts.chunk00025) (.one 26 OutputStarts.chunk00026)))
  out := ChunkTree.get (.fork 1759 (.fork 1715 (.fork 1693 (.fork 1682 (.fork 1677 (.fork 1674 (.fork 1673
    (.fork 1672 (.one 1672 Outputs.chunk01672) (.one 1673 Outputs.chunk01673)) (.one 1674 Outputs.chunk01674))
    (.fork 1676 (.fork 1675 (.one 1675 Outputs.chunk01675) (.one 1676 Outputs.chunk01676)) (.one 1677
    Outputs.chunk01677))) (.fork 1680 (.fork 1679 (.fork 1678 (.one 1678 Outputs.chunk01678) (.one 1679
    Outputs.chunk01679)) (.one 1680 Outputs.chunk01680)) (.fork 1681 (.one 1681 Outputs.chunk01681) (.one 1682
    Outputs.chunk01682)))) (.fork 1688 (.fork 1685 (.fork 1684 (.fork 1683 (.one 1683 Outputs.chunk01683) (.one 1684
    Outputs.chunk01684)) (.one 1685 Outputs.chunk01685)) (.fork 1687 (.fork 1686 (.one 1686 Outputs.chunk01686)
    (.one 1687 Outputs.chunk01687)) (.one 1688 Outputs.chunk01688))) (.fork 1691 (.fork 1690 (.fork 1689 (.one 1689
    Outputs.chunk01689) (.one 1690 Outputs.chunk01690)) (.one 1691 Outputs.chunk01691)) (.fork 1692 (.one 1692
    Outputs.chunk01692) (.one 1693 Outputs.chunk01693))))) (.fork 1704 (.fork 1699 (.fork 1696 (.fork 1695
    (.fork 1694 (.one 1694 Outputs.chunk01694) (.one 1695 Outputs.chunk01695)) (.one 1696 Outputs.chunk01696))
    (.fork 1698 (.fork 1697 (.one 1697 Outputs.chunk01697) (.one 1698 Outputs.chunk01698)) (.one 1699
    Outputs.chunk01699))) (.fork 1702 (.fork 1701 (.fork 1700 (.one 1700 Outputs.chunk01700) (.one 1701
    Outputs.chunk01701)) (.one 1702 Outputs.chunk01702)) (.fork 1703 (.one 1703 Outputs.chunk01703) (.one 1704
    Outputs.chunk01704)))) (.fork 1710 (.fork 1707 (.fork 1706 (.fork 1705 (.one 1705 Outputs.chunk01705) (.one 1706
    Outputs.chunk01706)) (.one 1707 Outputs.chunk01707)) (.fork 1709 (.fork 1708 (.one 1708 Outputs.chunk01708)
    (.one 1709 Outputs.chunk01709)) (.one 1710 Outputs.chunk01710))) (.fork 1713 (.fork 1712 (.fork 1711 (.one 1711
    Outputs.chunk01711) (.one 1712 Outputs.chunk01712)) (.one 1713 Outputs.chunk01713)) (.fork 1714 (.one 1714
    Outputs.chunk01714) (.one 1715 Outputs.chunk01715)))))) (.fork 1737 (.fork 1726 (.fork 1721 (.fork 1718
    (.fork 1717 (.fork 1716 (.one 1716 Outputs.chunk01716) (.one 1717 Outputs.chunk01717)) (.one 1718
    Outputs.chunk01718)) (.fork 1720 (.fork 1719 (.one 1719 Outputs.chunk01719) (.one 1720 Outputs.chunk01720))
    (.one 1721 Outputs.chunk01721))) (.fork 1724 (.fork 1723 (.fork 1722 (.one 1722 Outputs.chunk01722) (.one 1723
    Outputs.chunk01723)) (.one 1724 Outputs.chunk01724)) (.fork 1725 (.one 1725 Outputs.chunk01725) (.one 1726
    Outputs.chunk01726)))) (.fork 1732 (.fork 1729 (.fork 1728 (.fork 1727 (.one 1727 Outputs.chunk01727) (.one 1728
    Outputs.chunk01728)) (.one 1729 Outputs.chunk01729)) (.fork 1731 (.fork 1730 (.one 1730 Outputs.chunk01730)
    (.one 1731 Outputs.chunk01731)) (.one 1732 Outputs.chunk01732))) (.fork 1735 (.fork 1734 (.fork 1733 (.one 1733
    Outputs.chunk01733) (.one 1734 Outputs.chunk01734)) (.one 1735 Outputs.chunk01735)) (.fork 1736 (.one 1736
    Outputs.chunk01736) (.one 1737 Outputs.chunk01737))))) (.fork 1748 (.fork 1743 (.fork 1740 (.fork 1739
    (.fork 1738 (.one 1738 Outputs.chunk01738) (.one 1739 Outputs.chunk01739)) (.one 1740 Outputs.chunk01740))
    (.fork 1742 (.fork 1741 (.one 1741 Outputs.chunk01741) (.one 1742 Outputs.chunk01742)) (.one 1743
    Outputs.chunk01743))) (.fork 1746 (.fork 1745 (.fork 1744 (.one 1744 Outputs.chunk01744) (.one 1745
    Outputs.chunk01745)) (.one 1746 Outputs.chunk01746)) (.fork 1747 (.one 1747 Outputs.chunk01747) (.one 1748
    Outputs.chunk01748)))) (.fork 1754 (.fork 1751 (.fork 1750 (.fork 1749 (.one 1749 Outputs.chunk01749) (.one 1750
    Outputs.chunk01750)) (.one 1751 Outputs.chunk01751)) (.fork 1753 (.fork 1752 (.one 1752 Outputs.chunk01752)
    (.one 1753 Outputs.chunk01753)) (.one 1754 Outputs.chunk01754))) (.fork 1757 (.fork 1756 (.fork 1755 (.one 1755
    Outputs.chunk01755) (.one 1756 Outputs.chunk01756)) (.one 1757 Outputs.chunk01757)) (.fork 1758 (.one 1758
    Outputs.chunk01758) (.one 1759 Outputs.chunk01759))))))) (.fork 1982 (.fork 1781 (.fork 1770 (.fork 1765
    (.fork 1762 (.fork 1761 (.fork 1760 (.one 1760 Outputs.chunk01760) (.one 1761 Outputs.chunk01761)) (.one 1762
    Outputs.chunk01762)) (.fork 1764 (.fork 1763 (.one 1763 Outputs.chunk01763) (.one 1764 Outputs.chunk01764))
    (.one 1765 Outputs.chunk01765))) (.fork 1768 (.fork 1767 (.fork 1766 (.one 1766 Outputs.chunk01766) (.one 1767
    Outputs.chunk01767)) (.one 1768 Outputs.chunk01768)) (.fork 1769 (.one 1769 Outputs.chunk01769) (.one 1770
    Outputs.chunk01770)))) (.fork 1776 (.fork 1773 (.fork 1772 (.fork 1771 (.one 1771 Outputs.chunk01771) (.one 1772
    Outputs.chunk01772)) (.one 1773 Outputs.chunk01773)) (.fork 1775 (.fork 1774 (.one 1774 Outputs.chunk01774)
    (.one 1775 Outputs.chunk01775)) (.one 1776 Outputs.chunk01776))) (.fork 1779 (.fork 1778 (.fork 1777 (.one 1777
    Outputs.chunk01777) (.one 1778 Outputs.chunk01778)) (.one 1779 Outputs.chunk01779)) (.fork 1780 (.one 1780
    Outputs.chunk01780) (.one 1781 Outputs.chunk01781))))) (.fork 1792 (.fork 1787 (.fork 1784 (.fork 1783
    (.fork 1782 (.one 1782 Outputs.chunk01782) (.one 1783 Outputs.chunk01783)) (.one 1784 Outputs.chunk01784))
    (.fork 1786 (.fork 1785 (.one 1785 Outputs.chunk01785) (.one 1786 Outputs.chunk01786)) (.one 1787
    Outputs.chunk01787))) (.fork 1790 (.fork 1789 (.fork 1788 (.one 1788 Outputs.chunk01788) (.one 1789
    Outputs.chunk01789)) (.one 1790 Outputs.chunk01790)) (.fork 1791 (.one 1791 Outputs.chunk01791) (.one 1792
    Outputs.chunk01792)))) (.fork 1798 (.fork 1795 (.fork 1794 (.fork 1793 (.one 1793 Outputs.chunk01793) (.one 1794
    Outputs.chunk01794)) (.one 1795 Outputs.chunk01795)) (.fork 1797 (.fork 1796 (.one 1796 Outputs.chunk01796)
    (.one 1797 Outputs.chunk01797)) (.one 1798 Outputs.chunk01798))) (.fork 1980 (.fork 1800 (.fork 1799 (.one 1799
    Outputs.chunk01799) (.one 1800 Outputs.chunk01800)) (.one 1980 Outputs.chunk01980)) (.fork 1981 (.one 1981
    Outputs.chunk01981) (.one 1982 Outputs.chunk01982)))))) (.fork 2036 (.fork 1993 (.fork 1988 (.fork 1985
    (.fork 1984 (.fork 1983 (.one 1983 Outputs.chunk01983) (.one 1984 Outputs.chunk01984)) (.one 1985
    Outputs.chunk01985)) (.fork 1987 (.fork 1986 (.one 1986 Outputs.chunk01986) (.one 1987 Outputs.chunk01987))
    (.one 1988 Outputs.chunk01988))) (.fork 1991 (.fork 1990 (.fork 1989 (.one 1989 Outputs.chunk01989) (.one 1990
    Outputs.chunk01990)) (.one 1991 Outputs.chunk01991)) (.fork 1992 (.one 1992 Outputs.chunk01992) (.one 1993
    Outputs.chunk01993)))) (.fork 2030 (.fork 1996 (.fork 1995 (.fork 1994 (.one 1994 Outputs.chunk01994) (.one 1995
    Outputs.chunk01995)) (.one 1996 Outputs.chunk01996)) (.fork 2029 (.fork 1997 (.one 1997 Outputs.chunk01997)
    (.one 2029 Outputs.chunk02029)) (.one 2030 Outputs.chunk02030))) (.fork 2033 (.fork 2032 (.fork 2031 (.one 2031
    Outputs.chunk02031) (.one 2032 Outputs.chunk02032)) (.one 2033 Outputs.chunk02033)) (.fork 2035 (.one 2035
    Outputs.chunk02035) (.one 2036 Outputs.chunk02036))))) (.fork 2786 (.fork 2781 (.fork 2039 (.fork 2038
    (.fork 2037 (.one 2037 Outputs.chunk02037) (.one 2038 Outputs.chunk02038)) (.one 2039 Outputs.chunk02039))
    (.fork 2041 (.fork 2040 (.one 2040 Outputs.chunk02040) (.one 2041 Outputs.chunk02041)) (.one 2781
    Outputs.chunk02781))) (.fork 2784 (.fork 2783 (.fork 2782 (.one 2782 Outputs.chunk02782) (.one 2783
    Outputs.chunk02783)) (.one 2784 Outputs.chunk02784)) (.fork 2785 (.one 2785 Outputs.chunk02785) (.one 2786
    Outputs.chunk02786)))) (.fork 2792 (.fork 2789 (.fork 2788 (.fork 2787 (.one 2787 Outputs.chunk02787) (.one 2788
    Outputs.chunk02788)) (.one 2789 Outputs.chunk02789)) (.fork 2791 (.fork 2790 (.one 2790 Outputs.chunk02790)
    (.one 2791 Outputs.chunk02791)) (.one 2792 Outputs.chunk02792))) (.fork 2795 (.fork 2794 (.fork 2793 (.one 2793
    Outputs.chunk02793) (.one 2794 Outputs.chunk02794)) (.one 2795 Outputs.chunk02795)) (.fork 2796 (.one 2796
    Outputs.chunk02796) (.one 2797 Outputs.chunk02797))))))))
  cstart := ChunkTree.get (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 26 CopyStarts.chunk00026))
  copy := ChunkTree.get (.fork 210 (.fork 209 (.one 209 Copies.chunk00209) (.one 210 Copies.chunk00210)) (.fork 215
    (.one 215 Copies.chunk00215) (.one 217 Copies.chunk00217)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 53248 to 53255. -/
theorem rows000 : run test 53248 8 = true := by decide +kernel
/-- Rows 53256 to 53263. -/
theorem rows001 : run test 53256 8 = true := by decide +kernel
/-- Rows 53264 to 53271. -/
theorem rows002 : run test 53264 8 = true := by decide +kernel
/-- Rows 53272 to 53279. -/
theorem rows003 : run test 53272 8 = true := by decide +kernel
/-- Rows 53280 to 53287. -/
theorem rows004 : run test 53280 8 = true := by decide +kernel
/-- Rows 53288 to 53295. -/
theorem rows005 : run test 53288 8 = true := by decide +kernel
/-- Rows 53296 to 53303. -/
theorem rows006 : run test 53296 8 = true := by decide +kernel
/-- Rows 53304 to 53311. -/
theorem rows007 : run test 53304 8 = true := by decide +kernel
/-- Rows 53312 to 53319. -/
theorem rows008 : run test 53312 8 = true := by decide +kernel
/-- Rows 53320 to 53327. -/
theorem rows009 : run test 53320 8 = true := by decide +kernel
/-- Rows 53328 to 53335. -/
theorem rows010 : run test 53328 8 = true := by decide +kernel
/-- Rows 53336 to 53343. -/
theorem rows011 : run test 53336 8 = true := by decide +kernel
/-- Rows 53344 to 53351. -/
theorem rows012 : run test 53344 8 = true := by decide +kernel
/-- Rows 53352 to 53359. -/
theorem rows013 : run test 53352 8 = true := by decide +kernel
/-- Rows 53360 to 53367. -/
theorem rows014 : run test 53360 8 = true := by decide +kernel
/-- Rows 53368 to 53375. -/
theorem rows015 : run test 53368 8 = true := by decide +kernel
/-- Rows 53376 to 53383. -/
theorem rows016 : run test 53376 8 = true := by decide +kernel
/-- Rows 53384 to 53391. -/
theorem rows017 : run test 53384 8 = true := by decide +kernel
/-- Rows 53392 to 53399. -/
theorem rows018 : run test 53392 8 = true := by decide +kernel
/-- Rows 53400 to 53407. -/
theorem rows019 : run test 53400 8 = true := by decide +kernel
/-- Rows 53408 to 53415. -/
theorem rows020 : run test 53408 8 = true := by decide +kernel
/-- Rows 53416 to 53423. -/
theorem rows021 : run test 53416 8 = true := by decide +kernel
/-- Rows 53424 to 53431. -/
theorem rows022 : run test 53424 8 = true := by decide +kernel
/-- Rows 53432 to 53439. -/
theorem rows023 : run test 53432 8 = true := by decide +kernel
/-- Rows 53440 to 53447. -/
theorem rows024 : run test 53440 8 = true := by decide +kernel
/-- Rows 53448 to 53455. -/
theorem rows025 : run test 53448 8 = true := by decide +kernel
/-- Rows 53456 to 53463. -/
theorem rows026 : run test 53456 8 = true := by decide +kernel
/-- Rows 53464 to 53471. -/
theorem rows027 : run test 53464 8 = true := by decide +kernel
/-- Rows 53472 to 53479. -/
theorem rows028 : run test 53472 8 = true := by decide +kernel
/-- Rows 53480 to 53487. -/
theorem rows029 : run test 53480 8 = true := by decide +kernel
/-- Rows 53488 to 53495. -/
theorem rows030 : run test 53488 8 = true := by decide +kernel
/-- Rows 53496 to 53503. -/
theorem rows031 : run test 53496 8 = true := by decide +kernel
/-- Rows 53504 to 53511. -/
theorem rows032 : run test 53504 8 = true := by decide +kernel
/-- Rows 53512 to 53519. -/
theorem rows033 : run test 53512 8 = true := by decide +kernel
/-- Rows 53520 to 53527. -/
theorem rows034 : run test 53520 8 = true := by decide +kernel
/-- Rows 53528 to 53535. -/
theorem rows035 : run test 53528 8 = true := by decide +kernel
/-- Rows 53536 to 53543. -/
theorem rows036 : run test 53536 8 = true := by decide +kernel
/-- Rows 53544 to 53551. -/
theorem rows037 : run test 53544 8 = true := by decide +kernel
/-- Rows 53552 to 53559. -/
theorem rows038 : run test 53552 8 = true := by decide +kernel
/-- Rows 53560 to 53567. -/
theorem rows039 : run test 53560 8 = true := by decide +kernel
/-- Rows 53568 to 53575. -/
theorem rows040 : run test 53568 8 = true := by decide +kernel
/-- Rows 53576 to 53583. -/
theorem rows041 : run test 53576 8 = true := by decide +kernel
/-- Rows 53584 to 53591. -/
theorem rows042 : run test 53584 8 = true := by decide +kernel
/-- Rows 53592 to 53599. -/
theorem rows043 : run test 53592 8 = true := by decide +kernel
/-- Rows 53600 to 53607. -/
theorem rows044 : run test 53600 8 = true := by decide +kernel
/-- Rows 53608 to 53615. -/
theorem rows045 : run test 53608 8 = true := by decide +kernel
/-- Rows 53616 to 53623. -/
theorem rows046 : run test 53616 8 = true := by decide +kernel
/-- Rows 53624 to 53631. -/
theorem rows047 : run test 53624 8 = true := by decide +kernel
/-- Rows 53632 to 53639. -/
theorem rows048 : run test 53632 8 = true := by decide +kernel
/-- Rows 53640 to 53647. -/
theorem rows049 : run test 53640 8 = true := by decide +kernel
/-- Rows 53648 to 53655. -/
theorem rows050 : run test 53648 8 = true := by decide +kernel
/-- Rows 53656 to 53663. -/
theorem rows051 : run test 53656 8 = true := by decide +kernel
/-- Rows 53664 to 53671. -/
theorem rows052 : run test 53664 8 = true := by decide +kernel
/-- Rows 53672 to 53679. -/
theorem rows053 : run test 53672 8 = true := by decide +kernel
/-- Rows 53680 to 53687. -/
theorem rows054 : run test 53680 8 = true := by decide +kernel
/-- Rows 53688 to 53695. -/
theorem rows055 : run test 53688 8 = true := by decide +kernel
/-- Rows 53696 to 53703. -/
theorem rows056 : run test 53696 8 = true := by decide +kernel
/-- Rows 53704 to 53711. -/
theorem rows057 : run test 53704 8 = true := by decide +kernel
/-- Rows 53712 to 53719. -/
theorem rows058 : run test 53712 8 = true := by decide +kernel
/-- Rows 53720 to 53727. -/
theorem rows059 : run test 53720 8 = true := by decide +kernel
/-- Rows 53728 to 53735. -/
theorem rows060 : run test 53728 8 = true := by decide +kernel
/-- Rows 53736 to 53743. -/
theorem rows061 : run test 53736 8 = true := by decide +kernel
/-- Rows 53744 to 53751. -/
theorem rows062 : run test 53744 8 = true := by decide +kernel
/-- Rows 53752 to 53759. -/
theorem rows063 : run test 53752 8 = true := by decide +kernel
/-- Rows 53760 to 53767. -/
theorem rows064 : run test 53760 8 = true := by decide +kernel
/-- Rows 53768 to 53775. -/
theorem rows065 : run test 53768 8 = true := by decide +kernel
/-- Rows 53776 to 53783. -/
theorem rows066 : run test 53776 8 = true := by decide +kernel
/-- Rows 53784 to 53791. -/
theorem rows067 : run test 53784 8 = true := by decide +kernel
/-- Rows 53792 to 53799. -/
theorem rows068 : run test 53792 8 = true := by decide +kernel
/-- Rows 53800 to 53807. -/
theorem rows069 : run test 53800 8 = true := by decide +kernel
/-- Rows 53808 to 53815. -/
theorem rows070 : run test 53808 8 = true := by decide +kernel
/-- Rows 53816 to 53823. -/
theorem rows071 : run test 53816 8 = true := by decide +kernel
/-- Rows 53824 to 53831. -/
theorem rows072 : run test 53824 8 = true := by decide +kernel
/-- Rows 53832 to 53839. -/
theorem rows073 : run test 53832 8 = true := by decide +kernel
/-- Rows 53840 to 53847. -/
theorem rows074 : run test 53840 8 = true := by decide +kernel
/-- Rows 53848 to 53855. -/
theorem rows075 : run test 53848 8 = true := by decide +kernel
/-- Rows 53856 to 53863. -/
theorem rows076 : run test 53856 8 = true := by decide +kernel
/-- Rows 53864 to 53871. -/
theorem rows077 : run test 53864 8 = true := by decide +kernel
/-- Rows 53872 to 53879. -/
theorem rows078 : run test 53872 8 = true := by decide +kernel
/-- Rows 53880 to 53887. -/
theorem rows079 : run test 53880 8 = true := by decide +kernel
/-- Rows 53888 to 53895. -/
theorem rows080 : run test 53888 8 = true := by decide +kernel
/-- Rows 53896 to 53903. -/
theorem rows081 : run test 53896 8 = true := by decide +kernel
/-- Rows 53904 to 53911. -/
theorem rows082 : run test 53904 8 = true := by decide +kernel
/-- Rows 53912 to 53919. -/
theorem rows083 : run test 53912 8 = true := by decide +kernel
/-- Rows 53920 to 53927. -/
theorem rows084 : run test 53920 8 = true := by decide +kernel
/-- Rows 53928 to 53935. -/
theorem rows085 : run test 53928 8 = true := by decide +kernel
/-- Rows 53936 to 53943. -/
theorem rows086 : run test 53936 8 = true := by decide +kernel
/-- Rows 53944 to 53951. -/
theorem rows087 : run test 53944 8 = true := by decide +kernel
/-- Rows 53952 to 53959. -/
theorem rows088 : run test 53952 8 = true := by decide +kernel
/-- Rows 53960 to 53967. -/
theorem rows089 : run test 53960 8 = true := by decide +kernel
/-- Rows 53968 to 53975. -/
theorem rows090 : run test 53968 8 = true := by decide +kernel
/-- Rows 53976 to 53983. -/
theorem rows091 : run test 53976 8 = true := by decide +kernel
/-- Rows 53984 to 53991. -/
theorem rows092 : run test 53984 8 = true := by decide +kernel
/-- Rows 53992 to 53999. -/
theorem rows093 : run test 53992 8 = true := by decide +kernel
/-- Rows 54000 to 54007. -/
theorem rows094 : run test 54000 8 = true := by decide +kernel
/-- Rows 54008 to 54015. -/
theorem rows095 : run test 54008 8 = true := by decide +kernel
/-- Rows 54016 to 54023. -/
theorem rows096 : run test 54016 8 = true := by decide +kernel
/-- Rows 54024 to 54031. -/
theorem rows097 : run test 54024 8 = true := by decide +kernel
/-- Rows 54032 to 54039. -/
theorem rows098 : run test 54032 8 = true := by decide +kernel
/-- Rows 54040 to 54047. -/
theorem rows099 : run test 54040 8 = true := by decide +kernel
/-- Rows 54048 to 54055. -/
theorem rows100 : run test 54048 8 = true := by decide +kernel
/-- Rows 54056 to 54063. -/
theorem rows101 : run test 54056 8 = true := by decide +kernel
/-- Rows 54064 to 54071. -/
theorem rows102 : run test 54064 8 = true := by decide +kernel
/-- Rows 54072 to 54079. -/
theorem rows103 : run test 54072 8 = true := by decide +kernel
/-- Rows 54080 to 54087. -/
theorem rows104 : run test 54080 8 = true := by decide +kernel
/-- Rows 54088 to 54095. -/
theorem rows105 : run test 54088 8 = true := by decide +kernel
/-- Rows 54096 to 54103. -/
theorem rows106 : run test 54096 8 = true := by decide +kernel
/-- Rows 54104 to 54111. -/
theorem rows107 : run test 54104 8 = true := by decide +kernel
/-- Rows 54112 to 54119. -/
theorem rows108 : run test 54112 8 = true := by decide +kernel
/-- Rows 54120 to 54127. -/
theorem rows109 : run test 54120 8 = true := by decide +kernel
/-- Rows 54128 to 54135. -/
theorem rows110 : run test 54128 8 = true := by decide +kernel
/-- Rows 54136 to 54143. -/
theorem rows111 : run test 54136 8 = true := by decide +kernel
/-- Rows 54144 to 54151. -/
theorem rows112 : run test 54144 8 = true := by decide +kernel
/-- Rows 54152 to 54159. -/
theorem rows113 : run test 54152 8 = true := by decide +kernel
/-- Rows 54160 to 54167. -/
theorem rows114 : run test 54160 8 = true := by decide +kernel
/-- Rows 54168 to 54175. -/
theorem rows115 : run test 54168 8 = true := by decide +kernel
/-- Rows 54176 to 54183. -/
theorem rows116 : run test 54176 8 = true := by decide +kernel
/-- Rows 54184 to 54191. -/
theorem rows117 : run test 54184 8 = true := by decide +kernel
/-- Rows 54192 to 54199. -/
theorem rows118 : run test 54192 8 = true := by decide +kernel
/-- Rows 54200 to 54207. -/
theorem rows119 : run test 54200 8 = true := by decide +kernel
/-- Rows 54208 to 54215. -/
theorem rows120 : run test 54208 8 = true := by decide +kernel
/-- Rows 54216 to 54223. -/
theorem rows121 : run test 54216 8 = true := by decide +kernel
/-- Rows 54224 to 54231. -/
theorem rows122 : run test 54224 8 = true := by decide +kernel
/-- Rows 54232 to 54239. -/
theorem rows123 : run test 54232 8 = true := by decide +kernel
/-- Rows 54240 to 54247. -/
theorem rows124 : run test 54240 8 = true := by decide +kernel
/-- Rows 54248 to 54255. -/
theorem rows125 : run test 54248 8 = true := by decide +kernel
/-- Rows 54256 to 54263. -/
theorem rows126 : run test 54256 8 = true := by decide +kernel
/-- Rows 54264 to 54271. -/
theorem rows127 : run test 54264 8 = true := by decide +kernel

/-- Rows 53248 to 53375 pass. -/
theorem upto0016 : Upto test 53248 128 :=
  Upto.nil (p := test) (a := 53248) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 53248 to 53503 pass. -/
theorem upto0032 : Upto test 53248 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 53248 to 53631 pass. -/
theorem upto0048 : Upto test 53248 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 53248 to 53759 pass. -/
theorem upto0064 : Upto test 53248 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 53248 to 53887 pass. -/
theorem upto0080 : Upto test 53248 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 53248 to 54015 pass. -/
theorem upto0096 : Upto test 53248 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 53248 to 54143 pass. -/
theorem upto0112 : Upto test 53248 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 53248 to 54271 pass. -/
theorem rows : Upto test 53248 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part052
