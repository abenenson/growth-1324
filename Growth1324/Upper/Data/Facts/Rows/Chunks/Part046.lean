import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part034

/-! Rows 47104 to 48127 of the row test, window 46 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part046` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part046
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[17,18,19,20,21,22,23,24,58,59,183,184,185,186,187],[46],[2,3,7,22,
    23],[561,562,563,570,571,572,573,574,575,576,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,
    600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,626,627,628,
    629,630,631,632,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,
    658,659,660,661,662,663,675,676,677,678,679,680,681,688,689,690,691,692,693,694,695,702,703,704,705,706,707,708,
    709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,
    737,738,739,740,741,742,743,744,745,746,747,748,749,750,753,754,755,756,757,758,759,760,761,762,763,764,765,766,
    767,768,769,770,771,772,773,774,775,1876,1877,1878,1879,1880,1881,1882,1883,1884,1885,1886,1887,1888,1889,1890,
    1891,1892,1893,1894,1895,1896,1897,1898,1899,1900,1901,1902,1903,1904,1905,1906,1907,1908,1909,1910,1911,1912,
    1913,1914,1915,1916,2685,2686,2687,2688,2689,2690,2691,2692,2693,2694,2695,2696,2697,2698,2699,2700,2701],[7,23],
    [200,201,202,203],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 24 (.fork 20 (.fork 18 (.fork 17 (.one 17 Edges.chunk00017) (.one 18
    Edges.chunk00018)) (.fork 19 (.one 19 Edges.chunk00019) (.one 20 Edges.chunk00020))) (.fork 22 (.fork 21 (.one 21
    Edges.chunk00021) (.one 22 Edges.chunk00022)) (.fork 23 (.one 23 Edges.chunk00023) (.one 24 Edges.chunk00024))))
    (.fork 184 (.fork 59 (.fork 58 (.one 58 Edges.chunk00058) (.one 59 Edges.chunk00059)) (.fork 183 (.one 183
    Edges.chunk00183) (.one 184 Edges.chunk00184))) (.fork 186 (.fork 185 (.one 185 Edges.chunk00185) (.one 186
    Edges.chunk00186)) (.one 187 Edges.chunk00187))))
  gauge := ChunkTree.get (.one 46 Gauges.chunk00046)
  start := ChunkTree.get (.fork 7 (.fork 3 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 3
    OutputStarts.chunk00003)) (.one 7 OutputStarts.chunk00007)) (.fork 22 (.one 22 OutputStarts.chunk00022) (.one 23
    OutputStarts.chunk00023)))
  out := ChunkTree.get (.fork 714 (.fork 632 (.fork 602 (.fork 587 (.fork 574 (.fork 570 (.fork 562 (.fork 561
    (.one 561 Outputs.chunk00561) (.one 562 Outputs.chunk00562)) (.fork 563 (.one 563 Outputs.chunk00563) (.one 570
    Outputs.chunk00570))) (.fork 572 (.fork 571 (.one 571 Outputs.chunk00571) (.one 572 Outputs.chunk00572))
    (.fork 573 (.one 573 Outputs.chunk00573) (.one 574 Outputs.chunk00574)))) (.fork 584 (.fork 576 (.fork 575
    (.one 575 Outputs.chunk00575) (.one 576 Outputs.chunk00576)) (.fork 583 (.one 583 Outputs.chunk00583) (.one 584
    Outputs.chunk00584))) (.fork 586 (.fork 585 (.one 585 Outputs.chunk00585) (.one 586 Outputs.chunk00586))
    (.one 587 Outputs.chunk00587)))) (.fork 595 (.fork 591 (.fork 589 (.fork 588 (.one 588 Outputs.chunk00588)
    (.one 589 Outputs.chunk00589)) (.fork 590 (.one 590 Outputs.chunk00590) (.one 591 Outputs.chunk00591)))
    (.fork 593 (.fork 592 (.one 592 Outputs.chunk00592) (.one 593 Outputs.chunk00593)) (.fork 594 (.one 594
    Outputs.chunk00594) (.one 595 Outputs.chunk00595)))) (.fork 599 (.fork 597 (.fork 596 (.one 596
    Outputs.chunk00596) (.one 597 Outputs.chunk00597)) (.fork 598 (.one 598 Outputs.chunk00598) (.one 599
    Outputs.chunk00599))) (.fork 601 (.fork 600 (.one 600 Outputs.chunk00600) (.one 601 Outputs.chunk00601))
    (.one 602 Outputs.chunk00602))))) (.fork 617 (.fork 610 (.fork 606 (.fork 604 (.fork 603 (.one 603
    Outputs.chunk00603) (.one 604 Outputs.chunk00604)) (.fork 605 (.one 605 Outputs.chunk00605) (.one 606
    Outputs.chunk00606))) (.fork 608 (.fork 607 (.one 607 Outputs.chunk00607) (.one 608 Outputs.chunk00608))
    (.fork 609 (.one 609 Outputs.chunk00609) (.one 610 Outputs.chunk00610)))) (.fork 614 (.fork 612 (.fork 611
    (.one 611 Outputs.chunk00611) (.one 612 Outputs.chunk00612)) (.fork 613 (.one 613 Outputs.chunk00613) (.one 614
    Outputs.chunk00614))) (.fork 616 (.fork 615 (.one 615 Outputs.chunk00615) (.one 616 Outputs.chunk00616))
    (.one 617 Outputs.chunk00617)))) (.fork 624 (.fork 621 (.fork 619 (.fork 618 (.one 618 Outputs.chunk00618)
    (.one 619 Outputs.chunk00619)) (.fork 620 (.one 620 Outputs.chunk00620) (.one 621 Outputs.chunk00621)))
    (.fork 623 (.fork 622 (.one 622 Outputs.chunk00622) (.one 623 Outputs.chunk00623)) (.one 624
    Outputs.chunk00624))) (.fork 629 (.fork 627 (.fork 626 (.one 626 Outputs.chunk00626) (.one 627
    Outputs.chunk00627)) (.fork 628 (.one 628 Outputs.chunk00628) (.one 629 Outputs.chunk00629))) (.fork 631
    (.fork 630 (.one 630 Outputs.chunk00630) (.one 631 Outputs.chunk00631)) (.one 632 Outputs.chunk00632))))))
    (.fork 662 (.fork 648 (.fork 641 (.fork 637 (.fork 635 (.fork 634 (.one 634 Outputs.chunk00634) (.one 635
    Outputs.chunk00635)) (.fork 636 (.one 636 Outputs.chunk00636) (.one 637 Outputs.chunk00637))) (.fork 639
    (.fork 638 (.one 638 Outputs.chunk00638) (.one 639 Outputs.chunk00639)) (.fork 640 (.one 640 Outputs.chunk00640)
    (.one 641 Outputs.chunk00641)))) (.fork 645 (.fork 643 (.fork 642 (.one 642 Outputs.chunk00642) (.one 643
    Outputs.chunk00643)) (.fork 644 (.one 644 Outputs.chunk00644) (.one 645 Outputs.chunk00645))) (.fork 647
    (.fork 646 (.one 646 Outputs.chunk00646) (.one 647 Outputs.chunk00647)) (.one 648 Outputs.chunk00648))))
    (.fork 655 (.fork 652 (.fork 650 (.fork 649 (.one 649 Outputs.chunk00649) (.one 650 Outputs.chunk00650))
    (.fork 651 (.one 651 Outputs.chunk00651) (.one 652 Outputs.chunk00652))) (.fork 654 (.fork 653 (.one 653
    Outputs.chunk00653) (.one 654 Outputs.chunk00654)) (.one 655 Outputs.chunk00655))) (.fork 659 (.fork 657
    (.fork 656 (.one 656 Outputs.chunk00656) (.one 657 Outputs.chunk00657)) (.fork 658 (.one 658 Outputs.chunk00658)
    (.one 659 Outputs.chunk00659))) (.fork 661 (.fork 660 (.one 660 Outputs.chunk00660) (.one 661
    Outputs.chunk00661)) (.one 662 Outputs.chunk00662))))) (.fork 694 (.fork 681 (.fork 677 (.fork 675 (.fork 663
    (.one 663 Outputs.chunk00663) (.one 675 Outputs.chunk00675)) (.fork 676 (.one 676 Outputs.chunk00676) (.one 677
    Outputs.chunk00677))) (.fork 679 (.fork 678 (.one 678 Outputs.chunk00678) (.one 679 Outputs.chunk00679))
    (.fork 680 (.one 680 Outputs.chunk00680) (.one 681 Outputs.chunk00681)))) (.fork 691 (.fork 689 (.fork 688
    (.one 688 Outputs.chunk00688) (.one 689 Outputs.chunk00689)) (.fork 690 (.one 690 Outputs.chunk00690) (.one 691
    Outputs.chunk00691))) (.fork 693 (.fork 692 (.one 692 Outputs.chunk00692) (.one 693 Outputs.chunk00693))
    (.one 694 Outputs.chunk00694)))) (.fork 707 (.fork 704 (.fork 702 (.fork 695 (.one 695 Outputs.chunk00695)
    (.one 702 Outputs.chunk00702)) (.fork 703 (.one 703 Outputs.chunk00703) (.one 704 Outputs.chunk00704)))
    (.fork 706 (.fork 705 (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)) (.one 707
    Outputs.chunk00707))) (.fork 711 (.fork 709 (.fork 708 (.one 708 Outputs.chunk00708) (.one 709
    Outputs.chunk00709)) (.fork 710 (.one 710 Outputs.chunk00710) (.one 711 Outputs.chunk00711))) (.fork 713
    (.fork 712 (.one 712 Outputs.chunk00712) (.one 713 Outputs.chunk00713)) (.one 714 Outputs.chunk00714)))))))
    (.fork 775 (.fork 744 (.fork 729 (.fork 722 (.fork 718 (.fork 716 (.fork 715 (.one 715 Outputs.chunk00715)
    (.one 716 Outputs.chunk00716)) (.fork 717 (.one 717 Outputs.chunk00717) (.one 718 Outputs.chunk00718)))
    (.fork 720 (.fork 719 (.one 719 Outputs.chunk00719) (.one 720 Outputs.chunk00720)) (.fork 721 (.one 721
    Outputs.chunk00721) (.one 722 Outputs.chunk00722)))) (.fork 726 (.fork 724 (.fork 723 (.one 723
    Outputs.chunk00723) (.one 724 Outputs.chunk00724)) (.fork 725 (.one 725 Outputs.chunk00725) (.one 726
    Outputs.chunk00726))) (.fork 728 (.fork 727 (.one 727 Outputs.chunk00727) (.one 728 Outputs.chunk00728))
    (.one 729 Outputs.chunk00729)))) (.fork 737 (.fork 733 (.fork 731 (.fork 730 (.one 730 Outputs.chunk00730)
    (.one 731 Outputs.chunk00731)) (.fork 732 (.one 732 Outputs.chunk00732) (.one 733 Outputs.chunk00733)))
    (.fork 735 (.fork 734 (.one 734 Outputs.chunk00734) (.one 735 Outputs.chunk00735)) (.fork 736 (.one 736
    Outputs.chunk00736) (.one 737 Outputs.chunk00737)))) (.fork 741 (.fork 739 (.fork 738 (.one 738
    Outputs.chunk00738) (.one 739 Outputs.chunk00739)) (.fork 740 (.one 740 Outputs.chunk00740) (.one 741
    Outputs.chunk00741))) (.fork 743 (.fork 742 (.one 742 Outputs.chunk00742) (.one 743 Outputs.chunk00743))
    (.one 744 Outputs.chunk00744))))) (.fork 761 (.fork 754 (.fork 748 (.fork 746 (.fork 745 (.one 745
    Outputs.chunk00745) (.one 746 Outputs.chunk00746)) (.fork 747 (.one 747 Outputs.chunk00747) (.one 748
    Outputs.chunk00748))) (.fork 750 (.fork 749 (.one 749 Outputs.chunk00749) (.one 750 Outputs.chunk00750))
    (.fork 753 (.one 753 Outputs.chunk00753) (.one 754 Outputs.chunk00754)))) (.fork 758 (.fork 756 (.fork 755
    (.one 755 Outputs.chunk00755) (.one 756 Outputs.chunk00756)) (.fork 757 (.one 757 Outputs.chunk00757) (.one 758
    Outputs.chunk00758))) (.fork 760 (.fork 759 (.one 759 Outputs.chunk00759) (.one 760 Outputs.chunk00760))
    (.one 761 Outputs.chunk00761)))) (.fork 768 (.fork 765 (.fork 763 (.fork 762 (.one 762 Outputs.chunk00762)
    (.one 763 Outputs.chunk00763)) (.fork 764 (.one 764 Outputs.chunk00764) (.one 765 Outputs.chunk00765)))
    (.fork 767 (.fork 766 (.one 766 Outputs.chunk00766) (.one 767 Outputs.chunk00767)) (.one 768
    Outputs.chunk00768))) (.fork 772 (.fork 770 (.fork 769 (.one 769 Outputs.chunk00769) (.one 770
    Outputs.chunk00770)) (.fork 771 (.one 771 Outputs.chunk00771) (.one 772 Outputs.chunk00772))) (.fork 774
    (.fork 773 (.one 773 Outputs.chunk00773) (.one 774 Outputs.chunk00774)) (.one 775 Outputs.chunk00775))))))
    (.fork 1904 (.fork 1890 (.fork 1883 (.fork 1879 (.fork 1877 (.fork 1876 (.one 1876 Outputs.chunk01876) (.one 1877
    Outputs.chunk01877)) (.fork 1878 (.one 1878 Outputs.chunk01878) (.one 1879 Outputs.chunk01879))) (.fork 1881
    (.fork 1880 (.one 1880 Outputs.chunk01880) (.one 1881 Outputs.chunk01881)) (.fork 1882 (.one 1882
    Outputs.chunk01882) (.one 1883 Outputs.chunk01883)))) (.fork 1887 (.fork 1885 (.fork 1884 (.one 1884
    Outputs.chunk01884) (.one 1885 Outputs.chunk01885)) (.fork 1886 (.one 1886 Outputs.chunk01886) (.one 1887
    Outputs.chunk01887))) (.fork 1889 (.fork 1888 (.one 1888 Outputs.chunk01888) (.one 1889 Outputs.chunk01889))
    (.one 1890 Outputs.chunk01890)))) (.fork 1897 (.fork 1894 (.fork 1892 (.fork 1891 (.one 1891 Outputs.chunk01891)
    (.one 1892 Outputs.chunk01892)) (.fork 1893 (.one 1893 Outputs.chunk01893) (.one 1894 Outputs.chunk01894)))
    (.fork 1896 (.fork 1895 (.one 1895 Outputs.chunk01895) (.one 1896 Outputs.chunk01896)) (.one 1897
    Outputs.chunk01897))) (.fork 1901 (.fork 1899 (.fork 1898 (.one 1898 Outputs.chunk01898) (.one 1899
    Outputs.chunk01899)) (.fork 1900 (.one 1900 Outputs.chunk01900) (.one 1901 Outputs.chunk01901))) (.fork 1903
    (.fork 1902 (.one 1902 Outputs.chunk01902) (.one 1903 Outputs.chunk01903)) (.one 1904 Outputs.chunk01904)))))
    (.fork 2687 (.fork 1912 (.fork 1908 (.fork 1906 (.fork 1905 (.one 1905 Outputs.chunk01905) (.one 1906
    Outputs.chunk01906)) (.fork 1907 (.one 1907 Outputs.chunk01907) (.one 1908 Outputs.chunk01908))) (.fork 1910
    (.fork 1909 (.one 1909 Outputs.chunk01909) (.one 1910 Outputs.chunk01910)) (.fork 1911 (.one 1911
    Outputs.chunk01911) (.one 1912 Outputs.chunk01912)))) (.fork 1916 (.fork 1914 (.fork 1913 (.one 1913
    Outputs.chunk01913) (.one 1914 Outputs.chunk01914)) (.fork 1915 (.one 1915 Outputs.chunk01915) (.one 1916
    Outputs.chunk01916))) (.fork 2686 (.fork 2685 (.one 2685 Outputs.chunk02685) (.one 2686 Outputs.chunk02686))
    (.one 2687 Outputs.chunk02687)))) (.fork 2694 (.fork 2691 (.fork 2689 (.fork 2688 (.one 2688 Outputs.chunk02688)
    (.one 2689 Outputs.chunk02689)) (.fork 2690 (.one 2690 Outputs.chunk02690) (.one 2691 Outputs.chunk02691)))
    (.fork 2693 (.fork 2692 (.one 2692 Outputs.chunk02692) (.one 2693 Outputs.chunk02693)) (.one 2694
    Outputs.chunk02694))) (.fork 2698 (.fork 2696 (.fork 2695 (.one 2695 Outputs.chunk02695) (.one 2696
    Outputs.chunk02696)) (.fork 2697 (.one 2697 Outputs.chunk02697) (.one 2698 Outputs.chunk02698))) (.fork 2700
    (.fork 2699 (.one 2699 Outputs.chunk02699) (.one 2700 Outputs.chunk02700)) (.one 2701 Outputs.chunk02701))))))))
  cstart := ChunkTree.get (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 23 CopyStarts.chunk00023))
  copy := ChunkTree.get (.fork 201 (.fork 200 (.one 200 Copies.chunk00200) (.one 201 Copies.chunk00201)) (.fork 202
    (.one 202 Copies.chunk00202) (.one 203 Copies.chunk00203)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 47104 to 47111. -/
theorem rows000 : run test 47104 8 = true := by decide +kernel
/-- Rows 47112 to 47119. -/
theorem rows001 : run test 47112 8 = true := by decide +kernel
/-- Rows 47120 to 47127. -/
theorem rows002 : run test 47120 8 = true := by decide +kernel
/-- Rows 47128 to 47135. -/
theorem rows003 : run test 47128 8 = true := by decide +kernel
/-- Rows 47136 to 47143. -/
theorem rows004 : run test 47136 8 = true := by decide +kernel
/-- Rows 47144 to 47151. -/
theorem rows005 : run test 47144 8 = true := by decide +kernel
/-- Rows 47152 to 47159. -/
theorem rows006 : run test 47152 8 = true := by decide +kernel
/-- Rows 47160 to 47167. -/
theorem rows007 : run test 47160 8 = true := by decide +kernel
/-- Rows 47168 to 47175. -/
theorem rows008 : run test 47168 8 = true := by decide +kernel
/-- Rows 47176 to 47183. -/
theorem rows009 : run test 47176 8 = true := by decide +kernel
/-- Rows 47184 to 47191. -/
theorem rows010 : run test 47184 8 = true := by decide +kernel
/-- Rows 47192 to 47199. -/
theorem rows011 : run test 47192 8 = true := by decide +kernel
/-- Rows 47200 to 47207. -/
theorem rows012 : run test 47200 8 = true := by decide +kernel
/-- Rows 47208 to 47215. -/
theorem rows013 : run test 47208 8 = true := by decide +kernel
/-- Rows 47216 to 47223. -/
theorem rows014 : run test 47216 8 = true := by decide +kernel
/-- Rows 47224 to 47231. -/
theorem rows015 : run test 47224 8 = true := by decide +kernel
/-- Rows 47232 to 47239. -/
theorem rows016 : run test 47232 8 = true := by decide +kernel
/-- Rows 47240 to 47247. -/
theorem rows017 : run test 47240 8 = true := by decide +kernel
/-- Rows 47248 to 47255. -/
theorem rows018 : run test 47248 8 = true := by decide +kernel
/-- Rows 47256 to 47263. -/
theorem rows019 : run test 47256 8 = true := by decide +kernel
/-- Rows 47264 to 47271. -/
theorem rows020 : run test 47264 8 = true := by decide +kernel
/-- Rows 47272 to 47279. -/
theorem rows021 : run test 47272 8 = true := by decide +kernel
/-- Rows 47280 to 47287. -/
theorem rows022 : run test 47280 8 = true := by decide +kernel
/-- Rows 47288 to 47295. -/
theorem rows023 : run test 47288 8 = true := by decide +kernel
/-- Rows 47296 to 47303. -/
theorem rows024 : run test 47296 8 = true := by decide +kernel
/-- Rows 47304 to 47311. -/
theorem rows025 : run test 47304 8 = true := by decide +kernel
/-- Rows 47312 to 47319. -/
theorem rows026 : run test 47312 8 = true := by decide +kernel
/-- Rows 47320 to 47327. -/
theorem rows027 : run test 47320 8 = true := by decide +kernel
/-- Rows 47328 to 47335. -/
theorem rows028 : run test 47328 8 = true := by decide +kernel
/-- Rows 47336 to 47343. -/
theorem rows029 : run test 47336 8 = true := by decide +kernel
/-- Rows 47344 to 47351. -/
theorem rows030 : run test 47344 8 = true := by decide +kernel
/-- Rows 47352 to 47359. -/
theorem rows031 : run test 47352 8 = true := by decide +kernel
/-- Rows 47360 to 47367. -/
theorem rows032 : run test 47360 8 = true := by decide +kernel
/-- Rows 47368 to 47375. -/
theorem rows033 : run test 47368 8 = true := by decide +kernel
/-- Rows 47376 to 47383. -/
theorem rows034 : run test 47376 8 = true := by decide +kernel
/-- Rows 47384 to 47391. -/
theorem rows035 : run test 47384 8 = true := by decide +kernel
/-- Rows 47392 to 47399. -/
theorem rows036 : run test 47392 8 = true := by decide +kernel
/-- Rows 47400 to 47407. -/
theorem rows037 : run test 47400 8 = true := by decide +kernel
/-- Rows 47408 to 47415. -/
theorem rows038 : run test 47408 8 = true := by decide +kernel
/-- Rows 47416 to 47423. -/
theorem rows039 : run test 47416 8 = true := by decide +kernel
/-- Rows 47424 to 47431. -/
theorem rows040 : run test 47424 8 = true := by decide +kernel
/-- Rows 47432 to 47439. -/
theorem rows041 : run test 47432 8 = true := by decide +kernel
/-- Rows 47440 to 47447. -/
theorem rows042 : run test 47440 8 = true := by decide +kernel
/-- Rows 47448 to 47455. -/
theorem rows043 : run test 47448 8 = true := by decide +kernel
/-- Rows 47456 to 47463. -/
theorem rows044 : run test 47456 8 = true := by decide +kernel
/-- Rows 47464 to 47471. -/
theorem rows045 : run test 47464 8 = true := by decide +kernel
/-- Rows 47472 to 47479. -/
theorem rows046 : run test 47472 8 = true := by decide +kernel
/-- Rows 47480 to 47487. -/
theorem rows047 : run test 47480 8 = true := by decide +kernel
/-- Rows 47488 to 47495. -/
theorem rows048 : run test 47488 8 = true := by decide +kernel
/-- Rows 47496 to 47503. -/
theorem rows049 : run test 47496 8 = true := by decide +kernel
/-- Rows 47504 to 47511. -/
theorem rows050 : run test 47504 8 = true := by decide +kernel
/-- Rows 47512 to 47519. -/
theorem rows051 : run test 47512 8 = true := by decide +kernel
/-- Rows 47520 to 47527. -/
theorem rows052 : run test 47520 8 = true := by decide +kernel
/-- Rows 47528 to 47535. -/
theorem rows053 : run test 47528 8 = true := by decide +kernel
/-- Rows 47536 to 47543. -/
theorem rows054 : run test 47536 8 = true := by decide +kernel
/-- Rows 47544 to 47551. -/
theorem rows055 : run test 47544 8 = true := by decide +kernel
/-- Rows 47552 to 47559. -/
theorem rows056 : run test 47552 8 = true := by decide +kernel
/-- Rows 47560 to 47567. -/
theorem rows057 : run test 47560 8 = true := by decide +kernel
/-- Rows 47568 to 47575. -/
theorem rows058 : run test 47568 8 = true := by decide +kernel
/-- Rows 47576 to 47583. -/
theorem rows059 : run test 47576 8 = true := by decide +kernel
/-- Rows 47584 to 47591. -/
theorem rows060 : run test 47584 8 = true := by decide +kernel
/-- Rows 47592 to 47599. -/
theorem rows061 : run test 47592 8 = true := by decide +kernel
/-- Rows 47600 to 47607. -/
theorem rows062 : run test 47600 8 = true := by decide +kernel
/-- Rows 47608 to 47615. -/
theorem rows063 : run test 47608 8 = true := by decide +kernel
/-- Rows 47616 to 47623. -/
theorem rows064 : run test 47616 8 = true := by decide +kernel
/-- Rows 47624 to 47631. -/
theorem rows065 : run test 47624 8 = true := by decide +kernel
/-- Rows 47632 to 47639. -/
theorem rows066 : run test 47632 8 = true := by decide +kernel
/-- Rows 47640 to 47647. -/
theorem rows067 : run test 47640 8 = true := by decide +kernel
/-- Rows 47648 to 47655. -/
theorem rows068 : run test 47648 8 = true := by decide +kernel
/-- Rows 47656 to 47663. -/
theorem rows069 : run test 47656 8 = true := by decide +kernel
/-- Rows 47664 to 47671. -/
theorem rows070 : run test 47664 8 = true := by decide +kernel
/-- Rows 47672 to 47679. -/
theorem rows071 : run test 47672 8 = true := by decide +kernel
/-- Rows 47680 to 47687. -/
theorem rows072 : run test 47680 8 = true := by decide +kernel
/-- Rows 47688 to 47695. -/
theorem rows073 : run test 47688 8 = true := by decide +kernel
/-- Rows 47696 to 47703. -/
theorem rows074 : run test 47696 8 = true := by decide +kernel
/-- Rows 47704 to 47711. -/
theorem rows075 : run test 47704 8 = true := by decide +kernel
/-- Rows 47712 to 47719. -/
theorem rows076 : run test 47712 8 = true := by decide +kernel
/-- Rows 47720 to 47727. -/
theorem rows077 : run test 47720 8 = true := by decide +kernel
/-- Rows 47728 to 47735. -/
theorem rows078 : run test 47728 8 = true := by decide +kernel
/-- Rows 47736 to 47743. -/
theorem rows079 : run test 47736 8 = true := by decide +kernel
/-- Rows 47744 to 47751. -/
theorem rows080 : run test 47744 8 = true := by decide +kernel
/-- Rows 47752 to 47759. -/
theorem rows081 : run test 47752 8 = true := by decide +kernel
/-- Rows 47760 to 47767. -/
theorem rows082 : run test 47760 8 = true := by decide +kernel
/-- Rows 47768 to 47775. -/
theorem rows083 : run test 47768 8 = true := by decide +kernel
/-- Rows 47776 to 47783. -/
theorem rows084 : run test 47776 8 = true := by decide +kernel
/-- Rows 47784 to 47791. -/
theorem rows085 : run test 47784 8 = true := by decide +kernel
/-- Rows 47792 to 47799. -/
theorem rows086 : run test 47792 8 = true := by decide +kernel
/-- Rows 47800 to 47807. -/
theorem rows087 : run test 47800 8 = true := by decide +kernel
/-- Rows 47808 to 47815. -/
theorem rows088 : run test 47808 8 = true := by decide +kernel
/-- Rows 47816 to 47823. -/
theorem rows089 : run test 47816 8 = true := by decide +kernel
/-- Rows 47824 to 47831. -/
theorem rows090 : run test 47824 8 = true := by decide +kernel
/-- Rows 47832 to 47839. -/
theorem rows091 : run test 47832 8 = true := by decide +kernel
/-- Rows 47840 to 47847. -/
theorem rows092 : run test 47840 8 = true := by decide +kernel
/-- Rows 47848 to 47855. -/
theorem rows093 : run test 47848 8 = true := by decide +kernel
/-- Rows 47856 to 47863. -/
theorem rows094 : run test 47856 8 = true := by decide +kernel
/-- Rows 47864 to 47871. -/
theorem rows095 : run test 47864 8 = true := by decide +kernel
/-- Rows 47872 to 47879. -/
theorem rows096 : run test 47872 8 = true := by decide +kernel
/-- Rows 47880 to 47887. -/
theorem rows097 : run test 47880 8 = true := by decide +kernel
/-- Rows 47888 to 47895. -/
theorem rows098 : run test 47888 8 = true := by decide +kernel
/-- Rows 47896 to 47903. -/
theorem rows099 : run test 47896 8 = true := by decide +kernel
/-- Rows 47904 to 47911. -/
theorem rows100 : run test 47904 8 = true := by decide +kernel
/-- Rows 47912 to 47919. -/
theorem rows101 : run test 47912 8 = true := by decide +kernel
/-- Rows 47920 to 47927. -/
theorem rows102 : run test 47920 8 = true := by decide +kernel
/-- Rows 47928 to 47935. -/
theorem rows103 : run test 47928 8 = true := by decide +kernel
/-- Rows 47936 to 47943. -/
theorem rows104 : run test 47936 8 = true := by decide +kernel
/-- Rows 47944 to 47951. -/
theorem rows105 : run test 47944 8 = true := by decide +kernel
/-- Rows 47952 to 47959. -/
theorem rows106 : run test 47952 8 = true := by decide +kernel
/-- Rows 47960 to 47967. -/
theorem rows107 : run test 47960 8 = true := by decide +kernel
/-- Rows 47968 to 47975. -/
theorem rows108 : run test 47968 8 = true := by decide +kernel
/-- Rows 47976 to 47983. -/
theorem rows109 : run test 47976 8 = true := by decide +kernel
/-- Rows 47984 to 47991. -/
theorem rows110 : run test 47984 8 = true := by decide +kernel
/-- Rows 47992 to 47999. -/
theorem rows111 : run test 47992 8 = true := by decide +kernel
/-- Rows 48000 to 48007. -/
theorem rows112 : run test 48000 8 = true := by decide +kernel
/-- Rows 48008 to 48015. -/
theorem rows113 : run test 48008 8 = true := by decide +kernel
/-- Rows 48016 to 48023. -/
theorem rows114 : run test 48016 8 = true := by decide +kernel
/-- Rows 48024 to 48031. -/
theorem rows115 : run test 48024 8 = true := by decide +kernel
/-- Rows 48032 to 48039. -/
theorem rows116 : run test 48032 8 = true := by decide +kernel
/-- Rows 48040 to 48047. -/
theorem rows117 : run test 48040 8 = true := by decide +kernel
/-- Rows 48048 to 48055. -/
theorem rows118 : run test 48048 8 = true := by decide +kernel
/-- Rows 48056 to 48063. -/
theorem rows119 : run test 48056 8 = true := by decide +kernel
/-- Rows 48064 to 48071. -/
theorem rows120 : run test 48064 8 = true := by decide +kernel
/-- Rows 48072 to 48079. -/
theorem rows121 : run test 48072 8 = true := by decide +kernel
/-- Rows 48080 to 48087. -/
theorem rows122 : run test 48080 8 = true := by decide +kernel
/-- Rows 48088 to 48095. -/
theorem rows123 : run test 48088 8 = true := by decide +kernel
/-- Rows 48096 to 48103. -/
theorem rows124 : run test 48096 8 = true := by decide +kernel
/-- Rows 48104 to 48111. -/
theorem rows125 : run test 48104 8 = true := by decide +kernel
/-- Rows 48112 to 48119. -/
theorem rows126 : run test 48112 8 = true := by decide +kernel
/-- Rows 48120 to 48127. -/
theorem rows127 : run test 48120 8 = true := by decide +kernel

/-- Rows 47104 to 47231 pass. -/
theorem upto0016 : Upto test 47104 128 :=
  Upto.nil (p := test) (a := 47104) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 47104 to 47359 pass. -/
theorem upto0032 : Upto test 47104 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 47104 to 47487 pass. -/
theorem upto0048 : Upto test 47104 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 47104 to 47615 pass. -/
theorem upto0064 : Upto test 47104 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 47104 to 47743 pass. -/
theorem upto0080 : Upto test 47104 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 47104 to 47871 pass. -/
theorem upto0096 : Upto test 47104 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 47104 to 47999 pass. -/
theorem upto0112 : Upto test 47104 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 47104 to 48127 pass. -/
theorem rows : Upto test 47104 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part046
