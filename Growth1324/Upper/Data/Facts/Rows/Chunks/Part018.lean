import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part028

/-! Rows 18432 to 19455 of the row test, window 18 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part018` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part018
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[18,19,20,21,22,23,71,72,73,74,75],[18],[2,8,9],[588,589,590,591,592,
    593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,
    621,622,623,624,625,626,627,628,629,630,631,632,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,
    650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,
    678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,
    706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,
    734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,2237,
    2238,2239,2240,2241,2242,2243,2244,2245,2246,2247,2248,2249,2250,2251,2252,2253],[2,9],[176,177,178],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 23 (.fork 20 (.fork 19 (.fork 18 (.one 18 Edges.chunk00018) (.one 19
    Edges.chunk00019)) (.one 20 Edges.chunk00020)) (.fork 22 (.fork 21 (.one 21 Edges.chunk00021) (.one 22
    Edges.chunk00022)) (.one 23 Edges.chunk00023))) (.fork 73 (.fork 72 (.fork 71 (.one 71 Edges.chunk00071) (.one 72
    Edges.chunk00072)) (.one 73 Edges.chunk00073)) (.fork 74 (.one 74 Edges.chunk00074) (.one 75 Edges.chunk00075))))
  gauge := ChunkTree.get (.one 18 Gauges.chunk00018)
  start := ChunkTree.get (.fork 8 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 8 OutputStarts.chunk00008)) (.one 9
    OutputStarts.chunk00009))
  out := ChunkTree.get (.fork 683 (.fork 636 (.fork 611 (.fork 599 (.fork 593 (.fork 590 (.fork 589 (.fork 588
    (.one 588 Outputs.chunk00588) (.one 589 Outputs.chunk00589)) (.one 590 Outputs.chunk00590)) (.fork 592 (.fork 591
    (.one 591 Outputs.chunk00591) (.one 592 Outputs.chunk00592)) (.one 593 Outputs.chunk00593))) (.fork 596
    (.fork 595 (.fork 594 (.one 594 Outputs.chunk00594) (.one 595 Outputs.chunk00595)) (.one 596 Outputs.chunk00596))
    (.fork 598 (.fork 597 (.one 597 Outputs.chunk00597) (.one 598 Outputs.chunk00598)) (.one 599
    Outputs.chunk00599)))) (.fork 605 (.fork 602 (.fork 601 (.fork 600 (.one 600 Outputs.chunk00600) (.one 601
    Outputs.chunk00601)) (.one 602 Outputs.chunk00602)) (.fork 604 (.fork 603 (.one 603 Outputs.chunk00603) (.one 604
    Outputs.chunk00604)) (.one 605 Outputs.chunk00605))) (.fork 608 (.fork 607 (.fork 606 (.one 606
    Outputs.chunk00606) (.one 607 Outputs.chunk00607)) (.one 608 Outputs.chunk00608)) (.fork 610 (.fork 609 (.one 609
    Outputs.chunk00609) (.one 610 Outputs.chunk00610)) (.one 611 Outputs.chunk00611))))) (.fork 623 (.fork 617
    (.fork 614 (.fork 613 (.fork 612 (.one 612 Outputs.chunk00612) (.one 613 Outputs.chunk00613)) (.one 614
    Outputs.chunk00614)) (.fork 616 (.fork 615 (.one 615 Outputs.chunk00615) (.one 616 Outputs.chunk00616)) (.one 617
    Outputs.chunk00617))) (.fork 620 (.fork 619 (.fork 618 (.one 618 Outputs.chunk00618) (.one 619
    Outputs.chunk00619)) (.one 620 Outputs.chunk00620)) (.fork 622 (.fork 621 (.one 621 Outputs.chunk00621) (.one 622
    Outputs.chunk00622)) (.one 623 Outputs.chunk00623)))) (.fork 629 (.fork 626 (.fork 625 (.fork 624 (.one 624
    Outputs.chunk00624) (.one 625 Outputs.chunk00625)) (.one 626 Outputs.chunk00626)) (.fork 628 (.fork 627 (.one 627
    Outputs.chunk00627) (.one 628 Outputs.chunk00628)) (.one 629 Outputs.chunk00629))) (.fork 632 (.fork 631
    (.fork 630 (.one 630 Outputs.chunk00630) (.one 631 Outputs.chunk00631)) (.one 632 Outputs.chunk00632)) (.fork 635
    (.fork 634 (.one 634 Outputs.chunk00634) (.one 635 Outputs.chunk00635)) (.one 636 Outputs.chunk00636))))))
    (.fork 660 (.fork 648 (.fork 642 (.fork 639 (.fork 638 (.fork 637 (.one 637 Outputs.chunk00637) (.one 638
    Outputs.chunk00638)) (.one 639 Outputs.chunk00639)) (.fork 641 (.fork 640 (.one 640 Outputs.chunk00640) (.one 641
    Outputs.chunk00641)) (.one 642 Outputs.chunk00642))) (.fork 645 (.fork 644 (.fork 643 (.one 643
    Outputs.chunk00643) (.one 644 Outputs.chunk00644)) (.one 645 Outputs.chunk00645)) (.fork 647 (.fork 646 (.one 646
    Outputs.chunk00646) (.one 647 Outputs.chunk00647)) (.one 648 Outputs.chunk00648)))) (.fork 654 (.fork 651
    (.fork 650 (.fork 649 (.one 649 Outputs.chunk00649) (.one 650 Outputs.chunk00650)) (.one 651 Outputs.chunk00651))
    (.fork 653 (.fork 652 (.one 652 Outputs.chunk00652) (.one 653 Outputs.chunk00653)) (.one 654
    Outputs.chunk00654))) (.fork 657 (.fork 656 (.fork 655 (.one 655 Outputs.chunk00655) (.one 656
    Outputs.chunk00656)) (.one 657 Outputs.chunk00657)) (.fork 659 (.fork 658 (.one 658 Outputs.chunk00658) (.one 659
    Outputs.chunk00659)) (.one 660 Outputs.chunk00660))))) (.fork 672 (.fork 666 (.fork 663 (.fork 662 (.fork 661
    (.one 661 Outputs.chunk00661) (.one 662 Outputs.chunk00662)) (.one 663 Outputs.chunk00663)) (.fork 665 (.fork 664
    (.one 664 Outputs.chunk00664) (.one 665 Outputs.chunk00665)) (.one 666 Outputs.chunk00666))) (.fork 669
    (.fork 668 (.fork 667 (.one 667 Outputs.chunk00667) (.one 668 Outputs.chunk00668)) (.one 669 Outputs.chunk00669))
    (.fork 671 (.fork 670 (.one 670 Outputs.chunk00670) (.one 671 Outputs.chunk00671)) (.one 672
    Outputs.chunk00672)))) (.fork 678 (.fork 675 (.fork 674 (.fork 673 (.one 673 Outputs.chunk00673) (.one 674
    Outputs.chunk00674)) (.one 675 Outputs.chunk00675)) (.fork 677 (.fork 676 (.one 676 Outputs.chunk00676) (.one 677
    Outputs.chunk00677)) (.one 678 Outputs.chunk00678))) (.fork 681 (.fork 680 (.fork 679 (.one 679
    Outputs.chunk00679) (.one 680 Outputs.chunk00680)) (.one 681 Outputs.chunk00681)) (.fork 682 (.one 682
    Outputs.chunk00682) (.one 683 Outputs.chunk00683))))))) (.fork 730 (.fork 707 (.fork 695 (.fork 689 (.fork 686
    (.fork 685 (.fork 684 (.one 684 Outputs.chunk00684) (.one 685 Outputs.chunk00685)) (.one 686 Outputs.chunk00686))
    (.fork 688 (.fork 687 (.one 687 Outputs.chunk00687) (.one 688 Outputs.chunk00688)) (.one 689
    Outputs.chunk00689))) (.fork 692 (.fork 691 (.fork 690 (.one 690 Outputs.chunk00690) (.one 691
    Outputs.chunk00691)) (.one 692 Outputs.chunk00692)) (.fork 694 (.fork 693 (.one 693 Outputs.chunk00693) (.one 694
    Outputs.chunk00694)) (.one 695 Outputs.chunk00695)))) (.fork 701 (.fork 698 (.fork 697 (.fork 696 (.one 696
    Outputs.chunk00696) (.one 697 Outputs.chunk00697)) (.one 698 Outputs.chunk00698)) (.fork 700 (.fork 699 (.one 699
    Outputs.chunk00699) (.one 700 Outputs.chunk00700)) (.one 701 Outputs.chunk00701))) (.fork 704 (.fork 703
    (.fork 702 (.one 702 Outputs.chunk00702) (.one 703 Outputs.chunk00703)) (.one 704 Outputs.chunk00704)) (.fork 706
    (.fork 705 (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)) (.one 707 Outputs.chunk00707)))))
    (.fork 719 (.fork 713 (.fork 710 (.fork 709 (.fork 708 (.one 708 Outputs.chunk00708) (.one 709
    Outputs.chunk00709)) (.one 710 Outputs.chunk00710)) (.fork 712 (.fork 711 (.one 711 Outputs.chunk00711) (.one 712
    Outputs.chunk00712)) (.one 713 Outputs.chunk00713))) (.fork 716 (.fork 715 (.fork 714 (.one 714
    Outputs.chunk00714) (.one 715 Outputs.chunk00715)) (.one 716 Outputs.chunk00716)) (.fork 718 (.fork 717 (.one 717
    Outputs.chunk00717) (.one 718 Outputs.chunk00718)) (.one 719 Outputs.chunk00719)))) (.fork 725 (.fork 722
    (.fork 721 (.fork 720 (.one 720 Outputs.chunk00720) (.one 721 Outputs.chunk00721)) (.one 722 Outputs.chunk00722))
    (.fork 724 (.fork 723 (.one 723 Outputs.chunk00723) (.one 724 Outputs.chunk00724)) (.one 725
    Outputs.chunk00725))) (.fork 728 (.fork 727 (.fork 726 (.one 726 Outputs.chunk00726) (.one 727
    Outputs.chunk00727)) (.one 728 Outputs.chunk00728)) (.fork 729 (.one 729 Outputs.chunk00729) (.one 730
    Outputs.chunk00730)))))) (.fork 754 (.fork 742 (.fork 736 (.fork 733 (.fork 732 (.fork 731 (.one 731
    Outputs.chunk00731) (.one 732 Outputs.chunk00732)) (.one 733 Outputs.chunk00733)) (.fork 735 (.fork 734 (.one 734
    Outputs.chunk00734) (.one 735 Outputs.chunk00735)) (.one 736 Outputs.chunk00736))) (.fork 739 (.fork 738
    (.fork 737 (.one 737 Outputs.chunk00737) (.one 738 Outputs.chunk00738)) (.one 739 Outputs.chunk00739)) (.fork 741
    (.fork 740 (.one 740 Outputs.chunk00740) (.one 741 Outputs.chunk00741)) (.one 742 Outputs.chunk00742))))
    (.fork 748 (.fork 745 (.fork 744 (.fork 743 (.one 743 Outputs.chunk00743) (.one 744 Outputs.chunk00744))
    (.one 745 Outputs.chunk00745)) (.fork 747 (.fork 746 (.one 746 Outputs.chunk00746) (.one 747 Outputs.chunk00747))
    (.one 748 Outputs.chunk00748))) (.fork 751 (.fork 750 (.fork 749 (.one 749 Outputs.chunk00749) (.one 750
    Outputs.chunk00750)) (.one 751 Outputs.chunk00751)) (.fork 753 (.fork 752 (.one 752 Outputs.chunk00752) (.one 753
    Outputs.chunk00753)) (.one 754 Outputs.chunk00754))))) (.fork 2242 (.fork 760 (.fork 757 (.fork 756 (.fork 755
    (.one 755 Outputs.chunk00755) (.one 756 Outputs.chunk00756)) (.one 757 Outputs.chunk00757)) (.fork 759 (.fork 758
    (.one 758 Outputs.chunk00758) (.one 759 Outputs.chunk00759)) (.one 760 Outputs.chunk00760))) (.fork 2239
    (.fork 2238 (.fork 2237 (.one 2237 Outputs.chunk02237) (.one 2238 Outputs.chunk02238)) (.one 2239
    Outputs.chunk02239)) (.fork 2241 (.fork 2240 (.one 2240 Outputs.chunk02240) (.one 2241 Outputs.chunk02241))
    (.one 2242 Outputs.chunk02242)))) (.fork 2248 (.fork 2245 (.fork 2244 (.fork 2243 (.one 2243 Outputs.chunk02243)
    (.one 2244 Outputs.chunk02244)) (.one 2245 Outputs.chunk02245)) (.fork 2247 (.fork 2246 (.one 2246
    Outputs.chunk02246) (.one 2247 Outputs.chunk02247)) (.one 2248 Outputs.chunk02248))) (.fork 2251 (.fork 2250
    (.fork 2249 (.one 2249 Outputs.chunk02249) (.one 2250 Outputs.chunk02250)) (.one 2251 Outputs.chunk02251))
    (.fork 2252 (.one 2252 Outputs.chunk02252) (.one 2253 Outputs.chunk02253))))))))
  cstart := ChunkTree.get (.fork 2 (.one 2 CopyStarts.chunk00002) (.one 9 CopyStarts.chunk00009))
  copy := ChunkTree.get (.fork 177 (.fork 176 (.one 176 Copies.chunk00176) (.one 177 Copies.chunk00177)) (.one 178
    Copies.chunk00178))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 18432 to 18439. -/
theorem rows000 : run test 18432 8 = true := by decide +kernel
/-- Rows 18440 to 18447. -/
theorem rows001 : run test 18440 8 = true := by decide +kernel
/-- Rows 18448 to 18455. -/
theorem rows002 : run test 18448 8 = true := by decide +kernel
/-- Rows 18456 to 18463. -/
theorem rows003 : run test 18456 8 = true := by decide +kernel
/-- Rows 18464 to 18471. -/
theorem rows004 : run test 18464 8 = true := by decide +kernel
/-- Rows 18472 to 18479. -/
theorem rows005 : run test 18472 8 = true := by decide +kernel
/-- Rows 18480 to 18487. -/
theorem rows006 : run test 18480 8 = true := by decide +kernel
/-- Rows 18488 to 18495. -/
theorem rows007 : run test 18488 8 = true := by decide +kernel
/-- Rows 18496 to 18503. -/
theorem rows008 : run test 18496 8 = true := by decide +kernel
/-- Rows 18504 to 18511. -/
theorem rows009 : run test 18504 8 = true := by decide +kernel
/-- Rows 18512 to 18519. -/
theorem rows010 : run test 18512 8 = true := by decide +kernel
/-- Rows 18520 to 18527. -/
theorem rows011 : run test 18520 8 = true := by decide +kernel
/-- Rows 18528 to 18535. -/
theorem rows012 : run test 18528 8 = true := by decide +kernel
/-- Rows 18536 to 18543. -/
theorem rows013 : run test 18536 8 = true := by decide +kernel
/-- Rows 18544 to 18551. -/
theorem rows014 : run test 18544 8 = true := by decide +kernel
/-- Rows 18552 to 18559. -/
theorem rows015 : run test 18552 8 = true := by decide +kernel
/-- Rows 18560 to 18567. -/
theorem rows016 : run test 18560 8 = true := by decide +kernel
/-- Rows 18568 to 18575. -/
theorem rows017 : run test 18568 8 = true := by decide +kernel
/-- Rows 18576 to 18583. -/
theorem rows018 : run test 18576 8 = true := by decide +kernel
/-- Rows 18584 to 18591. -/
theorem rows019 : run test 18584 8 = true := by decide +kernel
/-- Rows 18592 to 18599. -/
theorem rows020 : run test 18592 8 = true := by decide +kernel
/-- Rows 18600 to 18607. -/
theorem rows021 : run test 18600 8 = true := by decide +kernel
/-- Rows 18608 to 18615. -/
theorem rows022 : run test 18608 8 = true := by decide +kernel
/-- Rows 18616 to 18623. -/
theorem rows023 : run test 18616 8 = true := by decide +kernel
/-- Rows 18624 to 18631. -/
theorem rows024 : run test 18624 8 = true := by decide +kernel
/-- Rows 18632 to 18639. -/
theorem rows025 : run test 18632 8 = true := by decide +kernel
/-- Rows 18640 to 18647. -/
theorem rows026 : run test 18640 8 = true := by decide +kernel
/-- Rows 18648 to 18655. -/
theorem rows027 : run test 18648 8 = true := by decide +kernel
/-- Rows 18656 to 18663. -/
theorem rows028 : run test 18656 8 = true := by decide +kernel
/-- Rows 18664 to 18671. -/
theorem rows029 : run test 18664 8 = true := by decide +kernel
/-- Rows 18672 to 18679. -/
theorem rows030 : run test 18672 8 = true := by decide +kernel
/-- Rows 18680 to 18687. -/
theorem rows031 : run test 18680 8 = true := by decide +kernel
/-- Rows 18688 to 18695. -/
theorem rows032 : run test 18688 8 = true := by decide +kernel
/-- Rows 18696 to 18703. -/
theorem rows033 : run test 18696 8 = true := by decide +kernel
/-- Rows 18704 to 18711. -/
theorem rows034 : run test 18704 8 = true := by decide +kernel
/-- Rows 18712 to 18719. -/
theorem rows035 : run test 18712 8 = true := by decide +kernel
/-- Rows 18720 to 18727. -/
theorem rows036 : run test 18720 8 = true := by decide +kernel
/-- Rows 18728 to 18735. -/
theorem rows037 : run test 18728 8 = true := by decide +kernel
/-- Rows 18736 to 18743. -/
theorem rows038 : run test 18736 8 = true := by decide +kernel
/-- Rows 18744 to 18751. -/
theorem rows039 : run test 18744 8 = true := by decide +kernel
/-- Rows 18752 to 18759. -/
theorem rows040 : run test 18752 8 = true := by decide +kernel
/-- Rows 18760 to 18767. -/
theorem rows041 : run test 18760 8 = true := by decide +kernel
/-- Rows 18768 to 18775. -/
theorem rows042 : run test 18768 8 = true := by decide +kernel
/-- Rows 18776 to 18783. -/
theorem rows043 : run test 18776 8 = true := by decide +kernel
/-- Rows 18784 to 18791. -/
theorem rows044 : run test 18784 8 = true := by decide +kernel
/-- Rows 18792 to 18799. -/
theorem rows045 : run test 18792 8 = true := by decide +kernel
/-- Rows 18800 to 18807. -/
theorem rows046 : run test 18800 8 = true := by decide +kernel
/-- Rows 18808 to 18815. -/
theorem rows047 : run test 18808 8 = true := by decide +kernel
/-- Rows 18816 to 18823. -/
theorem rows048 : run test 18816 8 = true := by decide +kernel
/-- Rows 18824 to 18831. -/
theorem rows049 : run test 18824 8 = true := by decide +kernel
/-- Rows 18832 to 18839. -/
theorem rows050 : run test 18832 8 = true := by decide +kernel
/-- Rows 18840 to 18847. -/
theorem rows051 : run test 18840 8 = true := by decide +kernel
/-- Rows 18848 to 18855. -/
theorem rows052 : run test 18848 8 = true := by decide +kernel
/-- Rows 18856 to 18863. -/
theorem rows053 : run test 18856 8 = true := by decide +kernel
/-- Rows 18864 to 18871. -/
theorem rows054 : run test 18864 8 = true := by decide +kernel
/-- Rows 18872 to 18879. -/
theorem rows055 : run test 18872 8 = true := by decide +kernel
/-- Rows 18880 to 18887. -/
theorem rows056 : run test 18880 8 = true := by decide +kernel
/-- Rows 18888 to 18895. -/
theorem rows057 : run test 18888 8 = true := by decide +kernel
/-- Rows 18896 to 18903. -/
theorem rows058 : run test 18896 8 = true := by decide +kernel
/-- Rows 18904 to 18911. -/
theorem rows059 : run test 18904 8 = true := by decide +kernel
/-- Rows 18912 to 18919. -/
theorem rows060 : run test 18912 8 = true := by decide +kernel
/-- Rows 18920 to 18927. -/
theorem rows061 : run test 18920 8 = true := by decide +kernel
/-- Rows 18928 to 18935. -/
theorem rows062 : run test 18928 8 = true := by decide +kernel
/-- Rows 18936 to 18943. -/
theorem rows063 : run test 18936 8 = true := by decide +kernel
/-- Rows 18944 to 18951. -/
theorem rows064 : run test 18944 8 = true := by decide +kernel
/-- Rows 18952 to 18959. -/
theorem rows065 : run test 18952 8 = true := by decide +kernel
/-- Rows 18960 to 18967. -/
theorem rows066 : run test 18960 8 = true := by decide +kernel
/-- Rows 18968 to 18975. -/
theorem rows067 : run test 18968 8 = true := by decide +kernel
/-- Rows 18976 to 18983. -/
theorem rows068 : run test 18976 8 = true := by decide +kernel
/-- Rows 18984 to 18991. -/
theorem rows069 : run test 18984 8 = true := by decide +kernel
/-- Rows 18992 to 18999. -/
theorem rows070 : run test 18992 8 = true := by decide +kernel
/-- Rows 19000 to 19007. -/
theorem rows071 : run test 19000 8 = true := by decide +kernel
/-- Rows 19008 to 19015. -/
theorem rows072 : run test 19008 8 = true := by decide +kernel
/-- Rows 19016 to 19023. -/
theorem rows073 : run test 19016 8 = true := by decide +kernel
/-- Rows 19024 to 19031. -/
theorem rows074 : run test 19024 8 = true := by decide +kernel
/-- Rows 19032 to 19039. -/
theorem rows075 : run test 19032 8 = true := by decide +kernel
/-- Rows 19040 to 19047. -/
theorem rows076 : run test 19040 8 = true := by decide +kernel
/-- Rows 19048 to 19055. -/
theorem rows077 : run test 19048 8 = true := by decide +kernel
/-- Rows 19056 to 19063. -/
theorem rows078 : run test 19056 8 = true := by decide +kernel
/-- Rows 19064 to 19071. -/
theorem rows079 : run test 19064 8 = true := by decide +kernel
/-- Rows 19072 to 19079. -/
theorem rows080 : run test 19072 8 = true := by decide +kernel
/-- Rows 19080 to 19087. -/
theorem rows081 : run test 19080 8 = true := by decide +kernel
/-- Rows 19088 to 19095. -/
theorem rows082 : run test 19088 8 = true := by decide +kernel
/-- Rows 19096 to 19103. -/
theorem rows083 : run test 19096 8 = true := by decide +kernel
/-- Rows 19104 to 19111. -/
theorem rows084 : run test 19104 8 = true := by decide +kernel
/-- Rows 19112 to 19119. -/
theorem rows085 : run test 19112 8 = true := by decide +kernel
/-- Rows 19120 to 19127. -/
theorem rows086 : run test 19120 8 = true := by decide +kernel
/-- Rows 19128 to 19135. -/
theorem rows087 : run test 19128 8 = true := by decide +kernel
/-- Rows 19136 to 19143. -/
theorem rows088 : run test 19136 8 = true := by decide +kernel
/-- Rows 19144 to 19151. -/
theorem rows089 : run test 19144 8 = true := by decide +kernel
/-- Rows 19152 to 19159. -/
theorem rows090 : run test 19152 8 = true := by decide +kernel
/-- Rows 19160 to 19167. -/
theorem rows091 : run test 19160 8 = true := by decide +kernel
/-- Rows 19168 to 19175. -/
theorem rows092 : run test 19168 8 = true := by decide +kernel
/-- Rows 19176 to 19183. -/
theorem rows093 : run test 19176 8 = true := by decide +kernel
/-- Rows 19184 to 19191. -/
theorem rows094 : run test 19184 8 = true := by decide +kernel
/-- Rows 19192 to 19199. -/
theorem rows095 : run test 19192 8 = true := by decide +kernel
/-- Rows 19200 to 19207. -/
theorem rows096 : run test 19200 8 = true := by decide +kernel
/-- Rows 19208 to 19215. -/
theorem rows097 : run test 19208 8 = true := by decide +kernel
/-- Rows 19216 to 19223. -/
theorem rows098 : run test 19216 8 = true := by decide +kernel
/-- Rows 19224 to 19231. -/
theorem rows099 : run test 19224 8 = true := by decide +kernel
/-- Rows 19232 to 19239. -/
theorem rows100 : run test 19232 8 = true := by decide +kernel
/-- Rows 19240 to 19247. -/
theorem rows101 : run test 19240 8 = true := by decide +kernel
/-- Rows 19248 to 19255. -/
theorem rows102 : run test 19248 8 = true := by decide +kernel
/-- Rows 19256 to 19263. -/
theorem rows103 : run test 19256 8 = true := by decide +kernel
/-- Rows 19264 to 19271. -/
theorem rows104 : run test 19264 8 = true := by decide +kernel
/-- Rows 19272 to 19279. -/
theorem rows105 : run test 19272 8 = true := by decide +kernel
/-- Rows 19280 to 19287. -/
theorem rows106 : run test 19280 8 = true := by decide +kernel
/-- Rows 19288 to 19295. -/
theorem rows107 : run test 19288 8 = true := by decide +kernel
/-- Rows 19296 to 19303. -/
theorem rows108 : run test 19296 8 = true := by decide +kernel
/-- Rows 19304 to 19311. -/
theorem rows109 : run test 19304 8 = true := by decide +kernel
/-- Rows 19312 to 19319. -/
theorem rows110 : run test 19312 8 = true := by decide +kernel
/-- Rows 19320 to 19327. -/
theorem rows111 : run test 19320 8 = true := by decide +kernel
/-- Rows 19328 to 19335. -/
theorem rows112 : run test 19328 8 = true := by decide +kernel
/-- Rows 19336 to 19343. -/
theorem rows113 : run test 19336 8 = true := by decide +kernel
/-- Rows 19344 to 19351. -/
theorem rows114 : run test 19344 8 = true := by decide +kernel
/-- Rows 19352 to 19359. -/
theorem rows115 : run test 19352 8 = true := by decide +kernel
/-- Rows 19360 to 19367. -/
theorem rows116 : run test 19360 8 = true := by decide +kernel
/-- Rows 19368 to 19375. -/
theorem rows117 : run test 19368 8 = true := by decide +kernel
/-- Rows 19376 to 19383. -/
theorem rows118 : run test 19376 8 = true := by decide +kernel
/-- Rows 19384 to 19391. -/
theorem rows119 : run test 19384 8 = true := by decide +kernel
/-- Rows 19392 to 19399. -/
theorem rows120 : run test 19392 8 = true := by decide +kernel
/-- Rows 19400 to 19407. -/
theorem rows121 : run test 19400 8 = true := by decide +kernel
/-- Rows 19408 to 19415. -/
theorem rows122 : run test 19408 8 = true := by decide +kernel
/-- Rows 19416 to 19423. -/
theorem rows123 : run test 19416 8 = true := by decide +kernel
/-- Rows 19424 to 19431. -/
theorem rows124 : run test 19424 8 = true := by decide +kernel
/-- Rows 19432 to 19439. -/
theorem rows125 : run test 19432 8 = true := by decide +kernel
/-- Rows 19440 to 19447. -/
theorem rows126 : run test 19440 8 = true := by decide +kernel
/-- Rows 19448 to 19455. -/
theorem rows127 : run test 19448 8 = true := by decide +kernel

/-- Rows 18432 to 18559 pass. -/
theorem upto0016 : Upto test 18432 128 :=
  Upto.nil (p := test) (a := 18432) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 18432 to 18687 pass. -/
theorem upto0032 : Upto test 18432 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 18432 to 18815 pass. -/
theorem upto0048 : Upto test 18432 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 18432 to 18943 pass. -/
theorem upto0064 : Upto test 18432 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 18432 to 19071 pass. -/
theorem upto0080 : Upto test 18432 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 18432 to 19199 pass. -/
theorem upto0096 : Upto test 18432 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 18432 to 19327 pass. -/
theorem upto0112 : Upto test 18432 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 18432 to 19455 pass. -/
theorem rows : Upto test 18432 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part018
