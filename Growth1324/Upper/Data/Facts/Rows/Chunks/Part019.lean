import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part029

/-! Rows 19456 to 20479 of the row test, window 19 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part019` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part019
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,21,22,23,24,25,26,27,28,29,30,31,32,34,75,76,77,78,79],[19],[0,2,3,
    4,9,10],[158,159,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,
    725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,753,754,
    755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,
    783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,
    811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,
    839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,
    867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,
    895,896,897,898,899,906,913,920,927,935,942,949,956,963,971,978,985,992,999,1049,2253,2254,2255,2256,2257,2258,
    2259,2260,2261,2262,2263,2264,2265,2266,2267,2268,2269],[2,3,4,9,10],[178,179,180],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 29 (.fork 24 (.fork 22 (.fork 21 (.fork 4 (.one 4 Edges.chunk00004) (.one 21
    Edges.chunk00021)) (.one 22 Edges.chunk00022)) (.fork 23 (.one 23 Edges.chunk00023) (.one 24 Edges.chunk00024)))
    (.fork 27 (.fork 26 (.fork 25 (.one 25 Edges.chunk00025) (.one 26 Edges.chunk00026)) (.one 27 Edges.chunk00027))
    (.fork 28 (.one 28 Edges.chunk00028) (.one 29 Edges.chunk00029)))) (.fork 75 (.fork 32 (.fork 31 (.fork 30
    (.one 30 Edges.chunk00030) (.one 31 Edges.chunk00031)) (.one 32 Edges.chunk00032)) (.fork 34 (.one 34
    Edges.chunk00034) (.one 75 Edges.chunk00075))) (.fork 77 (.fork 76 (.one 76 Edges.chunk00076) (.one 77
    Edges.chunk00077)) (.fork 78 (.one 78 Edges.chunk00078) (.one 79 Edges.chunk00079)))))
  gauge := ChunkTree.get (.one 19 Gauges.chunk00019)
  start := ChunkTree.get (.fork 3 (.fork 2 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 2
    OutputStarts.chunk00002)) (.one 3 OutputStarts.chunk00003)) (.fork 9 (.fork 4 (.one 4 OutputStarts.chunk00004)
    (.one 9 OutputStarts.chunk00009)) (.one 10 OutputStarts.chunk00010)))
  out := ChunkTree.get (.fork 816 (.fork 758 (.fork 727 (.fork 713 (.fork 706 (.fork 702 (.fork 159 (.fork 158
    (.one 158 Outputs.chunk00158) (.one 159 Outputs.chunk00159)) (.fork 701 (.one 701 Outputs.chunk00701) (.one 702
    Outputs.chunk00702))) (.fork 704 (.fork 703 (.one 703 Outputs.chunk00703) (.one 704 Outputs.chunk00704))
    (.fork 705 (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)))) (.fork 710 (.fork 708 (.fork 707
    (.one 707 Outputs.chunk00707) (.one 708 Outputs.chunk00708)) (.fork 709 (.one 709 Outputs.chunk00709) (.one 710
    Outputs.chunk00710))) (.fork 712 (.fork 711 (.one 711 Outputs.chunk00711) (.one 712 Outputs.chunk00712))
    (.one 713 Outputs.chunk00713)))) (.fork 720 (.fork 717 (.fork 715 (.fork 714 (.one 714 Outputs.chunk00714)
    (.one 715 Outputs.chunk00715)) (.fork 716 (.one 716 Outputs.chunk00716) (.one 717 Outputs.chunk00717)))
    (.fork 719 (.fork 718 (.one 718 Outputs.chunk00718) (.one 719 Outputs.chunk00719)) (.one 720
    Outputs.chunk00720))) (.fork 724 (.fork 722 (.fork 721 (.one 721 Outputs.chunk00721) (.one 722
    Outputs.chunk00722)) (.fork 723 (.one 723 Outputs.chunk00723) (.one 724 Outputs.chunk00724))) (.fork 726
    (.fork 725 (.one 725 Outputs.chunk00725) (.one 726 Outputs.chunk00726)) (.one 727 Outputs.chunk00727)))))
    (.fork 742 (.fork 735 (.fork 731 (.fork 729 (.fork 728 (.one 728 Outputs.chunk00728) (.one 729
    Outputs.chunk00729)) (.fork 730 (.one 730 Outputs.chunk00730) (.one 731 Outputs.chunk00731))) (.fork 733
    (.fork 732 (.one 732 Outputs.chunk00732) (.one 733 Outputs.chunk00733)) (.fork 734 (.one 734 Outputs.chunk00734)
    (.one 735 Outputs.chunk00735)))) (.fork 739 (.fork 737 (.fork 736 (.one 736 Outputs.chunk00736) (.one 737
    Outputs.chunk00737)) (.fork 738 (.one 738 Outputs.chunk00738) (.one 739 Outputs.chunk00739))) (.fork 741
    (.fork 740 (.one 740 Outputs.chunk00740) (.one 741 Outputs.chunk00741)) (.one 742 Outputs.chunk00742))))
    (.fork 749 (.fork 746 (.fork 744 (.fork 743 (.one 743 Outputs.chunk00743) (.one 744 Outputs.chunk00744))
    (.fork 745 (.one 745 Outputs.chunk00745) (.one 746 Outputs.chunk00746))) (.fork 748 (.fork 747 (.one 747
    Outputs.chunk00747) (.one 748 Outputs.chunk00748)) (.one 749 Outputs.chunk00749))) (.fork 755 (.fork 753
    (.fork 750 (.one 750 Outputs.chunk00750) (.one 753 Outputs.chunk00753)) (.fork 754 (.one 754 Outputs.chunk00754)
    (.one 755 Outputs.chunk00755))) (.fork 757 (.fork 756 (.one 756 Outputs.chunk00756) (.one 757
    Outputs.chunk00757)) (.one 758 Outputs.chunk00758)))))) (.fork 787 (.fork 773 (.fork 766 (.fork 762 (.fork 760
    (.fork 759 (.one 759 Outputs.chunk00759) (.one 760 Outputs.chunk00760)) (.fork 761 (.one 761 Outputs.chunk00761)
    (.one 762 Outputs.chunk00762))) (.fork 764 (.fork 763 (.one 763 Outputs.chunk00763) (.one 764
    Outputs.chunk00764)) (.fork 765 (.one 765 Outputs.chunk00765) (.one 766 Outputs.chunk00766)))) (.fork 770
    (.fork 768 (.fork 767 (.one 767 Outputs.chunk00767) (.one 768 Outputs.chunk00768)) (.fork 769 (.one 769
    Outputs.chunk00769) (.one 770 Outputs.chunk00770))) (.fork 772 (.fork 771 (.one 771 Outputs.chunk00771) (.one 772
    Outputs.chunk00772)) (.one 773 Outputs.chunk00773)))) (.fork 780 (.fork 777 (.fork 775 (.fork 774 (.one 774
    Outputs.chunk00774) (.one 775 Outputs.chunk00775)) (.fork 776 (.one 776 Outputs.chunk00776) (.one 777
    Outputs.chunk00777))) (.fork 779 (.fork 778 (.one 778 Outputs.chunk00778) (.one 779 Outputs.chunk00779))
    (.one 780 Outputs.chunk00780))) (.fork 784 (.fork 782 (.fork 781 (.one 781 Outputs.chunk00781) (.one 782
    Outputs.chunk00782)) (.fork 783 (.one 783 Outputs.chunk00783) (.one 784 Outputs.chunk00784))) (.fork 786
    (.fork 785 (.one 785 Outputs.chunk00785) (.one 786 Outputs.chunk00786)) (.one 787 Outputs.chunk00787)))))
    (.fork 802 (.fork 795 (.fork 791 (.fork 789 (.fork 788 (.one 788 Outputs.chunk00788) (.one 789
    Outputs.chunk00789)) (.fork 790 (.one 790 Outputs.chunk00790) (.one 791 Outputs.chunk00791))) (.fork 793
    (.fork 792 (.one 792 Outputs.chunk00792) (.one 793 Outputs.chunk00793)) (.fork 794 (.one 794 Outputs.chunk00794)
    (.one 795 Outputs.chunk00795)))) (.fork 799 (.fork 797 (.fork 796 (.one 796 Outputs.chunk00796) (.one 797
    Outputs.chunk00797)) (.fork 798 (.one 798 Outputs.chunk00798) (.one 799 Outputs.chunk00799))) (.fork 801
    (.fork 800 (.one 800 Outputs.chunk00800) (.one 801 Outputs.chunk00801)) (.one 802 Outputs.chunk00802))))
    (.fork 809 (.fork 806 (.fork 804 (.fork 803 (.one 803 Outputs.chunk00803) (.one 804 Outputs.chunk00804))
    (.fork 805 (.one 805 Outputs.chunk00805) (.one 806 Outputs.chunk00806))) (.fork 808 (.fork 807 (.one 807
    Outputs.chunk00807) (.one 808 Outputs.chunk00808)) (.one 809 Outputs.chunk00809))) (.fork 813 (.fork 811
    (.fork 810 (.one 810 Outputs.chunk00810) (.one 811 Outputs.chunk00811)) (.fork 812 (.one 812 Outputs.chunk00812)
    (.one 813 Outputs.chunk00813))) (.fork 815 (.fork 814 (.one 814 Outputs.chunk00814) (.one 815
    Outputs.chunk00815)) (.one 816 Outputs.chunk00816))))))) (.fork 874 (.fork 845 (.fork 831 (.fork 824 (.fork 820
    (.fork 818 (.fork 817 (.one 817 Outputs.chunk00817) (.one 818 Outputs.chunk00818)) (.fork 819 (.one 819
    Outputs.chunk00819) (.one 820 Outputs.chunk00820))) (.fork 822 (.fork 821 (.one 821 Outputs.chunk00821) (.one 822
    Outputs.chunk00822)) (.fork 823 (.one 823 Outputs.chunk00823) (.one 824 Outputs.chunk00824)))) (.fork 828
    (.fork 826 (.fork 825 (.one 825 Outputs.chunk00825) (.one 826 Outputs.chunk00826)) (.fork 827 (.one 827
    Outputs.chunk00827) (.one 828 Outputs.chunk00828))) (.fork 830 (.fork 829 (.one 829 Outputs.chunk00829) (.one 830
    Outputs.chunk00830)) (.one 831 Outputs.chunk00831)))) (.fork 838 (.fork 835 (.fork 833 (.fork 832 (.one 832
    Outputs.chunk00832) (.one 833 Outputs.chunk00833)) (.fork 834 (.one 834 Outputs.chunk00834) (.one 835
    Outputs.chunk00835))) (.fork 837 (.fork 836 (.one 836 Outputs.chunk00836) (.one 837 Outputs.chunk00837))
    (.one 838 Outputs.chunk00838))) (.fork 842 (.fork 840 (.fork 839 (.one 839 Outputs.chunk00839) (.one 840
    Outputs.chunk00840)) (.fork 841 (.one 841 Outputs.chunk00841) (.one 842 Outputs.chunk00842))) (.fork 844
    (.fork 843 (.one 843 Outputs.chunk00843) (.one 844 Outputs.chunk00844)) (.one 845 Outputs.chunk00845)))))
    (.fork 860 (.fork 853 (.fork 849 (.fork 847 (.fork 846 (.one 846 Outputs.chunk00846) (.one 847
    Outputs.chunk00847)) (.fork 848 (.one 848 Outputs.chunk00848) (.one 849 Outputs.chunk00849))) (.fork 851
    (.fork 850 (.one 850 Outputs.chunk00850) (.one 851 Outputs.chunk00851)) (.fork 852 (.one 852 Outputs.chunk00852)
    (.one 853 Outputs.chunk00853)))) (.fork 857 (.fork 855 (.fork 854 (.one 854 Outputs.chunk00854) (.one 855
    Outputs.chunk00855)) (.fork 856 (.one 856 Outputs.chunk00856) (.one 857 Outputs.chunk00857))) (.fork 859
    (.fork 858 (.one 858 Outputs.chunk00858) (.one 859 Outputs.chunk00859)) (.one 860 Outputs.chunk00860))))
    (.fork 867 (.fork 864 (.fork 862 (.fork 861 (.one 861 Outputs.chunk00861) (.one 862 Outputs.chunk00862))
    (.fork 863 (.one 863 Outputs.chunk00863) (.one 864 Outputs.chunk00864))) (.fork 866 (.fork 865 (.one 865
    Outputs.chunk00865) (.one 866 Outputs.chunk00866)) (.one 867 Outputs.chunk00867))) (.fork 871 (.fork 869
    (.fork 868 (.one 868 Outputs.chunk00868) (.one 869 Outputs.chunk00869)) (.fork 870 (.one 870 Outputs.chunk00870)
    (.one 871 Outputs.chunk00871))) (.fork 873 (.fork 872 (.one 872 Outputs.chunk00872) (.one 873
    Outputs.chunk00873)) (.one 874 Outputs.chunk00874)))))) (.fork 927 (.fork 889 (.fork 882 (.fork 878 (.fork 876
    (.fork 875 (.one 875 Outputs.chunk00875) (.one 876 Outputs.chunk00876)) (.fork 877 (.one 877 Outputs.chunk00877)
    (.one 878 Outputs.chunk00878))) (.fork 880 (.fork 879 (.one 879 Outputs.chunk00879) (.one 880
    Outputs.chunk00880)) (.fork 881 (.one 881 Outputs.chunk00881) (.one 882 Outputs.chunk00882)))) (.fork 886
    (.fork 884 (.fork 883 (.one 883 Outputs.chunk00883) (.one 884 Outputs.chunk00884)) (.fork 885 (.one 885
    Outputs.chunk00885) (.one 886 Outputs.chunk00886))) (.fork 888 (.fork 887 (.one 887 Outputs.chunk00887) (.one 888
    Outputs.chunk00888)) (.one 889 Outputs.chunk00889)))) (.fork 896 (.fork 893 (.fork 891 (.fork 890 (.one 890
    Outputs.chunk00890) (.one 891 Outputs.chunk00891)) (.fork 892 (.one 892 Outputs.chunk00892) (.one 893
    Outputs.chunk00893))) (.fork 895 (.fork 894 (.one 894 Outputs.chunk00894) (.one 895 Outputs.chunk00895))
    (.one 896 Outputs.chunk00896))) (.fork 906 (.fork 898 (.fork 897 (.one 897 Outputs.chunk00897) (.one 898
    Outputs.chunk00898)) (.fork 899 (.one 899 Outputs.chunk00899) (.one 906 Outputs.chunk00906))) (.fork 920
    (.fork 913 (.one 913 Outputs.chunk00913) (.one 920 Outputs.chunk00920)) (.one 927 Outputs.chunk00927)))))
    (.fork 2255 (.fork 978 (.fork 956 (.fork 942 (.fork 935 (.one 935 Outputs.chunk00935) (.one 942
    Outputs.chunk00942)) (.fork 949 (.one 949 Outputs.chunk00949) (.one 956 Outputs.chunk00956))) (.fork 971
    (.fork 963 (.one 963 Outputs.chunk00963) (.one 971 Outputs.chunk00971)) (.one 978 Outputs.chunk00978)))
    (.fork 1049 (.fork 992 (.fork 985 (.one 985 Outputs.chunk00985) (.one 992 Outputs.chunk00992)) (.fork 999
    (.one 999 Outputs.chunk00999) (.one 1049 Outputs.chunk01049))) (.fork 2254 (.fork 2253 (.one 2253
    Outputs.chunk02253) (.one 2254 Outputs.chunk02254)) (.one 2255 Outputs.chunk02255)))) (.fork 2262 (.fork 2259
    (.fork 2257 (.fork 2256 (.one 2256 Outputs.chunk02256) (.one 2257 Outputs.chunk02257)) (.fork 2258 (.one 2258
    Outputs.chunk02258) (.one 2259 Outputs.chunk02259))) (.fork 2261 (.fork 2260 (.one 2260 Outputs.chunk02260)
    (.one 2261 Outputs.chunk02261)) (.one 2262 Outputs.chunk02262))) (.fork 2266 (.fork 2264 (.fork 2263 (.one 2263
    Outputs.chunk02263) (.one 2264 Outputs.chunk02264)) (.fork 2265 (.one 2265 Outputs.chunk02265) (.one 2266
    Outputs.chunk02266))) (.fork 2268 (.fork 2267 (.one 2267 Outputs.chunk02267) (.one 2268 Outputs.chunk02268))
    (.one 2269 Outputs.chunk02269))))))))
  cstart := ChunkTree.get (.fork 4 (.fork 3 (.fork 2 (.one 2 CopyStarts.chunk00002) (.one 3 CopyStarts.chunk00003))
    (.one 4 CopyStarts.chunk00004)) (.fork 9 (.one 9 CopyStarts.chunk00009) (.one 10 CopyStarts.chunk00010)))
  copy := ChunkTree.get (.fork 179 (.fork 178 (.one 178 Copies.chunk00178) (.one 179 Copies.chunk00179)) (.one 180
    Copies.chunk00180))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 19456 to 19463. -/
theorem rows000 : run test 19456 8 = true := by decide +kernel
/-- Rows 19464 to 19471. -/
theorem rows001 : run test 19464 8 = true := by decide +kernel
/-- Rows 19472 to 19479. -/
theorem rows002 : run test 19472 8 = true := by decide +kernel
/-- Rows 19480 to 19487. -/
theorem rows003 : run test 19480 8 = true := by decide +kernel
/-- Rows 19488 to 19495. -/
theorem rows004 : run test 19488 8 = true := by decide +kernel
/-- Rows 19496 to 19503. -/
theorem rows005 : run test 19496 8 = true := by decide +kernel
/-- Rows 19504 to 19511. -/
theorem rows006 : run test 19504 8 = true := by decide +kernel
/-- Rows 19512 to 19519. -/
theorem rows007 : run test 19512 8 = true := by decide +kernel
/-- Rows 19520 to 19527. -/
theorem rows008 : run test 19520 8 = true := by decide +kernel
/-- Rows 19528 to 19535. -/
theorem rows009 : run test 19528 8 = true := by decide +kernel
/-- Rows 19536 to 19543. -/
theorem rows010 : run test 19536 8 = true := by decide +kernel
/-- Rows 19544 to 19551. -/
theorem rows011 : run test 19544 8 = true := by decide +kernel
/-- Rows 19552 to 19559. -/
theorem rows012 : run test 19552 8 = true := by decide +kernel
/-- Rows 19560 to 19567. -/
theorem rows013 : run test 19560 8 = true := by decide +kernel
/-- Rows 19568 to 19575. -/
theorem rows014 : run test 19568 8 = true := by decide +kernel
/-- Rows 19576 to 19583. -/
theorem rows015 : run test 19576 8 = true := by decide +kernel
/-- Rows 19584 to 19591. -/
theorem rows016 : run test 19584 8 = true := by decide +kernel
/-- Rows 19592 to 19599. -/
theorem rows017 : run test 19592 8 = true := by decide +kernel
/-- Rows 19600 to 19607. -/
theorem rows018 : run test 19600 8 = true := by decide +kernel
/-- Rows 19608 to 19615. -/
theorem rows019 : run test 19608 8 = true := by decide +kernel
/-- Rows 19616 to 19623. -/
theorem rows020 : run test 19616 8 = true := by decide +kernel
/-- Rows 19624 to 19631. -/
theorem rows021 : run test 19624 8 = true := by decide +kernel
/-- Rows 19632 to 19639. -/
theorem rows022 : run test 19632 8 = true := by decide +kernel
/-- Rows 19640 to 19647. -/
theorem rows023 : run test 19640 8 = true := by decide +kernel
/-- Rows 19648 to 19655. -/
theorem rows024 : run test 19648 8 = true := by decide +kernel
/-- Rows 19656 to 19663. -/
theorem rows025 : run test 19656 8 = true := by decide +kernel
/-- Rows 19664 to 19671. -/
theorem rows026 : run test 19664 8 = true := by decide +kernel
/-- Rows 19672 to 19679. -/
theorem rows027 : run test 19672 8 = true := by decide +kernel
/-- Rows 19680 to 19687. -/
theorem rows028 : run test 19680 8 = true := by decide +kernel
/-- Rows 19688 to 19695. -/
theorem rows029 : run test 19688 8 = true := by decide +kernel
/-- Rows 19696 to 19703. -/
theorem rows030 : run test 19696 8 = true := by decide +kernel
/-- Rows 19704 to 19711. -/
theorem rows031 : run test 19704 8 = true := by decide +kernel
/-- Rows 19712 to 19719. -/
theorem rows032 : run test 19712 8 = true := by decide +kernel
/-- Rows 19720 to 19727. -/
theorem rows033 : run test 19720 8 = true := by decide +kernel
/-- Rows 19728 to 19735. -/
theorem rows034 : run test 19728 8 = true := by decide +kernel
/-- Rows 19736 to 19743. -/
theorem rows035 : run test 19736 8 = true := by decide +kernel
/-- Rows 19744 to 19751. -/
theorem rows036 : run test 19744 8 = true := by decide +kernel
/-- Rows 19752 to 19759. -/
theorem rows037 : run test 19752 8 = true := by decide +kernel
/-- Rows 19760 to 19767. -/
theorem rows038 : run test 19760 8 = true := by decide +kernel
/-- Rows 19768 to 19775. -/
theorem rows039 : run test 19768 8 = true := by decide +kernel
/-- Rows 19776 to 19783. -/
theorem rows040 : run test 19776 8 = true := by decide +kernel
/-- Rows 19784 to 19791. -/
theorem rows041 : run test 19784 8 = true := by decide +kernel
/-- Rows 19792 to 19799. -/
theorem rows042 : run test 19792 8 = true := by decide +kernel
/-- Rows 19800 to 19807. -/
theorem rows043 : run test 19800 8 = true := by decide +kernel
/-- Rows 19808 to 19815. -/
theorem rows044 : run test 19808 8 = true := by decide +kernel
/-- Rows 19816 to 19823. -/
theorem rows045 : run test 19816 8 = true := by decide +kernel
/-- Rows 19824 to 19831. -/
theorem rows046 : run test 19824 8 = true := by decide +kernel
/-- Rows 19832 to 19839. -/
theorem rows047 : run test 19832 8 = true := by decide +kernel
/-- Rows 19840 to 19847. -/
theorem rows048 : run test 19840 8 = true := by decide +kernel
/-- Rows 19848 to 19855. -/
theorem rows049 : run test 19848 8 = true := by decide +kernel
/-- Rows 19856 to 19863. -/
theorem rows050 : run test 19856 8 = true := by decide +kernel
/-- Rows 19864 to 19871. -/
theorem rows051 : run test 19864 8 = true := by decide +kernel
/-- Rows 19872 to 19879. -/
theorem rows052 : run test 19872 8 = true := by decide +kernel
/-- Rows 19880 to 19887. -/
theorem rows053 : run test 19880 8 = true := by decide +kernel
/-- Rows 19888 to 19895. -/
theorem rows054 : run test 19888 8 = true := by decide +kernel
/-- Rows 19896 to 19903. -/
theorem rows055 : run test 19896 8 = true := by decide +kernel
/-- Rows 19904 to 19911. -/
theorem rows056 : run test 19904 8 = true := by decide +kernel
/-- Rows 19912 to 19919. -/
theorem rows057 : run test 19912 8 = true := by decide +kernel
/-- Rows 19920 to 19927. -/
theorem rows058 : run test 19920 8 = true := by decide +kernel
/-- Rows 19928 to 19935. -/
theorem rows059 : run test 19928 8 = true := by decide +kernel
/-- Rows 19936 to 19943. -/
theorem rows060 : run test 19936 8 = true := by decide +kernel
/-- Rows 19944 to 19951. -/
theorem rows061 : run test 19944 8 = true := by decide +kernel
/-- Rows 19952 to 19959. -/
theorem rows062 : run test 19952 8 = true := by decide +kernel
/-- Rows 19960 to 19967. -/
theorem rows063 : run test 19960 8 = true := by decide +kernel
/-- Rows 19968 to 19975. -/
theorem rows064 : run test 19968 8 = true := by decide +kernel
/-- Rows 19976 to 19983. -/
theorem rows065 : run test 19976 8 = true := by decide +kernel
/-- Rows 19984 to 19991. -/
theorem rows066 : run test 19984 8 = true := by decide +kernel
/-- Rows 19992 to 19999. -/
theorem rows067 : run test 19992 8 = true := by decide +kernel
/-- Rows 20000 to 20007. -/
theorem rows068 : run test 20000 8 = true := by decide +kernel
/-- Rows 20008 to 20015. -/
theorem rows069 : run test 20008 8 = true := by decide +kernel
/-- Rows 20016 to 20023. -/
theorem rows070 : run test 20016 8 = true := by decide +kernel
/-- Rows 20024 to 20031. -/
theorem rows071 : run test 20024 8 = true := by decide +kernel
/-- Rows 20032 to 20039. -/
theorem rows072 : run test 20032 8 = true := by decide +kernel
/-- Rows 20040 to 20047. -/
theorem rows073 : run test 20040 8 = true := by decide +kernel
/-- Rows 20048 to 20055. -/
theorem rows074 : run test 20048 8 = true := by decide +kernel
/-- Rows 20056 to 20063. -/
theorem rows075 : run test 20056 8 = true := by decide +kernel
/-- Rows 20064 to 20071. -/
theorem rows076 : run test 20064 8 = true := by decide +kernel
/-- Rows 20072 to 20079. -/
theorem rows077 : run test 20072 8 = true := by decide +kernel
/-- Rows 20080 to 20087. -/
theorem rows078 : run test 20080 8 = true := by decide +kernel
/-- Rows 20088 to 20095. -/
theorem rows079 : run test 20088 8 = true := by decide +kernel
/-- Rows 20096 to 20103. -/
theorem rows080 : run test 20096 8 = true := by decide +kernel
/-- Rows 20104 to 20111. -/
theorem rows081 : run test 20104 8 = true := by decide +kernel
/-- Rows 20112 to 20119. -/
theorem rows082 : run test 20112 8 = true := by decide +kernel
/-- Rows 20120 to 20127. -/
theorem rows083 : run test 20120 8 = true := by decide +kernel
/-- Rows 20128 to 20135. -/
theorem rows084 : run test 20128 8 = true := by decide +kernel
/-- Rows 20136 to 20143. -/
theorem rows085 : run test 20136 8 = true := by decide +kernel
/-- Rows 20144 to 20151. -/
theorem rows086 : run test 20144 8 = true := by decide +kernel
/-- Rows 20152 to 20159. -/
theorem rows087 : run test 20152 8 = true := by decide +kernel
/-- Rows 20160 to 20167. -/
theorem rows088 : run test 20160 8 = true := by decide +kernel
/-- Rows 20168 to 20175. -/
theorem rows089 : run test 20168 8 = true := by decide +kernel
/-- Rows 20176 to 20183. -/
theorem rows090 : run test 20176 8 = true := by decide +kernel
/-- Rows 20184 to 20191. -/
theorem rows091 : run test 20184 8 = true := by decide +kernel
/-- Rows 20192 to 20199. -/
theorem rows092 : run test 20192 8 = true := by decide +kernel
/-- Rows 20200 to 20207. -/
theorem rows093 : run test 20200 8 = true := by decide +kernel
/-- Rows 20208 to 20215. -/
theorem rows094 : run test 20208 8 = true := by decide +kernel
/-- Rows 20216 to 20223. -/
theorem rows095 : run test 20216 8 = true := by decide +kernel
/-- Rows 20224 to 20231. -/
theorem rows096 : run test 20224 8 = true := by decide +kernel
/-- Rows 20232 to 20239. -/
theorem rows097 : run test 20232 8 = true := by decide +kernel
/-- Rows 20240 to 20247. -/
theorem rows098 : run test 20240 8 = true := by decide +kernel
/-- Rows 20248 to 20255. -/
theorem rows099 : run test 20248 8 = true := by decide +kernel
/-- Rows 20256 to 20263. -/
theorem rows100 : run test 20256 8 = true := by decide +kernel
/-- Rows 20264 to 20271. -/
theorem rows101 : run test 20264 8 = true := by decide +kernel
/-- Rows 20272 to 20279. -/
theorem rows102 : run test 20272 8 = true := by decide +kernel
/-- Rows 20280 to 20287. -/
theorem rows103 : run test 20280 8 = true := by decide +kernel
/-- Rows 20288 to 20295. -/
theorem rows104 : run test 20288 8 = true := by decide +kernel
/-- Rows 20296 to 20303. -/
theorem rows105 : run test 20296 8 = true := by decide +kernel
/-- Rows 20304 to 20311. -/
theorem rows106 : run test 20304 8 = true := by decide +kernel
/-- Rows 20312 to 20319. -/
theorem rows107 : run test 20312 8 = true := by decide +kernel
/-- Rows 20320 to 20327. -/
theorem rows108 : run test 20320 8 = true := by decide +kernel
/-- Rows 20328 to 20335. -/
theorem rows109 : run test 20328 8 = true := by decide +kernel
/-- Rows 20336 to 20343. -/
theorem rows110 : run test 20336 8 = true := by decide +kernel
/-- Rows 20344 to 20351. -/
theorem rows111 : run test 20344 8 = true := by decide +kernel
/-- Rows 20352 to 20359. -/
theorem rows112 : run test 20352 8 = true := by decide +kernel
/-- Rows 20360 to 20367. -/
theorem rows113 : run test 20360 8 = true := by decide +kernel
/-- Rows 20368 to 20375. -/
theorem rows114 : run test 20368 8 = true := by decide +kernel
/-- Rows 20376 to 20383. -/
theorem rows115 : run test 20376 8 = true := by decide +kernel
/-- Rows 20384 to 20391. -/
theorem rows116 : run test 20384 8 = true := by decide +kernel
/-- Rows 20392 to 20399. -/
theorem rows117 : run test 20392 8 = true := by decide +kernel
/-- Rows 20400 to 20407. -/
theorem rows118 : run test 20400 8 = true := by decide +kernel
/-- Rows 20408 to 20415. -/
theorem rows119 : run test 20408 8 = true := by decide +kernel
/-- Rows 20416 to 20423. -/
theorem rows120 : run test 20416 8 = true := by decide +kernel
/-- Rows 20424 to 20431. -/
theorem rows121 : run test 20424 8 = true := by decide +kernel
/-- Rows 20432 to 20439. -/
theorem rows122 : run test 20432 8 = true := by decide +kernel
/-- Rows 20440 to 20447. -/
theorem rows123 : run test 20440 8 = true := by decide +kernel
/-- Rows 20448 to 20455. -/
theorem rows124 : run test 20448 8 = true := by decide +kernel
/-- Rows 20456 to 20463. -/
theorem rows125 : run test 20456 8 = true := by decide +kernel
/-- Rows 20464 to 20471. -/
theorem rows126 : run test 20464 8 = true := by decide +kernel
/-- Rows 20472 to 20479. -/
theorem rows127 : run test 20472 8 = true := by decide +kernel

/-- Rows 19456 to 19583 pass. -/
theorem upto0016 : Upto test 19456 128 :=
  Upto.nil (p := test) (a := 19456) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 19456 to 19711 pass. -/
theorem upto0032 : Upto test 19456 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 19456 to 19839 pass. -/
theorem upto0048 : Upto test 19456 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 19456 to 19967 pass. -/
theorem upto0064 : Upto test 19456 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 19456 to 20095 pass. -/
theorem upto0080 : Upto test 19456 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 19456 to 20223 pass. -/
theorem upto0096 : Upto test 19456 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 19456 to 20351 pass. -/
theorem upto0112 : Upto test 19456 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 19456 to 20479 pass. -/
theorem rows : Upto test 19456 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part019
