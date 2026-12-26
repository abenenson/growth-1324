import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part200

/-! Rows 367616 to 368639 of the row test, window 359 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part359` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part359
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,
    1162,1163,1164,1165,1166,1167,1171,1435,1436,1437,1438,1439],[359],[143,144,145,146,179,180],[13740,13741,13743,
    13744,13745,13746,13747,13748,13749,13750,13751,13752,13753,13754,13755,13756,13757,13758,13759,13760,13761,13762,
    13763,13764,13765,13766,13767,13768,13770,13772,13773,13774,13775,13776,13777,13778,13779,13780,13781,13782,13783,
    13784,13785,13786,13787,13788,13789,13790,13791,13792,13793,13794,13795,13796,13797,13798,13799,13800,13801,13802,
    13803,13804,13805,13806,13807,13808,13809,13810,13811,13812,13813,13814,13815,13816,13817,13818,13819,13820,13821,
    13822,13824,13826,13827,13828,13829,13830,13831,13832,13833,13834,13835,13836,13838,13839,13840,13842,13845,13846,
    13847,13851,13852,13853,13854,13855,13856,13857,13858,13859,13860,13861,13862,13863,13864,13865,13866,13867,13868,
    13869,13870,13871,13873,13874,13875,13876,13877,13878,13879,13880,13881,13882,13883,13884,13885,13886,13887,13888,
    13889,13890,13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13902,13903,13905,13907,13909,13910,
    13911,13934,13935,15641,15642,15643,15644,15645,15646,15647,15648,15649,15650,15651,15652,15653,15654,15655,15656,
    15657,15658,15659,15660,15661,15662,15663,15664,15665],[143,144,145,146,179,180],[947,948,949,950,951,952,953,954,
    955,956,957,958,959,960,961,962,963,964,965,966,967,968,971,972],[105,106,107,108],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1161 (.fork 1155 (.fork 1152 (.fork 1150 (.fork 1149 (.one 1149 Edges.chunk01149)
    (.one 1150 Edges.chunk01150)) (.fork 1151 (.one 1151 Edges.chunk01151) (.one 1152 Edges.chunk01152))) (.fork 1154
    (.fork 1153 (.one 1153 Edges.chunk01153) (.one 1154 Edges.chunk01154)) (.one 1155 Edges.chunk01155))) (.fork 1158
    (.fork 1157 (.fork 1156 (.one 1156 Edges.chunk01156) (.one 1157 Edges.chunk01157)) (.one 1158 Edges.chunk01158))
    (.fork 1160 (.fork 1159 (.one 1159 Edges.chunk01159) (.one 1160 Edges.chunk01160)) (.one 1161
    Edges.chunk01161)))) (.fork 1167 (.fork 1164 (.fork 1163 (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1163
    Edges.chunk01163)) (.one 1164 Edges.chunk01164)) (.fork 1166 (.fork 1165 (.one 1165 Edges.chunk01165) (.one 1166
    Edges.chunk01166)) (.one 1167 Edges.chunk01167))) (.fork 1436 (.fork 1435 (.fork 1171 (.one 1171
    Edges.chunk01171) (.one 1435 Edges.chunk01435)) (.one 1436 Edges.chunk01436)) (.fork 1438 (.fork 1437 (.one 1437
    Edges.chunk01437) (.one 1438 Edges.chunk01438)) (.one 1439 Edges.chunk01439)))))
  gauge := ChunkTree.get (.one 359 Gauges.chunk00359)
  start := ChunkTree.get (.fork 145 (.fork 144 (.fork 143 (.one 143 OutputStarts.chunk00143) (.one 144
    OutputStarts.chunk00144)) (.one 145 OutputStarts.chunk00145)) (.fork 179 (.fork 146 (.one 146
    OutputStarts.chunk00146) (.one 179 OutputStarts.chunk00179)) (.one 180 OutputStarts.chunk00180)))
  out := ChunkTree.get (.fork 13836 (.fork 13788 (.fork 13763 (.fork 13752 (.fork 13746 (.fork 13743 (.fork 13741
    (.fork 13740 (.one 13740 Outputs.chunk13740) (.one 13741 Outputs.chunk13741)) (.one 13743 Outputs.chunk13743))
    (.fork 13745 (.fork 13744 (.one 13744 Outputs.chunk13744) (.one 13745 Outputs.chunk13745)) (.one 13746
    Outputs.chunk13746))) (.fork 13749 (.fork 13748 (.fork 13747 (.one 13747 Outputs.chunk13747) (.one 13748
    Outputs.chunk13748)) (.one 13749 Outputs.chunk13749)) (.fork 13751 (.fork 13750 (.one 13750 Outputs.chunk13750)
    (.one 13751 Outputs.chunk13751)) (.one 13752 Outputs.chunk13752)))) (.fork 13758 (.fork 13755 (.fork 13754
    (.fork 13753 (.one 13753 Outputs.chunk13753) (.one 13754 Outputs.chunk13754)) (.one 13755 Outputs.chunk13755))
    (.fork 13757 (.fork 13756 (.one 13756 Outputs.chunk13756) (.one 13757 Outputs.chunk13757)) (.one 13758
    Outputs.chunk13758))) (.fork 13761 (.fork 13760 (.fork 13759 (.one 13759 Outputs.chunk13759) (.one 13760
    Outputs.chunk13760)) (.one 13761 Outputs.chunk13761)) (.fork 13762 (.one 13762 Outputs.chunk13762) (.one 13763
    Outputs.chunk13763))))) (.fork 13777 (.fork 13770 (.fork 13766 (.fork 13765 (.fork 13764 (.one 13764
    Outputs.chunk13764) (.one 13765 Outputs.chunk13765)) (.one 13766 Outputs.chunk13766)) (.fork 13768 (.fork 13767
    (.one 13767 Outputs.chunk13767) (.one 13768 Outputs.chunk13768)) (.one 13770 Outputs.chunk13770))) (.fork 13774
    (.fork 13773 (.fork 13772 (.one 13772 Outputs.chunk13772) (.one 13773 Outputs.chunk13773)) (.one 13774
    Outputs.chunk13774)) (.fork 13776 (.fork 13775 (.one 13775 Outputs.chunk13775) (.one 13776 Outputs.chunk13776))
    (.one 13777 Outputs.chunk13777)))) (.fork 13783 (.fork 13780 (.fork 13779 (.fork 13778 (.one 13778
    Outputs.chunk13778) (.one 13779 Outputs.chunk13779)) (.one 13780 Outputs.chunk13780)) (.fork 13782 (.fork 13781
    (.one 13781 Outputs.chunk13781) (.one 13782 Outputs.chunk13782)) (.one 13783 Outputs.chunk13783))) (.fork 13786
    (.fork 13785 (.fork 13784 (.one 13784 Outputs.chunk13784) (.one 13785 Outputs.chunk13785)) (.one 13786
    Outputs.chunk13786)) (.fork 13787 (.one 13787 Outputs.chunk13787) (.one 13788 Outputs.chunk13788))))))
    (.fork 13811 (.fork 13800 (.fork 13794 (.fork 13791 (.fork 13790 (.fork 13789 (.one 13789 Outputs.chunk13789)
    (.one 13790 Outputs.chunk13790)) (.one 13791 Outputs.chunk13791)) (.fork 13793 (.fork 13792 (.one 13792
    Outputs.chunk13792) (.one 13793 Outputs.chunk13793)) (.one 13794 Outputs.chunk13794))) (.fork 13797 (.fork 13796
    (.fork 13795 (.one 13795 Outputs.chunk13795) (.one 13796 Outputs.chunk13796)) (.one 13797 Outputs.chunk13797))
    (.fork 13799 (.fork 13798 (.one 13798 Outputs.chunk13798) (.one 13799 Outputs.chunk13799)) (.one 13800
    Outputs.chunk13800)))) (.fork 13806 (.fork 13803 (.fork 13802 (.fork 13801 (.one 13801 Outputs.chunk13801)
    (.one 13802 Outputs.chunk13802)) (.one 13803 Outputs.chunk13803)) (.fork 13805 (.fork 13804 (.one 13804
    Outputs.chunk13804) (.one 13805 Outputs.chunk13805)) (.one 13806 Outputs.chunk13806))) (.fork 13809 (.fork 13808
    (.fork 13807 (.one 13807 Outputs.chunk13807) (.one 13808 Outputs.chunk13808)) (.one 13809 Outputs.chunk13809))
    (.fork 13810 (.one 13810 Outputs.chunk13810) (.one 13811 Outputs.chunk13811))))) (.fork 13824 (.fork 13817
    (.fork 13814 (.fork 13813 (.fork 13812 (.one 13812 Outputs.chunk13812) (.one 13813 Outputs.chunk13813))
    (.one 13814 Outputs.chunk13814)) (.fork 13816 (.fork 13815 (.one 13815 Outputs.chunk13815) (.one 13816
    Outputs.chunk13816)) (.one 13817 Outputs.chunk13817))) (.fork 13820 (.fork 13819 (.fork 13818 (.one 13818
    Outputs.chunk13818) (.one 13819 Outputs.chunk13819)) (.one 13820 Outputs.chunk13820)) (.fork 13822 (.fork 13821
    (.one 13821 Outputs.chunk13821) (.one 13822 Outputs.chunk13822)) (.one 13824 Outputs.chunk13824)))) (.fork 13831
    (.fork 13828 (.fork 13827 (.fork 13826 (.one 13826 Outputs.chunk13826) (.one 13827 Outputs.chunk13827))
    (.one 13828 Outputs.chunk13828)) (.fork 13830 (.fork 13829 (.one 13829 Outputs.chunk13829) (.one 13830
    Outputs.chunk13830)) (.one 13831 Outputs.chunk13831))) (.fork 13834 (.fork 13833 (.fork 13832 (.one 13832
    Outputs.chunk13832) (.one 13833 Outputs.chunk13833)) (.one 13834 Outputs.chunk13834)) (.fork 13835 (.one 13835
    Outputs.chunk13835) (.one 13836 Outputs.chunk13836))))))) (.fork 13890 (.fork 13866 (.fork 13855 (.fork 13846
    (.fork 13840 (.fork 13839 (.fork 13838 (.one 13838 Outputs.chunk13838) (.one 13839 Outputs.chunk13839))
    (.one 13840 Outputs.chunk13840)) (.fork 13845 (.fork 13842 (.one 13842 Outputs.chunk13842) (.one 13845
    Outputs.chunk13845)) (.one 13846 Outputs.chunk13846))) (.fork 13852 (.fork 13851 (.fork 13847 (.one 13847
    Outputs.chunk13847) (.one 13851 Outputs.chunk13851)) (.one 13852 Outputs.chunk13852)) (.fork 13854 (.fork 13853
    (.one 13853 Outputs.chunk13853) (.one 13854 Outputs.chunk13854)) (.one 13855 Outputs.chunk13855)))) (.fork 13861
    (.fork 13858 (.fork 13857 (.fork 13856 (.one 13856 Outputs.chunk13856) (.one 13857 Outputs.chunk13857))
    (.one 13858 Outputs.chunk13858)) (.fork 13860 (.fork 13859 (.one 13859 Outputs.chunk13859) (.one 13860
    Outputs.chunk13860)) (.one 13861 Outputs.chunk13861))) (.fork 13864 (.fork 13863 (.fork 13862 (.one 13862
    Outputs.chunk13862) (.one 13863 Outputs.chunk13863)) (.one 13864 Outputs.chunk13864)) (.fork 13865 (.one 13865
    Outputs.chunk13865) (.one 13866 Outputs.chunk13866))))) (.fork 13879 (.fork 13873 (.fork 13869 (.fork 13868
    (.fork 13867 (.one 13867 Outputs.chunk13867) (.one 13868 Outputs.chunk13868)) (.one 13869 Outputs.chunk13869))
    (.fork 13871 (.fork 13870 (.one 13870 Outputs.chunk13870) (.one 13871 Outputs.chunk13871)) (.one 13873
    Outputs.chunk13873))) (.fork 13876 (.fork 13875 (.fork 13874 (.one 13874 Outputs.chunk13874) (.one 13875
    Outputs.chunk13875)) (.one 13876 Outputs.chunk13876)) (.fork 13878 (.fork 13877 (.one 13877 Outputs.chunk13877)
    (.one 13878 Outputs.chunk13878)) (.one 13879 Outputs.chunk13879)))) (.fork 13885 (.fork 13882 (.fork 13881
    (.fork 13880 (.one 13880 Outputs.chunk13880) (.one 13881 Outputs.chunk13881)) (.one 13882 Outputs.chunk13882))
    (.fork 13884 (.fork 13883 (.one 13883 Outputs.chunk13883) (.one 13884 Outputs.chunk13884)) (.one 13885
    Outputs.chunk13885))) (.fork 13888 (.fork 13887 (.fork 13886 (.one 13886 Outputs.chunk13886) (.one 13887
    Outputs.chunk13887)) (.one 13888 Outputs.chunk13888)) (.fork 13889 (.one 13889 Outputs.chunk13889) (.one 13890
    Outputs.chunk13890)))))) (.fork 15643 (.fork 13902 (.fork 13896 (.fork 13893 (.fork 13892 (.fork 13891
    (.one 13891 Outputs.chunk13891) (.one 13892 Outputs.chunk13892)) (.one 13893 Outputs.chunk13893)) (.fork 13895
    (.fork 13894 (.one 13894 Outputs.chunk13894) (.one 13895 Outputs.chunk13895)) (.one 13896 Outputs.chunk13896)))
    (.fork 13899 (.fork 13898 (.fork 13897 (.one 13897 Outputs.chunk13897) (.one 13898 Outputs.chunk13898))
    (.one 13899 Outputs.chunk13899)) (.fork 13901 (.fork 13900 (.one 13900 Outputs.chunk13900) (.one 13901
    Outputs.chunk13901)) (.one 13902 Outputs.chunk13902)))) (.fork 13911 (.fork 13907 (.fork 13905 (.fork 13903
    (.one 13903 Outputs.chunk13903) (.one 13905 Outputs.chunk13905)) (.one 13907 Outputs.chunk13907)) (.fork 13910
    (.fork 13909 (.one 13909 Outputs.chunk13909) (.one 13910 Outputs.chunk13910)) (.one 13911 Outputs.chunk13911)))
    (.fork 15641 (.fork 13935 (.fork 13934 (.one 13934 Outputs.chunk13934) (.one 13935 Outputs.chunk13935))
    (.one 15641 Outputs.chunk15641)) (.fork 15642 (.one 15642 Outputs.chunk15642) (.one 15643 Outputs.chunk15643)))))
    (.fork 15654 (.fork 15649 (.fork 15646 (.fork 15645 (.fork 15644 (.one 15644 Outputs.chunk15644) (.one 15645
    Outputs.chunk15645)) (.one 15646 Outputs.chunk15646)) (.fork 15648 (.fork 15647 (.one 15647 Outputs.chunk15647)
    (.one 15648 Outputs.chunk15648)) (.one 15649 Outputs.chunk15649))) (.fork 15652 (.fork 15651 (.fork 15650
    (.one 15650 Outputs.chunk15650) (.one 15651 Outputs.chunk15651)) (.one 15652 Outputs.chunk15652)) (.fork 15653
    (.one 15653 Outputs.chunk15653) (.one 15654 Outputs.chunk15654)))) (.fork 15660 (.fork 15657 (.fork 15656
    (.fork 15655 (.one 15655 Outputs.chunk15655) (.one 15656 Outputs.chunk15656)) (.one 15657 Outputs.chunk15657))
    (.fork 15659 (.fork 15658 (.one 15658 Outputs.chunk15658) (.one 15659 Outputs.chunk15659)) (.one 15660
    Outputs.chunk15660))) (.fork 15663 (.fork 15662 (.fork 15661 (.one 15661 Outputs.chunk15661) (.one 15662
    Outputs.chunk15662)) (.one 15663 Outputs.chunk15663)) (.fork 15664 (.one 15664 Outputs.chunk15664) (.one 15665
    Outputs.chunk15665))))))))
  cstart := ChunkTree.get (.fork 145 (.fork 144 (.fork 143 (.one 143 CopyStarts.chunk00143) (.one 144
    CopyStarts.chunk00144)) (.one 145 CopyStarts.chunk00145)) (.fork 179 (.fork 146 (.one 146 CopyStarts.chunk00146)
    (.one 179 CopyStarts.chunk00179)) (.one 180 CopyStarts.chunk00180)))
  copy := ChunkTree.get (.fork 958 (.fork 952 (.fork 949 (.fork 948 (.fork 947 (.one 947 Copies.chunk00947) (.one 948
    Copies.chunk00948)) (.one 949 Copies.chunk00949)) (.fork 951 (.fork 950 (.one 950 Copies.chunk00950) (.one 951
    Copies.chunk00951)) (.one 952 Copies.chunk00952))) (.fork 955 (.fork 954 (.fork 953 (.one 953 Copies.chunk00953)
    (.one 954 Copies.chunk00954)) (.one 955 Copies.chunk00955)) (.fork 957 (.fork 956 (.one 956 Copies.chunk00956)
    (.one 957 Copies.chunk00957)) (.one 958 Copies.chunk00958)))) (.fork 964 (.fork 961 (.fork 960 (.fork 959
    (.one 959 Copies.chunk00959) (.one 960 Copies.chunk00960)) (.one 961 Copies.chunk00961)) (.fork 963 (.fork 962
    (.one 962 Copies.chunk00962) (.one 963 Copies.chunk00963)) (.one 964 Copies.chunk00964))) (.fork 967 (.fork 966
    (.fork 965 (.one 965 Copies.chunk00965) (.one 966 Copies.chunk00966)) (.one 967 Copies.chunk00967)) (.fork 971
    (.fork 968 (.one 968 Copies.chunk00968) (.one 971 Copies.chunk00971)) (.one 972 Copies.chunk00972)))))
  label := ChunkTree.get (.fork 106 (.fork 105 (.one 105 Labels.chunk00105) (.one 106 Labels.chunk00106)) (.fork 107
    (.one 107 Labels.chunk00107) (.one 108 Labels.chunk00108)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 367616 to 367623. -/
theorem rows000 : run test 367616 8 = true := by decide +kernel
/-- Rows 367624 to 367631. -/
theorem rows001 : run test 367624 8 = true := by decide +kernel
/-- Rows 367632 to 367639. -/
theorem rows002 : run test 367632 8 = true := by decide +kernel
/-- Rows 367640 to 367647. -/
theorem rows003 : run test 367640 8 = true := by decide +kernel
/-- Rows 367648 to 367655. -/
theorem rows004 : run test 367648 8 = true := by decide +kernel
/-- Rows 367656 to 367663. -/
theorem rows005 : run test 367656 8 = true := by decide +kernel
/-- Rows 367664 to 367671. -/
theorem rows006 : run test 367664 8 = true := by decide +kernel
/-- Rows 367672 to 367679. -/
theorem rows007 : run test 367672 8 = true := by decide +kernel
/-- Rows 367680 to 367687. -/
theorem rows008 : run test 367680 8 = true := by decide +kernel
/-- Rows 367688 to 367695. -/
theorem rows009 : run test 367688 8 = true := by decide +kernel
/-- Rows 367696 to 367703. -/
theorem rows010 : run test 367696 8 = true := by decide +kernel
/-- Rows 367704 to 367711. -/
theorem rows011 : run test 367704 8 = true := by decide +kernel
/-- Rows 367712 to 367719. -/
theorem rows012 : run test 367712 8 = true := by decide +kernel
/-- Rows 367720 to 367727. -/
theorem rows013 : run test 367720 8 = true := by decide +kernel
/-- Rows 367728 to 367735. -/
theorem rows014 : run test 367728 8 = true := by decide +kernel
/-- Rows 367736 to 367743. -/
theorem rows015 : run test 367736 8 = true := by decide +kernel
/-- Rows 367744 to 367751. -/
theorem rows016 : run test 367744 8 = true := by decide +kernel
/-- Rows 367752 to 367759. -/
theorem rows017 : run test 367752 8 = true := by decide +kernel
/-- Rows 367760 to 367767. -/
theorem rows018 : run test 367760 8 = true := by decide +kernel
/-- Rows 367768 to 367775. -/
theorem rows019 : run test 367768 8 = true := by decide +kernel
/-- Rows 367776 to 367783. -/
theorem rows020 : run test 367776 8 = true := by decide +kernel
/-- Rows 367784 to 367791. -/
theorem rows021 : run test 367784 8 = true := by decide +kernel
/-- Rows 367792 to 367799. -/
theorem rows022 : run test 367792 8 = true := by decide +kernel
/-- Rows 367800 to 367807. -/
theorem rows023 : run test 367800 8 = true := by decide +kernel
/-- Rows 367808 to 367815. -/
theorem rows024 : run test 367808 8 = true := by decide +kernel
/-- Rows 367816 to 367823. -/
theorem rows025 : run test 367816 8 = true := by decide +kernel
/-- Rows 367824 to 367831. -/
theorem rows026 : run test 367824 8 = true := by decide +kernel
/-- Rows 367832 to 367839. -/
theorem rows027 : run test 367832 8 = true := by decide +kernel
/-- Rows 367840 to 367847. -/
theorem rows028 : run test 367840 8 = true := by decide +kernel
/-- Rows 367848 to 367855. -/
theorem rows029 : run test 367848 8 = true := by decide +kernel
/-- Rows 367856 to 367863. -/
theorem rows030 : run test 367856 8 = true := by decide +kernel
/-- Rows 367864 to 367871. -/
theorem rows031 : run test 367864 8 = true := by decide +kernel
/-- Rows 367872 to 367879. -/
theorem rows032 : run test 367872 8 = true := by decide +kernel
/-- Rows 367880 to 367887. -/
theorem rows033 : run test 367880 8 = true := by decide +kernel
/-- Rows 367888 to 367895. -/
theorem rows034 : run test 367888 8 = true := by decide +kernel
/-- Rows 367896 to 367903. -/
theorem rows035 : run test 367896 8 = true := by decide +kernel
/-- Rows 367904 to 367911. -/
theorem rows036 : run test 367904 8 = true := by decide +kernel
/-- Rows 367912 to 367919. -/
theorem rows037 : run test 367912 8 = true := by decide +kernel
/-- Rows 367920 to 367927. -/
theorem rows038 : run test 367920 8 = true := by decide +kernel
/-- Rows 367928 to 367935. -/
theorem rows039 : run test 367928 8 = true := by decide +kernel
/-- Rows 367936 to 367943. -/
theorem rows040 : run test 367936 8 = true := by decide +kernel
/-- Rows 367944 to 367951. -/
theorem rows041 : run test 367944 8 = true := by decide +kernel
/-- Rows 367952 to 367959. -/
theorem rows042 : run test 367952 8 = true := by decide +kernel
/-- Rows 367960 to 367967. -/
theorem rows043 : run test 367960 8 = true := by decide +kernel
/-- Rows 367968 to 367975. -/
theorem rows044 : run test 367968 8 = true := by decide +kernel
/-- Rows 367976 to 367983. -/
theorem rows045 : run test 367976 8 = true := by decide +kernel
/-- Rows 367984 to 367991. -/
theorem rows046 : run test 367984 8 = true := by decide +kernel
/-- Rows 367992 to 367999. -/
theorem rows047 : run test 367992 8 = true := by decide +kernel
/-- Rows 368000 to 368007. -/
theorem rows048 : run test 368000 8 = true := by decide +kernel
/-- Rows 368008 to 368015. -/
theorem rows049 : run test 368008 8 = true := by decide +kernel
/-- Rows 368016 to 368023. -/
theorem rows050 : run test 368016 8 = true := by decide +kernel
/-- Rows 368024 to 368031. -/
theorem rows051 : run test 368024 8 = true := by decide +kernel
/-- Rows 368032 to 368039. -/
theorem rows052 : run test 368032 8 = true := by decide +kernel
/-- Rows 368040 to 368047. -/
theorem rows053 : run test 368040 8 = true := by decide +kernel
/-- Rows 368048 to 368055. -/
theorem rows054 : run test 368048 8 = true := by decide +kernel
/-- Rows 368056 to 368063. -/
theorem rows055 : run test 368056 8 = true := by decide +kernel
/-- Rows 368064 to 368071. -/
theorem rows056 : run test 368064 8 = true := by decide +kernel
/-- Rows 368072 to 368079. -/
theorem rows057 : run test 368072 8 = true := by decide +kernel
/-- Rows 368080 to 368087. -/
theorem rows058 : run test 368080 8 = true := by decide +kernel
/-- Rows 368088 to 368095. -/
theorem rows059 : run test 368088 8 = true := by decide +kernel
/-- Rows 368096 to 368103. -/
theorem rows060 : run test 368096 8 = true := by decide +kernel
/-- Rows 368104 to 368111. -/
theorem rows061 : run test 368104 8 = true := by decide +kernel
/-- Rows 368112 to 368119. -/
theorem rows062 : run test 368112 8 = true := by decide +kernel
/-- Rows 368120 to 368127. -/
theorem rows063 : run test 368120 8 = true := by decide +kernel
/-- Rows 368128 to 368135. -/
theorem rows064 : run test 368128 8 = true := by decide +kernel
/-- Rows 368136 to 368143. -/
theorem rows065 : run test 368136 8 = true := by decide +kernel
/-- Rows 368144 to 368151. -/
theorem rows066 : run test 368144 8 = true := by decide +kernel
/-- Rows 368152 to 368159. -/
theorem rows067 : run test 368152 8 = true := by decide +kernel
/-- Rows 368160 to 368167. -/
theorem rows068 : run test 368160 8 = true := by decide +kernel
/-- Rows 368168 to 368175. -/
theorem rows069 : run test 368168 8 = true := by decide +kernel
/-- Rows 368176 to 368183. -/
theorem rows070 : run test 368176 8 = true := by decide +kernel
/-- Rows 368184 to 368191. -/
theorem rows071 : run test 368184 8 = true := by decide +kernel
/-- Rows 368192 to 368199. -/
theorem rows072 : run test 368192 8 = true := by decide +kernel
/-- Rows 368200 to 368207. -/
theorem rows073 : run test 368200 8 = true := by decide +kernel
/-- Rows 368208 to 368215. -/
theorem rows074 : run test 368208 8 = true := by decide +kernel
/-- Rows 368216 to 368223. -/
theorem rows075 : run test 368216 8 = true := by decide +kernel
/-- Rows 368224 to 368231. -/
theorem rows076 : run test 368224 8 = true := by decide +kernel
/-- Rows 368232 to 368239. -/
theorem rows077 : run test 368232 8 = true := by decide +kernel
/-- Rows 368240 to 368247. -/
theorem rows078 : run test 368240 8 = true := by decide +kernel
/-- Rows 368248 to 368255. -/
theorem rows079 : run test 368248 8 = true := by decide +kernel
/-- Rows 368256 to 368263. -/
theorem rows080 : run test 368256 8 = true := by decide +kernel
/-- Rows 368264 to 368271. -/
theorem rows081 : run test 368264 8 = true := by decide +kernel
/-- Rows 368272 to 368279. -/
theorem rows082 : run test 368272 8 = true := by decide +kernel
/-- Rows 368280 to 368287. -/
theorem rows083 : run test 368280 8 = true := by decide +kernel
/-- Rows 368288 to 368295. -/
theorem rows084 : run test 368288 8 = true := by decide +kernel
/-- Rows 368296 to 368303. -/
theorem rows085 : run test 368296 8 = true := by decide +kernel
/-- Rows 368304 to 368311. -/
theorem rows086 : run test 368304 8 = true := by decide +kernel
/-- Rows 368312 to 368319. -/
theorem rows087 : run test 368312 8 = true := by decide +kernel
/-- Rows 368320 to 368327. -/
theorem rows088 : run test 368320 8 = true := by decide +kernel
/-- Rows 368328 to 368335. -/
theorem rows089 : run test 368328 8 = true := by decide +kernel
/-- Rows 368336 to 368343. -/
theorem rows090 : run test 368336 8 = true := by decide +kernel
/-- Rows 368344 to 368351. -/
theorem rows091 : run test 368344 8 = true := by decide +kernel
/-- Rows 368352 to 368359. -/
theorem rows092 : run test 368352 8 = true := by decide +kernel
/-- Rows 368360 to 368367. -/
theorem rows093 : run test 368360 8 = true := by decide +kernel
/-- Rows 368368 to 368375. -/
theorem rows094 : run test 368368 8 = true := by decide +kernel
/-- Rows 368376 to 368383. -/
theorem rows095 : run test 368376 8 = true := by decide +kernel
/-- Rows 368384 to 368391. -/
theorem rows096 : run test 368384 8 = true := by decide +kernel
/-- Rows 368392 to 368399. -/
theorem rows097 : run test 368392 8 = true := by decide +kernel
/-- Rows 368400 to 368407. -/
theorem rows098 : run test 368400 8 = true := by decide +kernel
/-- Rows 368408 to 368415. -/
theorem rows099 : run test 368408 8 = true := by decide +kernel
/-- Rows 368416 to 368423. -/
theorem rows100 : run test 368416 8 = true := by decide +kernel
/-- Rows 368424 to 368431. -/
theorem rows101 : run test 368424 8 = true := by decide +kernel
/-- Rows 368432 to 368439. -/
theorem rows102 : run test 368432 8 = true := by decide +kernel
/-- Rows 368440 to 368447. -/
theorem rows103 : run test 368440 8 = true := by decide +kernel
/-- Rows 368448 to 368455. -/
theorem rows104 : run test 368448 8 = true := by decide +kernel
/-- Rows 368456 to 368463. -/
theorem rows105 : run test 368456 8 = true := by decide +kernel
/-- Rows 368464 to 368471. -/
theorem rows106 : run test 368464 8 = true := by decide +kernel
/-- Rows 368472 to 368479. -/
theorem rows107 : run test 368472 8 = true := by decide +kernel
/-- Rows 368480 to 368487. -/
theorem rows108 : run test 368480 8 = true := by decide +kernel
/-- Rows 368488 to 368495. -/
theorem rows109 : run test 368488 8 = true := by decide +kernel
/-- Rows 368496 to 368503. -/
theorem rows110 : run test 368496 8 = true := by decide +kernel
/-- Rows 368504 to 368511. -/
theorem rows111 : run test 368504 8 = true := by decide +kernel
/-- Rows 368512 to 368519. -/
theorem rows112 : run test 368512 8 = true := by decide +kernel
/-- Rows 368520 to 368527. -/
theorem rows113 : run test 368520 8 = true := by decide +kernel
/-- Rows 368528 to 368535. -/
theorem rows114 : run test 368528 8 = true := by decide +kernel
/-- Rows 368536 to 368543. -/
theorem rows115 : run test 368536 8 = true := by decide +kernel
/-- Rows 368544 to 368551. -/
theorem rows116 : run test 368544 8 = true := by decide +kernel
/-- Rows 368552 to 368559. -/
theorem rows117 : run test 368552 8 = true := by decide +kernel
/-- Rows 368560 to 368567. -/
theorem rows118 : run test 368560 8 = true := by decide +kernel
/-- Rows 368568 to 368575. -/
theorem rows119 : run test 368568 8 = true := by decide +kernel
/-- Rows 368576 to 368583. -/
theorem rows120 : run test 368576 8 = true := by decide +kernel
/-- Rows 368584 to 368591. -/
theorem rows121 : run test 368584 8 = true := by decide +kernel
/-- Rows 368592 to 368599. -/
theorem rows122 : run test 368592 8 = true := by decide +kernel
/-- Rows 368600 to 368607. -/
theorem rows123 : run test 368600 8 = true := by decide +kernel
/-- Rows 368608 to 368615. -/
theorem rows124 : run test 368608 8 = true := by decide +kernel
/-- Rows 368616 to 368623. -/
theorem rows125 : run test 368616 8 = true := by decide +kernel
/-- Rows 368624 to 368631. -/
theorem rows126 : run test 368624 8 = true := by decide +kernel
/-- Rows 368632 to 368639. -/
theorem rows127 : run test 368632 8 = true := by decide +kernel

/-- Rows 367616 to 367743 pass. -/
theorem upto0016 : Upto test 367616 128 :=
  Upto.nil (p := test) (a := 367616) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 367616 to 367871 pass. -/
theorem upto0032 : Upto test 367616 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 367616 to 367999 pass. -/
theorem upto0048 : Upto test 367616 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 367616 to 368127 pass. -/
theorem upto0064 : Upto test 367616 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 367616 to 368255 pass. -/
theorem upto0080 : Upto test 367616 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 367616 to 368383 pass. -/
theorem upto0096 : Upto test 367616 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 367616 to 368511 pass. -/
theorem upto0112 : Upto test 367616 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 367616 to 368639 pass. -/
theorem rows : Upto test 367616 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part359
