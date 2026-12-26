import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part177

/-! Rows 296960 to 297983 of the row test, window 290 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part290` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part290
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[715,717,718,719,721,724,725,728,729,730,731,732,1156,1157,1158,1159,
    1160,1161,1162,1163],[290],[89,90,91,144,145],[9776,9777,9778,9779,9780,9781,9782,9783,9784,9785,9786,9787,9793,
    9794,9795,9796,9797,9798,9799,9800,9801,9802,9803,9804,9805,9806,9807,9808,9809,9815,9816,9817,9818,9819,9820,
    9821,9822,9828,9829,9830,9831,9832,9833,9834,9835,9848,9849,9850,9851,9852,9853,9854,9855,9856,9857,9858,9859,
    9860,9861,9862,9863,9864,9887,9888,9889,9890,9891,9892,9894,9895,9896,9897,9899,9900,9901,9902,9904,9905,9906,
    9907,9908,9909,9910,9911,9912,9913,9914,9915,9916,9919,9920,9921,9922,9923,9924,9926,9927,9928,9929,9930,9931,
    9932,9933,9934,9935,9936,9938,9939,9941,9942,9943,9944,9945,9946,9947,9948,9949,9950,13815,13816,13817,13818,
    13819,13820,13822,13824,13826,13827,13828,13829,13830,13831,13832,13833,13834,13835,13836,13838,13839,13840,13841,
    13842,13843,13844,13845,13846,13847,13848,13849,13850,13851,13852,13853,13854,13855,13856,13857,13858,13859,13860,
    13861,13862,13863,13864,13865,13866,13867,13868,13869,13870,13871,13872,13873,13874,13875,13876,13877,13878],[89,
    90,91,144,145],[685,686,687,688,690,691,692,693,694,695,696,697,698,699,700,955,956,957,958,959,960,961,962],[60,
    61],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 730 (.fork 721 (.fork 718 (.fork 717 (.fork 715 (.one 715 Edges.chunk00715) (.one 717
    Edges.chunk00717)) (.one 718 Edges.chunk00718)) (.fork 719 (.one 719 Edges.chunk00719) (.one 721
    Edges.chunk00721))) (.fork 728 (.fork 725 (.fork 724 (.one 724 Edges.chunk00724) (.one 725 Edges.chunk00725))
    (.one 728 Edges.chunk00728)) (.fork 729 (.one 729 Edges.chunk00729) (.one 730 Edges.chunk00730)))) (.fork 1158
    (.fork 1156 (.fork 732 (.fork 731 (.one 731 Edges.chunk00731) (.one 732 Edges.chunk00732)) (.one 1156
    Edges.chunk01156)) (.fork 1157 (.one 1157 Edges.chunk01157) (.one 1158 Edges.chunk01158))) (.fork 1161
    (.fork 1160 (.fork 1159 (.one 1159 Edges.chunk01159) (.one 1160 Edges.chunk01160)) (.one 1161 Edges.chunk01161))
    (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1163 Edges.chunk01163)))))
  gauge := ChunkTree.get (.one 290 Gauges.chunk00290)
  start := ChunkTree.get (.fork 91 (.fork 90 (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 90
    OutputStarts.chunk00090)) (.one 91 OutputStarts.chunk00091)) (.fork 144 (.one 144 OutputStarts.chunk00144)
    (.one 145 OutputStarts.chunk00145)))
  out := ChunkTree.get (.fork 9916 (.fork 9835 (.fork 9803 (.fork 9787 (.fork 9781 (.fork 9778 (.fork 9777
    (.fork 9776 (.one 9776 Outputs.chunk09776) (.one 9777 Outputs.chunk09777)) (.one 9778 Outputs.chunk09778))
    (.fork 9780 (.fork 9779 (.one 9779 Outputs.chunk09779) (.one 9780 Outputs.chunk09780)) (.one 9781
    Outputs.chunk09781))) (.fork 9784 (.fork 9783 (.fork 9782 (.one 9782 Outputs.chunk09782) (.one 9783
    Outputs.chunk09783)) (.one 9784 Outputs.chunk09784)) (.fork 9786 (.fork 9785 (.one 9785 Outputs.chunk09785)
    (.one 9786 Outputs.chunk09786)) (.one 9787 Outputs.chunk09787)))) (.fork 9798 (.fork 9795 (.fork 9794 (.fork 9793
    (.one 9793 Outputs.chunk09793) (.one 9794 Outputs.chunk09794)) (.one 9795 Outputs.chunk09795)) (.fork 9797
    (.fork 9796 (.one 9796 Outputs.chunk09796) (.one 9797 Outputs.chunk09797)) (.one 9798 Outputs.chunk09798)))
    (.fork 9801 (.fork 9800 (.fork 9799 (.one 9799 Outputs.chunk09799) (.one 9800 Outputs.chunk09800)) (.one 9801
    Outputs.chunk09801)) (.fork 9802 (.one 9802 Outputs.chunk09802) (.one 9803 Outputs.chunk09803))))) (.fork 9819
    (.fork 9809 (.fork 9806 (.fork 9805 (.fork 9804 (.one 9804 Outputs.chunk09804) (.one 9805 Outputs.chunk09805))
    (.one 9806 Outputs.chunk09806)) (.fork 9808 (.fork 9807 (.one 9807 Outputs.chunk09807) (.one 9808
    Outputs.chunk09808)) (.one 9809 Outputs.chunk09809))) (.fork 9817 (.fork 9816 (.fork 9815 (.one 9815
    Outputs.chunk09815) (.one 9816 Outputs.chunk09816)) (.one 9817 Outputs.chunk09817)) (.fork 9818 (.one 9818
    Outputs.chunk09818) (.one 9819 Outputs.chunk09819)))) (.fork 9830 (.fork 9822 (.fork 9821 (.fork 9820 (.one 9820
    Outputs.chunk09820) (.one 9821 Outputs.chunk09821)) (.one 9822 Outputs.chunk09822)) (.fork 9829 (.fork 9828
    (.one 9828 Outputs.chunk09828) (.one 9829 Outputs.chunk09829)) (.one 9830 Outputs.chunk09830))) (.fork 9833
    (.fork 9832 (.fork 9831 (.one 9831 Outputs.chunk09831) (.one 9832 Outputs.chunk09832)) (.one 9833
    Outputs.chunk09833)) (.fork 9834 (.one 9834 Outputs.chunk09834) (.one 9835 Outputs.chunk09835)))))) (.fork 9891
    (.fork 9858 (.fork 9853 (.fork 9850 (.fork 9849 (.fork 9848 (.one 9848 Outputs.chunk09848) (.one 9849
    Outputs.chunk09849)) (.one 9850 Outputs.chunk09850)) (.fork 9852 (.fork 9851 (.one 9851 Outputs.chunk09851)
    (.one 9852 Outputs.chunk09852)) (.one 9853 Outputs.chunk09853))) (.fork 9856 (.fork 9855 (.fork 9854 (.one 9854
    Outputs.chunk09854) (.one 9855 Outputs.chunk09855)) (.one 9856 Outputs.chunk09856)) (.fork 9857 (.one 9857
    Outputs.chunk09857) (.one 9858 Outputs.chunk09858)))) (.fork 9864 (.fork 9861 (.fork 9860 (.fork 9859 (.one 9859
    Outputs.chunk09859) (.one 9860 Outputs.chunk09860)) (.one 9861 Outputs.chunk09861)) (.fork 9863 (.fork 9862
    (.one 9862 Outputs.chunk09862) (.one 9863 Outputs.chunk09863)) (.one 9864 Outputs.chunk09864))) (.fork 9889
    (.fork 9888 (.fork 9887 (.one 9887 Outputs.chunk09887) (.one 9888 Outputs.chunk09888)) (.one 9889
    Outputs.chunk09889)) (.fork 9890 (.one 9890 Outputs.chunk09890) (.one 9891 Outputs.chunk09891))))) (.fork 9905
    (.fork 9899 (.fork 9895 (.fork 9894 (.fork 9892 (.one 9892 Outputs.chunk09892) (.one 9894 Outputs.chunk09894))
    (.one 9895 Outputs.chunk09895)) (.fork 9897 (.fork 9896 (.one 9896 Outputs.chunk09896) (.one 9897
    Outputs.chunk09897)) (.one 9899 Outputs.chunk09899))) (.fork 9902 (.fork 9901 (.fork 9900 (.one 9900
    Outputs.chunk09900) (.one 9901 Outputs.chunk09901)) (.one 9902 Outputs.chunk09902)) (.fork 9904 (.one 9904
    Outputs.chunk09904) (.one 9905 Outputs.chunk09905)))) (.fork 9911 (.fork 9908 (.fork 9907 (.fork 9906 (.one 9906
    Outputs.chunk09906) (.one 9907 Outputs.chunk09907)) (.one 9908 Outputs.chunk09908)) (.fork 9910 (.fork 9909
    (.one 9909 Outputs.chunk09909) (.one 9910 Outputs.chunk09910)) (.one 9911 Outputs.chunk09911))) (.fork 9914
    (.fork 9913 (.fork 9912 (.one 9912 Outputs.chunk09912) (.one 9913 Outputs.chunk09913)) (.one 9914
    Outputs.chunk09914)) (.fork 9915 (.one 9915 Outputs.chunk09915) (.one 9916 Outputs.chunk09916))))))) (.fork 13833
    (.fork 9944 (.fork 9931 (.fork 9924 (.fork 9921 (.fork 9920 (.fork 9919 (.one 9919 Outputs.chunk09919) (.one 9920
    Outputs.chunk09920)) (.one 9921 Outputs.chunk09921)) (.fork 9923 (.fork 9922 (.one 9922 Outputs.chunk09922)
    (.one 9923 Outputs.chunk09923)) (.one 9924 Outputs.chunk09924))) (.fork 9928 (.fork 9927 (.fork 9926 (.one 9926
    Outputs.chunk09926) (.one 9927 Outputs.chunk09927)) (.one 9928 Outputs.chunk09928)) (.fork 9930 (.fork 9929
    (.one 9929 Outputs.chunk09929) (.one 9930 Outputs.chunk09930)) (.one 9931 Outputs.chunk09931)))) (.fork 9938
    (.fork 9934 (.fork 9933 (.fork 9932 (.one 9932 Outputs.chunk09932) (.one 9933 Outputs.chunk09933)) (.one 9934
    Outputs.chunk09934)) (.fork 9936 (.fork 9935 (.one 9935 Outputs.chunk09935) (.one 9936 Outputs.chunk09936))
    (.one 9938 Outputs.chunk09938))) (.fork 9942 (.fork 9941 (.fork 9939 (.one 9939 Outputs.chunk09939) (.one 9941
    Outputs.chunk09941)) (.one 9942 Outputs.chunk09942)) (.fork 9943 (.one 9943 Outputs.chunk09943) (.one 9944
    Outputs.chunk09944))))) (.fork 13819 (.fork 9950 (.fork 9947 (.fork 9946 (.fork 9945 (.one 9945
    Outputs.chunk09945) (.one 9946 Outputs.chunk09946)) (.one 9947 Outputs.chunk09947)) (.fork 9949 (.fork 9948
    (.one 9948 Outputs.chunk09948) (.one 9949 Outputs.chunk09949)) (.one 9950 Outputs.chunk09950))) (.fork 13817
    (.fork 13816 (.fork 13815 (.one 13815 Outputs.chunk13815) (.one 13816 Outputs.chunk13816)) (.one 13817
    Outputs.chunk13817)) (.fork 13818 (.one 13818 Outputs.chunk13818) (.one 13819 Outputs.chunk13819)))) (.fork 13828
    (.fork 13824 (.fork 13822 (.fork 13820 (.one 13820 Outputs.chunk13820) (.one 13822 Outputs.chunk13822))
    (.one 13824 Outputs.chunk13824)) (.fork 13827 (.fork 13826 (.one 13826 Outputs.chunk13826) (.one 13827
    Outputs.chunk13827)) (.one 13828 Outputs.chunk13828))) (.fork 13831 (.fork 13830 (.fork 13829 (.one 13829
    Outputs.chunk13829) (.one 13830 Outputs.chunk13830)) (.one 13831 Outputs.chunk13831)) (.fork 13832 (.one 13832
    Outputs.chunk13832) (.one 13833 Outputs.chunk13833)))))) (.fork 13856 (.fork 13845 (.fork 13840 (.fork 13836
    (.fork 13835 (.fork 13834 (.one 13834 Outputs.chunk13834) (.one 13835 Outputs.chunk13835)) (.one 13836
    Outputs.chunk13836)) (.fork 13839 (.fork 13838 (.one 13838 Outputs.chunk13838) (.one 13839 Outputs.chunk13839))
    (.one 13840 Outputs.chunk13840))) (.fork 13843 (.fork 13842 (.fork 13841 (.one 13841 Outputs.chunk13841)
    (.one 13842 Outputs.chunk13842)) (.one 13843 Outputs.chunk13843)) (.fork 13844 (.one 13844 Outputs.chunk13844)
    (.one 13845 Outputs.chunk13845)))) (.fork 13851 (.fork 13848 (.fork 13847 (.fork 13846 (.one 13846
    Outputs.chunk13846) (.one 13847 Outputs.chunk13847)) (.one 13848 Outputs.chunk13848)) (.fork 13850 (.fork 13849
    (.one 13849 Outputs.chunk13849) (.one 13850 Outputs.chunk13850)) (.one 13851 Outputs.chunk13851))) (.fork 13854
    (.fork 13853 (.fork 13852 (.one 13852 Outputs.chunk13852) (.one 13853 Outputs.chunk13853)) (.one 13854
    Outputs.chunk13854)) (.fork 13855 (.one 13855 Outputs.chunk13855) (.one 13856 Outputs.chunk13856)))))
    (.fork 13867 (.fork 13862 (.fork 13859 (.fork 13858 (.fork 13857 (.one 13857 Outputs.chunk13857) (.one 13858
    Outputs.chunk13858)) (.one 13859 Outputs.chunk13859)) (.fork 13861 (.fork 13860 (.one 13860 Outputs.chunk13860)
    (.one 13861 Outputs.chunk13861)) (.one 13862 Outputs.chunk13862))) (.fork 13865 (.fork 13864 (.fork 13863
    (.one 13863 Outputs.chunk13863) (.one 13864 Outputs.chunk13864)) (.one 13865 Outputs.chunk13865)) (.fork 13866
    (.one 13866 Outputs.chunk13866) (.one 13867 Outputs.chunk13867)))) (.fork 13873 (.fork 13870 (.fork 13869
    (.fork 13868 (.one 13868 Outputs.chunk13868) (.one 13869 Outputs.chunk13869)) (.one 13870 Outputs.chunk13870))
    (.fork 13872 (.fork 13871 (.one 13871 Outputs.chunk13871) (.one 13872 Outputs.chunk13872)) (.one 13873
    Outputs.chunk13873))) (.fork 13876 (.fork 13875 (.fork 13874 (.one 13874 Outputs.chunk13874) (.one 13875
    Outputs.chunk13875)) (.one 13876 Outputs.chunk13876)) (.fork 13877 (.one 13877 Outputs.chunk13877) (.one 13878
    Outputs.chunk13878))))))))
  cstart := ChunkTree.get (.fork 91 (.fork 90 (.fork 89 (.one 89 CopyStarts.chunk00089) (.one 90
    CopyStarts.chunk00090)) (.one 91 CopyStarts.chunk00091)) (.fork 144 (.one 144 CopyStarts.chunk00144) (.one 145
    CopyStarts.chunk00145)))
  copy := ChunkTree.get (.fork 697 (.fork 691 (.fork 687 (.fork 686 (.fork 685 (.one 685 Copies.chunk00685) (.one 686
    Copies.chunk00686)) (.one 687 Copies.chunk00687)) (.fork 690 (.fork 688 (.one 688 Copies.chunk00688) (.one 690
    Copies.chunk00690)) (.one 691 Copies.chunk00691))) (.fork 694 (.fork 693 (.fork 692 (.one 692 Copies.chunk00692)
    (.one 693 Copies.chunk00693)) (.one 694 Copies.chunk00694)) (.fork 696 (.fork 695 (.one 695 Copies.chunk00695)
    (.one 696 Copies.chunk00696)) (.one 697 Copies.chunk00697)))) (.fork 957 (.fork 700 (.fork 699 (.fork 698
    (.one 698 Copies.chunk00698) (.one 699 Copies.chunk00699)) (.one 700 Copies.chunk00700)) (.fork 956 (.fork 955
    (.one 955 Copies.chunk00955) (.one 956 Copies.chunk00956)) (.one 957 Copies.chunk00957))) (.fork 960 (.fork 959
    (.fork 958 (.one 958 Copies.chunk00958) (.one 959 Copies.chunk00959)) (.one 960 Copies.chunk00960)) (.fork 961
    (.one 961 Copies.chunk00961) (.one 962 Copies.chunk00962)))))
  label := ChunkTree.get (.fork 60 (.one 60 Labels.chunk00060) (.one 61 Labels.chunk00061))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 296960 to 296967. -/
theorem rows000 : run test 296960 8 = true := by decide +kernel
/-- Rows 296968 to 296975. -/
theorem rows001 : run test 296968 8 = true := by decide +kernel
/-- Rows 296976 to 296983. -/
theorem rows002 : run test 296976 8 = true := by decide +kernel
/-- Rows 296984 to 296991. -/
theorem rows003 : run test 296984 8 = true := by decide +kernel
/-- Rows 296992 to 296999. -/
theorem rows004 : run test 296992 8 = true := by decide +kernel
/-- Rows 297000 to 297007. -/
theorem rows005 : run test 297000 8 = true := by decide +kernel
/-- Rows 297008 to 297015. -/
theorem rows006 : run test 297008 8 = true := by decide +kernel
/-- Rows 297016 to 297023. -/
theorem rows007 : run test 297016 8 = true := by decide +kernel
/-- Rows 297024 to 297031. -/
theorem rows008 : run test 297024 8 = true := by decide +kernel
/-- Rows 297032 to 297039. -/
theorem rows009 : run test 297032 8 = true := by decide +kernel
/-- Rows 297040 to 297047. -/
theorem rows010 : run test 297040 8 = true := by decide +kernel
/-- Rows 297048 to 297055. -/
theorem rows011 : run test 297048 8 = true := by decide +kernel
/-- Rows 297056 to 297063. -/
theorem rows012 : run test 297056 8 = true := by decide +kernel
/-- Rows 297064 to 297071. -/
theorem rows013 : run test 297064 8 = true := by decide +kernel
/-- Rows 297072 to 297079. -/
theorem rows014 : run test 297072 8 = true := by decide +kernel
/-- Rows 297080 to 297087. -/
theorem rows015 : run test 297080 8 = true := by decide +kernel
/-- Rows 297088 to 297095. -/
theorem rows016 : run test 297088 8 = true := by decide +kernel
/-- Rows 297096 to 297103. -/
theorem rows017 : run test 297096 8 = true := by decide +kernel
/-- Rows 297104 to 297111. -/
theorem rows018 : run test 297104 8 = true := by decide +kernel
/-- Rows 297112 to 297119. -/
theorem rows019 : run test 297112 8 = true := by decide +kernel
/-- Rows 297120 to 297127. -/
theorem rows020 : run test 297120 8 = true := by decide +kernel
/-- Rows 297128 to 297135. -/
theorem rows021 : run test 297128 8 = true := by decide +kernel
/-- Rows 297136 to 297143. -/
theorem rows022 : run test 297136 8 = true := by decide +kernel
/-- Rows 297144 to 297151. -/
theorem rows023 : run test 297144 8 = true := by decide +kernel
/-- Rows 297152 to 297159. -/
theorem rows024 : run test 297152 8 = true := by decide +kernel
/-- Rows 297160 to 297167. -/
theorem rows025 : run test 297160 8 = true := by decide +kernel
/-- Rows 297168 to 297175. -/
theorem rows026 : run test 297168 8 = true := by decide +kernel
/-- Rows 297176 to 297183. -/
theorem rows027 : run test 297176 8 = true := by decide +kernel
/-- Rows 297184 to 297191. -/
theorem rows028 : run test 297184 8 = true := by decide +kernel
/-- Rows 297192 to 297199. -/
theorem rows029 : run test 297192 8 = true := by decide +kernel
/-- Rows 297200 to 297207. -/
theorem rows030 : run test 297200 8 = true := by decide +kernel
/-- Rows 297208 to 297215. -/
theorem rows031 : run test 297208 8 = true := by decide +kernel
/-- Rows 297216 to 297223. -/
theorem rows032 : run test 297216 8 = true := by decide +kernel
/-- Rows 297224 to 297231. -/
theorem rows033 : run test 297224 8 = true := by decide +kernel
/-- Rows 297232 to 297239. -/
theorem rows034 : run test 297232 8 = true := by decide +kernel
/-- Rows 297240 to 297247. -/
theorem rows035 : run test 297240 8 = true := by decide +kernel
/-- Rows 297248 to 297255. -/
theorem rows036 : run test 297248 8 = true := by decide +kernel
/-- Rows 297256 to 297263. -/
theorem rows037 : run test 297256 8 = true := by decide +kernel
/-- Rows 297264 to 297271. -/
theorem rows038 : run test 297264 8 = true := by decide +kernel
/-- Rows 297272 to 297279. -/
theorem rows039 : run test 297272 8 = true := by decide +kernel
/-- Rows 297280 to 297287. -/
theorem rows040 : run test 297280 8 = true := by decide +kernel
/-- Rows 297288 to 297295. -/
theorem rows041 : run test 297288 8 = true := by decide +kernel
/-- Rows 297296 to 297303. -/
theorem rows042 : run test 297296 8 = true := by decide +kernel
/-- Rows 297304 to 297311. -/
theorem rows043 : run test 297304 8 = true := by decide +kernel
/-- Rows 297312 to 297319. -/
theorem rows044 : run test 297312 8 = true := by decide +kernel
/-- Rows 297320 to 297327. -/
theorem rows045 : run test 297320 8 = true := by decide +kernel
/-- Rows 297328 to 297335. -/
theorem rows046 : run test 297328 8 = true := by decide +kernel
/-- Rows 297336 to 297343. -/
theorem rows047 : run test 297336 8 = true := by decide +kernel
/-- Rows 297344 to 297351. -/
theorem rows048 : run test 297344 8 = true := by decide +kernel
/-- Rows 297352 to 297359. -/
theorem rows049 : run test 297352 8 = true := by decide +kernel
/-- Rows 297360 to 297367. -/
theorem rows050 : run test 297360 8 = true := by decide +kernel
/-- Rows 297368 to 297375. -/
theorem rows051 : run test 297368 8 = true := by decide +kernel
/-- Rows 297376 to 297383. -/
theorem rows052 : run test 297376 8 = true := by decide +kernel
/-- Rows 297384 to 297391. -/
theorem rows053 : run test 297384 8 = true := by decide +kernel
/-- Rows 297392 to 297399. -/
theorem rows054 : run test 297392 8 = true := by decide +kernel
/-- Rows 297400 to 297407. -/
theorem rows055 : run test 297400 8 = true := by decide +kernel
/-- Rows 297408 to 297415. -/
theorem rows056 : run test 297408 8 = true := by decide +kernel
/-- Rows 297416 to 297423. -/
theorem rows057 : run test 297416 8 = true := by decide +kernel
/-- Rows 297424 to 297431. -/
theorem rows058 : run test 297424 8 = true := by decide +kernel
/-- Rows 297432 to 297439. -/
theorem rows059 : run test 297432 8 = true := by decide +kernel
/-- Rows 297440 to 297447. -/
theorem rows060 : run test 297440 8 = true := by decide +kernel
/-- Rows 297448 to 297455. -/
theorem rows061 : run test 297448 8 = true := by decide +kernel
/-- Rows 297456 to 297463. -/
theorem rows062 : run test 297456 8 = true := by decide +kernel
/-- Rows 297464 to 297471. -/
theorem rows063 : run test 297464 8 = true := by decide +kernel
/-- Rows 297472 to 297479. -/
theorem rows064 : run test 297472 8 = true := by decide +kernel
/-- Rows 297480 to 297487. -/
theorem rows065 : run test 297480 8 = true := by decide +kernel
/-- Rows 297488 to 297495. -/
theorem rows066 : run test 297488 8 = true := by decide +kernel
/-- Rows 297496 to 297503. -/
theorem rows067 : run test 297496 8 = true := by decide +kernel
/-- Rows 297504 to 297511. -/
theorem rows068 : run test 297504 8 = true := by decide +kernel
/-- Rows 297512 to 297519. -/
theorem rows069 : run test 297512 8 = true := by decide +kernel
/-- Rows 297520 to 297527. -/
theorem rows070 : run test 297520 8 = true := by decide +kernel
/-- Rows 297528 to 297535. -/
theorem rows071 : run test 297528 8 = true := by decide +kernel
/-- Rows 297536 to 297543. -/
theorem rows072 : run test 297536 8 = true := by decide +kernel
/-- Rows 297544 to 297551. -/
theorem rows073 : run test 297544 8 = true := by decide +kernel
/-- Rows 297552 to 297559. -/
theorem rows074 : run test 297552 8 = true := by decide +kernel
/-- Rows 297560 to 297567. -/
theorem rows075 : run test 297560 8 = true := by decide +kernel
/-- Rows 297568 to 297575. -/
theorem rows076 : run test 297568 8 = true := by decide +kernel
/-- Rows 297576 to 297583. -/
theorem rows077 : run test 297576 8 = true := by decide +kernel
/-- Rows 297584 to 297591. -/
theorem rows078 : run test 297584 8 = true := by decide +kernel
/-- Rows 297592 to 297599. -/
theorem rows079 : run test 297592 8 = true := by decide +kernel
/-- Rows 297600 to 297607. -/
theorem rows080 : run test 297600 8 = true := by decide +kernel
/-- Rows 297608 to 297615. -/
theorem rows081 : run test 297608 8 = true := by decide +kernel
/-- Rows 297616 to 297623. -/
theorem rows082 : run test 297616 8 = true := by decide +kernel
/-- Rows 297624 to 297631. -/
theorem rows083 : run test 297624 8 = true := by decide +kernel
/-- Rows 297632 to 297639. -/
theorem rows084 : run test 297632 8 = true := by decide +kernel
/-- Rows 297640 to 297647. -/
theorem rows085 : run test 297640 8 = true := by decide +kernel
/-- Rows 297648 to 297655. -/
theorem rows086 : run test 297648 8 = true := by decide +kernel
/-- Rows 297656 to 297663. -/
theorem rows087 : run test 297656 8 = true := by decide +kernel
/-- Rows 297664 to 297671. -/
theorem rows088 : run test 297664 8 = true := by decide +kernel
/-- Rows 297672 to 297679. -/
theorem rows089 : run test 297672 8 = true := by decide +kernel
/-- Rows 297680 to 297687. -/
theorem rows090 : run test 297680 8 = true := by decide +kernel
/-- Rows 297688 to 297695. -/
theorem rows091 : run test 297688 8 = true := by decide +kernel
/-- Rows 297696 to 297703. -/
theorem rows092 : run test 297696 8 = true := by decide +kernel
/-- Rows 297704 to 297711. -/
theorem rows093 : run test 297704 8 = true := by decide +kernel
/-- Rows 297712 to 297719. -/
theorem rows094 : run test 297712 8 = true := by decide +kernel
/-- Rows 297720 to 297727. -/
theorem rows095 : run test 297720 8 = true := by decide +kernel
/-- Rows 297728 to 297735. -/
theorem rows096 : run test 297728 8 = true := by decide +kernel
/-- Rows 297736 to 297743. -/
theorem rows097 : run test 297736 8 = true := by decide +kernel
/-- Rows 297744 to 297751. -/
theorem rows098 : run test 297744 8 = true := by decide +kernel
/-- Rows 297752 to 297759. -/
theorem rows099 : run test 297752 8 = true := by decide +kernel
/-- Rows 297760 to 297767. -/
theorem rows100 : run test 297760 8 = true := by decide +kernel
/-- Rows 297768 to 297775. -/
theorem rows101 : run test 297768 8 = true := by decide +kernel
/-- Rows 297776 to 297783. -/
theorem rows102 : run test 297776 8 = true := by decide +kernel
/-- Rows 297784 to 297791. -/
theorem rows103 : run test 297784 8 = true := by decide +kernel
/-- Rows 297792 to 297799. -/
theorem rows104 : run test 297792 8 = true := by decide +kernel
/-- Rows 297800 to 297807. -/
theorem rows105 : run test 297800 8 = true := by decide +kernel
/-- Rows 297808 to 297815. -/
theorem rows106 : run test 297808 8 = true := by decide +kernel
/-- Rows 297816 to 297823. -/
theorem rows107 : run test 297816 8 = true := by decide +kernel
/-- Rows 297824 to 297831. -/
theorem rows108 : run test 297824 8 = true := by decide +kernel
/-- Rows 297832 to 297839. -/
theorem rows109 : run test 297832 8 = true := by decide +kernel
/-- Rows 297840 to 297847. -/
theorem rows110 : run test 297840 8 = true := by decide +kernel
/-- Rows 297848 to 297855. -/
theorem rows111 : run test 297848 8 = true := by decide +kernel
/-- Rows 297856 to 297863. -/
theorem rows112 : run test 297856 8 = true := by decide +kernel
/-- Rows 297864 to 297871. -/
theorem rows113 : run test 297864 8 = true := by decide +kernel
/-- Rows 297872 to 297879. -/
theorem rows114 : run test 297872 8 = true := by decide +kernel
/-- Rows 297880 to 297887. -/
theorem rows115 : run test 297880 8 = true := by decide +kernel
/-- Rows 297888 to 297895. -/
theorem rows116 : run test 297888 8 = true := by decide +kernel
/-- Rows 297896 to 297903. -/
theorem rows117 : run test 297896 8 = true := by decide +kernel
/-- Rows 297904 to 297911. -/
theorem rows118 : run test 297904 8 = true := by decide +kernel
/-- Rows 297912 to 297919. -/
theorem rows119 : run test 297912 8 = true := by decide +kernel
/-- Rows 297920 to 297927. -/
theorem rows120 : run test 297920 8 = true := by decide +kernel
/-- Rows 297928 to 297935. -/
theorem rows121 : run test 297928 8 = true := by decide +kernel
/-- Rows 297936 to 297943. -/
theorem rows122 : run test 297936 8 = true := by decide +kernel
/-- Rows 297944 to 297951. -/
theorem rows123 : run test 297944 8 = true := by decide +kernel
/-- Rows 297952 to 297959. -/
theorem rows124 : run test 297952 8 = true := by decide +kernel
/-- Rows 297960 to 297967. -/
theorem rows125 : run test 297960 8 = true := by decide +kernel
/-- Rows 297968 to 297975. -/
theorem rows126 : run test 297968 8 = true := by decide +kernel
/-- Rows 297976 to 297983. -/
theorem rows127 : run test 297976 8 = true := by decide +kernel

/-- Rows 296960 to 297087 pass. -/
theorem upto0016 : Upto test 296960 128 :=
  Upto.nil (p := test) (a := 296960) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 296960 to 297215 pass. -/
theorem upto0032 : Upto test 296960 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 296960 to 297343 pass. -/
theorem upto0048 : Upto test 296960 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 296960 to 297471 pass. -/
theorem upto0064 : Upto test 296960 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 296960 to 297599 pass. -/
theorem upto0080 : Upto test 296960 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 296960 to 297727 pass. -/
theorem upto0096 : Upto test 296960 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 296960 to 297855 pass. -/
theorem upto0112 : Upto test 296960 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 296960 to 297983 pass. -/
theorem rows : Upto test 296960 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part290
