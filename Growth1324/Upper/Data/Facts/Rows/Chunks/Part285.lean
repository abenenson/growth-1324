import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part113
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175

/-! Rows 291840 to 292863 of the row test, window 285 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part285` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part285
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[629,631,633,637,638,639,640,641,642,643,644,646,649,650,674,1127,
    1128,1129,1130,1131,1138,1139,1140,1141,1142,1143],[285],[78,79,80,81,84,140,141,142,143],[8864,8865,8866,8867,
    8873,8874,8875,8876,8877,8878,8879,8880,8887,8888,8889,8890,8891,8892,8893,8894,8923,8924,8925,8926,8927,8928,
    8929,8930,8931,8932,8933,8934,8935,8936,8937,8938,8939,8940,8941,8942,8943,8944,8945,8946,8947,8948,8949,8950,
    8951,8952,8953,8954,8955,8962,8963,8964,8965,8966,8967,8968,8969,8970,8971,8972,8973,8974,8975,8976,8977,8978,
    8979,8980,8981,8982,8983,8984,8985,8986,8987,8988,8989,8990,8991,8992,8993,8994,9000,9001,9002,9003,9004,9005,
    9006,9007,9008,9009,9010,9011,9012,9013,9014,9015,9022,9023,9024,9025,9026,9027,9028,9029,9035,9036,9037,9038,
    9039,9040,9041,9042,9055,9056,9057,9058,9059,9060,9061,9062,9063,9064,9065,9066,9067,9068,9069,9070,9071,9224,
    13581,13583,13584,13585,13590,13591,13592,13593,13594,13595,13596,13597,13598,13599,13600,13602,13603,13604,13605,
    13606,13607,13608,13610,13611,13612,13662,13664,13665,13671,13672,13673,13674,13675,13676,13677,13678,13679,13680,
    13681,13682,13683,13684,13685,13686,13687,13688,13689,13690,13691,13692,13693,13694,13695,13696],[79,80,81,141,
    142,143],[607,608,609,610,611,612,614,615,930,931,932,933,934],[56],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 649 (.fork 640 (.fork 637 (.fork 631 (.fork 629 (.one 629 Edges.chunk00629) (.one 631
    Edges.chunk00631)) (.fork 633 (.one 633 Edges.chunk00633) (.one 637 Edges.chunk00637))) (.fork 639 (.fork 638
    (.one 638 Edges.chunk00638) (.one 639 Edges.chunk00639)) (.one 640 Edges.chunk00640))) (.fork 643 (.fork 642
    (.fork 641 (.one 641 Edges.chunk00641) (.one 642 Edges.chunk00642)) (.one 643 Edges.chunk00643)) (.fork 646
    (.fork 644 (.one 644 Edges.chunk00644) (.one 646 Edges.chunk00646)) (.one 649 Edges.chunk00649)))) (.fork 1131
    (.fork 1128 (.fork 674 (.fork 650 (.one 650 Edges.chunk00650) (.one 674 Edges.chunk00674)) (.fork 1127 (.one 1127
    Edges.chunk01127) (.one 1128 Edges.chunk01128))) (.fork 1130 (.fork 1129 (.one 1129 Edges.chunk01129) (.one 1130
    Edges.chunk01130)) (.one 1131 Edges.chunk01131))) (.fork 1140 (.fork 1139 (.fork 1138 (.one 1138
    Edges.chunk01138) (.one 1139 Edges.chunk01139)) (.one 1140 Edges.chunk01140)) (.fork 1142 (.fork 1141 (.one 1141
    Edges.chunk01141) (.one 1142 Edges.chunk01142)) (.one 1143 Edges.chunk01143)))))
  gauge := ChunkTree.get (.one 285 Gauges.chunk00285)
  start := ChunkTree.get (.fork 84 (.fork 80 (.fork 79 (.fork 78 (.one 78 OutputStarts.chunk00078) (.one 79
    OutputStarts.chunk00079)) (.one 80 OutputStarts.chunk00080)) (.fork 81 (.one 81 OutputStarts.chunk00081) (.one 84
    OutputStarts.chunk00084))) (.fork 141 (.fork 140 (.one 140 OutputStarts.chunk00140) (.one 141
    OutputStarts.chunk00141)) (.fork 142 (.one 142 OutputStarts.chunk00142) (.one 143 OutputStarts.chunk00143))))
  out := ChunkTree.get (.fork 9008 (.fork 8950 (.fork 8926 (.fork 8880 (.fork 8874 (.fork 8866 (.fork 8865
    (.fork 8864 (.one 8864 Outputs.chunk08864) (.one 8865 Outputs.chunk08865)) (.one 8866 Outputs.chunk08866))
    (.fork 8873 (.fork 8867 (.one 8867 Outputs.chunk08867) (.one 8873 Outputs.chunk08873)) (.one 8874
    Outputs.chunk08874))) (.fork 8877 (.fork 8876 (.fork 8875 (.one 8875 Outputs.chunk08875) (.one 8876
    Outputs.chunk08876)) (.one 8877 Outputs.chunk08877)) (.fork 8879 (.fork 8878 (.one 8878 Outputs.chunk08878)
    (.one 8879 Outputs.chunk08879)) (.one 8880 Outputs.chunk08880)))) (.fork 8892 (.fork 8889 (.fork 8888 (.fork 8887
    (.one 8887 Outputs.chunk08887) (.one 8888 Outputs.chunk08888)) (.one 8889 Outputs.chunk08889)) (.fork 8891
    (.fork 8890 (.one 8890 Outputs.chunk08890) (.one 8891 Outputs.chunk08891)) (.one 8892 Outputs.chunk08892)))
    (.fork 8923 (.fork 8894 (.fork 8893 (.one 8893 Outputs.chunk08893) (.one 8894 Outputs.chunk08894)) (.one 8923
    Outputs.chunk08923)) (.fork 8925 (.fork 8924 (.one 8924 Outputs.chunk08924) (.one 8925 Outputs.chunk08925))
    (.one 8926 Outputs.chunk08926))))) (.fork 8938 (.fork 8932 (.fork 8929 (.fork 8928 (.fork 8927 (.one 8927
    Outputs.chunk08927) (.one 8928 Outputs.chunk08928)) (.one 8929 Outputs.chunk08929)) (.fork 8931 (.fork 8930
    (.one 8930 Outputs.chunk08930) (.one 8931 Outputs.chunk08931)) (.one 8932 Outputs.chunk08932))) (.fork 8935
    (.fork 8934 (.fork 8933 (.one 8933 Outputs.chunk08933) (.one 8934 Outputs.chunk08934)) (.one 8935
    Outputs.chunk08935)) (.fork 8937 (.fork 8936 (.one 8936 Outputs.chunk08936) (.one 8937 Outputs.chunk08937))
    (.one 8938 Outputs.chunk08938)))) (.fork 8944 (.fork 8941 (.fork 8940 (.fork 8939 (.one 8939 Outputs.chunk08939)
    (.one 8940 Outputs.chunk08940)) (.one 8941 Outputs.chunk08941)) (.fork 8943 (.fork 8942 (.one 8942
    Outputs.chunk08942) (.one 8943 Outputs.chunk08943)) (.one 8944 Outputs.chunk08944))) (.fork 8947 (.fork 8946
    (.fork 8945 (.one 8945 Outputs.chunk08945) (.one 8946 Outputs.chunk08946)) (.one 8947 Outputs.chunk08947))
    (.fork 8949 (.fork 8948 (.one 8948 Outputs.chunk08948) (.one 8949 Outputs.chunk08949)) (.one 8950
    Outputs.chunk08950)))))) (.fork 8980 (.fork 8968 (.fork 8962 (.fork 8953 (.fork 8952 (.fork 8951 (.one 8951
    Outputs.chunk08951) (.one 8952 Outputs.chunk08952)) (.one 8953 Outputs.chunk08953)) (.fork 8955 (.fork 8954
    (.one 8954 Outputs.chunk08954) (.one 8955 Outputs.chunk08955)) (.one 8962 Outputs.chunk08962))) (.fork 8965
    (.fork 8964 (.fork 8963 (.one 8963 Outputs.chunk08963) (.one 8964 Outputs.chunk08964)) (.one 8965
    Outputs.chunk08965)) (.fork 8967 (.fork 8966 (.one 8966 Outputs.chunk08966) (.one 8967 Outputs.chunk08967))
    (.one 8968 Outputs.chunk08968)))) (.fork 8974 (.fork 8971 (.fork 8970 (.fork 8969 (.one 8969 Outputs.chunk08969)
    (.one 8970 Outputs.chunk08970)) (.one 8971 Outputs.chunk08971)) (.fork 8973 (.fork 8972 (.one 8972
    Outputs.chunk08972) (.one 8973 Outputs.chunk08973)) (.one 8974 Outputs.chunk08974))) (.fork 8977 (.fork 8976
    (.fork 8975 (.one 8975 Outputs.chunk08975) (.one 8976 Outputs.chunk08976)) (.one 8977 Outputs.chunk08977))
    (.fork 8979 (.fork 8978 (.one 8978 Outputs.chunk08978) (.one 8979 Outputs.chunk08979)) (.one 8980
    Outputs.chunk08980))))) (.fork 8992 (.fork 8986 (.fork 8983 (.fork 8982 (.fork 8981 (.one 8981
    Outputs.chunk08981) (.one 8982 Outputs.chunk08982)) (.one 8983 Outputs.chunk08983)) (.fork 8985 (.fork 8984
    (.one 8984 Outputs.chunk08984) (.one 8985 Outputs.chunk08985)) (.one 8986 Outputs.chunk08986))) (.fork 8989
    (.fork 8988 (.fork 8987 (.one 8987 Outputs.chunk08987) (.one 8988 Outputs.chunk08988)) (.one 8989
    Outputs.chunk08989)) (.fork 8991 (.fork 8990 (.one 8990 Outputs.chunk08990) (.one 8991 Outputs.chunk08991))
    (.one 8992 Outputs.chunk08992)))) (.fork 9003 (.fork 9000 (.fork 8994 (.fork 8993 (.one 8993 Outputs.chunk08993)
    (.one 8994 Outputs.chunk08994)) (.one 9000 Outputs.chunk09000)) (.fork 9002 (.fork 9001 (.one 9001
    Outputs.chunk09001) (.one 9002 Outputs.chunk09002)) (.one 9003 Outputs.chunk09003))) (.fork 9006 (.fork 9005
    (.fork 9004 (.one 9004 Outputs.chunk09004) (.one 9005 Outputs.chunk09005)) (.one 9006 Outputs.chunk09006))
    (.fork 9007 (.one 9007 Outputs.chunk09007) (.one 9008 Outputs.chunk09008))))))) (.fork 13592 (.fork 9055
    (.fork 9026 (.fork 9014 (.fork 9011 (.fork 9010 (.fork 9009 (.one 9009 Outputs.chunk09009) (.one 9010
    Outputs.chunk09010)) (.one 9011 Outputs.chunk09011)) (.fork 9013 (.fork 9012 (.one 9012 Outputs.chunk09012)
    (.one 9013 Outputs.chunk09013)) (.one 9014 Outputs.chunk09014))) (.fork 9023 (.fork 9022 (.fork 9015 (.one 9015
    Outputs.chunk09015) (.one 9022 Outputs.chunk09022)) (.one 9023 Outputs.chunk09023)) (.fork 9025 (.fork 9024
    (.one 9024 Outputs.chunk09024) (.one 9025 Outputs.chunk09025)) (.one 9026 Outputs.chunk09026)))) (.fork 9037
    (.fork 9029 (.fork 9028 (.fork 9027 (.one 9027 Outputs.chunk09027) (.one 9028 Outputs.chunk09028)) (.one 9029
    Outputs.chunk09029)) (.fork 9036 (.fork 9035 (.one 9035 Outputs.chunk09035) (.one 9036 Outputs.chunk09036))
    (.one 9037 Outputs.chunk09037))) (.fork 9040 (.fork 9039 (.fork 9038 (.one 9038 Outputs.chunk09038) (.one 9039
    Outputs.chunk09039)) (.one 9040 Outputs.chunk09040)) (.fork 9042 (.fork 9041 (.one 9041 Outputs.chunk09041)
    (.one 9042 Outputs.chunk09042)) (.one 9055 Outputs.chunk09055))))) (.fork 9067 (.fork 9061 (.fork 9058
    (.fork 9057 (.fork 9056 (.one 9056 Outputs.chunk09056) (.one 9057 Outputs.chunk09057)) (.one 9058
    Outputs.chunk09058)) (.fork 9060 (.fork 9059 (.one 9059 Outputs.chunk09059) (.one 9060 Outputs.chunk09060))
    (.one 9061 Outputs.chunk09061))) (.fork 9064 (.fork 9063 (.fork 9062 (.one 9062 Outputs.chunk09062) (.one 9063
    Outputs.chunk09063)) (.one 9064 Outputs.chunk09064)) (.fork 9066 (.fork 9065 (.one 9065 Outputs.chunk09065)
    (.one 9066 Outputs.chunk09066)) (.one 9067 Outputs.chunk09067)))) (.fork 13581 (.fork 9070 (.fork 9069
    (.fork 9068 (.one 9068 Outputs.chunk09068) (.one 9069 Outputs.chunk09069)) (.one 9070 Outputs.chunk09070))
    (.fork 9224 (.fork 9071 (.one 9071 Outputs.chunk09071) (.one 9224 Outputs.chunk09224)) (.one 13581
    Outputs.chunk13581))) (.fork 13585 (.fork 13584 (.fork 13583 (.one 13583 Outputs.chunk13583) (.one 13584
    Outputs.chunk13584)) (.one 13585 Outputs.chunk13585)) (.fork 13591 (.fork 13590 (.one 13590 Outputs.chunk13590)
    (.one 13591 Outputs.chunk13591)) (.one 13592 Outputs.chunk13592)))))) (.fork 13673 (.fork 13605 (.fork 13598
    (.fork 13595 (.fork 13594 (.fork 13593 (.one 13593 Outputs.chunk13593) (.one 13594 Outputs.chunk13594))
    (.one 13595 Outputs.chunk13595)) (.fork 13597 (.fork 13596 (.one 13596 Outputs.chunk13596) (.one 13597
    Outputs.chunk13597)) (.one 13598 Outputs.chunk13598))) (.fork 13602 (.fork 13600 (.fork 13599 (.one 13599
    Outputs.chunk13599) (.one 13600 Outputs.chunk13600)) (.one 13602 Outputs.chunk13602)) (.fork 13604 (.fork 13603
    (.one 13603 Outputs.chunk13603) (.one 13604 Outputs.chunk13604)) (.one 13605 Outputs.chunk13605)))) (.fork 13612
    (.fork 13608 (.fork 13607 (.fork 13606 (.one 13606 Outputs.chunk13606) (.one 13607 Outputs.chunk13607))
    (.one 13608 Outputs.chunk13608)) (.fork 13611 (.fork 13610 (.one 13610 Outputs.chunk13610) (.one 13611
    Outputs.chunk13611)) (.one 13612 Outputs.chunk13612))) (.fork 13665 (.fork 13664 (.fork 13662 (.one 13662
    Outputs.chunk13662) (.one 13664 Outputs.chunk13664)) (.one 13665 Outputs.chunk13665)) (.fork 13672 (.fork 13671
    (.one 13671 Outputs.chunk13671) (.one 13672 Outputs.chunk13672)) (.one 13673 Outputs.chunk13673))))) (.fork 13685
    (.fork 13679 (.fork 13676 (.fork 13675 (.fork 13674 (.one 13674 Outputs.chunk13674) (.one 13675
    Outputs.chunk13675)) (.one 13676 Outputs.chunk13676)) (.fork 13678 (.fork 13677 (.one 13677 Outputs.chunk13677)
    (.one 13678 Outputs.chunk13678)) (.one 13679 Outputs.chunk13679))) (.fork 13682 (.fork 13681 (.fork 13680
    (.one 13680 Outputs.chunk13680) (.one 13681 Outputs.chunk13681)) (.one 13682 Outputs.chunk13682)) (.fork 13684
    (.fork 13683 (.one 13683 Outputs.chunk13683) (.one 13684 Outputs.chunk13684)) (.one 13685 Outputs.chunk13685))))
    (.fork 13691 (.fork 13688 (.fork 13687 (.fork 13686 (.one 13686 Outputs.chunk13686) (.one 13687
    Outputs.chunk13687)) (.one 13688 Outputs.chunk13688)) (.fork 13690 (.fork 13689 (.one 13689 Outputs.chunk13689)
    (.one 13690 Outputs.chunk13690)) (.one 13691 Outputs.chunk13691))) (.fork 13694 (.fork 13693 (.fork 13692
    (.one 13692 Outputs.chunk13692) (.one 13693 Outputs.chunk13693)) (.one 13694 Outputs.chunk13694)) (.fork 13695
    (.one 13695 Outputs.chunk13695) (.one 13696 Outputs.chunk13696))))))))
  cstart := ChunkTree.get (.fork 81 (.fork 80 (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 80
    CopyStarts.chunk00080)) (.one 81 CopyStarts.chunk00081)) (.fork 142 (.fork 141 (.one 141 CopyStarts.chunk00141)
    (.one 142 CopyStarts.chunk00142)) (.one 143 CopyStarts.chunk00143)))
  copy := ChunkTree.get (.fork 614 (.fork 610 (.fork 608 (.fork 607 (.one 607 Copies.chunk00607) (.one 608
    Copies.chunk00608)) (.fork 609 (.one 609 Copies.chunk00609) (.one 610 Copies.chunk00610))) (.fork 612 (.fork 611
    (.one 611 Copies.chunk00611) (.one 612 Copies.chunk00612)) (.one 614 Copies.chunk00614))) (.fork 931 (.fork 930
    (.fork 615 (.one 615 Copies.chunk00615) (.one 930 Copies.chunk00930)) (.one 931 Copies.chunk00931)) (.fork 933
    (.fork 932 (.one 932 Copies.chunk00932) (.one 933 Copies.chunk00933)) (.one 934 Copies.chunk00934))))
  label := ChunkTree.get (.one 56 Labels.chunk00056)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 291840 to 291847. -/
theorem rows000 : run test 291840 8 = true := by decide +kernel
/-- Rows 291848 to 291855. -/
theorem rows001 : run test 291848 8 = true := by decide +kernel
/-- Rows 291856 to 291863. -/
theorem rows002 : run test 291856 8 = true := by decide +kernel
/-- Rows 291864 to 291871. -/
theorem rows003 : run test 291864 8 = true := by decide +kernel
/-- Rows 291872 to 291879. -/
theorem rows004 : run test 291872 8 = true := by decide +kernel
/-- Rows 291880 to 291887. -/
theorem rows005 : run test 291880 8 = true := by decide +kernel
/-- Rows 291888 to 291895. -/
theorem rows006 : run test 291888 8 = true := by decide +kernel
/-- Rows 291896 to 291903. -/
theorem rows007 : run test 291896 8 = true := by decide +kernel
/-- Rows 291904 to 291911. -/
theorem rows008 : run test 291904 8 = true := by decide +kernel
/-- Rows 291912 to 291919. -/
theorem rows009 : run test 291912 8 = true := by decide +kernel
/-- Rows 291920 to 291927. -/
theorem rows010 : run test 291920 8 = true := by decide +kernel
/-- Rows 291928 to 291935. -/
theorem rows011 : run test 291928 8 = true := by decide +kernel
/-- Rows 291936 to 291943. -/
theorem rows012 : run test 291936 8 = true := by decide +kernel
/-- Rows 291944 to 291951. -/
theorem rows013 : run test 291944 8 = true := by decide +kernel
/-- Rows 291952 to 291959. -/
theorem rows014 : run test 291952 8 = true := by decide +kernel
/-- Rows 291960 to 291967. -/
theorem rows015 : run test 291960 8 = true := by decide +kernel
/-- Rows 291968 to 291975. -/
theorem rows016 : run test 291968 8 = true := by decide +kernel
/-- Rows 291976 to 291983. -/
theorem rows017 : run test 291976 8 = true := by decide +kernel
/-- Rows 291984 to 291991. -/
theorem rows018 : run test 291984 8 = true := by decide +kernel
/-- Rows 291992 to 291999. -/
theorem rows019 : run test 291992 8 = true := by decide +kernel
/-- Rows 292000 to 292007. -/
theorem rows020 : run test 292000 8 = true := by decide +kernel
/-- Rows 292008 to 292015. -/
theorem rows021 : run test 292008 8 = true := by decide +kernel
/-- Rows 292016 to 292023. -/
theorem rows022 : run test 292016 8 = true := by decide +kernel
/-- Rows 292024 to 292031. -/
theorem rows023 : run test 292024 8 = true := by decide +kernel
/-- Rows 292032 to 292039. -/
theorem rows024 : run test 292032 8 = true := by decide +kernel
/-- Rows 292040 to 292047. -/
theorem rows025 : run test 292040 8 = true := by decide +kernel
/-- Rows 292048 to 292055. -/
theorem rows026 : run test 292048 8 = true := by decide +kernel
/-- Rows 292056 to 292063. -/
theorem rows027 : run test 292056 8 = true := by decide +kernel
/-- Rows 292064 to 292071. -/
theorem rows028 : run test 292064 8 = true := by decide +kernel
/-- Rows 292072 to 292079. -/
theorem rows029 : run test 292072 8 = true := by decide +kernel
/-- Rows 292080 to 292087. -/
theorem rows030 : run test 292080 8 = true := by decide +kernel
/-- Rows 292088 to 292095. -/
theorem rows031 : run test 292088 8 = true := by decide +kernel
/-- Rows 292096 to 292103. -/
theorem rows032 : run test 292096 8 = true := by decide +kernel
/-- Rows 292104 to 292111. -/
theorem rows033 : run test 292104 8 = true := by decide +kernel
/-- Rows 292112 to 292119. -/
theorem rows034 : run test 292112 8 = true := by decide +kernel
/-- Rows 292120 to 292127. -/
theorem rows035 : run test 292120 8 = true := by decide +kernel
/-- Rows 292128 to 292135. -/
theorem rows036 : run test 292128 8 = true := by decide +kernel
/-- Rows 292136 to 292143. -/
theorem rows037 : run test 292136 8 = true := by decide +kernel
/-- Rows 292144 to 292151. -/
theorem rows038 : run test 292144 8 = true := by decide +kernel
/-- Rows 292152 to 292159. -/
theorem rows039 : run test 292152 8 = true := by decide +kernel
/-- Rows 292160 to 292167. -/
theorem rows040 : run test 292160 8 = true := by decide +kernel
/-- Rows 292168 to 292175. -/
theorem rows041 : run test 292168 8 = true := by decide +kernel
/-- Rows 292176 to 292183. -/
theorem rows042 : run test 292176 8 = true := by decide +kernel
/-- Rows 292184 to 292191. -/
theorem rows043 : run test 292184 8 = true := by decide +kernel
/-- Rows 292192 to 292199. -/
theorem rows044 : run test 292192 8 = true := by decide +kernel
/-- Rows 292200 to 292207. -/
theorem rows045 : run test 292200 8 = true := by decide +kernel
/-- Rows 292208 to 292215. -/
theorem rows046 : run test 292208 8 = true := by decide +kernel
/-- Rows 292216 to 292223. -/
theorem rows047 : run test 292216 8 = true := by decide +kernel
/-- Rows 292224 to 292231. -/
theorem rows048 : run test 292224 8 = true := by decide +kernel
/-- Rows 292232 to 292239. -/
theorem rows049 : run test 292232 8 = true := by decide +kernel
/-- Rows 292240 to 292247. -/
theorem rows050 : run test 292240 8 = true := by decide +kernel
/-- Rows 292248 to 292255. -/
theorem rows051 : run test 292248 8 = true := by decide +kernel
/-- Rows 292256 to 292263. -/
theorem rows052 : run test 292256 8 = true := by decide +kernel
/-- Rows 292264 to 292271. -/
theorem rows053 : run test 292264 8 = true := by decide +kernel
/-- Rows 292272 to 292279. -/
theorem rows054 : run test 292272 8 = true := by decide +kernel
/-- Rows 292280 to 292287. -/
theorem rows055 : run test 292280 8 = true := by decide +kernel
/-- Rows 292288 to 292295. -/
theorem rows056 : run test 292288 8 = true := by decide +kernel
/-- Rows 292296 to 292303. -/
theorem rows057 : run test 292296 8 = true := by decide +kernel
/-- Rows 292304 to 292311. -/
theorem rows058 : run test 292304 8 = true := by decide +kernel
/-- Rows 292312 to 292319. -/
theorem rows059 : run test 292312 8 = true := by decide +kernel
/-- Rows 292320 to 292327. -/
theorem rows060 : run test 292320 8 = true := by decide +kernel
/-- Rows 292328 to 292335. -/
theorem rows061 : run test 292328 8 = true := by decide +kernel
/-- Rows 292336 to 292343. -/
theorem rows062 : run test 292336 8 = true := by decide +kernel
/-- Rows 292344 to 292351. -/
theorem rows063 : run test 292344 8 = true := by decide +kernel
/-- Rows 292352 to 292359. -/
theorem rows064 : run test 292352 8 = true := by decide +kernel
/-- Rows 292360 to 292367. -/
theorem rows065 : run test 292360 8 = true := by decide +kernel
/-- Rows 292368 to 292375. -/
theorem rows066 : run test 292368 8 = true := by decide +kernel
/-- Rows 292376 to 292383. -/
theorem rows067 : run test 292376 8 = true := by decide +kernel
/-- Rows 292384 to 292391. -/
theorem rows068 : run test 292384 8 = true := by decide +kernel
/-- Rows 292392 to 292399. -/
theorem rows069 : run test 292392 8 = true := by decide +kernel
/-- Rows 292400 to 292407. -/
theorem rows070 : run test 292400 8 = true := by decide +kernel
/-- Rows 292408 to 292415. -/
theorem rows071 : run test 292408 8 = true := by decide +kernel
/-- Rows 292416 to 292423. -/
theorem rows072 : run test 292416 8 = true := by decide +kernel
/-- Rows 292424 to 292431. -/
theorem rows073 : run test 292424 8 = true := by decide +kernel
/-- Rows 292432 to 292439. -/
theorem rows074 : run test 292432 8 = true := by decide +kernel
/-- Rows 292440 to 292447. -/
theorem rows075 : run test 292440 8 = true := by decide +kernel
/-- Rows 292448 to 292455. -/
theorem rows076 : run test 292448 8 = true := by decide +kernel
/-- Rows 292456 to 292463. -/
theorem rows077 : run test 292456 8 = true := by decide +kernel
/-- Rows 292464 to 292471. -/
theorem rows078 : run test 292464 8 = true := by decide +kernel
/-- Rows 292472 to 292479. -/
theorem rows079 : run test 292472 8 = true := by decide +kernel
/-- Rows 292480 to 292487. -/
theorem rows080 : run test 292480 8 = true := by decide +kernel
/-- Rows 292488 to 292495. -/
theorem rows081 : run test 292488 8 = true := by decide +kernel
/-- Rows 292496 to 292503. -/
theorem rows082 : run test 292496 8 = true := by decide +kernel
/-- Rows 292504 to 292511. -/
theorem rows083 : run test 292504 8 = true := by decide +kernel
/-- Rows 292512 to 292519. -/
theorem rows084 : run test 292512 8 = true := by decide +kernel
/-- Rows 292520 to 292527. -/
theorem rows085 : run test 292520 8 = true := by decide +kernel
/-- Rows 292528 to 292535. -/
theorem rows086 : run test 292528 8 = true := by decide +kernel
/-- Rows 292536 to 292543. -/
theorem rows087 : run test 292536 8 = true := by decide +kernel
/-- Rows 292544 to 292551. -/
theorem rows088 : run test 292544 8 = true := by decide +kernel
/-- Rows 292552 to 292559. -/
theorem rows089 : run test 292552 8 = true := by decide +kernel
/-- Rows 292560 to 292567. -/
theorem rows090 : run test 292560 8 = true := by decide +kernel
/-- Rows 292568 to 292575. -/
theorem rows091 : run test 292568 8 = true := by decide +kernel
/-- Rows 292576 to 292583. -/
theorem rows092 : run test 292576 8 = true := by decide +kernel
/-- Rows 292584 to 292591. -/
theorem rows093 : run test 292584 8 = true := by decide +kernel
/-- Rows 292592 to 292599. -/
theorem rows094 : run test 292592 8 = true := by decide +kernel
/-- Rows 292600 to 292607. -/
theorem rows095 : run test 292600 8 = true := by decide +kernel
/-- Rows 292608 to 292615. -/
theorem rows096 : run test 292608 8 = true := by decide +kernel
/-- Rows 292616 to 292623. -/
theorem rows097 : run test 292616 8 = true := by decide +kernel
/-- Rows 292624 to 292631. -/
theorem rows098 : run test 292624 8 = true := by decide +kernel
/-- Rows 292632 to 292639. -/
theorem rows099 : run test 292632 8 = true := by decide +kernel
/-- Rows 292640 to 292647. -/
theorem rows100 : run test 292640 8 = true := by decide +kernel
/-- Rows 292648 to 292655. -/
theorem rows101 : run test 292648 8 = true := by decide +kernel
/-- Rows 292656 to 292663. -/
theorem rows102 : run test 292656 8 = true := by decide +kernel
/-- Rows 292664 to 292671. -/
theorem rows103 : run test 292664 8 = true := by decide +kernel
/-- Rows 292672 to 292679. -/
theorem rows104 : run test 292672 8 = true := by decide +kernel
/-- Rows 292680 to 292687. -/
theorem rows105 : run test 292680 8 = true := by decide +kernel
/-- Rows 292688 to 292695. -/
theorem rows106 : run test 292688 8 = true := by decide +kernel
/-- Rows 292696 to 292703. -/
theorem rows107 : run test 292696 8 = true := by decide +kernel
/-- Rows 292704 to 292711. -/
theorem rows108 : run test 292704 8 = true := by decide +kernel
/-- Rows 292712 to 292719. -/
theorem rows109 : run test 292712 8 = true := by decide +kernel
/-- Rows 292720 to 292727. -/
theorem rows110 : run test 292720 8 = true := by decide +kernel
/-- Rows 292728 to 292735. -/
theorem rows111 : run test 292728 8 = true := by decide +kernel
/-- Rows 292736 to 292743. -/
theorem rows112 : run test 292736 8 = true := by decide +kernel
/-- Rows 292744 to 292751. -/
theorem rows113 : run test 292744 8 = true := by decide +kernel
/-- Rows 292752 to 292759. -/
theorem rows114 : run test 292752 8 = true := by decide +kernel
/-- Rows 292760 to 292767. -/
theorem rows115 : run test 292760 8 = true := by decide +kernel
/-- Rows 292768 to 292775. -/
theorem rows116 : run test 292768 8 = true := by decide +kernel
/-- Rows 292776 to 292783. -/
theorem rows117 : run test 292776 8 = true := by decide +kernel
/-- Rows 292784 to 292791. -/
theorem rows118 : run test 292784 8 = true := by decide +kernel
/-- Rows 292792 to 292799. -/
theorem rows119 : run test 292792 8 = true := by decide +kernel
/-- Rows 292800 to 292807. -/
theorem rows120 : run test 292800 8 = true := by decide +kernel
/-- Rows 292808 to 292815. -/
theorem rows121 : run test 292808 8 = true := by decide +kernel
/-- Rows 292816 to 292823. -/
theorem rows122 : run test 292816 8 = true := by decide +kernel
/-- Rows 292824 to 292831. -/
theorem rows123 : run test 292824 8 = true := by decide +kernel
/-- Rows 292832 to 292839. -/
theorem rows124 : run test 292832 8 = true := by decide +kernel
/-- Rows 292840 to 292847. -/
theorem rows125 : run test 292840 8 = true := by decide +kernel
/-- Rows 292848 to 292855. -/
theorem rows126 : run test 292848 8 = true := by decide +kernel
/-- Rows 292856 to 292863. -/
theorem rows127 : run test 292856 8 = true := by decide +kernel

/-- Rows 291840 to 291967 pass. -/
theorem upto0016 : Upto test 291840 128 :=
  Upto.nil (p := test) (a := 291840) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 291840 to 292095 pass. -/
theorem upto0032 : Upto test 291840 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 291840 to 292223 pass. -/
theorem upto0048 : Upto test 291840 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 291840 to 292351 pass. -/
theorem upto0064 : Upto test 291840 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 291840 to 292479 pass. -/
theorem upto0080 : Upto test 291840 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 291840 to 292607 pass. -/
theorem upto0096 : Upto test 291840 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 291840 to 292735 pass. -/
theorem upto0112 : Upto test 291840 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 291840 to 292863 pass. -/
theorem rows : Upto test 291840 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part285
