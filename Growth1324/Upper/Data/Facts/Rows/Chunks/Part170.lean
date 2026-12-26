import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part113
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part119

/-! Rows 174080 to 175103 of the row test, window 170 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part170` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part170
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[629,631,633,636,637,638,639,640,641,642,649,650,679,680,681,682,683],
    [170],[78,79,80,81,84,85],[8860,8861,8862,8863,8864,8865,8866,8867,8873,8874,8875,8876,8877,8878,8879,8880,8887,
    8888,8889,8890,8891,8892,8893,8894,8908,8909,8910,8911,8912,8913,8914,8915,8916,8917,8918,8919,8920,8921,8922,
    8923,8924,8925,8926,8927,8928,8929,8930,8931,8932,8933,8934,8935,8936,8937,8938,8939,8940,8941,8942,8943,8944,
    8945,8946,8947,8948,8949,8950,8951,8952,8953,8954,8955,8962,8963,8964,8965,8966,8967,8968,8969,8970,8971,8972,
    8973,8974,8975,8976,8977,8978,8979,8980,8981,8982,8983,8984,8985,8986,8987,8988,8989,8990,8991,8992,8993,8994,
    9000,9001,9002,9003,9004,9005,9006,9007,9008,9009,9010,9011,9055,9056,9057,9058,9059,9060,9061,9062,9063,9064,
    9065,9066,9067,9068,9069,9070,9071,9286,9288,9290,9293,9294,9295,9296,9297,9298,9299,9300,9301,9302,9303,9304,
    9305,9306,9307,9308,9309,9310,9311,9312,9313,9314,9315,9316,9317,9318],[78,79,80,81,85],[605,606,607,608,609,610,
    611,612,613,614,615],[21],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 641 (.fork 637 (.fork 633 (.fork 631 (.fork 629 (.one 629 Edges.chunk00629) (.one 631
    Edges.chunk00631)) (.one 633 Edges.chunk00633)) (.fork 636 (.one 636 Edges.chunk00636) (.one 637
    Edges.chunk00637))) (.fork 639 (.fork 638 (.one 638 Edges.chunk00638) (.one 639 Edges.chunk00639)) (.fork 640
    (.one 640 Edges.chunk00640) (.one 641 Edges.chunk00641)))) (.fork 679 (.fork 649 (.fork 642 (.one 642
    Edges.chunk00642) (.one 649 Edges.chunk00649)) (.fork 650 (.one 650 Edges.chunk00650) (.one 679
    Edges.chunk00679))) (.fork 681 (.fork 680 (.one 680 Edges.chunk00680) (.one 681 Edges.chunk00681)) (.fork 682
    (.one 682 Edges.chunk00682) (.one 683 Edges.chunk00683)))))
  gauge := ChunkTree.get (.one 170 Gauges.chunk00170)
  start := ChunkTree.get (.fork 80 (.fork 79 (.fork 78 (.one 78 OutputStarts.chunk00078) (.one 79
    OutputStarts.chunk00079)) (.one 80 OutputStarts.chunk00080)) (.fork 84 (.fork 81 (.one 81
    OutputStarts.chunk00081) (.one 84 OutputStarts.chunk00084)) (.one 85 OutputStarts.chunk00085)))
  out := ChunkTree.get (.fork 8971 (.fork 8924 (.fork 8891 (.fork 8875 (.fork 8865 (.fork 8862 (.fork 8861
    (.fork 8860 (.one 8860 Outputs.chunk08860) (.one 8861 Outputs.chunk08861)) (.one 8862 Outputs.chunk08862))
    (.fork 8864 (.fork 8863 (.one 8863 Outputs.chunk08863) (.one 8864 Outputs.chunk08864)) (.one 8865
    Outputs.chunk08865))) (.fork 8873 (.fork 8867 (.fork 8866 (.one 8866 Outputs.chunk08866) (.one 8867
    Outputs.chunk08867)) (.one 8873 Outputs.chunk08873)) (.fork 8874 (.one 8874 Outputs.chunk08874) (.one 8875
    Outputs.chunk08875)))) (.fork 8880 (.fork 8878 (.fork 8877 (.fork 8876 (.one 8876 Outputs.chunk08876) (.one 8877
    Outputs.chunk08877)) (.one 8878 Outputs.chunk08878)) (.fork 8879 (.one 8879 Outputs.chunk08879) (.one 8880
    Outputs.chunk08880))) (.fork 8889 (.fork 8888 (.fork 8887 (.one 8887 Outputs.chunk08887) (.one 8888
    Outputs.chunk08888)) (.one 8889 Outputs.chunk08889)) (.fork 8890 (.one 8890 Outputs.chunk08890) (.one 8891
    Outputs.chunk08891))))) (.fork 8914 (.fork 8909 (.fork 8894 (.fork 8893 (.fork 8892 (.one 8892
    Outputs.chunk08892) (.one 8893 Outputs.chunk08893)) (.one 8894 Outputs.chunk08894)) (.fork 8908 (.one 8908
    Outputs.chunk08908) (.one 8909 Outputs.chunk08909))) (.fork 8912 (.fork 8911 (.fork 8910 (.one 8910
    Outputs.chunk08910) (.one 8911 Outputs.chunk08911)) (.one 8912 Outputs.chunk08912)) (.fork 8913 (.one 8913
    Outputs.chunk08913) (.one 8914 Outputs.chunk08914)))) (.fork 8919 (.fork 8917 (.fork 8916 (.fork 8915 (.one 8915
    Outputs.chunk08915) (.one 8916 Outputs.chunk08916)) (.one 8917 Outputs.chunk08917)) (.fork 8918 (.one 8918
    Outputs.chunk08918) (.one 8919 Outputs.chunk08919))) (.fork 8922 (.fork 8921 (.fork 8920 (.one 8920
    Outputs.chunk08920) (.one 8921 Outputs.chunk08921)) (.one 8922 Outputs.chunk08922)) (.fork 8923 (.one 8923
    Outputs.chunk08923) (.one 8924 Outputs.chunk08924)))))) (.fork 8945 (.fork 8935 (.fork 8930 (.fork 8927
    (.fork 8926 (.fork 8925 (.one 8925 Outputs.chunk08925) (.one 8926 Outputs.chunk08926)) (.one 8927
    Outputs.chunk08927)) (.fork 8929 (.fork 8928 (.one 8928 Outputs.chunk08928) (.one 8929 Outputs.chunk08929))
    (.one 8930 Outputs.chunk08930))) (.fork 8933 (.fork 8932 (.fork 8931 (.one 8931 Outputs.chunk08931) (.one 8932
    Outputs.chunk08932)) (.one 8933 Outputs.chunk08933)) (.fork 8934 (.one 8934 Outputs.chunk08934) (.one 8935
    Outputs.chunk08935)))) (.fork 8940 (.fork 8938 (.fork 8937 (.fork 8936 (.one 8936 Outputs.chunk08936) (.one 8937
    Outputs.chunk08937)) (.one 8938 Outputs.chunk08938)) (.fork 8939 (.one 8939 Outputs.chunk08939) (.one 8940
    Outputs.chunk08940))) (.fork 8943 (.fork 8942 (.fork 8941 (.one 8941 Outputs.chunk08941) (.one 8942
    Outputs.chunk08942)) (.one 8943 Outputs.chunk08943)) (.fork 8944 (.one 8944 Outputs.chunk08944) (.one 8945
    Outputs.chunk08945))))) (.fork 8955 (.fork 8950 (.fork 8948 (.fork 8947 (.fork 8946 (.one 8946
    Outputs.chunk08946) (.one 8947 Outputs.chunk08947)) (.one 8948 Outputs.chunk08948)) (.fork 8949 (.one 8949
    Outputs.chunk08949) (.one 8950 Outputs.chunk08950))) (.fork 8953 (.fork 8952 (.fork 8951 (.one 8951
    Outputs.chunk08951) (.one 8952 Outputs.chunk08952)) (.one 8953 Outputs.chunk08953)) (.fork 8954 (.one 8954
    Outputs.chunk08954) (.one 8955 Outputs.chunk08955)))) (.fork 8966 (.fork 8964 (.fork 8963 (.fork 8962 (.one 8962
    Outputs.chunk08962) (.one 8963 Outputs.chunk08963)) (.one 8964 Outputs.chunk08964)) (.fork 8965 (.one 8965
    Outputs.chunk08965) (.one 8966 Outputs.chunk08966))) (.fork 8969 (.fork 8968 (.fork 8967 (.one 8967
    Outputs.chunk08967) (.one 8968 Outputs.chunk08968)) (.one 8969 Outputs.chunk08969)) (.fork 8970 (.one 8970
    Outputs.chunk08970) (.one 8971 Outputs.chunk08971))))))) (.fork 9060 (.fork 8992 (.fork 8982 (.fork 8977
    (.fork 8974 (.fork 8973 (.fork 8972 (.one 8972 Outputs.chunk08972) (.one 8973 Outputs.chunk08973)) (.one 8974
    Outputs.chunk08974)) (.fork 8976 (.fork 8975 (.one 8975 Outputs.chunk08975) (.one 8976 Outputs.chunk08976))
    (.one 8977 Outputs.chunk08977))) (.fork 8980 (.fork 8979 (.fork 8978 (.one 8978 Outputs.chunk08978) (.one 8979
    Outputs.chunk08979)) (.one 8980 Outputs.chunk08980)) (.fork 8981 (.one 8981 Outputs.chunk08981) (.one 8982
    Outputs.chunk08982)))) (.fork 8987 (.fork 8985 (.fork 8984 (.fork 8983 (.one 8983 Outputs.chunk08983) (.one 8984
    Outputs.chunk08984)) (.one 8985 Outputs.chunk08985)) (.fork 8986 (.one 8986 Outputs.chunk08986) (.one 8987
    Outputs.chunk08987))) (.fork 8990 (.fork 8989 (.fork 8988 (.one 8988 Outputs.chunk08988) (.one 8989
    Outputs.chunk08989)) (.one 8990 Outputs.chunk08990)) (.fork 8991 (.one 8991 Outputs.chunk08991) (.one 8992
    Outputs.chunk08992))))) (.fork 9007 (.fork 9002 (.fork 9000 (.fork 8994 (.fork 8993 (.one 8993
    Outputs.chunk08993) (.one 8994 Outputs.chunk08994)) (.one 9000 Outputs.chunk09000)) (.fork 9001 (.one 9001
    Outputs.chunk09001) (.one 9002 Outputs.chunk09002))) (.fork 9005 (.fork 9004 (.fork 9003 (.one 9003
    Outputs.chunk09003) (.one 9004 Outputs.chunk09004)) (.one 9005 Outputs.chunk09005)) (.fork 9006 (.one 9006
    Outputs.chunk09006) (.one 9007 Outputs.chunk09007)))) (.fork 9055 (.fork 9010 (.fork 9009 (.fork 9008 (.one 9008
    Outputs.chunk09008) (.one 9009 Outputs.chunk09009)) (.one 9010 Outputs.chunk09010)) (.fork 9011 (.one 9011
    Outputs.chunk09011) (.one 9055 Outputs.chunk09055))) (.fork 9058 (.fork 9057 (.fork 9056 (.one 9056
    Outputs.chunk09056) (.one 9057 Outputs.chunk09057)) (.one 9058 Outputs.chunk09058)) (.fork 9059 (.one 9059
    Outputs.chunk09059) (.one 9060 Outputs.chunk09060)))))) (.fork 9298 (.fork 9070 (.fork 9065 (.fork 9063
    (.fork 9062 (.fork 9061 (.one 9061 Outputs.chunk09061) (.one 9062 Outputs.chunk09062)) (.one 9063
    Outputs.chunk09063)) (.fork 9064 (.one 9064 Outputs.chunk09064) (.one 9065 Outputs.chunk09065))) (.fork 9068
    (.fork 9067 (.fork 9066 (.one 9066 Outputs.chunk09066) (.one 9067 Outputs.chunk09067)) (.one 9068
    Outputs.chunk09068)) (.fork 9069 (.one 9069 Outputs.chunk09069) (.one 9070 Outputs.chunk09070)))) (.fork 9293
    (.fork 9288 (.fork 9286 (.fork 9071 (.one 9071 Outputs.chunk09071) (.one 9286 Outputs.chunk09286)) (.one 9288
    Outputs.chunk09288)) (.fork 9290 (.one 9290 Outputs.chunk09290) (.one 9293 Outputs.chunk09293))) (.fork 9296
    (.fork 9295 (.fork 9294 (.one 9294 Outputs.chunk09294) (.one 9295 Outputs.chunk09295)) (.one 9296
    Outputs.chunk09296)) (.fork 9297 (.one 9297 Outputs.chunk09297) (.one 9298 Outputs.chunk09298))))) (.fork 9308
    (.fork 9303 (.fork 9301 (.fork 9300 (.fork 9299 (.one 9299 Outputs.chunk09299) (.one 9300 Outputs.chunk09300))
    (.one 9301 Outputs.chunk09301)) (.fork 9302 (.one 9302 Outputs.chunk09302) (.one 9303 Outputs.chunk09303)))
    (.fork 9306 (.fork 9305 (.fork 9304 (.one 9304 Outputs.chunk09304) (.one 9305 Outputs.chunk09305)) (.one 9306
    Outputs.chunk09306)) (.fork 9307 (.one 9307 Outputs.chunk09307) (.one 9308 Outputs.chunk09308)))) (.fork 9313
    (.fork 9311 (.fork 9310 (.fork 9309 (.one 9309 Outputs.chunk09309) (.one 9310 Outputs.chunk09310)) (.one 9311
    Outputs.chunk09311)) (.fork 9312 (.one 9312 Outputs.chunk09312) (.one 9313 Outputs.chunk09313))) (.fork 9316
    (.fork 9315 (.fork 9314 (.one 9314 Outputs.chunk09314) (.one 9315 Outputs.chunk09315)) (.one 9316
    Outputs.chunk09316)) (.fork 9317 (.one 9317 Outputs.chunk09317) (.one 9318 Outputs.chunk09318))))))))
  cstart := ChunkTree.get (.fork 80 (.fork 79 (.fork 78 (.one 78 CopyStarts.chunk00078) (.one 79
    CopyStarts.chunk00079)) (.one 80 CopyStarts.chunk00080)) (.fork 81 (.one 81 CopyStarts.chunk00081) (.one 85
    CopyStarts.chunk00085)))
  copy := ChunkTree.get (.fork 610 (.fork 607 (.fork 606 (.fork 605 (.one 605 Copies.chunk00605) (.one 606
    Copies.chunk00606)) (.one 607 Copies.chunk00607)) (.fork 609 (.fork 608 (.one 608 Copies.chunk00608) (.one 609
    Copies.chunk00609)) (.one 610 Copies.chunk00610))) (.fork 613 (.fork 612 (.fork 611 (.one 611 Copies.chunk00611)
    (.one 612 Copies.chunk00612)) (.one 613 Copies.chunk00613)) (.fork 614 (.one 614 Copies.chunk00614) (.one 615
    Copies.chunk00615))))
  label := ChunkTree.get (.one 21 Labels.chunk00021)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 174080 to 174087. -/
theorem rows000 : run test 174080 8 = true := by decide +kernel
/-- Rows 174088 to 174095. -/
theorem rows001 : run test 174088 8 = true := by decide +kernel
/-- Rows 174096 to 174103. -/
theorem rows002 : run test 174096 8 = true := by decide +kernel
/-- Rows 174104 to 174111. -/
theorem rows003 : run test 174104 8 = true := by decide +kernel
/-- Rows 174112 to 174119. -/
theorem rows004 : run test 174112 8 = true := by decide +kernel
/-- Rows 174120 to 174127. -/
theorem rows005 : run test 174120 8 = true := by decide +kernel
/-- Rows 174128 to 174135. -/
theorem rows006 : run test 174128 8 = true := by decide +kernel
/-- Rows 174136 to 174143. -/
theorem rows007 : run test 174136 8 = true := by decide +kernel
/-- Rows 174144 to 174151. -/
theorem rows008 : run test 174144 8 = true := by decide +kernel
/-- Rows 174152 to 174159. -/
theorem rows009 : run test 174152 8 = true := by decide +kernel
/-- Rows 174160 to 174167. -/
theorem rows010 : run test 174160 8 = true := by decide +kernel
/-- Rows 174168 to 174175. -/
theorem rows011 : run test 174168 8 = true := by decide +kernel
/-- Rows 174176 to 174183. -/
theorem rows012 : run test 174176 8 = true := by decide +kernel
/-- Rows 174184 to 174191. -/
theorem rows013 : run test 174184 8 = true := by decide +kernel
/-- Rows 174192 to 174199. -/
theorem rows014 : run test 174192 8 = true := by decide +kernel
/-- Rows 174200 to 174207. -/
theorem rows015 : run test 174200 8 = true := by decide +kernel
/-- Rows 174208 to 174215. -/
theorem rows016 : run test 174208 8 = true := by decide +kernel
/-- Rows 174216 to 174223. -/
theorem rows017 : run test 174216 8 = true := by decide +kernel
/-- Rows 174224 to 174231. -/
theorem rows018 : run test 174224 8 = true := by decide +kernel
/-- Rows 174232 to 174239. -/
theorem rows019 : run test 174232 8 = true := by decide +kernel
/-- Rows 174240 to 174247. -/
theorem rows020 : run test 174240 8 = true := by decide +kernel
/-- Rows 174248 to 174255. -/
theorem rows021 : run test 174248 8 = true := by decide +kernel
/-- Rows 174256 to 174263. -/
theorem rows022 : run test 174256 8 = true := by decide +kernel
/-- Rows 174264 to 174271. -/
theorem rows023 : run test 174264 8 = true := by decide +kernel
/-- Rows 174272 to 174279. -/
theorem rows024 : run test 174272 8 = true := by decide +kernel
/-- Rows 174280 to 174287. -/
theorem rows025 : run test 174280 8 = true := by decide +kernel
/-- Rows 174288 to 174295. -/
theorem rows026 : run test 174288 8 = true := by decide +kernel
/-- Rows 174296 to 174303. -/
theorem rows027 : run test 174296 8 = true := by decide +kernel
/-- Rows 174304 to 174311. -/
theorem rows028 : run test 174304 8 = true := by decide +kernel
/-- Rows 174312 to 174319. -/
theorem rows029 : run test 174312 8 = true := by decide +kernel
/-- Rows 174320 to 174327. -/
theorem rows030 : run test 174320 8 = true := by decide +kernel
/-- Rows 174328 to 174335. -/
theorem rows031 : run test 174328 8 = true := by decide +kernel
/-- Rows 174336 to 174343. -/
theorem rows032 : run test 174336 8 = true := by decide +kernel
/-- Rows 174344 to 174351. -/
theorem rows033 : run test 174344 8 = true := by decide +kernel
/-- Rows 174352 to 174359. -/
theorem rows034 : run test 174352 8 = true := by decide +kernel
/-- Rows 174360 to 174367. -/
theorem rows035 : run test 174360 8 = true := by decide +kernel
/-- Rows 174368 to 174375. -/
theorem rows036 : run test 174368 8 = true := by decide +kernel
/-- Rows 174376 to 174383. -/
theorem rows037 : run test 174376 8 = true := by decide +kernel
/-- Rows 174384 to 174391. -/
theorem rows038 : run test 174384 8 = true := by decide +kernel
/-- Rows 174392 to 174399. -/
theorem rows039 : run test 174392 8 = true := by decide +kernel
/-- Rows 174400 to 174407. -/
theorem rows040 : run test 174400 8 = true := by decide +kernel
/-- Rows 174408 to 174415. -/
theorem rows041 : run test 174408 8 = true := by decide +kernel
/-- Rows 174416 to 174423. -/
theorem rows042 : run test 174416 8 = true := by decide +kernel
/-- Rows 174424 to 174431. -/
theorem rows043 : run test 174424 8 = true := by decide +kernel
/-- Rows 174432 to 174439. -/
theorem rows044 : run test 174432 8 = true := by decide +kernel
/-- Rows 174440 to 174447. -/
theorem rows045 : run test 174440 8 = true := by decide +kernel
/-- Rows 174448 to 174455. -/
theorem rows046 : run test 174448 8 = true := by decide +kernel
/-- Rows 174456 to 174463. -/
theorem rows047 : run test 174456 8 = true := by decide +kernel
/-- Rows 174464 to 174471. -/
theorem rows048 : run test 174464 8 = true := by decide +kernel
/-- Rows 174472 to 174479. -/
theorem rows049 : run test 174472 8 = true := by decide +kernel
/-- Rows 174480 to 174487. -/
theorem rows050 : run test 174480 8 = true := by decide +kernel
/-- Rows 174488 to 174495. -/
theorem rows051 : run test 174488 8 = true := by decide +kernel
/-- Rows 174496 to 174503. -/
theorem rows052 : run test 174496 8 = true := by decide +kernel
/-- Rows 174504 to 174511. -/
theorem rows053 : run test 174504 8 = true := by decide +kernel
/-- Rows 174512 to 174519. -/
theorem rows054 : run test 174512 8 = true := by decide +kernel
/-- Rows 174520 to 174527. -/
theorem rows055 : run test 174520 8 = true := by decide +kernel
/-- Rows 174528 to 174535. -/
theorem rows056 : run test 174528 8 = true := by decide +kernel
/-- Rows 174536 to 174543. -/
theorem rows057 : run test 174536 8 = true := by decide +kernel
/-- Rows 174544 to 174551. -/
theorem rows058 : run test 174544 8 = true := by decide +kernel
/-- Rows 174552 to 174559. -/
theorem rows059 : run test 174552 8 = true := by decide +kernel
/-- Rows 174560 to 174567. -/
theorem rows060 : run test 174560 8 = true := by decide +kernel
/-- Rows 174568 to 174575. -/
theorem rows061 : run test 174568 8 = true := by decide +kernel
/-- Rows 174576 to 174583. -/
theorem rows062 : run test 174576 8 = true := by decide +kernel
/-- Rows 174584 to 174591. -/
theorem rows063 : run test 174584 8 = true := by decide +kernel
/-- Rows 174592 to 174599. -/
theorem rows064 : run test 174592 8 = true := by decide +kernel
/-- Rows 174600 to 174607. -/
theorem rows065 : run test 174600 8 = true := by decide +kernel
/-- Rows 174608 to 174615. -/
theorem rows066 : run test 174608 8 = true := by decide +kernel
/-- Rows 174616 to 174623. -/
theorem rows067 : run test 174616 8 = true := by decide +kernel
/-- Rows 174624 to 174631. -/
theorem rows068 : run test 174624 8 = true := by decide +kernel
/-- Rows 174632 to 174639. -/
theorem rows069 : run test 174632 8 = true := by decide +kernel
/-- Rows 174640 to 174647. -/
theorem rows070 : run test 174640 8 = true := by decide +kernel
/-- Rows 174648 to 174655. -/
theorem rows071 : run test 174648 8 = true := by decide +kernel
/-- Rows 174656 to 174663. -/
theorem rows072 : run test 174656 8 = true := by decide +kernel
/-- Rows 174664 to 174671. -/
theorem rows073 : run test 174664 8 = true := by decide +kernel
/-- Rows 174672 to 174679. -/
theorem rows074 : run test 174672 8 = true := by decide +kernel
/-- Rows 174680 to 174687. -/
theorem rows075 : run test 174680 8 = true := by decide +kernel
/-- Rows 174688 to 174695. -/
theorem rows076 : run test 174688 8 = true := by decide +kernel
/-- Rows 174696 to 174703. -/
theorem rows077 : run test 174696 8 = true := by decide +kernel
/-- Rows 174704 to 174711. -/
theorem rows078 : run test 174704 8 = true := by decide +kernel
/-- Rows 174712 to 174719. -/
theorem rows079 : run test 174712 8 = true := by decide +kernel
/-- Rows 174720 to 174727. -/
theorem rows080 : run test 174720 8 = true := by decide +kernel
/-- Rows 174728 to 174735. -/
theorem rows081 : run test 174728 8 = true := by decide +kernel
/-- Rows 174736 to 174743. -/
theorem rows082 : run test 174736 8 = true := by decide +kernel
/-- Rows 174744 to 174751. -/
theorem rows083 : run test 174744 8 = true := by decide +kernel
/-- Rows 174752 to 174759. -/
theorem rows084 : run test 174752 8 = true := by decide +kernel
/-- Rows 174760 to 174767. -/
theorem rows085 : run test 174760 8 = true := by decide +kernel
/-- Rows 174768 to 174775. -/
theorem rows086 : run test 174768 8 = true := by decide +kernel
/-- Rows 174776 to 174783. -/
theorem rows087 : run test 174776 8 = true := by decide +kernel
/-- Rows 174784 to 174791. -/
theorem rows088 : run test 174784 8 = true := by decide +kernel
/-- Rows 174792 to 174799. -/
theorem rows089 : run test 174792 8 = true := by decide +kernel
/-- Rows 174800 to 174807. -/
theorem rows090 : run test 174800 8 = true := by decide +kernel
/-- Rows 174808 to 174815. -/
theorem rows091 : run test 174808 8 = true := by decide +kernel
/-- Rows 174816 to 174823. -/
theorem rows092 : run test 174816 8 = true := by decide +kernel
/-- Rows 174824 to 174831. -/
theorem rows093 : run test 174824 8 = true := by decide +kernel
/-- Rows 174832 to 174839. -/
theorem rows094 : run test 174832 8 = true := by decide +kernel
/-- Rows 174840 to 174847. -/
theorem rows095 : run test 174840 8 = true := by decide +kernel
/-- Rows 174848 to 174855. -/
theorem rows096 : run test 174848 8 = true := by decide +kernel
/-- Rows 174856 to 174863. -/
theorem rows097 : run test 174856 8 = true := by decide +kernel
/-- Rows 174864 to 174871. -/
theorem rows098 : run test 174864 8 = true := by decide +kernel
/-- Rows 174872 to 174879. -/
theorem rows099 : run test 174872 8 = true := by decide +kernel
/-- Rows 174880 to 174887. -/
theorem rows100 : run test 174880 8 = true := by decide +kernel
/-- Rows 174888 to 174895. -/
theorem rows101 : run test 174888 8 = true := by decide +kernel
/-- Rows 174896 to 174903. -/
theorem rows102 : run test 174896 8 = true := by decide +kernel
/-- Rows 174904 to 174911. -/
theorem rows103 : run test 174904 8 = true := by decide +kernel
/-- Rows 174912 to 174919. -/
theorem rows104 : run test 174912 8 = true := by decide +kernel
/-- Rows 174920 to 174927. -/
theorem rows105 : run test 174920 8 = true := by decide +kernel
/-- Rows 174928 to 174935. -/
theorem rows106 : run test 174928 8 = true := by decide +kernel
/-- Rows 174936 to 174943. -/
theorem rows107 : run test 174936 8 = true := by decide +kernel
/-- Rows 174944 to 174951. -/
theorem rows108 : run test 174944 8 = true := by decide +kernel
/-- Rows 174952 to 174959. -/
theorem rows109 : run test 174952 8 = true := by decide +kernel
/-- Rows 174960 to 174967. -/
theorem rows110 : run test 174960 8 = true := by decide +kernel
/-- Rows 174968 to 174975. -/
theorem rows111 : run test 174968 8 = true := by decide +kernel
/-- Rows 174976 to 174983. -/
theorem rows112 : run test 174976 8 = true := by decide +kernel
/-- Rows 174984 to 174991. -/
theorem rows113 : run test 174984 8 = true := by decide +kernel
/-- Rows 174992 to 174999. -/
theorem rows114 : run test 174992 8 = true := by decide +kernel
/-- Rows 175000 to 175007. -/
theorem rows115 : run test 175000 8 = true := by decide +kernel
/-- Rows 175008 to 175015. -/
theorem rows116 : run test 175008 8 = true := by decide +kernel
/-- Rows 175016 to 175023. -/
theorem rows117 : run test 175016 8 = true := by decide +kernel
/-- Rows 175024 to 175031. -/
theorem rows118 : run test 175024 8 = true := by decide +kernel
/-- Rows 175032 to 175039. -/
theorem rows119 : run test 175032 8 = true := by decide +kernel
/-- Rows 175040 to 175047. -/
theorem rows120 : run test 175040 8 = true := by decide +kernel
/-- Rows 175048 to 175055. -/
theorem rows121 : run test 175048 8 = true := by decide +kernel
/-- Rows 175056 to 175063. -/
theorem rows122 : run test 175056 8 = true := by decide +kernel
/-- Rows 175064 to 175071. -/
theorem rows123 : run test 175064 8 = true := by decide +kernel
/-- Rows 175072 to 175079. -/
theorem rows124 : run test 175072 8 = true := by decide +kernel
/-- Rows 175080 to 175087. -/
theorem rows125 : run test 175080 8 = true := by decide +kernel
/-- Rows 175088 to 175095. -/
theorem rows126 : run test 175088 8 = true := by decide +kernel
/-- Rows 175096 to 175103. -/
theorem rows127 : run test 175096 8 = true := by decide +kernel

/-- Rows 174080 to 174207 pass. -/
theorem upto0016 : Upto test 174080 128 :=
  Upto.nil (p := test) (a := 174080) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 174080 to 174335 pass. -/
theorem upto0032 : Upto test 174080 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 174080 to 174463 pass. -/
theorem upto0048 : Upto test 174080 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 174080 to 174591 pass. -/
theorem upto0064 : Upto test 174080 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 174080 to 174719 pass. -/
theorem upto0080 : Upto test 174080 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 174080 to 174847 pass. -/
theorem upto0096 : Upto test 174080 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 174080 to 174975 pass. -/
theorem upto0112 : Upto test 174080 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 174080 to 175103 pass. -/
theorem rows : Upto test 174080 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part170
