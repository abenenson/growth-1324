import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182

/-! Rows 309248 to 310271 of the row test, window 302 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part302` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part302
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[914,916,918,921,922,923,925,926,927,928,931,935,1164,1165,1166,1167,
    1206,1207,1208,1209,1210,1211],[302],[114,115,116,145,150,151],[11883,11884,11885,11886,11887,11888,11889,11890,
    11896,11897,11898,11899,11900,11901,11902,11903,11910,11911,11912,11913,11914,11915,11916,11937,11938,11939,11940,
    11941,11942,11943,11944,11945,11946,11947,11948,11949,11950,11951,11952,11953,11954,11955,11956,11957,11958,11959,
    11960,11961,11962,11963,11964,11965,11966,11967,11968,11969,11970,11971,11972,11973,11974,11975,11976,11977,11978,
    11984,11985,11986,11987,11988,11989,11990,11991,11992,11993,11994,11995,11996,11997,11998,11999,12000,12001,12002,
    12003,12004,12005,12006,12007,12008,12009,12010,12011,12012,12013,12014,12015,12016,12023,12024,12025,12026,12027,
    12028,12029,12030,12031,12032,12033,12034,12035,12036,12037,12038,12058,12059,12060,12078,12079,12080,12081,12082,
    12083,12084,12085,12086,12087,12088,12089,12090,12091,12092,12093,12094,13880,13881,13882,13883,13884,13887,13888,
    13889,13890,13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13902,13903,13909,13910,13911,14170,
    14172,14174,14176,14177,14178,14179,14180,14181,14182,14183,14184,14185,14186,14187,14188,14189,14190,14191,14192,
    14193,14194,14195,14196,14197,14198,14199,14200,14201,14202],[115,116,145,151],[816,817,818,819,820,821,822,823,
    825,826,963,964,965,966,967,968],[65,66],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 931 (.fork 923 (.fork 918 (.fork 916 (.fork 914 (.one 914 Edges.chunk00914) (.one 916
    Edges.chunk00916)) (.one 918 Edges.chunk00918)) (.fork 922 (.fork 921 (.one 921 Edges.chunk00921) (.one 922
    Edges.chunk00922)) (.one 923 Edges.chunk00923))) (.fork 927 (.fork 926 (.fork 925 (.one 925 Edges.chunk00925)
    (.one 926 Edges.chunk00926)) (.one 927 Edges.chunk00927)) (.fork 928 (.one 928 Edges.chunk00928) (.one 931
    Edges.chunk00931)))) (.fork 1206 (.fork 1165 (.fork 1164 (.fork 935 (.one 935 Edges.chunk00935) (.one 1164
    Edges.chunk01164)) (.one 1165 Edges.chunk01165)) (.fork 1167 (.fork 1166 (.one 1166 Edges.chunk01166) (.one 1167
    Edges.chunk01167)) (.one 1206 Edges.chunk01206))) (.fork 1209 (.fork 1208 (.fork 1207 (.one 1207
    Edges.chunk01207) (.one 1208 Edges.chunk01208)) (.one 1209 Edges.chunk01209)) (.fork 1210 (.one 1210
    Edges.chunk01210) (.one 1211 Edges.chunk01211)))))
  gauge := ChunkTree.get (.one 302 Gauges.chunk00302)
  start := ChunkTree.get (.fork 116 (.fork 115 (.fork 114 (.one 114 OutputStarts.chunk00114) (.one 115
    OutputStarts.chunk00115)) (.one 116 OutputStarts.chunk00116)) (.fork 150 (.fork 145 (.one 145
    OutputStarts.chunk00145) (.one 150 OutputStarts.chunk00150)) (.one 151 OutputStarts.chunk00151)))
  out := ChunkTree.get (.fork 12013 (.fork 11961 (.fork 11937 (.fork 11899 (.fork 11888 (.fork 11885 (.fork 11884
    (.fork 11883 (.one 11883 Outputs.chunk11883) (.one 11884 Outputs.chunk11884)) (.one 11885 Outputs.chunk11885))
    (.fork 11887 (.fork 11886 (.one 11886 Outputs.chunk11886) (.one 11887 Outputs.chunk11887)) (.one 11888
    Outputs.chunk11888))) (.fork 11896 (.fork 11890 (.fork 11889 (.one 11889 Outputs.chunk11889) (.one 11890
    Outputs.chunk11890)) (.one 11896 Outputs.chunk11896)) (.fork 11898 (.fork 11897 (.one 11897 Outputs.chunk11897)
    (.one 11898 Outputs.chunk11898)) (.one 11899 Outputs.chunk11899)))) (.fork 11911 (.fork 11902 (.fork 11901
    (.fork 11900 (.one 11900 Outputs.chunk11900) (.one 11901 Outputs.chunk11901)) (.one 11902 Outputs.chunk11902))
    (.fork 11910 (.fork 11903 (.one 11903 Outputs.chunk11903) (.one 11910 Outputs.chunk11910)) (.one 11911
    Outputs.chunk11911))) (.fork 11914 (.fork 11913 (.fork 11912 (.one 11912 Outputs.chunk11912) (.one 11913
    Outputs.chunk11913)) (.one 11914 Outputs.chunk11914)) (.fork 11916 (.fork 11915 (.one 11915 Outputs.chunk11915)
    (.one 11916 Outputs.chunk11916)) (.one 11937 Outputs.chunk11937))))) (.fork 11949 (.fork 11943 (.fork 11940
    (.fork 11939 (.fork 11938 (.one 11938 Outputs.chunk11938) (.one 11939 Outputs.chunk11939)) (.one 11940
    Outputs.chunk11940)) (.fork 11942 (.fork 11941 (.one 11941 Outputs.chunk11941) (.one 11942 Outputs.chunk11942))
    (.one 11943 Outputs.chunk11943))) (.fork 11946 (.fork 11945 (.fork 11944 (.one 11944 Outputs.chunk11944)
    (.one 11945 Outputs.chunk11945)) (.one 11946 Outputs.chunk11946)) (.fork 11948 (.fork 11947 (.one 11947
    Outputs.chunk11947) (.one 11948 Outputs.chunk11948)) (.one 11949 Outputs.chunk11949)))) (.fork 11955 (.fork 11952
    (.fork 11951 (.fork 11950 (.one 11950 Outputs.chunk11950) (.one 11951 Outputs.chunk11951)) (.one 11952
    Outputs.chunk11952)) (.fork 11954 (.fork 11953 (.one 11953 Outputs.chunk11953) (.one 11954 Outputs.chunk11954))
    (.one 11955 Outputs.chunk11955))) (.fork 11958 (.fork 11957 (.fork 11956 (.one 11956 Outputs.chunk11956)
    (.one 11957 Outputs.chunk11957)) (.one 11958 Outputs.chunk11958)) (.fork 11960 (.fork 11959 (.one 11959
    Outputs.chunk11959) (.one 11960 Outputs.chunk11960)) (.one 11961 Outputs.chunk11961)))))) (.fork 11990
    (.fork 11973 (.fork 11967 (.fork 11964 (.fork 11963 (.fork 11962 (.one 11962 Outputs.chunk11962) (.one 11963
    Outputs.chunk11963)) (.one 11964 Outputs.chunk11964)) (.fork 11966 (.fork 11965 (.one 11965 Outputs.chunk11965)
    (.one 11966 Outputs.chunk11966)) (.one 11967 Outputs.chunk11967))) (.fork 11970 (.fork 11969 (.fork 11968
    (.one 11968 Outputs.chunk11968) (.one 11969 Outputs.chunk11969)) (.one 11970 Outputs.chunk11970)) (.fork 11972
    (.fork 11971 (.one 11971 Outputs.chunk11971) (.one 11972 Outputs.chunk11972)) (.one 11973 Outputs.chunk11973))))
    (.fork 11984 (.fork 11976 (.fork 11975 (.fork 11974 (.one 11974 Outputs.chunk11974) (.one 11975
    Outputs.chunk11975)) (.one 11976 Outputs.chunk11976)) (.fork 11978 (.fork 11977 (.one 11977 Outputs.chunk11977)
    (.one 11978 Outputs.chunk11978)) (.one 11984 Outputs.chunk11984))) (.fork 11987 (.fork 11986 (.fork 11985
    (.one 11985 Outputs.chunk11985) (.one 11986 Outputs.chunk11986)) (.one 11987 Outputs.chunk11987)) (.fork 11989
    (.fork 11988 (.one 11988 Outputs.chunk11988) (.one 11989 Outputs.chunk11989)) (.one 11990 Outputs.chunk11990)))))
    (.fork 12002 (.fork 11996 (.fork 11993 (.fork 11992 (.fork 11991 (.one 11991 Outputs.chunk11991) (.one 11992
    Outputs.chunk11992)) (.one 11993 Outputs.chunk11993)) (.fork 11995 (.fork 11994 (.one 11994 Outputs.chunk11994)
    (.one 11995 Outputs.chunk11995)) (.one 11996 Outputs.chunk11996))) (.fork 11999 (.fork 11998 (.fork 11997
    (.one 11997 Outputs.chunk11997) (.one 11998 Outputs.chunk11998)) (.one 11999 Outputs.chunk11999)) (.fork 12001
    (.fork 12000 (.one 12000 Outputs.chunk12000) (.one 12001 Outputs.chunk12001)) (.one 12002 Outputs.chunk12002))))
    (.fork 12008 (.fork 12005 (.fork 12004 (.fork 12003 (.one 12003 Outputs.chunk12003) (.one 12004
    Outputs.chunk12004)) (.one 12005 Outputs.chunk12005)) (.fork 12007 (.fork 12006 (.one 12006 Outputs.chunk12006)
    (.one 12007 Outputs.chunk12007)) (.one 12008 Outputs.chunk12008))) (.fork 12011 (.fork 12010 (.fork 12009
    (.one 12009 Outputs.chunk12009) (.one 12010 Outputs.chunk12010)) (.one 12011 Outputs.chunk12011)) (.fork 12012
    (.one 12012 Outputs.chunk12012) (.one 12013 Outputs.chunk12013))))))) (.fork 13889 (.fork 12079 (.fork 12031
    (.fork 12025 (.fork 12016 (.fork 12015 (.fork 12014 (.one 12014 Outputs.chunk12014) (.one 12015
    Outputs.chunk12015)) (.one 12016 Outputs.chunk12016)) (.fork 12024 (.fork 12023 (.one 12023 Outputs.chunk12023)
    (.one 12024 Outputs.chunk12024)) (.one 12025 Outputs.chunk12025))) (.fork 12028 (.fork 12027 (.fork 12026
    (.one 12026 Outputs.chunk12026) (.one 12027 Outputs.chunk12027)) (.one 12028 Outputs.chunk12028)) (.fork 12030
    (.fork 12029 (.one 12029 Outputs.chunk12029) (.one 12030 Outputs.chunk12030)) (.one 12031 Outputs.chunk12031))))
    (.fork 12037 (.fork 12034 (.fork 12033 (.fork 12032 (.one 12032 Outputs.chunk12032) (.one 12033
    Outputs.chunk12033)) (.one 12034 Outputs.chunk12034)) (.fork 12036 (.fork 12035 (.one 12035 Outputs.chunk12035)
    (.one 12036 Outputs.chunk12036)) (.one 12037 Outputs.chunk12037))) (.fork 12059 (.fork 12058 (.fork 12038
    (.one 12038 Outputs.chunk12038) (.one 12058 Outputs.chunk12058)) (.one 12059 Outputs.chunk12059)) (.fork 12078
    (.fork 12060 (.one 12060 Outputs.chunk12060) (.one 12078 Outputs.chunk12078)) (.one 12079 Outputs.chunk12079)))))
    (.fork 12091 (.fork 12085 (.fork 12082 (.fork 12081 (.fork 12080 (.one 12080 Outputs.chunk12080) (.one 12081
    Outputs.chunk12081)) (.one 12082 Outputs.chunk12082)) (.fork 12084 (.fork 12083 (.one 12083 Outputs.chunk12083)
    (.one 12084 Outputs.chunk12084)) (.one 12085 Outputs.chunk12085))) (.fork 12088 (.fork 12087 (.fork 12086
    (.one 12086 Outputs.chunk12086) (.one 12087 Outputs.chunk12087)) (.one 12088 Outputs.chunk12088)) (.fork 12090
    (.fork 12089 (.one 12089 Outputs.chunk12089) (.one 12090 Outputs.chunk12090)) (.one 12091 Outputs.chunk12091))))
    (.fork 13882 (.fork 12094 (.fork 12093 (.fork 12092 (.one 12092 Outputs.chunk12092) (.one 12093
    Outputs.chunk12093)) (.one 12094 Outputs.chunk12094)) (.fork 13881 (.fork 13880 (.one 13880 Outputs.chunk13880)
    (.one 13881 Outputs.chunk13881)) (.one 13882 Outputs.chunk13882))) (.fork 13887 (.fork 13884 (.fork 13883
    (.one 13883 Outputs.chunk13883) (.one 13884 Outputs.chunk13884)) (.one 13887 Outputs.chunk13887)) (.fork 13888
    (.one 13888 Outputs.chunk13888) (.one 13889 Outputs.chunk13889)))))) (.fork 14179 (.fork 13901 (.fork 13895
    (.fork 13892 (.fork 13891 (.fork 13890 (.one 13890 Outputs.chunk13890) (.one 13891 Outputs.chunk13891))
    (.one 13892 Outputs.chunk13892)) (.fork 13894 (.fork 13893 (.one 13893 Outputs.chunk13893) (.one 13894
    Outputs.chunk13894)) (.one 13895 Outputs.chunk13895))) (.fork 13898 (.fork 13897 (.fork 13896 (.one 13896
    Outputs.chunk13896) (.one 13897 Outputs.chunk13897)) (.one 13898 Outputs.chunk13898)) (.fork 13900 (.fork 13899
    (.one 13899 Outputs.chunk13899) (.one 13900 Outputs.chunk13900)) (.one 13901 Outputs.chunk13901)))) (.fork 14170
    (.fork 13909 (.fork 13903 (.fork 13902 (.one 13902 Outputs.chunk13902) (.one 13903 Outputs.chunk13903))
    (.one 13909 Outputs.chunk13909)) (.fork 13911 (.fork 13910 (.one 13910 Outputs.chunk13910) (.one 13911
    Outputs.chunk13911)) (.one 14170 Outputs.chunk14170))) (.fork 14176 (.fork 14174 (.fork 14172 (.one 14172
    Outputs.chunk14172) (.one 14174 Outputs.chunk14174)) (.one 14176 Outputs.chunk14176)) (.fork 14178 (.fork 14177
    (.one 14177 Outputs.chunk14177) (.one 14178 Outputs.chunk14178)) (.one 14179 Outputs.chunk14179))))) (.fork 14191
    (.fork 14185 (.fork 14182 (.fork 14181 (.fork 14180 (.one 14180 Outputs.chunk14180) (.one 14181
    Outputs.chunk14181)) (.one 14182 Outputs.chunk14182)) (.fork 14184 (.fork 14183 (.one 14183 Outputs.chunk14183)
    (.one 14184 Outputs.chunk14184)) (.one 14185 Outputs.chunk14185))) (.fork 14188 (.fork 14187 (.fork 14186
    (.one 14186 Outputs.chunk14186) (.one 14187 Outputs.chunk14187)) (.one 14188 Outputs.chunk14188)) (.fork 14190
    (.fork 14189 (.one 14189 Outputs.chunk14189) (.one 14190 Outputs.chunk14190)) (.one 14191 Outputs.chunk14191))))
    (.fork 14197 (.fork 14194 (.fork 14193 (.fork 14192 (.one 14192 Outputs.chunk14192) (.one 14193
    Outputs.chunk14193)) (.one 14194 Outputs.chunk14194)) (.fork 14196 (.fork 14195 (.one 14195 Outputs.chunk14195)
    (.one 14196 Outputs.chunk14196)) (.one 14197 Outputs.chunk14197))) (.fork 14200 (.fork 14199 (.fork 14198
    (.one 14198 Outputs.chunk14198) (.one 14199 Outputs.chunk14199)) (.one 14200 Outputs.chunk14200)) (.fork 14201
    (.one 14201 Outputs.chunk14201) (.one 14202 Outputs.chunk14202))))))))
  cstart := ChunkTree.get (.fork 116 (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 116 CopyStarts.chunk00116))
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 151 CopyStarts.chunk00151)))
  copy := ChunkTree.get (.fork 823 (.fork 819 (.fork 817 (.fork 816 (.one 816 Copies.chunk00816) (.one 817
    Copies.chunk00817)) (.fork 818 (.one 818 Copies.chunk00818) (.one 819 Copies.chunk00819))) (.fork 821 (.fork 820
    (.one 820 Copies.chunk00820) (.one 821 Copies.chunk00821)) (.fork 822 (.one 822 Copies.chunk00822) (.one 823
    Copies.chunk00823)))) (.fork 964 (.fork 826 (.fork 825 (.one 825 Copies.chunk00825) (.one 826 Copies.chunk00826))
    (.fork 963 (.one 963 Copies.chunk00963) (.one 964 Copies.chunk00964))) (.fork 966 (.fork 965 (.one 965
    Copies.chunk00965) (.one 966 Copies.chunk00966)) (.fork 967 (.one 967 Copies.chunk00967) (.one 968
    Copies.chunk00968)))))
  label := ChunkTree.get (.fork 65 (.one 65 Labels.chunk00065) (.one 66 Labels.chunk00066))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 309248 to 309255. -/
theorem rows000 : run test 309248 8 = true := by decide +kernel
/-- Rows 309256 to 309263. -/
theorem rows001 : run test 309256 8 = true := by decide +kernel
/-- Rows 309264 to 309271. -/
theorem rows002 : run test 309264 8 = true := by decide +kernel
/-- Rows 309272 to 309279. -/
theorem rows003 : run test 309272 8 = true := by decide +kernel
/-- Rows 309280 to 309287. -/
theorem rows004 : run test 309280 8 = true := by decide +kernel
/-- Rows 309288 to 309295. -/
theorem rows005 : run test 309288 8 = true := by decide +kernel
/-- Rows 309296 to 309303. -/
theorem rows006 : run test 309296 8 = true := by decide +kernel
/-- Rows 309304 to 309311. -/
theorem rows007 : run test 309304 8 = true := by decide +kernel
/-- Rows 309312 to 309319. -/
theorem rows008 : run test 309312 8 = true := by decide +kernel
/-- Rows 309320 to 309327. -/
theorem rows009 : run test 309320 8 = true := by decide +kernel
/-- Rows 309328 to 309335. -/
theorem rows010 : run test 309328 8 = true := by decide +kernel
/-- Rows 309336 to 309343. -/
theorem rows011 : run test 309336 8 = true := by decide +kernel
/-- Rows 309344 to 309351. -/
theorem rows012 : run test 309344 8 = true := by decide +kernel
/-- Rows 309352 to 309359. -/
theorem rows013 : run test 309352 8 = true := by decide +kernel
/-- Rows 309360 to 309367. -/
theorem rows014 : run test 309360 8 = true := by decide +kernel
/-- Rows 309368 to 309375. -/
theorem rows015 : run test 309368 8 = true := by decide +kernel
/-- Rows 309376 to 309383. -/
theorem rows016 : run test 309376 8 = true := by decide +kernel
/-- Rows 309384 to 309391. -/
theorem rows017 : run test 309384 8 = true := by decide +kernel
/-- Rows 309392 to 309399. -/
theorem rows018 : run test 309392 8 = true := by decide +kernel
/-- Rows 309400 to 309407. -/
theorem rows019 : run test 309400 8 = true := by decide +kernel
/-- Rows 309408 to 309415. -/
theorem rows020 : run test 309408 8 = true := by decide +kernel
/-- Rows 309416 to 309423. -/
theorem rows021 : run test 309416 8 = true := by decide +kernel
/-- Rows 309424 to 309431. -/
theorem rows022 : run test 309424 8 = true := by decide +kernel
/-- Rows 309432 to 309439. -/
theorem rows023 : run test 309432 8 = true := by decide +kernel
/-- Rows 309440 to 309447. -/
theorem rows024 : run test 309440 8 = true := by decide +kernel
/-- Rows 309448 to 309455. -/
theorem rows025 : run test 309448 8 = true := by decide +kernel
/-- Rows 309456 to 309463. -/
theorem rows026 : run test 309456 8 = true := by decide +kernel
/-- Rows 309464 to 309471. -/
theorem rows027 : run test 309464 8 = true := by decide +kernel
/-- Rows 309472 to 309479. -/
theorem rows028 : run test 309472 8 = true := by decide +kernel
/-- Rows 309480 to 309487. -/
theorem rows029 : run test 309480 8 = true := by decide +kernel
/-- Rows 309488 to 309495. -/
theorem rows030 : run test 309488 8 = true := by decide +kernel
/-- Rows 309496 to 309503. -/
theorem rows031 : run test 309496 8 = true := by decide +kernel
/-- Rows 309504 to 309511. -/
theorem rows032 : run test 309504 8 = true := by decide +kernel
/-- Rows 309512 to 309519. -/
theorem rows033 : run test 309512 8 = true := by decide +kernel
/-- Rows 309520 to 309527. -/
theorem rows034 : run test 309520 8 = true := by decide +kernel
/-- Rows 309528 to 309535. -/
theorem rows035 : run test 309528 8 = true := by decide +kernel
/-- Rows 309536 to 309543. -/
theorem rows036 : run test 309536 8 = true := by decide +kernel
/-- Rows 309544 to 309551. -/
theorem rows037 : run test 309544 8 = true := by decide +kernel
/-- Rows 309552 to 309559. -/
theorem rows038 : run test 309552 8 = true := by decide +kernel
/-- Rows 309560 to 309567. -/
theorem rows039 : run test 309560 8 = true := by decide +kernel
/-- Rows 309568 to 309575. -/
theorem rows040 : run test 309568 8 = true := by decide +kernel
/-- Rows 309576 to 309583. -/
theorem rows041 : run test 309576 8 = true := by decide +kernel
/-- Rows 309584 to 309591. -/
theorem rows042 : run test 309584 8 = true := by decide +kernel
/-- Rows 309592 to 309599. -/
theorem rows043 : run test 309592 8 = true := by decide +kernel
/-- Rows 309600 to 309607. -/
theorem rows044 : run test 309600 8 = true := by decide +kernel
/-- Rows 309608 to 309615. -/
theorem rows045 : run test 309608 8 = true := by decide +kernel
/-- Rows 309616 to 309623. -/
theorem rows046 : run test 309616 8 = true := by decide +kernel
/-- Rows 309624 to 309631. -/
theorem rows047 : run test 309624 8 = true := by decide +kernel
/-- Rows 309632 to 309639. -/
theorem rows048 : run test 309632 8 = true := by decide +kernel
/-- Rows 309640 to 309647. -/
theorem rows049 : run test 309640 8 = true := by decide +kernel
/-- Rows 309648 to 309655. -/
theorem rows050 : run test 309648 8 = true := by decide +kernel
/-- Rows 309656 to 309663. -/
theorem rows051 : run test 309656 8 = true := by decide +kernel
/-- Rows 309664 to 309671. -/
theorem rows052 : run test 309664 8 = true := by decide +kernel
/-- Rows 309672 to 309679. -/
theorem rows053 : run test 309672 8 = true := by decide +kernel
/-- Rows 309680 to 309687. -/
theorem rows054 : run test 309680 8 = true := by decide +kernel
/-- Rows 309688 to 309695. -/
theorem rows055 : run test 309688 8 = true := by decide +kernel
/-- Rows 309696 to 309703. -/
theorem rows056 : run test 309696 8 = true := by decide +kernel
/-- Rows 309704 to 309711. -/
theorem rows057 : run test 309704 8 = true := by decide +kernel
/-- Rows 309712 to 309719. -/
theorem rows058 : run test 309712 8 = true := by decide +kernel
/-- Rows 309720 to 309727. -/
theorem rows059 : run test 309720 8 = true := by decide +kernel
/-- Rows 309728 to 309735. -/
theorem rows060 : run test 309728 8 = true := by decide +kernel
/-- Rows 309736 to 309743. -/
theorem rows061 : run test 309736 8 = true := by decide +kernel
/-- Rows 309744 to 309751. -/
theorem rows062 : run test 309744 8 = true := by decide +kernel
/-- Rows 309752 to 309759. -/
theorem rows063 : run test 309752 8 = true := by decide +kernel
/-- Rows 309760 to 309767. -/
theorem rows064 : run test 309760 8 = true := by decide +kernel
/-- Rows 309768 to 309775. -/
theorem rows065 : run test 309768 8 = true := by decide +kernel
/-- Rows 309776 to 309783. -/
theorem rows066 : run test 309776 8 = true := by decide +kernel
/-- Rows 309784 to 309791. -/
theorem rows067 : run test 309784 8 = true := by decide +kernel
/-- Rows 309792 to 309799. -/
theorem rows068 : run test 309792 8 = true := by decide +kernel
/-- Rows 309800 to 309807. -/
theorem rows069 : run test 309800 8 = true := by decide +kernel
/-- Rows 309808 to 309815. -/
theorem rows070 : run test 309808 8 = true := by decide +kernel
/-- Rows 309816 to 309823. -/
theorem rows071 : run test 309816 8 = true := by decide +kernel
/-- Rows 309824 to 309831. -/
theorem rows072 : run test 309824 8 = true := by decide +kernel
/-- Rows 309832 to 309839. -/
theorem rows073 : run test 309832 8 = true := by decide +kernel
/-- Rows 309840 to 309847. -/
theorem rows074 : run test 309840 8 = true := by decide +kernel
/-- Rows 309848 to 309855. -/
theorem rows075 : run test 309848 8 = true := by decide +kernel
/-- Rows 309856 to 309863. -/
theorem rows076 : run test 309856 8 = true := by decide +kernel
/-- Rows 309864 to 309871. -/
theorem rows077 : run test 309864 8 = true := by decide +kernel
/-- Rows 309872 to 309879. -/
theorem rows078 : run test 309872 8 = true := by decide +kernel
/-- Rows 309880 to 309887. -/
theorem rows079 : run test 309880 8 = true := by decide +kernel
/-- Rows 309888 to 309895. -/
theorem rows080 : run test 309888 8 = true := by decide +kernel
/-- Rows 309896 to 309903. -/
theorem rows081 : run test 309896 8 = true := by decide +kernel
/-- Rows 309904 to 309911. -/
theorem rows082 : run test 309904 8 = true := by decide +kernel
/-- Rows 309912 to 309919. -/
theorem rows083 : run test 309912 8 = true := by decide +kernel
/-- Rows 309920 to 309927. -/
theorem rows084 : run test 309920 8 = true := by decide +kernel
/-- Rows 309928 to 309935. -/
theorem rows085 : run test 309928 8 = true := by decide +kernel
/-- Rows 309936 to 309943. -/
theorem rows086 : run test 309936 8 = true := by decide +kernel
/-- Rows 309944 to 309951. -/
theorem rows087 : run test 309944 8 = true := by decide +kernel
/-- Rows 309952 to 309959. -/
theorem rows088 : run test 309952 8 = true := by decide +kernel
/-- Rows 309960 to 309967. -/
theorem rows089 : run test 309960 8 = true := by decide +kernel
/-- Rows 309968 to 309975. -/
theorem rows090 : run test 309968 8 = true := by decide +kernel
/-- Rows 309976 to 309983. -/
theorem rows091 : run test 309976 8 = true := by decide +kernel
/-- Rows 309984 to 309991. -/
theorem rows092 : run test 309984 8 = true := by decide +kernel
/-- Rows 309992 to 309999. -/
theorem rows093 : run test 309992 8 = true := by decide +kernel
/-- Rows 310000 to 310007. -/
theorem rows094 : run test 310000 8 = true := by decide +kernel
/-- Rows 310008 to 310015. -/
theorem rows095 : run test 310008 8 = true := by decide +kernel
/-- Rows 310016 to 310023. -/
theorem rows096 : run test 310016 8 = true := by decide +kernel
/-- Rows 310024 to 310031. -/
theorem rows097 : run test 310024 8 = true := by decide +kernel
/-- Rows 310032 to 310039. -/
theorem rows098 : run test 310032 8 = true := by decide +kernel
/-- Rows 310040 to 310047. -/
theorem rows099 : run test 310040 8 = true := by decide +kernel
/-- Rows 310048 to 310055. -/
theorem rows100 : run test 310048 8 = true := by decide +kernel
/-- Rows 310056 to 310063. -/
theorem rows101 : run test 310056 8 = true := by decide +kernel
/-- Rows 310064 to 310071. -/
theorem rows102 : run test 310064 8 = true := by decide +kernel
/-- Rows 310072 to 310079. -/
theorem rows103 : run test 310072 8 = true := by decide +kernel
/-- Rows 310080 to 310087. -/
theorem rows104 : run test 310080 8 = true := by decide +kernel
/-- Rows 310088 to 310095. -/
theorem rows105 : run test 310088 8 = true := by decide +kernel
/-- Rows 310096 to 310103. -/
theorem rows106 : run test 310096 8 = true := by decide +kernel
/-- Rows 310104 to 310111. -/
theorem rows107 : run test 310104 8 = true := by decide +kernel
/-- Rows 310112 to 310119. -/
theorem rows108 : run test 310112 8 = true := by decide +kernel
/-- Rows 310120 to 310127. -/
theorem rows109 : run test 310120 8 = true := by decide +kernel
/-- Rows 310128 to 310135. -/
theorem rows110 : run test 310128 8 = true := by decide +kernel
/-- Rows 310136 to 310143. -/
theorem rows111 : run test 310136 8 = true := by decide +kernel
/-- Rows 310144 to 310151. -/
theorem rows112 : run test 310144 8 = true := by decide +kernel
/-- Rows 310152 to 310159. -/
theorem rows113 : run test 310152 8 = true := by decide +kernel
/-- Rows 310160 to 310167. -/
theorem rows114 : run test 310160 8 = true := by decide +kernel
/-- Rows 310168 to 310175. -/
theorem rows115 : run test 310168 8 = true := by decide +kernel
/-- Rows 310176 to 310183. -/
theorem rows116 : run test 310176 8 = true := by decide +kernel
/-- Rows 310184 to 310191. -/
theorem rows117 : run test 310184 8 = true := by decide +kernel
/-- Rows 310192 to 310199. -/
theorem rows118 : run test 310192 8 = true := by decide +kernel
/-- Rows 310200 to 310207. -/
theorem rows119 : run test 310200 8 = true := by decide +kernel
/-- Rows 310208 to 310215. -/
theorem rows120 : run test 310208 8 = true := by decide +kernel
/-- Rows 310216 to 310223. -/
theorem rows121 : run test 310216 8 = true := by decide +kernel
/-- Rows 310224 to 310231. -/
theorem rows122 : run test 310224 8 = true := by decide +kernel
/-- Rows 310232 to 310239. -/
theorem rows123 : run test 310232 8 = true := by decide +kernel
/-- Rows 310240 to 310247. -/
theorem rows124 : run test 310240 8 = true := by decide +kernel
/-- Rows 310248 to 310255. -/
theorem rows125 : run test 310248 8 = true := by decide +kernel
/-- Rows 310256 to 310263. -/
theorem rows126 : run test 310256 8 = true := by decide +kernel
/-- Rows 310264 to 310271. -/
theorem rows127 : run test 310264 8 = true := by decide +kernel

/-- Rows 309248 to 309375 pass. -/
theorem upto0016 : Upto test 309248 128 :=
  Upto.nil (p := test) (a := 309248) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 309248 to 309503 pass. -/
theorem upto0032 : Upto test 309248 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 309248 to 309631 pass. -/
theorem upto0048 : Upto test 309248 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 309248 to 309759 pass. -/
theorem upto0064 : Upto test 309248 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 309248 to 309887 pass. -/
theorem upto0080 : Upto test 309248 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 309248 to 310015 pass. -/
theorem upto0096 : Upto test 309248 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 309248 to 310143 pass. -/
theorem upto0112 : Upto test 309248 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 309248 to 310271 pass. -/
theorem rows : Upto test 309248 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part302
