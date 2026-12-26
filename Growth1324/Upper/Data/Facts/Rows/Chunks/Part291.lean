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
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178

/-! Rows 297984 to 299007 of the row test, window 291 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part291` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part291
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[732,733,735,736,737,738,739,741,742,1163,1164,1165,1166,1167],[291],
    [91,92,145,146],[9950,9951,9952,9953,9955,9956,9958,9959,9960,9961,9962,9963,9964,9965,9966,9967,9968,9969,9970,
    9971,9972,9973,9974,9975,9976,9977,9978,9979,9980,9981,9988,9989,9990,9991,9992,9993,9994,9995,9996,10003,10004,
    10005,10006,10008,10009,10010,10011,10012,10013,10015,10016,10017,10018,10019,10020,10021,10022,10023,10025,10026,
    10027,10028,10030,10031,10032,10033,10034,10035,10036,10037,10038,10039,10040,10042,10043,10045,10046,10047,10048,
    10049,10050,10051,10052,10053,10054,10055,10056,10057,10058,10059,10060,10061,10062,10063,10064,10065,10066,10067,
    10068,10075,10076,10077,10078,10079,10080,10081,10082,10090,10091,10092,10093,10094,10095,10096,10097,10098,10099,
    10100,10101,13874,13875,13876,13877,13878,13879,13880,13881,13882,13883,13884,13885,13886,13887,13888,13889,13890,
    13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13902,13903,13904,13905,13906,13907,13908,13909,
    13910,13911,13912,13913,13914],[91,92,145,146],[701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,
    717,962,963,964,965,966,967,968],[61],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 739 (.fork 736 (.fork 733 (.fork 732 (.one 732 Edges.chunk00732) (.one 733
    Edges.chunk00733)) (.fork 735 (.one 735 Edges.chunk00735) (.one 736 Edges.chunk00736))) (.fork 738 (.fork 737
    (.one 737 Edges.chunk00737) (.one 738 Edges.chunk00738)) (.one 739 Edges.chunk00739))) (.fork 1164 (.fork 742
    (.fork 741 (.one 741 Edges.chunk00741) (.one 742 Edges.chunk00742)) (.fork 1163 (.one 1163 Edges.chunk01163)
    (.one 1164 Edges.chunk01164))) (.fork 1166 (.fork 1165 (.one 1165 Edges.chunk01165) (.one 1166 Edges.chunk01166))
    (.one 1167 Edges.chunk01167))))
  gauge := ChunkTree.get (.one 291 Gauges.chunk00291)
  start := ChunkTree.get (.fork 92 (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 92 OutputStarts.chunk00092))
    (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 146 OutputStarts.chunk00146)))
  out := ChunkTree.get (.fork 10049 (.fork 10003 (.fork 9971 (.fork 9961 (.fork 9955 (.fork 9952 (.fork 9951
    (.fork 9950 (.one 9950 Outputs.chunk09950) (.one 9951 Outputs.chunk09951)) (.one 9952 Outputs.chunk09952))
    (.fork 9953 (.one 9953 Outputs.chunk09953) (.one 9955 Outputs.chunk09955))) (.fork 9959 (.fork 9958 (.fork 9956
    (.one 9956 Outputs.chunk09956) (.one 9958 Outputs.chunk09958)) (.one 9959 Outputs.chunk09959)) (.fork 9960
    (.one 9960 Outputs.chunk09960) (.one 9961 Outputs.chunk09961)))) (.fork 9966 (.fork 9964 (.fork 9963 (.fork 9962
    (.one 9962 Outputs.chunk09962) (.one 9963 Outputs.chunk09963)) (.one 9964 Outputs.chunk09964)) (.fork 9965
    (.one 9965 Outputs.chunk09965) (.one 9966 Outputs.chunk09966))) (.fork 9969 (.fork 9968 (.fork 9967 (.one 9967
    Outputs.chunk09967) (.one 9968 Outputs.chunk09968)) (.one 9969 Outputs.chunk09969)) (.fork 9970 (.one 9970
    Outputs.chunk09970) (.one 9971 Outputs.chunk09971))))) (.fork 9981 (.fork 9976 (.fork 9974 (.fork 9973
    (.fork 9972 (.one 9972 Outputs.chunk09972) (.one 9973 Outputs.chunk09973)) (.one 9974 Outputs.chunk09974))
    (.fork 9975 (.one 9975 Outputs.chunk09975) (.one 9976 Outputs.chunk09976))) (.fork 9979 (.fork 9978 (.fork 9977
    (.one 9977 Outputs.chunk09977) (.one 9978 Outputs.chunk09978)) (.one 9979 Outputs.chunk09979)) (.fork 9980
    (.one 9980 Outputs.chunk09980) (.one 9981 Outputs.chunk09981)))) (.fork 9992 (.fork 9990 (.fork 9989 (.fork 9988
    (.one 9988 Outputs.chunk09988) (.one 9989 Outputs.chunk09989)) (.one 9990 Outputs.chunk09990)) (.fork 9991
    (.one 9991 Outputs.chunk09991) (.one 9992 Outputs.chunk09992))) (.fork 9995 (.fork 9994 (.fork 9993 (.one 9993
    Outputs.chunk09993) (.one 9994 Outputs.chunk09994)) (.one 9995 Outputs.chunk09995)) (.fork 9996 (.one 9996
    Outputs.chunk09996) (.one 10003 Outputs.chunk10003)))))) (.fork 10026 (.fork 10015 (.fork 10009 (.fork 10006
    (.fork 10005 (.fork 10004 (.one 10004 Outputs.chunk10004) (.one 10005 Outputs.chunk10005)) (.one 10006
    Outputs.chunk10006)) (.fork 10008 (.one 10008 Outputs.chunk10008) (.one 10009 Outputs.chunk10009))) (.fork 10012
    (.fork 10011 (.fork 10010 (.one 10010 Outputs.chunk10010) (.one 10011 Outputs.chunk10011)) (.one 10012
    Outputs.chunk10012)) (.fork 10013 (.one 10013 Outputs.chunk10013) (.one 10015 Outputs.chunk10015)))) (.fork 10020
    (.fork 10018 (.fork 10017 (.fork 10016 (.one 10016 Outputs.chunk10016) (.one 10017 Outputs.chunk10017))
    (.one 10018 Outputs.chunk10018)) (.fork 10019 (.one 10019 Outputs.chunk10019) (.one 10020 Outputs.chunk10020)))
    (.fork 10023 (.fork 10022 (.fork 10021 (.one 10021 Outputs.chunk10021) (.one 10022 Outputs.chunk10022))
    (.one 10023 Outputs.chunk10023)) (.fork 10025 (.one 10025 Outputs.chunk10025) (.one 10026 Outputs.chunk10026)))))
    (.fork 10037 (.fork 10032 (.fork 10030 (.fork 10028 (.fork 10027 (.one 10027 Outputs.chunk10027) (.one 10028
    Outputs.chunk10028)) (.one 10030 Outputs.chunk10030)) (.fork 10031 (.one 10031 Outputs.chunk10031) (.one 10032
    Outputs.chunk10032))) (.fork 10035 (.fork 10034 (.fork 10033 (.one 10033 Outputs.chunk10033) (.one 10034
    Outputs.chunk10034)) (.one 10035 Outputs.chunk10035)) (.fork 10036 (.one 10036 Outputs.chunk10036) (.one 10037
    Outputs.chunk10037)))) (.fork 10043 (.fork 10040 (.fork 10039 (.fork 10038 (.one 10038 Outputs.chunk10038)
    (.one 10039 Outputs.chunk10039)) (.one 10040 Outputs.chunk10040)) (.fork 10042 (.one 10042 Outputs.chunk10042)
    (.one 10043 Outputs.chunk10043))) (.fork 10047 (.fork 10046 (.fork 10045 (.one 10045 Outputs.chunk10045)
    (.one 10046 Outputs.chunk10046)) (.one 10047 Outputs.chunk10047)) (.fork 10048 (.one 10048 Outputs.chunk10048)
    (.one 10049 Outputs.chunk10049))))))) (.fork 13874 (.fork 10075 (.fork 10059 (.fork 10054 (.fork 10052
    (.fork 10051 (.fork 10050 (.one 10050 Outputs.chunk10050) (.one 10051 Outputs.chunk10051)) (.one 10052
    Outputs.chunk10052)) (.fork 10053 (.one 10053 Outputs.chunk10053) (.one 10054 Outputs.chunk10054))) (.fork 10057
    (.fork 10056 (.fork 10055 (.one 10055 Outputs.chunk10055) (.one 10056 Outputs.chunk10056)) (.one 10057
    Outputs.chunk10057)) (.fork 10058 (.one 10058 Outputs.chunk10058) (.one 10059 Outputs.chunk10059)))) (.fork 10064
    (.fork 10062 (.fork 10061 (.fork 10060 (.one 10060 Outputs.chunk10060) (.one 10061 Outputs.chunk10061))
    (.one 10062 Outputs.chunk10062)) (.fork 10063 (.one 10063 Outputs.chunk10063) (.one 10064 Outputs.chunk10064)))
    (.fork 10067 (.fork 10066 (.fork 10065 (.one 10065 Outputs.chunk10065) (.one 10066 Outputs.chunk10066))
    (.one 10067 Outputs.chunk10067)) (.fork 10068 (.one 10068 Outputs.chunk10068) (.one 10075 Outputs.chunk10075)))))
    (.fork 10092 (.fork 10080 (.fork 10078 (.fork 10077 (.fork 10076 (.one 10076 Outputs.chunk10076) (.one 10077
    Outputs.chunk10077)) (.one 10078 Outputs.chunk10078)) (.fork 10079 (.one 10079 Outputs.chunk10079) (.one 10080
    Outputs.chunk10080))) (.fork 10090 (.fork 10082 (.fork 10081 (.one 10081 Outputs.chunk10081) (.one 10082
    Outputs.chunk10082)) (.one 10090 Outputs.chunk10090)) (.fork 10091 (.one 10091 Outputs.chunk10091) (.one 10092
    Outputs.chunk10092)))) (.fork 10097 (.fork 10095 (.fork 10094 (.fork 10093 (.one 10093 Outputs.chunk10093)
    (.one 10094 Outputs.chunk10094)) (.one 10095 Outputs.chunk10095)) (.fork 10096 (.one 10096 Outputs.chunk10096)
    (.one 10097 Outputs.chunk10097))) (.fork 10100 (.fork 10099 (.fork 10098 (.one 10098 Outputs.chunk10098)
    (.one 10099 Outputs.chunk10099)) (.one 10100 Outputs.chunk10100)) (.fork 10101 (.one 10101 Outputs.chunk10101)
    (.one 13874 Outputs.chunk13874)))))) (.fork 13894 (.fork 13884 (.fork 13879 (.fork 13877 (.fork 13876
    (.fork 13875 (.one 13875 Outputs.chunk13875) (.one 13876 Outputs.chunk13876)) (.one 13877 Outputs.chunk13877))
    (.fork 13878 (.one 13878 Outputs.chunk13878) (.one 13879 Outputs.chunk13879))) (.fork 13882 (.fork 13881
    (.fork 13880 (.one 13880 Outputs.chunk13880) (.one 13881 Outputs.chunk13881)) (.one 13882 Outputs.chunk13882))
    (.fork 13883 (.one 13883 Outputs.chunk13883) (.one 13884 Outputs.chunk13884)))) (.fork 13889 (.fork 13887
    (.fork 13886 (.fork 13885 (.one 13885 Outputs.chunk13885) (.one 13886 Outputs.chunk13886)) (.one 13887
    Outputs.chunk13887)) (.fork 13888 (.one 13888 Outputs.chunk13888) (.one 13889 Outputs.chunk13889))) (.fork 13892
    (.fork 13891 (.fork 13890 (.one 13890 Outputs.chunk13890) (.one 13891 Outputs.chunk13891)) (.one 13892
    Outputs.chunk13892)) (.fork 13893 (.one 13893 Outputs.chunk13893) (.one 13894 Outputs.chunk13894)))))
    (.fork 13904 (.fork 13899 (.fork 13897 (.fork 13896 (.fork 13895 (.one 13895 Outputs.chunk13895) (.one 13896
    Outputs.chunk13896)) (.one 13897 Outputs.chunk13897)) (.fork 13898 (.one 13898 Outputs.chunk13898) (.one 13899
    Outputs.chunk13899))) (.fork 13902 (.fork 13901 (.fork 13900 (.one 13900 Outputs.chunk13900) (.one 13901
    Outputs.chunk13901)) (.one 13902 Outputs.chunk13902)) (.fork 13903 (.one 13903 Outputs.chunk13903) (.one 13904
    Outputs.chunk13904)))) (.fork 13909 (.fork 13907 (.fork 13906 (.fork 13905 (.one 13905 Outputs.chunk13905)
    (.one 13906 Outputs.chunk13906)) (.one 13907 Outputs.chunk13907)) (.fork 13908 (.one 13908 Outputs.chunk13908)
    (.one 13909 Outputs.chunk13909))) (.fork 13912 (.fork 13911 (.fork 13910 (.one 13910 Outputs.chunk13910)
    (.one 13911 Outputs.chunk13911)) (.one 13912 Outputs.chunk13912)) (.fork 13913 (.one 13913 Outputs.chunk13913)
    (.one 13914 Outputs.chunk13914))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 92 CopyStarts.chunk00092))
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 146 CopyStarts.chunk00146)))
  copy := ChunkTree.get (.fork 712 (.fork 706 (.fork 703 (.fork 702 (.fork 701 (.one 701 Copies.chunk00701) (.one 702
    Copies.chunk00702)) (.one 703 Copies.chunk00703)) (.fork 705 (.fork 704 (.one 704 Copies.chunk00704) (.one 705
    Copies.chunk00705)) (.one 706 Copies.chunk00706))) (.fork 709 (.fork 708 (.fork 707 (.one 707 Copies.chunk00707)
    (.one 708 Copies.chunk00708)) (.one 709 Copies.chunk00709)) (.fork 711 (.fork 710 (.one 710 Copies.chunk00710)
    (.one 711 Copies.chunk00711)) (.one 712 Copies.chunk00712)))) (.fork 962 (.fork 715 (.fork 714 (.fork 713
    (.one 713 Copies.chunk00713) (.one 714 Copies.chunk00714)) (.one 715 Copies.chunk00715)) (.fork 717 (.fork 716
    (.one 716 Copies.chunk00716) (.one 717 Copies.chunk00717)) (.one 962 Copies.chunk00962))) (.fork 965 (.fork 964
    (.fork 963 (.one 963 Copies.chunk00963) (.one 964 Copies.chunk00964)) (.one 965 Copies.chunk00965)) (.fork 967
    (.fork 966 (.one 966 Copies.chunk00966) (.one 967 Copies.chunk00967)) (.one 968 Copies.chunk00968)))))
  label := ChunkTree.get (.one 61 Labels.chunk00061)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 297984 to 297991. -/
theorem rows000 : run test 297984 8 = true := by decide +kernel
/-- Rows 297992 to 297999. -/
theorem rows001 : run test 297992 8 = true := by decide +kernel
/-- Rows 298000 to 298007. -/
theorem rows002 : run test 298000 8 = true := by decide +kernel
/-- Rows 298008 to 298015. -/
theorem rows003 : run test 298008 8 = true := by decide +kernel
/-- Rows 298016 to 298023. -/
theorem rows004 : run test 298016 8 = true := by decide +kernel
/-- Rows 298024 to 298031. -/
theorem rows005 : run test 298024 8 = true := by decide +kernel
/-- Rows 298032 to 298039. -/
theorem rows006 : run test 298032 8 = true := by decide +kernel
/-- Rows 298040 to 298047. -/
theorem rows007 : run test 298040 8 = true := by decide +kernel
/-- Rows 298048 to 298055. -/
theorem rows008 : run test 298048 8 = true := by decide +kernel
/-- Rows 298056 to 298063. -/
theorem rows009 : run test 298056 8 = true := by decide +kernel
/-- Rows 298064 to 298071. -/
theorem rows010 : run test 298064 8 = true := by decide +kernel
/-- Rows 298072 to 298079. -/
theorem rows011 : run test 298072 8 = true := by decide +kernel
/-- Rows 298080 to 298087. -/
theorem rows012 : run test 298080 8 = true := by decide +kernel
/-- Rows 298088 to 298095. -/
theorem rows013 : run test 298088 8 = true := by decide +kernel
/-- Rows 298096 to 298103. -/
theorem rows014 : run test 298096 8 = true := by decide +kernel
/-- Rows 298104 to 298111. -/
theorem rows015 : run test 298104 8 = true := by decide +kernel
/-- Rows 298112 to 298119. -/
theorem rows016 : run test 298112 8 = true := by decide +kernel
/-- Rows 298120 to 298127. -/
theorem rows017 : run test 298120 8 = true := by decide +kernel
/-- Rows 298128 to 298135. -/
theorem rows018 : run test 298128 8 = true := by decide +kernel
/-- Rows 298136 to 298143. -/
theorem rows019 : run test 298136 8 = true := by decide +kernel
/-- Rows 298144 to 298151. -/
theorem rows020 : run test 298144 8 = true := by decide +kernel
/-- Rows 298152 to 298159. -/
theorem rows021 : run test 298152 8 = true := by decide +kernel
/-- Rows 298160 to 298167. -/
theorem rows022 : run test 298160 8 = true := by decide +kernel
/-- Rows 298168 to 298175. -/
theorem rows023 : run test 298168 8 = true := by decide +kernel
/-- Rows 298176 to 298183. -/
theorem rows024 : run test 298176 8 = true := by decide +kernel
/-- Rows 298184 to 298191. -/
theorem rows025 : run test 298184 8 = true := by decide +kernel
/-- Rows 298192 to 298199. -/
theorem rows026 : run test 298192 8 = true := by decide +kernel
/-- Rows 298200 to 298207. -/
theorem rows027 : run test 298200 8 = true := by decide +kernel
/-- Rows 298208 to 298215. -/
theorem rows028 : run test 298208 8 = true := by decide +kernel
/-- Rows 298216 to 298223. -/
theorem rows029 : run test 298216 8 = true := by decide +kernel
/-- Rows 298224 to 298231. -/
theorem rows030 : run test 298224 8 = true := by decide +kernel
/-- Rows 298232 to 298239. -/
theorem rows031 : run test 298232 8 = true := by decide +kernel
/-- Rows 298240 to 298247. -/
theorem rows032 : run test 298240 8 = true := by decide +kernel
/-- Rows 298248 to 298255. -/
theorem rows033 : run test 298248 8 = true := by decide +kernel
/-- Rows 298256 to 298263. -/
theorem rows034 : run test 298256 8 = true := by decide +kernel
/-- Rows 298264 to 298271. -/
theorem rows035 : run test 298264 8 = true := by decide +kernel
/-- Rows 298272 to 298279. -/
theorem rows036 : run test 298272 8 = true := by decide +kernel
/-- Rows 298280 to 298287. -/
theorem rows037 : run test 298280 8 = true := by decide +kernel
/-- Rows 298288 to 298295. -/
theorem rows038 : run test 298288 8 = true := by decide +kernel
/-- Rows 298296 to 298303. -/
theorem rows039 : run test 298296 8 = true := by decide +kernel
/-- Rows 298304 to 298311. -/
theorem rows040 : run test 298304 8 = true := by decide +kernel
/-- Rows 298312 to 298319. -/
theorem rows041 : run test 298312 8 = true := by decide +kernel
/-- Rows 298320 to 298327. -/
theorem rows042 : run test 298320 8 = true := by decide +kernel
/-- Rows 298328 to 298335. -/
theorem rows043 : run test 298328 8 = true := by decide +kernel
/-- Rows 298336 to 298343. -/
theorem rows044 : run test 298336 8 = true := by decide +kernel
/-- Rows 298344 to 298351. -/
theorem rows045 : run test 298344 8 = true := by decide +kernel
/-- Rows 298352 to 298359. -/
theorem rows046 : run test 298352 8 = true := by decide +kernel
/-- Rows 298360 to 298367. -/
theorem rows047 : run test 298360 8 = true := by decide +kernel
/-- Rows 298368 to 298375. -/
theorem rows048 : run test 298368 8 = true := by decide +kernel
/-- Rows 298376 to 298383. -/
theorem rows049 : run test 298376 8 = true := by decide +kernel
/-- Rows 298384 to 298391. -/
theorem rows050 : run test 298384 8 = true := by decide +kernel
/-- Rows 298392 to 298399. -/
theorem rows051 : run test 298392 8 = true := by decide +kernel
/-- Rows 298400 to 298407. -/
theorem rows052 : run test 298400 8 = true := by decide +kernel
/-- Rows 298408 to 298415. -/
theorem rows053 : run test 298408 8 = true := by decide +kernel
/-- Rows 298416 to 298423. -/
theorem rows054 : run test 298416 8 = true := by decide +kernel
/-- Rows 298424 to 298431. -/
theorem rows055 : run test 298424 8 = true := by decide +kernel
/-- Rows 298432 to 298439. -/
theorem rows056 : run test 298432 8 = true := by decide +kernel
/-- Rows 298440 to 298447. -/
theorem rows057 : run test 298440 8 = true := by decide +kernel
/-- Rows 298448 to 298455. -/
theorem rows058 : run test 298448 8 = true := by decide +kernel
/-- Rows 298456 to 298463. -/
theorem rows059 : run test 298456 8 = true := by decide +kernel
/-- Rows 298464 to 298471. -/
theorem rows060 : run test 298464 8 = true := by decide +kernel
/-- Rows 298472 to 298479. -/
theorem rows061 : run test 298472 8 = true := by decide +kernel
/-- Rows 298480 to 298487. -/
theorem rows062 : run test 298480 8 = true := by decide +kernel
/-- Rows 298488 to 298495. -/
theorem rows063 : run test 298488 8 = true := by decide +kernel
/-- Rows 298496 to 298503. -/
theorem rows064 : run test 298496 8 = true := by decide +kernel
/-- Rows 298504 to 298511. -/
theorem rows065 : run test 298504 8 = true := by decide +kernel
/-- Rows 298512 to 298519. -/
theorem rows066 : run test 298512 8 = true := by decide +kernel
/-- Rows 298520 to 298527. -/
theorem rows067 : run test 298520 8 = true := by decide +kernel
/-- Rows 298528 to 298535. -/
theorem rows068 : run test 298528 8 = true := by decide +kernel
/-- Rows 298536 to 298543. -/
theorem rows069 : run test 298536 8 = true := by decide +kernel
/-- Rows 298544 to 298551. -/
theorem rows070 : run test 298544 8 = true := by decide +kernel
/-- Rows 298552 to 298559. -/
theorem rows071 : run test 298552 8 = true := by decide +kernel
/-- Rows 298560 to 298567. -/
theorem rows072 : run test 298560 8 = true := by decide +kernel
/-- Rows 298568 to 298575. -/
theorem rows073 : run test 298568 8 = true := by decide +kernel
/-- Rows 298576 to 298583. -/
theorem rows074 : run test 298576 8 = true := by decide +kernel
/-- Rows 298584 to 298591. -/
theorem rows075 : run test 298584 8 = true := by decide +kernel
/-- Rows 298592 to 298599. -/
theorem rows076 : run test 298592 8 = true := by decide +kernel
/-- Rows 298600 to 298607. -/
theorem rows077 : run test 298600 8 = true := by decide +kernel
/-- Rows 298608 to 298615. -/
theorem rows078 : run test 298608 8 = true := by decide +kernel
/-- Rows 298616 to 298623. -/
theorem rows079 : run test 298616 8 = true := by decide +kernel
/-- Rows 298624 to 298631. -/
theorem rows080 : run test 298624 8 = true := by decide +kernel
/-- Rows 298632 to 298639. -/
theorem rows081 : run test 298632 8 = true := by decide +kernel
/-- Rows 298640 to 298647. -/
theorem rows082 : run test 298640 8 = true := by decide +kernel
/-- Rows 298648 to 298655. -/
theorem rows083 : run test 298648 8 = true := by decide +kernel
/-- Rows 298656 to 298663. -/
theorem rows084 : run test 298656 8 = true := by decide +kernel
/-- Rows 298664 to 298671. -/
theorem rows085 : run test 298664 8 = true := by decide +kernel
/-- Rows 298672 to 298679. -/
theorem rows086 : run test 298672 8 = true := by decide +kernel
/-- Rows 298680 to 298687. -/
theorem rows087 : run test 298680 8 = true := by decide +kernel
/-- Rows 298688 to 298695. -/
theorem rows088 : run test 298688 8 = true := by decide +kernel
/-- Rows 298696 to 298703. -/
theorem rows089 : run test 298696 8 = true := by decide +kernel
/-- Rows 298704 to 298711. -/
theorem rows090 : run test 298704 8 = true := by decide +kernel
/-- Rows 298712 to 298719. -/
theorem rows091 : run test 298712 8 = true := by decide +kernel
/-- Rows 298720 to 298727. -/
theorem rows092 : run test 298720 8 = true := by decide +kernel
/-- Rows 298728 to 298735. -/
theorem rows093 : run test 298728 8 = true := by decide +kernel
/-- Rows 298736 to 298743. -/
theorem rows094 : run test 298736 8 = true := by decide +kernel
/-- Rows 298744 to 298751. -/
theorem rows095 : run test 298744 8 = true := by decide +kernel
/-- Rows 298752 to 298759. -/
theorem rows096 : run test 298752 8 = true := by decide +kernel
/-- Rows 298760 to 298767. -/
theorem rows097 : run test 298760 8 = true := by decide +kernel
/-- Rows 298768 to 298775. -/
theorem rows098 : run test 298768 8 = true := by decide +kernel
/-- Rows 298776 to 298783. -/
theorem rows099 : run test 298776 8 = true := by decide +kernel
/-- Rows 298784 to 298791. -/
theorem rows100 : run test 298784 8 = true := by decide +kernel
/-- Rows 298792 to 298799. -/
theorem rows101 : run test 298792 8 = true := by decide +kernel
/-- Rows 298800 to 298807. -/
theorem rows102 : run test 298800 8 = true := by decide +kernel
/-- Rows 298808 to 298815. -/
theorem rows103 : run test 298808 8 = true := by decide +kernel
/-- Rows 298816 to 298823. -/
theorem rows104 : run test 298816 8 = true := by decide +kernel
/-- Rows 298824 to 298831. -/
theorem rows105 : run test 298824 8 = true := by decide +kernel
/-- Rows 298832 to 298839. -/
theorem rows106 : run test 298832 8 = true := by decide +kernel
/-- Rows 298840 to 298847. -/
theorem rows107 : run test 298840 8 = true := by decide +kernel
/-- Rows 298848 to 298855. -/
theorem rows108 : run test 298848 8 = true := by decide +kernel
/-- Rows 298856 to 298863. -/
theorem rows109 : run test 298856 8 = true := by decide +kernel
/-- Rows 298864 to 298871. -/
theorem rows110 : run test 298864 8 = true := by decide +kernel
/-- Rows 298872 to 298879. -/
theorem rows111 : run test 298872 8 = true := by decide +kernel
/-- Rows 298880 to 298887. -/
theorem rows112 : run test 298880 8 = true := by decide +kernel
/-- Rows 298888 to 298895. -/
theorem rows113 : run test 298888 8 = true := by decide +kernel
/-- Rows 298896 to 298903. -/
theorem rows114 : run test 298896 8 = true := by decide +kernel
/-- Rows 298904 to 298911. -/
theorem rows115 : run test 298904 8 = true := by decide +kernel
/-- Rows 298912 to 298919. -/
theorem rows116 : run test 298912 8 = true := by decide +kernel
/-- Rows 298920 to 298927. -/
theorem rows117 : run test 298920 8 = true := by decide +kernel
/-- Rows 298928 to 298935. -/
theorem rows118 : run test 298928 8 = true := by decide +kernel
/-- Rows 298936 to 298943. -/
theorem rows119 : run test 298936 8 = true := by decide +kernel
/-- Rows 298944 to 298951. -/
theorem rows120 : run test 298944 8 = true := by decide +kernel
/-- Rows 298952 to 298959. -/
theorem rows121 : run test 298952 8 = true := by decide +kernel
/-- Rows 298960 to 298967. -/
theorem rows122 : run test 298960 8 = true := by decide +kernel
/-- Rows 298968 to 298975. -/
theorem rows123 : run test 298968 8 = true := by decide +kernel
/-- Rows 298976 to 298983. -/
theorem rows124 : run test 298976 8 = true := by decide +kernel
/-- Rows 298984 to 298991. -/
theorem rows125 : run test 298984 8 = true := by decide +kernel
/-- Rows 298992 to 298999. -/
theorem rows126 : run test 298992 8 = true := by decide +kernel
/-- Rows 299000 to 299007. -/
theorem rows127 : run test 299000 8 = true := by decide +kernel

/-- Rows 297984 to 298111 pass. -/
theorem upto0016 : Upto test 297984 128 :=
  Upto.nil (p := test) (a := 297984) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 297984 to 298239 pass. -/
theorem upto0032 : Upto test 297984 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 297984 to 298367 pass. -/
theorem upto0048 : Upto test 297984 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 297984 to 298495 pass. -/
theorem upto0064 : Upto test 297984 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 297984 to 298623 pass. -/
theorem upto0080 : Upto test 297984 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 297984 to 298751 pass. -/
theorem upto0096 : Upto test 297984 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 297984 to 298879 pass. -/
theorem upto0112 : Upto test 297984 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 297984 to 299007 pass. -/
theorem rows : Upto test 297984 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part291
