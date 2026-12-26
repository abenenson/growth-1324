import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178

/-! Rows 299008 to 300031 of the row test, window 292 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part292` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part292
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[742,743,745,746,748,750,752,755,759,760,1162,1165,1166,1167,1168,
    1169,1170,1171],[292],[92,93,94,95,145,146],[10101,10102,10103,10104,10105,10106,10107,10108,10109,10110,10111,
    10112,10113,10114,10115,10116,10117,10118,10119,10120,10121,10122,10123,10124,10125,10126,10133,10134,10135,10136,
    10137,10138,10139,10140,10141,10142,10143,10144,10145,10146,10147,10148,10149,10150,10151,10152,10153,10154,10155,
    10156,10157,10158,10159,10160,10161,10162,10163,10164,10165,10171,10172,10173,10174,10175,10176,10177,10178,10179,
    10180,10181,10182,10183,10184,10185,10186,10193,10194,10195,10196,10197,10198,10199,10200,10206,10207,10208,10209,
    10210,10211,10212,10213,10226,10227,10228,10229,10230,10231,10232,10233,10234,10235,10236,10237,10238,10239,10240,
    10241,10242,10265,10266,10267,10268,10269,10270,10271,10272,10274,10275,10277,10278,10279,10280,10281,13858,13859,
    13890,13891,13892,13893,13894,13895,13896,13897,13898,13899,13900,13901,13902,13903,13904,13905,13907,13909,13910,
    13911,13912,13913,13914,13915,13916,13917,13918,13919,13920,13921,13922,13923,13924,13925,13926,13927,13928,13929,
    13930,13931,13932,13933,13934,13935,13936,13937,13938,13939,13940,13941,13942],[92,93,94,95,145,146],[717,718,719,
    721,723,724,726,727,728,729,730,964,965,966,967,968,969,970,971,972,973],[61,62],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 759 (.fork 748 (.fork 745 (.fork 743 (.fork 742 (.one 742 Edges.chunk00742) (.one 743
    Edges.chunk00743)) (.one 745 Edges.chunk00745)) (.fork 746 (.one 746 Edges.chunk00746) (.one 748
    Edges.chunk00748))) (.fork 752 (.fork 750 (.one 750 Edges.chunk00750) (.one 752 Edges.chunk00752)) (.fork 755
    (.one 755 Edges.chunk00755) (.one 759 Edges.chunk00759)))) (.fork 1167 (.fork 1165 (.fork 1162 (.fork 760
    (.one 760 Edges.chunk00760) (.one 1162 Edges.chunk01162)) (.one 1165 Edges.chunk01165)) (.fork 1166 (.one 1166
    Edges.chunk01166) (.one 1167 Edges.chunk01167))) (.fork 1169 (.fork 1168 (.one 1168 Edges.chunk01168) (.one 1169
    Edges.chunk01169)) (.fork 1170 (.one 1170 Edges.chunk01170) (.one 1171 Edges.chunk01171)))))
  gauge := ChunkTree.get (.one 292 Gauges.chunk00292)
  start := ChunkTree.get (.fork 94 (.fork 93 (.fork 92 (.one 92 OutputStarts.chunk00092) (.one 93
    OutputStarts.chunk00093)) (.one 94 OutputStarts.chunk00094)) (.fork 145 (.fork 95 (.one 95
    OutputStarts.chunk00095) (.one 145 OutputStarts.chunk00145)) (.one 146 OutputStarts.chunk00146)))
  out := ChunkTree.get (.fork 10210 (.fork 10150 (.fork 10122 (.fork 10111 (.fork 10106 (.fork 10103 (.fork 10102
    (.fork 10101 (.one 10101 Outputs.chunk10101) (.one 10102 Outputs.chunk10102)) (.one 10103 Outputs.chunk10103))
    (.fork 10105 (.fork 10104 (.one 10104 Outputs.chunk10104) (.one 10105 Outputs.chunk10105)) (.one 10106
    Outputs.chunk10106))) (.fork 10109 (.fork 10108 (.fork 10107 (.one 10107 Outputs.chunk10107) (.one 10108
    Outputs.chunk10108)) (.one 10109 Outputs.chunk10109)) (.fork 10110 (.one 10110 Outputs.chunk10110) (.one 10111
    Outputs.chunk10111)))) (.fork 10117 (.fork 10114 (.fork 10113 (.fork 10112 (.one 10112 Outputs.chunk10112)
    (.one 10113 Outputs.chunk10113)) (.one 10114 Outputs.chunk10114)) (.fork 10116 (.fork 10115 (.one 10115
    Outputs.chunk10115) (.one 10116 Outputs.chunk10116)) (.one 10117 Outputs.chunk10117))) (.fork 10120 (.fork 10119
    (.fork 10118 (.one 10118 Outputs.chunk10118) (.one 10119 Outputs.chunk10119)) (.one 10120 Outputs.chunk10120))
    (.fork 10121 (.one 10121 Outputs.chunk10121) (.one 10122 Outputs.chunk10122))))) (.fork 10139 (.fork 10134
    (.fork 10125 (.fork 10124 (.fork 10123 (.one 10123 Outputs.chunk10123) (.one 10124 Outputs.chunk10124))
    (.one 10125 Outputs.chunk10125)) (.fork 10133 (.fork 10126 (.one 10126 Outputs.chunk10126) (.one 10133
    Outputs.chunk10133)) (.one 10134 Outputs.chunk10134))) (.fork 10137 (.fork 10136 (.fork 10135 (.one 10135
    Outputs.chunk10135) (.one 10136 Outputs.chunk10136)) (.one 10137 Outputs.chunk10137)) (.fork 10138 (.one 10138
    Outputs.chunk10138) (.one 10139 Outputs.chunk10139)))) (.fork 10145 (.fork 10142 (.fork 10141 (.fork 10140
    (.one 10140 Outputs.chunk10140) (.one 10141 Outputs.chunk10141)) (.one 10142 Outputs.chunk10142)) (.fork 10144
    (.fork 10143 (.one 10143 Outputs.chunk10143) (.one 10144 Outputs.chunk10144)) (.one 10145 Outputs.chunk10145)))
    (.fork 10148 (.fork 10147 (.fork 10146 (.one 10146 Outputs.chunk10146) (.one 10147 Outputs.chunk10147))
    (.one 10148 Outputs.chunk10148)) (.fork 10149 (.one 10149 Outputs.chunk10149) (.one 10150
    Outputs.chunk10150)))))) (.fork 10177 (.fork 10161 (.fork 10156 (.fork 10153 (.fork 10152 (.fork 10151
    (.one 10151 Outputs.chunk10151) (.one 10152 Outputs.chunk10152)) (.one 10153 Outputs.chunk10153)) (.fork 10155
    (.fork 10154 (.one 10154 Outputs.chunk10154) (.one 10155 Outputs.chunk10155)) (.one 10156 Outputs.chunk10156)))
    (.fork 10159 (.fork 10158 (.fork 10157 (.one 10157 Outputs.chunk10157) (.one 10158 Outputs.chunk10158))
    (.one 10159 Outputs.chunk10159)) (.fork 10160 (.one 10160 Outputs.chunk10160) (.one 10161 Outputs.chunk10161))))
    (.fork 10172 (.fork 10164 (.fork 10163 (.fork 10162 (.one 10162 Outputs.chunk10162) (.one 10163
    Outputs.chunk10163)) (.one 10164 Outputs.chunk10164)) (.fork 10171 (.fork 10165 (.one 10165 Outputs.chunk10165)
    (.one 10171 Outputs.chunk10171)) (.one 10172 Outputs.chunk10172))) (.fork 10175 (.fork 10174 (.fork 10173
    (.one 10173 Outputs.chunk10173) (.one 10174 Outputs.chunk10174)) (.one 10175 Outputs.chunk10175)) (.fork 10176
    (.one 10176 Outputs.chunk10176) (.one 10177 Outputs.chunk10177))))) (.fork 10194 (.fork 10183 (.fork 10180
    (.fork 10179 (.fork 10178 (.one 10178 Outputs.chunk10178) (.one 10179 Outputs.chunk10179)) (.one 10180
    Outputs.chunk10180)) (.fork 10182 (.fork 10181 (.one 10181 Outputs.chunk10181) (.one 10182 Outputs.chunk10182))
    (.one 10183 Outputs.chunk10183))) (.fork 10186 (.fork 10185 (.fork 10184 (.one 10184 Outputs.chunk10184)
    (.one 10185 Outputs.chunk10185)) (.one 10186 Outputs.chunk10186)) (.fork 10193 (.one 10193 Outputs.chunk10193)
    (.one 10194 Outputs.chunk10194)))) (.fork 10200 (.fork 10197 (.fork 10196 (.fork 10195 (.one 10195
    Outputs.chunk10195) (.one 10196 Outputs.chunk10196)) (.one 10197 Outputs.chunk10197)) (.fork 10199 (.fork 10198
    (.one 10198 Outputs.chunk10198) (.one 10199 Outputs.chunk10199)) (.one 10200 Outputs.chunk10200))) (.fork 10208
    (.fork 10207 (.fork 10206 (.one 10206 Outputs.chunk10206) (.one 10207 Outputs.chunk10207)) (.one 10208
    Outputs.chunk10208)) (.fork 10209 (.one 10209 Outputs.chunk10209) (.one 10210 Outputs.chunk10210)))))))
    (.fork 13896 (.fork 10266 (.fork 10233 (.fork 10228 (.fork 10213 (.fork 10212 (.fork 10211 (.one 10211
    Outputs.chunk10211) (.one 10212 Outputs.chunk10212)) (.one 10213 Outputs.chunk10213)) (.fork 10227 (.fork 10226
    (.one 10226 Outputs.chunk10226) (.one 10227 Outputs.chunk10227)) (.one 10228 Outputs.chunk10228))) (.fork 10231
    (.fork 10230 (.fork 10229 (.one 10229 Outputs.chunk10229) (.one 10230 Outputs.chunk10230)) (.one 10231
    Outputs.chunk10231)) (.fork 10232 (.one 10232 Outputs.chunk10232) (.one 10233 Outputs.chunk10233)))) (.fork 10239
    (.fork 10236 (.fork 10235 (.fork 10234 (.one 10234 Outputs.chunk10234) (.one 10235 Outputs.chunk10235))
    (.one 10236 Outputs.chunk10236)) (.fork 10238 (.fork 10237 (.one 10237 Outputs.chunk10237) (.one 10238
    Outputs.chunk10238)) (.one 10239 Outputs.chunk10239))) (.fork 10242 (.fork 10241 (.fork 10240 (.one 10240
    Outputs.chunk10240) (.one 10241 Outputs.chunk10241)) (.one 10242 Outputs.chunk10242)) (.fork 10265 (.one 10265
    Outputs.chunk10265) (.one 10266 Outputs.chunk10266))))) (.fork 10279 (.fork 10272 (.fork 10269 (.fork 10268
    (.fork 10267 (.one 10267 Outputs.chunk10267) (.one 10268 Outputs.chunk10268)) (.one 10269 Outputs.chunk10269))
    (.fork 10271 (.fork 10270 (.one 10270 Outputs.chunk10270) (.one 10271 Outputs.chunk10271)) (.one 10272
    Outputs.chunk10272))) (.fork 10277 (.fork 10275 (.fork 10274 (.one 10274 Outputs.chunk10274) (.one 10275
    Outputs.chunk10275)) (.one 10277 Outputs.chunk10277)) (.fork 10278 (.one 10278 Outputs.chunk10278) (.one 10279
    Outputs.chunk10279)))) (.fork 13891 (.fork 13858 (.fork 10281 (.fork 10280 (.one 10280 Outputs.chunk10280)
    (.one 10281 Outputs.chunk10281)) (.one 13858 Outputs.chunk13858)) (.fork 13890 (.fork 13859 (.one 13859
    Outputs.chunk13859) (.one 13890 Outputs.chunk13890)) (.one 13891 Outputs.chunk13891))) (.fork 13894 (.fork 13893
    (.fork 13892 (.one 13892 Outputs.chunk13892) (.one 13893 Outputs.chunk13893)) (.one 13894 Outputs.chunk13894))
    (.fork 13895 (.one 13895 Outputs.chunk13895) (.one 13896 Outputs.chunk13896)))))) (.fork 13920 (.fork 13909
    (.fork 13902 (.fork 13899 (.fork 13898 (.fork 13897 (.one 13897 Outputs.chunk13897) (.one 13898
    Outputs.chunk13898)) (.one 13899 Outputs.chunk13899)) (.fork 13901 (.fork 13900 (.one 13900 Outputs.chunk13900)
    (.one 13901 Outputs.chunk13901)) (.one 13902 Outputs.chunk13902))) (.fork 13905 (.fork 13904 (.fork 13903
    (.one 13903 Outputs.chunk13903) (.one 13904 Outputs.chunk13904)) (.one 13905 Outputs.chunk13905)) (.fork 13907
    (.one 13907 Outputs.chunk13907) (.one 13909 Outputs.chunk13909)))) (.fork 13915 (.fork 13912 (.fork 13911
    (.fork 13910 (.one 13910 Outputs.chunk13910) (.one 13911 Outputs.chunk13911)) (.one 13912 Outputs.chunk13912))
    (.fork 13914 (.fork 13913 (.one 13913 Outputs.chunk13913) (.one 13914 Outputs.chunk13914)) (.one 13915
    Outputs.chunk13915))) (.fork 13918 (.fork 13917 (.fork 13916 (.one 13916 Outputs.chunk13916) (.one 13917
    Outputs.chunk13917)) (.one 13918 Outputs.chunk13918)) (.fork 13919 (.one 13919 Outputs.chunk13919) (.one 13920
    Outputs.chunk13920))))) (.fork 13931 (.fork 13926 (.fork 13923 (.fork 13922 (.fork 13921 (.one 13921
    Outputs.chunk13921) (.one 13922 Outputs.chunk13922)) (.one 13923 Outputs.chunk13923)) (.fork 13925 (.fork 13924
    (.one 13924 Outputs.chunk13924) (.one 13925 Outputs.chunk13925)) (.one 13926 Outputs.chunk13926))) (.fork 13929
    (.fork 13928 (.fork 13927 (.one 13927 Outputs.chunk13927) (.one 13928 Outputs.chunk13928)) (.one 13929
    Outputs.chunk13929)) (.fork 13930 (.one 13930 Outputs.chunk13930) (.one 13931 Outputs.chunk13931)))) (.fork 13937
    (.fork 13934 (.fork 13933 (.fork 13932 (.one 13932 Outputs.chunk13932) (.one 13933 Outputs.chunk13933))
    (.one 13934 Outputs.chunk13934)) (.fork 13936 (.fork 13935 (.one 13935 Outputs.chunk13935) (.one 13936
    Outputs.chunk13936)) (.one 13937 Outputs.chunk13937))) (.fork 13940 (.fork 13939 (.fork 13938 (.one 13938
    Outputs.chunk13938) (.one 13939 Outputs.chunk13939)) (.one 13940 Outputs.chunk13940)) (.fork 13941 (.one 13941
    Outputs.chunk13941) (.one 13942 Outputs.chunk13942))))))))
  cstart := ChunkTree.get (.fork 94 (.fork 93 (.fork 92 (.one 92 CopyStarts.chunk00092) (.one 93
    CopyStarts.chunk00093)) (.one 94 CopyStarts.chunk00094)) (.fork 145 (.fork 95 (.one 95 CopyStarts.chunk00095)
    (.one 145 CopyStarts.chunk00145)) (.one 146 CopyStarts.chunk00146)))
  copy := ChunkTree.get (.fork 730 (.fork 724 (.fork 719 (.fork 718 (.fork 717 (.one 717 Copies.chunk00717) (.one 718
    Copies.chunk00718)) (.one 719 Copies.chunk00719)) (.fork 723 (.fork 721 (.one 721 Copies.chunk00721) (.one 723
    Copies.chunk00723)) (.one 724 Copies.chunk00724))) (.fork 728 (.fork 727 (.fork 726 (.one 726 Copies.chunk00726)
    (.one 727 Copies.chunk00727)) (.one 728 Copies.chunk00728)) (.fork 729 (.one 729 Copies.chunk00729) (.one 730
    Copies.chunk00730)))) (.fork 968 (.fork 966 (.fork 965 (.fork 964 (.one 964 Copies.chunk00964) (.one 965
    Copies.chunk00965)) (.one 966 Copies.chunk00966)) (.fork 967 (.one 967 Copies.chunk00967) (.one 968
    Copies.chunk00968))) (.fork 971 (.fork 970 (.fork 969 (.one 969 Copies.chunk00969) (.one 970 Copies.chunk00970))
    (.one 971 Copies.chunk00971)) (.fork 972 (.one 972 Copies.chunk00972) (.one 973 Copies.chunk00973)))))
  label := ChunkTree.get (.fork 61 (.one 61 Labels.chunk00061) (.one 62 Labels.chunk00062))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 299008 to 299015. -/
theorem rows000 : run test 299008 8 = true := by decide +kernel
/-- Rows 299016 to 299023. -/
theorem rows001 : run test 299016 8 = true := by decide +kernel
/-- Rows 299024 to 299031. -/
theorem rows002 : run test 299024 8 = true := by decide +kernel
/-- Rows 299032 to 299039. -/
theorem rows003 : run test 299032 8 = true := by decide +kernel
/-- Rows 299040 to 299047. -/
theorem rows004 : run test 299040 8 = true := by decide +kernel
/-- Rows 299048 to 299055. -/
theorem rows005 : run test 299048 8 = true := by decide +kernel
/-- Rows 299056 to 299063. -/
theorem rows006 : run test 299056 8 = true := by decide +kernel
/-- Rows 299064 to 299071. -/
theorem rows007 : run test 299064 8 = true := by decide +kernel
/-- Rows 299072 to 299079. -/
theorem rows008 : run test 299072 8 = true := by decide +kernel
/-- Rows 299080 to 299087. -/
theorem rows009 : run test 299080 8 = true := by decide +kernel
/-- Rows 299088 to 299095. -/
theorem rows010 : run test 299088 8 = true := by decide +kernel
/-- Rows 299096 to 299103. -/
theorem rows011 : run test 299096 8 = true := by decide +kernel
/-- Rows 299104 to 299111. -/
theorem rows012 : run test 299104 8 = true := by decide +kernel
/-- Rows 299112 to 299119. -/
theorem rows013 : run test 299112 8 = true := by decide +kernel
/-- Rows 299120 to 299127. -/
theorem rows014 : run test 299120 8 = true := by decide +kernel
/-- Rows 299128 to 299135. -/
theorem rows015 : run test 299128 8 = true := by decide +kernel
/-- Rows 299136 to 299143. -/
theorem rows016 : run test 299136 8 = true := by decide +kernel
/-- Rows 299144 to 299151. -/
theorem rows017 : run test 299144 8 = true := by decide +kernel
/-- Rows 299152 to 299159. -/
theorem rows018 : run test 299152 8 = true := by decide +kernel
/-- Rows 299160 to 299167. -/
theorem rows019 : run test 299160 8 = true := by decide +kernel
/-- Rows 299168 to 299175. -/
theorem rows020 : run test 299168 8 = true := by decide +kernel
/-- Rows 299176 to 299183. -/
theorem rows021 : run test 299176 8 = true := by decide +kernel
/-- Rows 299184 to 299191. -/
theorem rows022 : run test 299184 8 = true := by decide +kernel
/-- Rows 299192 to 299199. -/
theorem rows023 : run test 299192 8 = true := by decide +kernel
/-- Rows 299200 to 299207. -/
theorem rows024 : run test 299200 8 = true := by decide +kernel
/-- Rows 299208 to 299215. -/
theorem rows025 : run test 299208 8 = true := by decide +kernel
/-- Rows 299216 to 299223. -/
theorem rows026 : run test 299216 8 = true := by decide +kernel
/-- Rows 299224 to 299231. -/
theorem rows027 : run test 299224 8 = true := by decide +kernel
/-- Rows 299232 to 299239. -/
theorem rows028 : run test 299232 8 = true := by decide +kernel
/-- Rows 299240 to 299247. -/
theorem rows029 : run test 299240 8 = true := by decide +kernel
/-- Rows 299248 to 299255. -/
theorem rows030 : run test 299248 8 = true := by decide +kernel
/-- Rows 299256 to 299263. -/
theorem rows031 : run test 299256 8 = true := by decide +kernel
/-- Rows 299264 to 299271. -/
theorem rows032 : run test 299264 8 = true := by decide +kernel
/-- Rows 299272 to 299279. -/
theorem rows033 : run test 299272 8 = true := by decide +kernel
/-- Rows 299280 to 299287. -/
theorem rows034 : run test 299280 8 = true := by decide +kernel
/-- Rows 299288 to 299295. -/
theorem rows035 : run test 299288 8 = true := by decide +kernel
/-- Rows 299296 to 299303. -/
theorem rows036 : run test 299296 8 = true := by decide +kernel
/-- Rows 299304 to 299311. -/
theorem rows037 : run test 299304 8 = true := by decide +kernel
/-- Rows 299312 to 299319. -/
theorem rows038 : run test 299312 8 = true := by decide +kernel
/-- Rows 299320 to 299327. -/
theorem rows039 : run test 299320 8 = true := by decide +kernel
/-- Rows 299328 to 299335. -/
theorem rows040 : run test 299328 8 = true := by decide +kernel
/-- Rows 299336 to 299343. -/
theorem rows041 : run test 299336 8 = true := by decide +kernel
/-- Rows 299344 to 299351. -/
theorem rows042 : run test 299344 8 = true := by decide +kernel
/-- Rows 299352 to 299359. -/
theorem rows043 : run test 299352 8 = true := by decide +kernel
/-- Rows 299360 to 299367. -/
theorem rows044 : run test 299360 8 = true := by decide +kernel
/-- Rows 299368 to 299375. -/
theorem rows045 : run test 299368 8 = true := by decide +kernel
/-- Rows 299376 to 299383. -/
theorem rows046 : run test 299376 8 = true := by decide +kernel
/-- Rows 299384 to 299391. -/
theorem rows047 : run test 299384 8 = true := by decide +kernel
/-- Rows 299392 to 299399. -/
theorem rows048 : run test 299392 8 = true := by decide +kernel
/-- Rows 299400 to 299407. -/
theorem rows049 : run test 299400 8 = true := by decide +kernel
/-- Rows 299408 to 299415. -/
theorem rows050 : run test 299408 8 = true := by decide +kernel
/-- Rows 299416 to 299423. -/
theorem rows051 : run test 299416 8 = true := by decide +kernel
/-- Rows 299424 to 299431. -/
theorem rows052 : run test 299424 8 = true := by decide +kernel
/-- Rows 299432 to 299439. -/
theorem rows053 : run test 299432 8 = true := by decide +kernel
/-- Rows 299440 to 299447. -/
theorem rows054 : run test 299440 8 = true := by decide +kernel
/-- Rows 299448 to 299455. -/
theorem rows055 : run test 299448 8 = true := by decide +kernel
/-- Rows 299456 to 299463. -/
theorem rows056 : run test 299456 8 = true := by decide +kernel
/-- Rows 299464 to 299471. -/
theorem rows057 : run test 299464 8 = true := by decide +kernel
/-- Rows 299472 to 299479. -/
theorem rows058 : run test 299472 8 = true := by decide +kernel
/-- Rows 299480 to 299487. -/
theorem rows059 : run test 299480 8 = true := by decide +kernel
/-- Rows 299488 to 299495. -/
theorem rows060 : run test 299488 8 = true := by decide +kernel
/-- Rows 299496 to 299503. -/
theorem rows061 : run test 299496 8 = true := by decide +kernel
/-- Rows 299504 to 299511. -/
theorem rows062 : run test 299504 8 = true := by decide +kernel
/-- Rows 299512 to 299519. -/
theorem rows063 : run test 299512 8 = true := by decide +kernel
/-- Rows 299520 to 299527. -/
theorem rows064 : run test 299520 8 = true := by decide +kernel
/-- Rows 299528 to 299535. -/
theorem rows065 : run test 299528 8 = true := by decide +kernel
/-- Rows 299536 to 299543. -/
theorem rows066 : run test 299536 8 = true := by decide +kernel
/-- Rows 299544 to 299551. -/
theorem rows067 : run test 299544 8 = true := by decide +kernel
/-- Rows 299552 to 299559. -/
theorem rows068 : run test 299552 8 = true := by decide +kernel
/-- Rows 299560 to 299567. -/
theorem rows069 : run test 299560 8 = true := by decide +kernel
/-- Rows 299568 to 299575. -/
theorem rows070 : run test 299568 8 = true := by decide +kernel
/-- Rows 299576 to 299583. -/
theorem rows071 : run test 299576 8 = true := by decide +kernel
/-- Rows 299584 to 299591. -/
theorem rows072 : run test 299584 8 = true := by decide +kernel
/-- Rows 299592 to 299599. -/
theorem rows073 : run test 299592 8 = true := by decide +kernel
/-- Rows 299600 to 299607. -/
theorem rows074 : run test 299600 8 = true := by decide +kernel
/-- Rows 299608 to 299615. -/
theorem rows075 : run test 299608 8 = true := by decide +kernel
/-- Rows 299616 to 299623. -/
theorem rows076 : run test 299616 8 = true := by decide +kernel
/-- Rows 299624 to 299631. -/
theorem rows077 : run test 299624 8 = true := by decide +kernel
/-- Rows 299632 to 299639. -/
theorem rows078 : run test 299632 8 = true := by decide +kernel
/-- Rows 299640 to 299647. -/
theorem rows079 : run test 299640 8 = true := by decide +kernel
/-- Rows 299648 to 299655. -/
theorem rows080 : run test 299648 8 = true := by decide +kernel
/-- Rows 299656 to 299663. -/
theorem rows081 : run test 299656 8 = true := by decide +kernel
/-- Rows 299664 to 299671. -/
theorem rows082 : run test 299664 8 = true := by decide +kernel
/-- Rows 299672 to 299679. -/
theorem rows083 : run test 299672 8 = true := by decide +kernel
/-- Rows 299680 to 299687. -/
theorem rows084 : run test 299680 8 = true := by decide +kernel
/-- Rows 299688 to 299695. -/
theorem rows085 : run test 299688 8 = true := by decide +kernel
/-- Rows 299696 to 299703. -/
theorem rows086 : run test 299696 8 = true := by decide +kernel
/-- Rows 299704 to 299711. -/
theorem rows087 : run test 299704 8 = true := by decide +kernel
/-- Rows 299712 to 299719. -/
theorem rows088 : run test 299712 8 = true := by decide +kernel
/-- Rows 299720 to 299727. -/
theorem rows089 : run test 299720 8 = true := by decide +kernel
/-- Rows 299728 to 299735. -/
theorem rows090 : run test 299728 8 = true := by decide +kernel
/-- Rows 299736 to 299743. -/
theorem rows091 : run test 299736 8 = true := by decide +kernel
/-- Rows 299744 to 299751. -/
theorem rows092 : run test 299744 8 = true := by decide +kernel
/-- Rows 299752 to 299759. -/
theorem rows093 : run test 299752 8 = true := by decide +kernel
/-- Rows 299760 to 299767. -/
theorem rows094 : run test 299760 8 = true := by decide +kernel
/-- Rows 299768 to 299775. -/
theorem rows095 : run test 299768 8 = true := by decide +kernel
/-- Rows 299776 to 299783. -/
theorem rows096 : run test 299776 8 = true := by decide +kernel
/-- Rows 299784 to 299791. -/
theorem rows097 : run test 299784 8 = true := by decide +kernel
/-- Rows 299792 to 299799. -/
theorem rows098 : run test 299792 8 = true := by decide +kernel
/-- Rows 299800 to 299807. -/
theorem rows099 : run test 299800 8 = true := by decide +kernel
/-- Rows 299808 to 299815. -/
theorem rows100 : run test 299808 8 = true := by decide +kernel
/-- Rows 299816 to 299823. -/
theorem rows101 : run test 299816 8 = true := by decide +kernel
/-- Rows 299824 to 299831. -/
theorem rows102 : run test 299824 8 = true := by decide +kernel
/-- Rows 299832 to 299839. -/
theorem rows103 : run test 299832 8 = true := by decide +kernel
/-- Rows 299840 to 299847. -/
theorem rows104 : run test 299840 8 = true := by decide +kernel
/-- Rows 299848 to 299855. -/
theorem rows105 : run test 299848 8 = true := by decide +kernel
/-- Rows 299856 to 299863. -/
theorem rows106 : run test 299856 8 = true := by decide +kernel
/-- Rows 299864 to 299871. -/
theorem rows107 : run test 299864 8 = true := by decide +kernel
/-- Rows 299872 to 299879. -/
theorem rows108 : run test 299872 8 = true := by decide +kernel
/-- Rows 299880 to 299887. -/
theorem rows109 : run test 299880 8 = true := by decide +kernel
/-- Rows 299888 to 299895. -/
theorem rows110 : run test 299888 8 = true := by decide +kernel
/-- Rows 299896 to 299903. -/
theorem rows111 : run test 299896 8 = true := by decide +kernel
/-- Rows 299904 to 299911. -/
theorem rows112 : run test 299904 8 = true := by decide +kernel
/-- Rows 299912 to 299919. -/
theorem rows113 : run test 299912 8 = true := by decide +kernel
/-- Rows 299920 to 299927. -/
theorem rows114 : run test 299920 8 = true := by decide +kernel
/-- Rows 299928 to 299935. -/
theorem rows115 : run test 299928 8 = true := by decide +kernel
/-- Rows 299936 to 299943. -/
theorem rows116 : run test 299936 8 = true := by decide +kernel
/-- Rows 299944 to 299951. -/
theorem rows117 : run test 299944 8 = true := by decide +kernel
/-- Rows 299952 to 299959. -/
theorem rows118 : run test 299952 8 = true := by decide +kernel
/-- Rows 299960 to 299967. -/
theorem rows119 : run test 299960 8 = true := by decide +kernel
/-- Rows 299968 to 299975. -/
theorem rows120 : run test 299968 8 = true := by decide +kernel
/-- Rows 299976 to 299983. -/
theorem rows121 : run test 299976 8 = true := by decide +kernel
/-- Rows 299984 to 299991. -/
theorem rows122 : run test 299984 8 = true := by decide +kernel
/-- Rows 299992 to 299999. -/
theorem rows123 : run test 299992 8 = true := by decide +kernel
/-- Rows 300000 to 300007. -/
theorem rows124 : run test 300000 8 = true := by decide +kernel
/-- Rows 300008 to 300015. -/
theorem rows125 : run test 300008 8 = true := by decide +kernel
/-- Rows 300016 to 300023. -/
theorem rows126 : run test 300016 8 = true := by decide +kernel
/-- Rows 300024 to 300031. -/
theorem rows127 : run test 300024 8 = true := by decide +kernel

/-- Rows 299008 to 299135 pass. -/
theorem upto0016 : Upto test 299008 128 :=
  Upto.nil (p := test) (a := 299008) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 299008 to 299263 pass. -/
theorem upto0032 : Upto test 299008 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 299008 to 299391 pass. -/
theorem upto0048 : Upto test 299008 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 299008 to 299519 pass. -/
theorem upto0064 : Upto test 299008 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 299008 to 299647 pass. -/
theorem upto0080 : Upto test 299008 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 299008 to 299775 pass. -/
theorem upto0096 : Upto test 299008 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 299008 to 299903 pass. -/
theorem upto0112 : Upto test 299008 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 299008 to 300031 pass. -/
theorem rows : Upto test 299008 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part292
