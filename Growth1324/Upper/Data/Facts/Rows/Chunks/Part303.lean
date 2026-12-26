import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182

/-! Rows 310272 to 311295 of the row test, window 303 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part303` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part303
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[929,930,931,935,937,939,941,944,946,947,948,951,953,959,960,961,1042,
    1043,1166,1167,1168,1169,1170,1171,1183,1208,1209,1210,1211,1212,1213,1214,1215],[303],[116,117,118,119,120,130,
    145,146,147,151,152],[12045,12046,12047,12048,12049,12050,12051,12060,12061,12062,12063,12064,12065,12095,12096,
    12097,12098,12099,12100,12101,12108,12109,12110,12111,12112,12113,12114,12115,12121,12122,12123,12124,12125,12126,
    12127,12128,12135,12136,12137,12138,12139,12140,12141,12142,12154,12155,12156,12157,12158,12159,12160,12161,12168,
    12169,12170,12171,12172,12173,12174,12175,12181,12182,12183,12184,12185,12186,12187,12188,12201,12202,12203,12204,
    12205,12206,12207,12208,12214,12215,12216,12217,12218,12219,12220,12221,12246,12247,12248,12249,12250,12251,12252,
    12253,12254,12255,12256,12257,12258,12259,12260,12261,12262,12263,12264,12265,12266,12267,12268,12269,12270,12271,
    12272,12273,12274,12275,12276,12277,12278,12279,12280,12281,12282,12283,12284,12285,12286,12287,12789,12790,12791,
    12792,12793,12794,12795,12796,12797,12798,12799,12800,13904,13905,13907,13912,13913,13914,13915,13916,13917,13918,
    13919,13921,13923,13925,13927,13928,13929,13930,13934,13935,13936,13937,13938,13939,13940,14012,14013,14014,14183,
    14185,14187,14189,14191,14193,14195,14198,14200,14202,14203,14204,14205,14206,14207,14208,14209,14210,14211,14212,
    14213,14214,14215,14216,14217,14218,14219,14220,14221,14222,14223,14224],[116,118,119,120,130,145,146,147,151,
    152],[824,828,830,831,832,833,840,841,842,967,968,969,970,971,972,973,981],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1042 (.fork 946 (.fork 937 (.fork 931 (.fork 930 (.fork 929 (.one 929
    Edges.chunk00929) (.one 930 Edges.chunk00930)) (.one 931 Edges.chunk00931)) (.fork 935 (.one 935
    Edges.chunk00935) (.one 937 Edges.chunk00937))) (.fork 941 (.fork 939 (.one 939 Edges.chunk00939) (.one 941
    Edges.chunk00941)) (.fork 944 (.one 944 Edges.chunk00944) (.one 946 Edges.chunk00946)))) (.fork 953 (.fork 948
    (.fork 947 (.one 947 Edges.chunk00947) (.one 948 Edges.chunk00948)) (.fork 951 (.one 951 Edges.chunk00951)
    (.one 953 Edges.chunk00953))) (.fork 960 (.fork 959 (.one 959 Edges.chunk00959) (.one 960 Edges.chunk00960))
    (.fork 961 (.one 961 Edges.chunk00961) (.one 1042 Edges.chunk01042))))) (.fork 1183 (.fork 1168 (.fork 1166
    (.fork 1043 (.one 1043 Edges.chunk01043) (.one 1166 Edges.chunk01166)) (.fork 1167 (.one 1167 Edges.chunk01167)
    (.one 1168 Edges.chunk01168))) (.fork 1170 (.fork 1169 (.one 1169 Edges.chunk01169) (.one 1170 Edges.chunk01170))
    (.fork 1171 (.one 1171 Edges.chunk01171) (.one 1183 Edges.chunk01183)))) (.fork 1211 (.fork 1209 (.fork 1208
    (.one 1208 Edges.chunk01208) (.one 1209 Edges.chunk01209)) (.fork 1210 (.one 1210 Edges.chunk01210) (.one 1211
    Edges.chunk01211))) (.fork 1213 (.fork 1212 (.one 1212 Edges.chunk01212) (.one 1213 Edges.chunk01213))
    (.fork 1214 (.one 1214 Edges.chunk01214) (.one 1215 Edges.chunk01215))))))
  gauge := ChunkTree.get (.one 303 Gauges.chunk00303)
  start := ChunkTree.get (.fork 130 (.fork 118 (.fork 117 (.fork 116 (.one 116 OutputStarts.chunk00116) (.one 117
    OutputStarts.chunk00117)) (.one 118 OutputStarts.chunk00118)) (.fork 120 (.fork 119 (.one 119
    OutputStarts.chunk00119) (.one 120 OutputStarts.chunk00120)) (.one 130 OutputStarts.chunk00130))) (.fork 147
    (.fork 146 (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 146 OutputStarts.chunk00146)) (.one 147
    OutputStarts.chunk00147)) (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 152 OutputStarts.chunk00152))))
  out := ChunkTree.get (.fork 12260 (.fork 12159 (.fork 12112 (.fork 12065 (.fork 12051 (.fork 12048 (.fork 12046
    (.fork 12045 (.one 12045 Outputs.chunk12045) (.one 12046 Outputs.chunk12046)) (.fork 12047 (.one 12047
    Outputs.chunk12047) (.one 12048 Outputs.chunk12048))) (.fork 12050 (.fork 12049 (.one 12049 Outputs.chunk12049)
    (.one 12050 Outputs.chunk12050)) (.one 12051 Outputs.chunk12051))) (.fork 12062 (.fork 12061 (.fork 12060
    (.one 12060 Outputs.chunk12060) (.one 12061 Outputs.chunk12061)) (.one 12062 Outputs.chunk12062)) (.fork 12064
    (.fork 12063 (.one 12063 Outputs.chunk12063) (.one 12064 Outputs.chunk12064)) (.one 12065 Outputs.chunk12065))))
    (.fork 12100 (.fork 12097 (.fork 12096 (.fork 12095 (.one 12095 Outputs.chunk12095) (.one 12096
    Outputs.chunk12096)) (.one 12097 Outputs.chunk12097)) (.fork 12099 (.fork 12098 (.one 12098 Outputs.chunk12098)
    (.one 12099 Outputs.chunk12099)) (.one 12100 Outputs.chunk12100))) (.fork 12109 (.fork 12108 (.fork 12101
    (.one 12101 Outputs.chunk12101) (.one 12108 Outputs.chunk12108)) (.one 12109 Outputs.chunk12109)) (.fork 12111
    (.fork 12110 (.one 12110 Outputs.chunk12110) (.one 12111 Outputs.chunk12111)) (.one 12112 Outputs.chunk12112)))))
    (.fork 12136 (.fork 12124 (.fork 12121 (.fork 12114 (.fork 12113 (.one 12113 Outputs.chunk12113) (.one 12114
    Outputs.chunk12114)) (.fork 12115 (.one 12115 Outputs.chunk12115) (.one 12121 Outputs.chunk12121))) (.fork 12123
    (.fork 12122 (.one 12122 Outputs.chunk12122) (.one 12123 Outputs.chunk12123)) (.one 12124 Outputs.chunk12124)))
    (.fork 12127 (.fork 12126 (.fork 12125 (.one 12125 Outputs.chunk12125) (.one 12126 Outputs.chunk12126))
    (.one 12127 Outputs.chunk12127)) (.fork 12135 (.fork 12128 (.one 12128 Outputs.chunk12128) (.one 12135
    Outputs.chunk12135)) (.one 12136 Outputs.chunk12136)))) (.fork 12142 (.fork 12139 (.fork 12138 (.fork 12137
    (.one 12137 Outputs.chunk12137) (.one 12138 Outputs.chunk12138)) (.one 12139 Outputs.chunk12139)) (.fork 12141
    (.fork 12140 (.one 12140 Outputs.chunk12140) (.one 12141 Outputs.chunk12141)) (.one 12142 Outputs.chunk12142)))
    (.fork 12156 (.fork 12155 (.fork 12154 (.one 12154 Outputs.chunk12154) (.one 12155 Outputs.chunk12155))
    (.one 12156 Outputs.chunk12156)) (.fork 12158 (.fork 12157 (.one 12157 Outputs.chunk12157) (.one 12158
    Outputs.chunk12158)) (.one 12159 Outputs.chunk12159)))))) (.fork 12207 (.fork 12183 (.fork 12172 (.fork 12169
    (.fork 12161 (.fork 12160 (.one 12160 Outputs.chunk12160) (.one 12161 Outputs.chunk12161)) (.fork 12168
    (.one 12168 Outputs.chunk12168) (.one 12169 Outputs.chunk12169))) (.fork 12171 (.fork 12170 (.one 12170
    Outputs.chunk12170) (.one 12171 Outputs.chunk12171)) (.one 12172 Outputs.chunk12172))) (.fork 12175 (.fork 12174
    (.fork 12173 (.one 12173 Outputs.chunk12173) (.one 12174 Outputs.chunk12174)) (.one 12175 Outputs.chunk12175))
    (.fork 12182 (.fork 12181 (.one 12181 Outputs.chunk12181) (.one 12182 Outputs.chunk12182)) (.one 12183
    Outputs.chunk12183)))) (.fork 12201 (.fork 12186 (.fork 12185 (.fork 12184 (.one 12184 Outputs.chunk12184)
    (.one 12185 Outputs.chunk12185)) (.one 12186 Outputs.chunk12186)) (.fork 12188 (.fork 12187 (.one 12187
    Outputs.chunk12187) (.one 12188 Outputs.chunk12188)) (.one 12201 Outputs.chunk12201))) (.fork 12204 (.fork 12203
    (.fork 12202 (.one 12202 Outputs.chunk12202) (.one 12203 Outputs.chunk12203)) (.one 12204 Outputs.chunk12204))
    (.fork 12206 (.fork 12205 (.one 12205 Outputs.chunk12205) (.one 12206 Outputs.chunk12206)) (.one 12207
    Outputs.chunk12207))))) (.fork 12248 (.fork 12218 (.fork 12215 (.fork 12214 (.fork 12208 (.one 12208
    Outputs.chunk12208) (.one 12214 Outputs.chunk12214)) (.one 12215 Outputs.chunk12215)) (.fork 12217 (.fork 12216
    (.one 12216 Outputs.chunk12216) (.one 12217 Outputs.chunk12217)) (.one 12218 Outputs.chunk12218))) (.fork 12221
    (.fork 12220 (.fork 12219 (.one 12219 Outputs.chunk12219) (.one 12220 Outputs.chunk12220)) (.one 12221
    Outputs.chunk12221)) (.fork 12247 (.fork 12246 (.one 12246 Outputs.chunk12246) (.one 12247 Outputs.chunk12247))
    (.one 12248 Outputs.chunk12248)))) (.fork 12254 (.fork 12251 (.fork 12250 (.fork 12249 (.one 12249
    Outputs.chunk12249) (.one 12250 Outputs.chunk12250)) (.one 12251 Outputs.chunk12251)) (.fork 12253 (.fork 12252
    (.one 12252 Outputs.chunk12252) (.one 12253 Outputs.chunk12253)) (.one 12254 Outputs.chunk12254))) (.fork 12257
    (.fork 12256 (.fork 12255 (.one 12255 Outputs.chunk12255) (.one 12256 Outputs.chunk12256)) (.one 12257
    Outputs.chunk12257)) (.fork 12259 (.fork 12258 (.one 12258 Outputs.chunk12258) (.one 12259 Outputs.chunk12259))
    (.one 12260 Outputs.chunk12260))))))) (.fork 13919 (.fork 12285 (.fork 12273 (.fork 12267 (.fork 12264
    (.fork 12262 (.fork 12261 (.one 12261 Outputs.chunk12261) (.one 12262 Outputs.chunk12262)) (.fork 12263
    (.one 12263 Outputs.chunk12263) (.one 12264 Outputs.chunk12264))) (.fork 12266 (.fork 12265 (.one 12265
    Outputs.chunk12265) (.one 12266 Outputs.chunk12266)) (.one 12267 Outputs.chunk12267))) (.fork 12270 (.fork 12269
    (.fork 12268 (.one 12268 Outputs.chunk12268) (.one 12269 Outputs.chunk12269)) (.one 12270 Outputs.chunk12270))
    (.fork 12272 (.fork 12271 (.one 12271 Outputs.chunk12271) (.one 12272 Outputs.chunk12272)) (.one 12273
    Outputs.chunk12273)))) (.fork 12279 (.fork 12276 (.fork 12275 (.fork 12274 (.one 12274 Outputs.chunk12274)
    (.one 12275 Outputs.chunk12275)) (.one 12276 Outputs.chunk12276)) (.fork 12278 (.fork 12277 (.one 12277
    Outputs.chunk12277) (.one 12278 Outputs.chunk12278)) (.one 12279 Outputs.chunk12279))) (.fork 12282 (.fork 12281
    (.fork 12280 (.one 12280 Outputs.chunk12280) (.one 12281 Outputs.chunk12281)) (.one 12282 Outputs.chunk12282))
    (.fork 12284 (.fork 12283 (.one 12283 Outputs.chunk12283) (.one 12284 Outputs.chunk12284)) (.one 12285
    Outputs.chunk12285))))) (.fork 12799 (.fork 12793 (.fork 12790 (.fork 12287 (.fork 12286 (.one 12286
    Outputs.chunk12286) (.one 12287 Outputs.chunk12287)) (.fork 12789 (.one 12789 Outputs.chunk12789) (.one 12790
    Outputs.chunk12790))) (.fork 12792 (.fork 12791 (.one 12791 Outputs.chunk12791) (.one 12792 Outputs.chunk12792))
    (.one 12793 Outputs.chunk12793))) (.fork 12796 (.fork 12795 (.fork 12794 (.one 12794 Outputs.chunk12794)
    (.one 12795 Outputs.chunk12795)) (.one 12796 Outputs.chunk12796)) (.fork 12798 (.fork 12797 (.one 12797
    Outputs.chunk12797) (.one 12798 Outputs.chunk12798)) (.one 12799 Outputs.chunk12799)))) (.fork 13913 (.fork 13905
    (.fork 13904 (.fork 12800 (.one 12800 Outputs.chunk12800) (.one 13904 Outputs.chunk13904)) (.one 13905
    Outputs.chunk13905)) (.fork 13912 (.fork 13907 (.one 13907 Outputs.chunk13907) (.one 13912 Outputs.chunk13912))
    (.one 13913 Outputs.chunk13913))) (.fork 13916 (.fork 13915 (.fork 13914 (.one 13914 Outputs.chunk13914)
    (.one 13915 Outputs.chunk13915)) (.one 13916 Outputs.chunk13916)) (.fork 13918 (.fork 13917 (.one 13917
    Outputs.chunk13917) (.one 13918 Outputs.chunk13918)) (.one 13919 Outputs.chunk13919)))))) (.fork 14198
    (.fork 13939 (.fork 13930 (.fork 13927 (.fork 13923 (.fork 13921 (.one 13921 Outputs.chunk13921) (.one 13923
    Outputs.chunk13923)) (.fork 13925 (.one 13925 Outputs.chunk13925) (.one 13927 Outputs.chunk13927))) (.fork 13929
    (.fork 13928 (.one 13928 Outputs.chunk13928) (.one 13929 Outputs.chunk13929)) (.one 13930 Outputs.chunk13930)))
    (.fork 13936 (.fork 13935 (.fork 13934 (.one 13934 Outputs.chunk13934) (.one 13935 Outputs.chunk13935))
    (.one 13936 Outputs.chunk13936)) (.fork 13938 (.fork 13937 (.one 13937 Outputs.chunk13937) (.one 13938
    Outputs.chunk13938)) (.one 13939 Outputs.chunk13939)))) (.fork 14185 (.fork 14013 (.fork 14012 (.fork 13940
    (.one 13940 Outputs.chunk13940) (.one 14012 Outputs.chunk14012)) (.one 14013 Outputs.chunk14013)) (.fork 14183
    (.fork 14014 (.one 14014 Outputs.chunk14014) (.one 14183 Outputs.chunk14183)) (.one 14185 Outputs.chunk14185)))
    (.fork 14191 (.fork 14189 (.fork 14187 (.one 14187 Outputs.chunk14187) (.one 14189 Outputs.chunk14189))
    (.one 14191 Outputs.chunk14191)) (.fork 14195 (.fork 14193 (.one 14193 Outputs.chunk14193) (.one 14195
    Outputs.chunk14195)) (.one 14198 Outputs.chunk14198))))) (.fork 14212 (.fork 14206 (.fork 14203 (.fork 14202
    (.fork 14200 (.one 14200 Outputs.chunk14200) (.one 14202 Outputs.chunk14202)) (.one 14203 Outputs.chunk14203))
    (.fork 14205 (.fork 14204 (.one 14204 Outputs.chunk14204) (.one 14205 Outputs.chunk14205)) (.one 14206
    Outputs.chunk14206))) (.fork 14209 (.fork 14208 (.fork 14207 (.one 14207 Outputs.chunk14207) (.one 14208
    Outputs.chunk14208)) (.one 14209 Outputs.chunk14209)) (.fork 14211 (.fork 14210 (.one 14210 Outputs.chunk14210)
    (.one 14211 Outputs.chunk14211)) (.one 14212 Outputs.chunk14212)))) (.fork 14218 (.fork 14215 (.fork 14214
    (.fork 14213 (.one 14213 Outputs.chunk14213) (.one 14214 Outputs.chunk14214)) (.one 14215 Outputs.chunk14215))
    (.fork 14217 (.fork 14216 (.one 14216 Outputs.chunk14216) (.one 14217 Outputs.chunk14217)) (.one 14218
    Outputs.chunk14218))) (.fork 14221 (.fork 14220 (.fork 14219 (.one 14219 Outputs.chunk14219) (.one 14220
    Outputs.chunk14220)) (.one 14221 Outputs.chunk14221)) (.fork 14223 (.fork 14222 (.one 14222 Outputs.chunk14222)
    (.one 14223 Outputs.chunk14223)) (.one 14224 Outputs.chunk14224))))))))
  cstart := ChunkTree.get (.fork 130 (.fork 119 (.fork 118 (.fork 116 (.one 116 CopyStarts.chunk00116) (.one 118
    CopyStarts.chunk00118)) (.one 119 CopyStarts.chunk00119)) (.fork 120 (.one 120 CopyStarts.chunk00120) (.one 130
    CopyStarts.chunk00130))) (.fork 147 (.fork 146 (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 146
    CopyStarts.chunk00146)) (.one 147 CopyStarts.chunk00147)) (.fork 151 (.one 151 CopyStarts.chunk00151) (.one 152
    CopyStarts.chunk00152))))
  copy := ChunkTree.get (.fork 842 (.fork 832 (.fork 830 (.fork 828 (.fork 824 (.one 824 Copies.chunk00824) (.one 828
    Copies.chunk00828)) (.one 830 Copies.chunk00830)) (.fork 831 (.one 831 Copies.chunk00831) (.one 832
    Copies.chunk00832))) (.fork 840 (.fork 833 (.one 833 Copies.chunk00833) (.one 840 Copies.chunk00840)) (.fork 841
    (.one 841 Copies.chunk00841) (.one 842 Copies.chunk00842)))) (.fork 970 (.fork 968 (.fork 967 (.one 967
    Copies.chunk00967) (.one 968 Copies.chunk00968)) (.fork 969 (.one 969 Copies.chunk00969) (.one 970
    Copies.chunk00970))) (.fork 972 (.fork 971 (.one 971 Copies.chunk00971) (.one 972 Copies.chunk00972)) (.fork 973
    (.one 973 Copies.chunk00973) (.one 981 Copies.chunk00981)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 310272 to 310279. -/
theorem rows000 : run test 310272 8 = true := by decide +kernel
/-- Rows 310280 to 310287. -/
theorem rows001 : run test 310280 8 = true := by decide +kernel
/-- Rows 310288 to 310295. -/
theorem rows002 : run test 310288 8 = true := by decide +kernel
/-- Rows 310296 to 310303. -/
theorem rows003 : run test 310296 8 = true := by decide +kernel
/-- Rows 310304 to 310311. -/
theorem rows004 : run test 310304 8 = true := by decide +kernel
/-- Rows 310312 to 310319. -/
theorem rows005 : run test 310312 8 = true := by decide +kernel
/-- Rows 310320 to 310327. -/
theorem rows006 : run test 310320 8 = true := by decide +kernel
/-- Rows 310328 to 310335. -/
theorem rows007 : run test 310328 8 = true := by decide +kernel
/-- Rows 310336 to 310343. -/
theorem rows008 : run test 310336 8 = true := by decide +kernel
/-- Rows 310344 to 310351. -/
theorem rows009 : run test 310344 8 = true := by decide +kernel
/-- Rows 310352 to 310359. -/
theorem rows010 : run test 310352 8 = true := by decide +kernel
/-- Rows 310360 to 310367. -/
theorem rows011 : run test 310360 8 = true := by decide +kernel
/-- Rows 310368 to 310375. -/
theorem rows012 : run test 310368 8 = true := by decide +kernel
/-- Rows 310376 to 310383. -/
theorem rows013 : run test 310376 8 = true := by decide +kernel
/-- Rows 310384 to 310391. -/
theorem rows014 : run test 310384 8 = true := by decide +kernel
/-- Rows 310392 to 310399. -/
theorem rows015 : run test 310392 8 = true := by decide +kernel
/-- Rows 310400 to 310407. -/
theorem rows016 : run test 310400 8 = true := by decide +kernel
/-- Rows 310408 to 310415. -/
theorem rows017 : run test 310408 8 = true := by decide +kernel
/-- Rows 310416 to 310423. -/
theorem rows018 : run test 310416 8 = true := by decide +kernel
/-- Rows 310424 to 310431. -/
theorem rows019 : run test 310424 8 = true := by decide +kernel
/-- Rows 310432 to 310439. -/
theorem rows020 : run test 310432 8 = true := by decide +kernel
/-- Rows 310440 to 310447. -/
theorem rows021 : run test 310440 8 = true := by decide +kernel
/-- Rows 310448 to 310455. -/
theorem rows022 : run test 310448 8 = true := by decide +kernel
/-- Rows 310456 to 310463. -/
theorem rows023 : run test 310456 8 = true := by decide +kernel
/-- Rows 310464 to 310471. -/
theorem rows024 : run test 310464 8 = true := by decide +kernel
/-- Rows 310472 to 310479. -/
theorem rows025 : run test 310472 8 = true := by decide +kernel
/-- Rows 310480 to 310487. -/
theorem rows026 : run test 310480 8 = true := by decide +kernel
/-- Rows 310488 to 310495. -/
theorem rows027 : run test 310488 8 = true := by decide +kernel
/-- Rows 310496 to 310503. -/
theorem rows028 : run test 310496 8 = true := by decide +kernel
/-- Rows 310504 to 310511. -/
theorem rows029 : run test 310504 8 = true := by decide +kernel
/-- Rows 310512 to 310519. -/
theorem rows030 : run test 310512 8 = true := by decide +kernel
/-- Rows 310520 to 310527. -/
theorem rows031 : run test 310520 8 = true := by decide +kernel
/-- Rows 310528 to 310535. -/
theorem rows032 : run test 310528 8 = true := by decide +kernel
/-- Rows 310536 to 310543. -/
theorem rows033 : run test 310536 8 = true := by decide +kernel
/-- Rows 310544 to 310551. -/
theorem rows034 : run test 310544 8 = true := by decide +kernel
/-- Rows 310552 to 310559. -/
theorem rows035 : run test 310552 8 = true := by decide +kernel
/-- Rows 310560 to 310567. -/
theorem rows036 : run test 310560 8 = true := by decide +kernel
/-- Rows 310568 to 310575. -/
theorem rows037 : run test 310568 8 = true := by decide +kernel
/-- Rows 310576 to 310583. -/
theorem rows038 : run test 310576 8 = true := by decide +kernel
/-- Rows 310584 to 310591. -/
theorem rows039 : run test 310584 8 = true := by decide +kernel
/-- Rows 310592 to 310599. -/
theorem rows040 : run test 310592 8 = true := by decide +kernel
/-- Rows 310600 to 310607. -/
theorem rows041 : run test 310600 8 = true := by decide +kernel
/-- Rows 310608 to 310615. -/
theorem rows042 : run test 310608 8 = true := by decide +kernel
/-- Rows 310616 to 310623. -/
theorem rows043 : run test 310616 8 = true := by decide +kernel
/-- Rows 310624 to 310631. -/
theorem rows044 : run test 310624 8 = true := by decide +kernel
/-- Rows 310632 to 310639. -/
theorem rows045 : run test 310632 8 = true := by decide +kernel
/-- Rows 310640 to 310647. -/
theorem rows046 : run test 310640 8 = true := by decide +kernel
/-- Rows 310648 to 310655. -/
theorem rows047 : run test 310648 8 = true := by decide +kernel
/-- Rows 310656 to 310663. -/
theorem rows048 : run test 310656 8 = true := by decide +kernel
/-- Rows 310664 to 310671. -/
theorem rows049 : run test 310664 8 = true := by decide +kernel
/-- Rows 310672 to 310679. -/
theorem rows050 : run test 310672 8 = true := by decide +kernel
/-- Rows 310680 to 310687. -/
theorem rows051 : run test 310680 8 = true := by decide +kernel
/-- Rows 310688 to 310695. -/
theorem rows052 : run test 310688 8 = true := by decide +kernel
/-- Rows 310696 to 310703. -/
theorem rows053 : run test 310696 8 = true := by decide +kernel
/-- Rows 310704 to 310711. -/
theorem rows054 : run test 310704 8 = true := by decide +kernel
/-- Rows 310712 to 310719. -/
theorem rows055 : run test 310712 8 = true := by decide +kernel
/-- Rows 310720 to 310727. -/
theorem rows056 : run test 310720 8 = true := by decide +kernel
/-- Rows 310728 to 310735. -/
theorem rows057 : run test 310728 8 = true := by decide +kernel
/-- Rows 310736 to 310743. -/
theorem rows058 : run test 310736 8 = true := by decide +kernel
/-- Rows 310744 to 310751. -/
theorem rows059 : run test 310744 8 = true := by decide +kernel
/-- Rows 310752 to 310759. -/
theorem rows060 : run test 310752 8 = true := by decide +kernel
/-- Rows 310760 to 310767. -/
theorem rows061 : run test 310760 8 = true := by decide +kernel
/-- Rows 310768 to 310775. -/
theorem rows062 : run test 310768 8 = true := by decide +kernel
/-- Rows 310776 to 310783. -/
theorem rows063 : run test 310776 8 = true := by decide +kernel
/-- Rows 310784 to 310791. -/
theorem rows064 : run test 310784 8 = true := by decide +kernel
/-- Rows 310792 to 310799. -/
theorem rows065 : run test 310792 8 = true := by decide +kernel
/-- Rows 310800 to 310807. -/
theorem rows066 : run test 310800 8 = true := by decide +kernel
/-- Rows 310808 to 310815. -/
theorem rows067 : run test 310808 8 = true := by decide +kernel
/-- Rows 310816 to 310823. -/
theorem rows068 : run test 310816 8 = true := by decide +kernel
/-- Rows 310824 to 310831. -/
theorem rows069 : run test 310824 8 = true := by decide +kernel
/-- Rows 310832 to 310839. -/
theorem rows070 : run test 310832 8 = true := by decide +kernel
/-- Rows 310840 to 310847. -/
theorem rows071 : run test 310840 8 = true := by decide +kernel
/-- Rows 310848 to 310855. -/
theorem rows072 : run test 310848 8 = true := by decide +kernel
/-- Rows 310856 to 310863. -/
theorem rows073 : run test 310856 8 = true := by decide +kernel
/-- Rows 310864 to 310871. -/
theorem rows074 : run test 310864 8 = true := by decide +kernel
/-- Rows 310872 to 310879. -/
theorem rows075 : run test 310872 8 = true := by decide +kernel
/-- Rows 310880 to 310887. -/
theorem rows076 : run test 310880 8 = true := by decide +kernel
/-- Rows 310888 to 310895. -/
theorem rows077 : run test 310888 8 = true := by decide +kernel
/-- Rows 310896 to 310903. -/
theorem rows078 : run test 310896 8 = true := by decide +kernel
/-- Rows 310904 to 310911. -/
theorem rows079 : run test 310904 8 = true := by decide +kernel
/-- Rows 310912 to 310919. -/
theorem rows080 : run test 310912 8 = true := by decide +kernel
/-- Rows 310920 to 310927. -/
theorem rows081 : run test 310920 8 = true := by decide +kernel
/-- Rows 310928 to 310935. -/
theorem rows082 : run test 310928 8 = true := by decide +kernel
/-- Rows 310936 to 310943. -/
theorem rows083 : run test 310936 8 = true := by decide +kernel
/-- Rows 310944 to 310951. -/
theorem rows084 : run test 310944 8 = true := by decide +kernel
/-- Rows 310952 to 310959. -/
theorem rows085 : run test 310952 8 = true := by decide +kernel
/-- Rows 310960 to 310967. -/
theorem rows086 : run test 310960 8 = true := by decide +kernel
/-- Rows 310968 to 310975. -/
theorem rows087 : run test 310968 8 = true := by decide +kernel
/-- Rows 310976 to 310983. -/
theorem rows088 : run test 310976 8 = true := by decide +kernel
/-- Rows 310984 to 310991. -/
theorem rows089 : run test 310984 8 = true := by decide +kernel
/-- Rows 310992 to 310999. -/
theorem rows090 : run test 310992 8 = true := by decide +kernel
/-- Rows 311000 to 311007. -/
theorem rows091 : run test 311000 8 = true := by decide +kernel
/-- Rows 311008 to 311015. -/
theorem rows092 : run test 311008 8 = true := by decide +kernel
/-- Rows 311016 to 311023. -/
theorem rows093 : run test 311016 8 = true := by decide +kernel
/-- Rows 311024 to 311031. -/
theorem rows094 : run test 311024 8 = true := by decide +kernel
/-- Rows 311032 to 311039. -/
theorem rows095 : run test 311032 8 = true := by decide +kernel
/-- Rows 311040 to 311047. -/
theorem rows096 : run test 311040 8 = true := by decide +kernel
/-- Rows 311048 to 311055. -/
theorem rows097 : run test 311048 8 = true := by decide +kernel
/-- Rows 311056 to 311063. -/
theorem rows098 : run test 311056 8 = true := by decide +kernel
/-- Rows 311064 to 311071. -/
theorem rows099 : run test 311064 8 = true := by decide +kernel
/-- Rows 311072 to 311079. -/
theorem rows100 : run test 311072 8 = true := by decide +kernel
/-- Rows 311080 to 311087. -/
theorem rows101 : run test 311080 8 = true := by decide +kernel
/-- Rows 311088 to 311095. -/
theorem rows102 : run test 311088 8 = true := by decide +kernel
/-- Rows 311096 to 311103. -/
theorem rows103 : run test 311096 8 = true := by decide +kernel
/-- Rows 311104 to 311111. -/
theorem rows104 : run test 311104 8 = true := by decide +kernel
/-- Rows 311112 to 311119. -/
theorem rows105 : run test 311112 8 = true := by decide +kernel
/-- Rows 311120 to 311127. -/
theorem rows106 : run test 311120 8 = true := by decide +kernel
/-- Rows 311128 to 311135. -/
theorem rows107 : run test 311128 8 = true := by decide +kernel
/-- Rows 311136 to 311143. -/
theorem rows108 : run test 311136 8 = true := by decide +kernel
/-- Rows 311144 to 311151. -/
theorem rows109 : run test 311144 8 = true := by decide +kernel
/-- Rows 311152 to 311159. -/
theorem rows110 : run test 311152 8 = true := by decide +kernel
/-- Rows 311160 to 311167. -/
theorem rows111 : run test 311160 8 = true := by decide +kernel
/-- Rows 311168 to 311175. -/
theorem rows112 : run test 311168 8 = true := by decide +kernel
/-- Rows 311176 to 311183. -/
theorem rows113 : run test 311176 8 = true := by decide +kernel
/-- Rows 311184 to 311191. -/
theorem rows114 : run test 311184 8 = true := by decide +kernel
/-- Rows 311192 to 311199. -/
theorem rows115 : run test 311192 8 = true := by decide +kernel
/-- Rows 311200 to 311207. -/
theorem rows116 : run test 311200 8 = true := by decide +kernel
/-- Rows 311208 to 311215. -/
theorem rows117 : run test 311208 8 = true := by decide +kernel
/-- Rows 311216 to 311223. -/
theorem rows118 : run test 311216 8 = true := by decide +kernel
/-- Rows 311224 to 311231. -/
theorem rows119 : run test 311224 8 = true := by decide +kernel
/-- Rows 311232 to 311239. -/
theorem rows120 : run test 311232 8 = true := by decide +kernel
/-- Rows 311240 to 311247. -/
theorem rows121 : run test 311240 8 = true := by decide +kernel
/-- Rows 311248 to 311255. -/
theorem rows122 : run test 311248 8 = true := by decide +kernel
/-- Rows 311256 to 311263. -/
theorem rows123 : run test 311256 8 = true := by decide +kernel
/-- Rows 311264 to 311271. -/
theorem rows124 : run test 311264 8 = true := by decide +kernel
/-- Rows 311272 to 311279. -/
theorem rows125 : run test 311272 8 = true := by decide +kernel
/-- Rows 311280 to 311287. -/
theorem rows126 : run test 311280 8 = true := by decide +kernel
/-- Rows 311288 to 311295. -/
theorem rows127 : run test 311288 8 = true := by decide +kernel

/-- Rows 310272 to 310399 pass. -/
theorem upto0016 : Upto test 310272 128 :=
  Upto.nil (p := test) (a := 310272) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 310272 to 310527 pass. -/
theorem upto0032 : Upto test 310272 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 310272 to 310655 pass. -/
theorem upto0048 : Upto test 310272 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 310272 to 310783 pass. -/
theorem upto0064 : Upto test 310272 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 310272 to 310911 pass. -/
theorem upto0080 : Upto test 310272 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 310272 to 311039 pass. -/
theorem upto0096 : Upto test 310272 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 310272 to 311167 pass. -/
theorem upto0112 : Upto test 310272 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 310272 to 311295 pass. -/
theorem rows : Upto test 310272 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part303
