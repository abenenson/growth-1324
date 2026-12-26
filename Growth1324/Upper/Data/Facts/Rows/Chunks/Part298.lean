import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part145
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part180

/-! Rows 305152 to 306175 of the row test, window 298 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part298` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part298
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[844,850,851,853,854,856,857,858,859,1151,1152,1153,1154,1190,1191,
    1192,1193,1194,1195],[298],[105,106,107,143,144,148,149],[11147,11148,11149,11150,11151,11152,11153,11196,11197,
    11198,11199,11200,11201,11202,11203,11204,11205,11206,11207,11208,11209,11210,11211,11212,11213,11214,11215,11216,
    11217,11218,11219,11220,11221,11222,11223,11224,11225,11226,11227,11228,11229,11230,11231,11232,11233,11234,11235,
    11236,11237,11243,11244,11245,11246,11247,11248,11249,11250,11251,11252,11253,11254,11255,11256,11257,11258,11259,
    11260,11261,11262,11263,11264,11265,11266,11267,11268,11269,11270,11271,11272,11273,11274,11275,11276,11277,11278,
    11279,11280,11281,11282,11283,11290,11291,11292,11293,11294,11295,11296,11297,11298,11299,11300,11301,11302,11303,
    11304,11305,11306,11307,11308,11309,11310,11311,11312,11313,11314,11315,11316,11317,11318,11319,11320,11321,11328,
    11329,11330,11331,11332,11333,11334,11335,11336,13768,13775,13776,13777,13778,13779,13780,13781,13782,13783,13784,
    13785,13786,13787,13788,13790,13791,13792,13793,13794,13795,13796,14068,14077,14078,14079,14080,14081,14082,14083,
    14084,14085,14086,14087,14088,14089,14090,14091,14092,14093,14094,14095,14096,14097,14098,14099,14100,14101,14102,
    14103,14104],[106,107,143,144,149],[782,783,784,785,786,787,788,789,950,951,952,953],[64],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1151 (.fork 854 (.fork 851 (.fork 850 (.fork 844 (.one 844 Edges.chunk00844) (.one 850
    Edges.chunk00850)) (.one 851 Edges.chunk00851)) (.fork 853 (.one 853 Edges.chunk00853) (.one 854
    Edges.chunk00854))) (.fork 858 (.fork 857 (.fork 856 (.one 856 Edges.chunk00856) (.one 857 Edges.chunk00857))
    (.one 858 Edges.chunk00858)) (.fork 859 (.one 859 Edges.chunk00859) (.one 1151 Edges.chunk01151)))) (.fork 1191
    (.fork 1154 (.fork 1153 (.fork 1152 (.one 1152 Edges.chunk01152) (.one 1153 Edges.chunk01153)) (.one 1154
    Edges.chunk01154)) (.fork 1190 (.one 1190 Edges.chunk01190) (.one 1191 Edges.chunk01191))) (.fork 1193
    (.fork 1192 (.one 1192 Edges.chunk01192) (.one 1193 Edges.chunk01193)) (.fork 1194 (.one 1194 Edges.chunk01194)
    (.one 1195 Edges.chunk01195)))))
  gauge := ChunkTree.get (.one 298 Gauges.chunk00298)
  start := ChunkTree.get (.fork 143 (.fork 106 (.fork 105 (.one 105 OutputStarts.chunk00105) (.one 106
    OutputStarts.chunk00106)) (.fork 107 (.one 107 OutputStarts.chunk00107) (.one 143 OutputStarts.chunk00143)))
    (.fork 148 (.fork 144 (.one 144 OutputStarts.chunk00144) (.one 148 OutputStarts.chunk00148)) (.one 149
    OutputStarts.chunk00149)))
  out := ChunkTree.get (.fork 11290 (.fork 11234 (.fork 11211 (.fork 11200 (.fork 11152 (.fork 11149 (.fork 11148
    (.fork 11147 (.one 11147 Outputs.chunk11147) (.one 11148 Outputs.chunk11148)) (.one 11149 Outputs.chunk11149))
    (.fork 11151 (.fork 11150 (.one 11150 Outputs.chunk11150) (.one 11151 Outputs.chunk11151)) (.one 11152
    Outputs.chunk11152))) (.fork 11197 (.fork 11196 (.fork 11153 (.one 11153 Outputs.chunk11153) (.one 11196
    Outputs.chunk11196)) (.one 11197 Outputs.chunk11197)) (.fork 11199 (.fork 11198 (.one 11198 Outputs.chunk11198)
    (.one 11199 Outputs.chunk11199)) (.one 11200 Outputs.chunk11200)))) (.fork 11206 (.fork 11203 (.fork 11202
    (.fork 11201 (.one 11201 Outputs.chunk11201) (.one 11202 Outputs.chunk11202)) (.one 11203 Outputs.chunk11203))
    (.fork 11205 (.fork 11204 (.one 11204 Outputs.chunk11204) (.one 11205 Outputs.chunk11205)) (.one 11206
    Outputs.chunk11206))) (.fork 11209 (.fork 11208 (.fork 11207 (.one 11207 Outputs.chunk11207) (.one 11208
    Outputs.chunk11208)) (.one 11209 Outputs.chunk11209)) (.fork 11210 (.one 11210 Outputs.chunk11210) (.one 11211
    Outputs.chunk11211))))) (.fork 11223 (.fork 11217 (.fork 11214 (.fork 11213 (.fork 11212 (.one 11212
    Outputs.chunk11212) (.one 11213 Outputs.chunk11213)) (.one 11214 Outputs.chunk11214)) (.fork 11216 (.fork 11215
    (.one 11215 Outputs.chunk11215) (.one 11216 Outputs.chunk11216)) (.one 11217 Outputs.chunk11217))) (.fork 11220
    (.fork 11219 (.fork 11218 (.one 11218 Outputs.chunk11218) (.one 11219 Outputs.chunk11219)) (.one 11220
    Outputs.chunk11220)) (.fork 11222 (.fork 11221 (.one 11221 Outputs.chunk11221) (.one 11222 Outputs.chunk11222))
    (.one 11223 Outputs.chunk11223)))) (.fork 11229 (.fork 11226 (.fork 11225 (.fork 11224 (.one 11224
    Outputs.chunk11224) (.one 11225 Outputs.chunk11225)) (.one 11226 Outputs.chunk11226)) (.fork 11228 (.fork 11227
    (.one 11227 Outputs.chunk11227) (.one 11228 Outputs.chunk11228)) (.one 11229 Outputs.chunk11229))) (.fork 11232
    (.fork 11231 (.fork 11230 (.one 11230 Outputs.chunk11230) (.one 11231 Outputs.chunk11231)) (.one 11232
    Outputs.chunk11232)) (.fork 11233 (.one 11233 Outputs.chunk11233) (.one 11234 Outputs.chunk11234))))))
    (.fork 11262 (.fork 11251 (.fork 11245 (.fork 11237 (.fork 11236 (.fork 11235 (.one 11235 Outputs.chunk11235)
    (.one 11236 Outputs.chunk11236)) (.one 11237 Outputs.chunk11237)) (.fork 11244 (.fork 11243 (.one 11243
    Outputs.chunk11243) (.one 11244 Outputs.chunk11244)) (.one 11245 Outputs.chunk11245))) (.fork 11248 (.fork 11247
    (.fork 11246 (.one 11246 Outputs.chunk11246) (.one 11247 Outputs.chunk11247)) (.one 11248 Outputs.chunk11248))
    (.fork 11250 (.fork 11249 (.one 11249 Outputs.chunk11249) (.one 11250 Outputs.chunk11250)) (.one 11251
    Outputs.chunk11251)))) (.fork 11257 (.fork 11254 (.fork 11253 (.fork 11252 (.one 11252 Outputs.chunk11252)
    (.one 11253 Outputs.chunk11253)) (.one 11254 Outputs.chunk11254)) (.fork 11256 (.fork 11255 (.one 11255
    Outputs.chunk11255) (.one 11256 Outputs.chunk11256)) (.one 11257 Outputs.chunk11257))) (.fork 11260 (.fork 11259
    (.fork 11258 (.one 11258 Outputs.chunk11258) (.one 11259 Outputs.chunk11259)) (.one 11260 Outputs.chunk11260))
    (.fork 11261 (.one 11261 Outputs.chunk11261) (.one 11262 Outputs.chunk11262))))) (.fork 11273 (.fork 11268
    (.fork 11265 (.fork 11264 (.fork 11263 (.one 11263 Outputs.chunk11263) (.one 11264 Outputs.chunk11264))
    (.one 11265 Outputs.chunk11265)) (.fork 11267 (.fork 11266 (.one 11266 Outputs.chunk11266) (.one 11267
    Outputs.chunk11267)) (.one 11268 Outputs.chunk11268))) (.fork 11271 (.fork 11270 (.fork 11269 (.one 11269
    Outputs.chunk11269) (.one 11270 Outputs.chunk11270)) (.one 11271 Outputs.chunk11271)) (.fork 11272 (.one 11272
    Outputs.chunk11272) (.one 11273 Outputs.chunk11273)))) (.fork 11279 (.fork 11276 (.fork 11275 (.fork 11274
    (.one 11274 Outputs.chunk11274) (.one 11275 Outputs.chunk11275)) (.one 11276 Outputs.chunk11276)) (.fork 11278
    (.fork 11277 (.one 11277 Outputs.chunk11277) (.one 11278 Outputs.chunk11278)) (.one 11279 Outputs.chunk11279)))
    (.fork 11282 (.fork 11281 (.fork 11280 (.one 11280 Outputs.chunk11280) (.one 11281 Outputs.chunk11281))
    (.one 11282 Outputs.chunk11282)) (.fork 11283 (.one 11283 Outputs.chunk11283) (.one 11290
    Outputs.chunk11290))))))) (.fork 13779 (.fork 11313 (.fork 11302 (.fork 11296 (.fork 11293 (.fork 11292
    (.fork 11291 (.one 11291 Outputs.chunk11291) (.one 11292 Outputs.chunk11292)) (.one 11293 Outputs.chunk11293))
    (.fork 11295 (.fork 11294 (.one 11294 Outputs.chunk11294) (.one 11295 Outputs.chunk11295)) (.one 11296
    Outputs.chunk11296))) (.fork 11299 (.fork 11298 (.fork 11297 (.one 11297 Outputs.chunk11297) (.one 11298
    Outputs.chunk11298)) (.one 11299 Outputs.chunk11299)) (.fork 11301 (.fork 11300 (.one 11300 Outputs.chunk11300)
    (.one 11301 Outputs.chunk11301)) (.one 11302 Outputs.chunk11302)))) (.fork 11308 (.fork 11305 (.fork 11304
    (.fork 11303 (.one 11303 Outputs.chunk11303) (.one 11304 Outputs.chunk11304)) (.one 11305 Outputs.chunk11305))
    (.fork 11307 (.fork 11306 (.one 11306 Outputs.chunk11306) (.one 11307 Outputs.chunk11307)) (.one 11308
    Outputs.chunk11308))) (.fork 11311 (.fork 11310 (.fork 11309 (.one 11309 Outputs.chunk11309) (.one 11310
    Outputs.chunk11310)) (.one 11311 Outputs.chunk11311)) (.fork 11312 (.one 11312 Outputs.chunk11312) (.one 11313
    Outputs.chunk11313))))) (.fork 11331 (.fork 11319 (.fork 11316 (.fork 11315 (.fork 11314 (.one 11314
    Outputs.chunk11314) (.one 11315 Outputs.chunk11315)) (.one 11316 Outputs.chunk11316)) (.fork 11318 (.fork 11317
    (.one 11317 Outputs.chunk11317) (.one 11318 Outputs.chunk11318)) (.one 11319 Outputs.chunk11319))) (.fork 11328
    (.fork 11321 (.fork 11320 (.one 11320 Outputs.chunk11320) (.one 11321 Outputs.chunk11321)) (.one 11328
    Outputs.chunk11328)) (.fork 11330 (.fork 11329 (.one 11329 Outputs.chunk11329) (.one 11330 Outputs.chunk11330))
    (.one 11331 Outputs.chunk11331)))) (.fork 13768 (.fork 11334 (.fork 11333 (.fork 11332 (.one 11332
    Outputs.chunk11332) (.one 11333 Outputs.chunk11333)) (.one 11334 Outputs.chunk11334)) (.fork 11336 (.fork 11335
    (.one 11335 Outputs.chunk11335) (.one 11336 Outputs.chunk11336)) (.one 13768 Outputs.chunk13768))) (.fork 13777
    (.fork 13776 (.fork 13775 (.one 13775 Outputs.chunk13775) (.one 13776 Outputs.chunk13776)) (.one 13777
    Outputs.chunk13777)) (.fork 13778 (.one 13778 Outputs.chunk13778) (.one 13779 Outputs.chunk13779))))))
    (.fork 14082 (.fork 13792 (.fork 13785 (.fork 13782 (.fork 13781 (.fork 13780 (.one 13780 Outputs.chunk13780)
    (.one 13781 Outputs.chunk13781)) (.one 13782 Outputs.chunk13782)) (.fork 13784 (.fork 13783 (.one 13783
    Outputs.chunk13783) (.one 13784 Outputs.chunk13784)) (.one 13785 Outputs.chunk13785))) (.fork 13788 (.fork 13787
    (.fork 13786 (.one 13786 Outputs.chunk13786) (.one 13787 Outputs.chunk13787)) (.one 13788 Outputs.chunk13788))
    (.fork 13791 (.fork 13790 (.one 13790 Outputs.chunk13790) (.one 13791 Outputs.chunk13791)) (.one 13792
    Outputs.chunk13792)))) (.fork 14077 (.fork 13795 (.fork 13794 (.fork 13793 (.one 13793 Outputs.chunk13793)
    (.one 13794 Outputs.chunk13794)) (.one 13795 Outputs.chunk13795)) (.fork 14068 (.fork 13796 (.one 13796
    Outputs.chunk13796) (.one 14068 Outputs.chunk14068)) (.one 14077 Outputs.chunk14077))) (.fork 14080 (.fork 14079
    (.fork 14078 (.one 14078 Outputs.chunk14078) (.one 14079 Outputs.chunk14079)) (.one 14080 Outputs.chunk14080))
    (.fork 14081 (.one 14081 Outputs.chunk14081) (.one 14082 Outputs.chunk14082))))) (.fork 14093 (.fork 14088
    (.fork 14085 (.fork 14084 (.fork 14083 (.one 14083 Outputs.chunk14083) (.one 14084 Outputs.chunk14084))
    (.one 14085 Outputs.chunk14085)) (.fork 14087 (.fork 14086 (.one 14086 Outputs.chunk14086) (.one 14087
    Outputs.chunk14087)) (.one 14088 Outputs.chunk14088))) (.fork 14091 (.fork 14090 (.fork 14089 (.one 14089
    Outputs.chunk14089) (.one 14090 Outputs.chunk14090)) (.one 14091 Outputs.chunk14091)) (.fork 14092 (.one 14092
    Outputs.chunk14092) (.one 14093 Outputs.chunk14093)))) (.fork 14099 (.fork 14096 (.fork 14095 (.fork 14094
    (.one 14094 Outputs.chunk14094) (.one 14095 Outputs.chunk14095)) (.one 14096 Outputs.chunk14096)) (.fork 14098
    (.fork 14097 (.one 14097 Outputs.chunk14097) (.one 14098 Outputs.chunk14098)) (.one 14099 Outputs.chunk14099)))
    (.fork 14102 (.fork 14101 (.fork 14100 (.one 14100 Outputs.chunk14100) (.one 14101 Outputs.chunk14101))
    (.one 14102 Outputs.chunk14102)) (.fork 14103 (.one 14103 Outputs.chunk14103) (.one 14104
    Outputs.chunk14104))))))))
  cstart := ChunkTree.get (.fork 143 (.fork 107 (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 107
    CopyStarts.chunk00107)) (.one 143 CopyStarts.chunk00143)) (.fork 144 (.one 144 CopyStarts.chunk00144) (.one 149
    CopyStarts.chunk00149)))
  copy := ChunkTree.get (.fork 787 (.fork 784 (.fork 783 (.fork 782 (.one 782 Copies.chunk00782) (.one 783
    Copies.chunk00783)) (.one 784 Copies.chunk00784)) (.fork 786 (.fork 785 (.one 785 Copies.chunk00785) (.one 786
    Copies.chunk00786)) (.one 787 Copies.chunk00787))) (.fork 950 (.fork 789 (.fork 788 (.one 788 Copies.chunk00788)
    (.one 789 Copies.chunk00789)) (.one 950 Copies.chunk00950)) (.fork 952 (.fork 951 (.one 951 Copies.chunk00951)
    (.one 952 Copies.chunk00952)) (.one 953 Copies.chunk00953))))
  label := ChunkTree.get (.one 64 Labels.chunk00064)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 305152 to 305159. -/
theorem rows000 : run test 305152 8 = true := by decide +kernel
/-- Rows 305160 to 305167. -/
theorem rows001 : run test 305160 8 = true := by decide +kernel
/-- Rows 305168 to 305175. -/
theorem rows002 : run test 305168 8 = true := by decide +kernel
/-- Rows 305176 to 305183. -/
theorem rows003 : run test 305176 8 = true := by decide +kernel
/-- Rows 305184 to 305191. -/
theorem rows004 : run test 305184 8 = true := by decide +kernel
/-- Rows 305192 to 305199. -/
theorem rows005 : run test 305192 8 = true := by decide +kernel
/-- Rows 305200 to 305207. -/
theorem rows006 : run test 305200 8 = true := by decide +kernel
/-- Rows 305208 to 305215. -/
theorem rows007 : run test 305208 8 = true := by decide +kernel
/-- Rows 305216 to 305223. -/
theorem rows008 : run test 305216 8 = true := by decide +kernel
/-- Rows 305224 to 305231. -/
theorem rows009 : run test 305224 8 = true := by decide +kernel
/-- Rows 305232 to 305239. -/
theorem rows010 : run test 305232 8 = true := by decide +kernel
/-- Rows 305240 to 305247. -/
theorem rows011 : run test 305240 8 = true := by decide +kernel
/-- Rows 305248 to 305255. -/
theorem rows012 : run test 305248 8 = true := by decide +kernel
/-- Rows 305256 to 305263. -/
theorem rows013 : run test 305256 8 = true := by decide +kernel
/-- Rows 305264 to 305271. -/
theorem rows014 : run test 305264 8 = true := by decide +kernel
/-- Rows 305272 to 305279. -/
theorem rows015 : run test 305272 8 = true := by decide +kernel
/-- Rows 305280 to 305287. -/
theorem rows016 : run test 305280 8 = true := by decide +kernel
/-- Rows 305288 to 305295. -/
theorem rows017 : run test 305288 8 = true := by decide +kernel
/-- Rows 305296 to 305303. -/
theorem rows018 : run test 305296 8 = true := by decide +kernel
/-- Rows 305304 to 305311. -/
theorem rows019 : run test 305304 8 = true := by decide +kernel
/-- Rows 305312 to 305319. -/
theorem rows020 : run test 305312 8 = true := by decide +kernel
/-- Rows 305320 to 305327. -/
theorem rows021 : run test 305320 8 = true := by decide +kernel
/-- Rows 305328 to 305335. -/
theorem rows022 : run test 305328 8 = true := by decide +kernel
/-- Rows 305336 to 305343. -/
theorem rows023 : run test 305336 8 = true := by decide +kernel
/-- Rows 305344 to 305351. -/
theorem rows024 : run test 305344 8 = true := by decide +kernel
/-- Rows 305352 to 305359. -/
theorem rows025 : run test 305352 8 = true := by decide +kernel
/-- Rows 305360 to 305367. -/
theorem rows026 : run test 305360 8 = true := by decide +kernel
/-- Rows 305368 to 305375. -/
theorem rows027 : run test 305368 8 = true := by decide +kernel
/-- Rows 305376 to 305383. -/
theorem rows028 : run test 305376 8 = true := by decide +kernel
/-- Rows 305384 to 305391. -/
theorem rows029 : run test 305384 8 = true := by decide +kernel
/-- Rows 305392 to 305399. -/
theorem rows030 : run test 305392 8 = true := by decide +kernel
/-- Rows 305400 to 305407. -/
theorem rows031 : run test 305400 8 = true := by decide +kernel
/-- Rows 305408 to 305415. -/
theorem rows032 : run test 305408 8 = true := by decide +kernel
/-- Rows 305416 to 305423. -/
theorem rows033 : run test 305416 8 = true := by decide +kernel
/-- Rows 305424 to 305431. -/
theorem rows034 : run test 305424 8 = true := by decide +kernel
/-- Rows 305432 to 305439. -/
theorem rows035 : run test 305432 8 = true := by decide +kernel
/-- Rows 305440 to 305447. -/
theorem rows036 : run test 305440 8 = true := by decide +kernel
/-- Rows 305448 to 305455. -/
theorem rows037 : run test 305448 8 = true := by decide +kernel
/-- Rows 305456 to 305463. -/
theorem rows038 : run test 305456 8 = true := by decide +kernel
/-- Rows 305464 to 305471. -/
theorem rows039 : run test 305464 8 = true := by decide +kernel
/-- Rows 305472 to 305479. -/
theorem rows040 : run test 305472 8 = true := by decide +kernel
/-- Rows 305480 to 305487. -/
theorem rows041 : run test 305480 8 = true := by decide +kernel
/-- Rows 305488 to 305495. -/
theorem rows042 : run test 305488 8 = true := by decide +kernel
/-- Rows 305496 to 305503. -/
theorem rows043 : run test 305496 8 = true := by decide +kernel
/-- Rows 305504 to 305511. -/
theorem rows044 : run test 305504 8 = true := by decide +kernel
/-- Rows 305512 to 305519. -/
theorem rows045 : run test 305512 8 = true := by decide +kernel
/-- Rows 305520 to 305527. -/
theorem rows046 : run test 305520 8 = true := by decide +kernel
/-- Rows 305528 to 305535. -/
theorem rows047 : run test 305528 8 = true := by decide +kernel
/-- Rows 305536 to 305543. -/
theorem rows048 : run test 305536 8 = true := by decide +kernel
/-- Rows 305544 to 305551. -/
theorem rows049 : run test 305544 8 = true := by decide +kernel
/-- Rows 305552 to 305559. -/
theorem rows050 : run test 305552 8 = true := by decide +kernel
/-- Rows 305560 to 305567. -/
theorem rows051 : run test 305560 8 = true := by decide +kernel
/-- Rows 305568 to 305575. -/
theorem rows052 : run test 305568 8 = true := by decide +kernel
/-- Rows 305576 to 305583. -/
theorem rows053 : run test 305576 8 = true := by decide +kernel
/-- Rows 305584 to 305591. -/
theorem rows054 : run test 305584 8 = true := by decide +kernel
/-- Rows 305592 to 305599. -/
theorem rows055 : run test 305592 8 = true := by decide +kernel
/-- Rows 305600 to 305607. -/
theorem rows056 : run test 305600 8 = true := by decide +kernel
/-- Rows 305608 to 305615. -/
theorem rows057 : run test 305608 8 = true := by decide +kernel
/-- Rows 305616 to 305623. -/
theorem rows058 : run test 305616 8 = true := by decide +kernel
/-- Rows 305624 to 305631. -/
theorem rows059 : run test 305624 8 = true := by decide +kernel
/-- Rows 305632 to 305639. -/
theorem rows060 : run test 305632 8 = true := by decide +kernel
/-- Rows 305640 to 305647. -/
theorem rows061 : run test 305640 8 = true := by decide +kernel
/-- Rows 305648 to 305655. -/
theorem rows062 : run test 305648 8 = true := by decide +kernel
/-- Rows 305656 to 305663. -/
theorem rows063 : run test 305656 8 = true := by decide +kernel
/-- Rows 305664 to 305671. -/
theorem rows064 : run test 305664 8 = true := by decide +kernel
/-- Rows 305672 to 305679. -/
theorem rows065 : run test 305672 8 = true := by decide +kernel
/-- Rows 305680 to 305687. -/
theorem rows066 : run test 305680 8 = true := by decide +kernel
/-- Rows 305688 to 305695. -/
theorem rows067 : run test 305688 8 = true := by decide +kernel
/-- Rows 305696 to 305703. -/
theorem rows068 : run test 305696 8 = true := by decide +kernel
/-- Rows 305704 to 305711. -/
theorem rows069 : run test 305704 8 = true := by decide +kernel
/-- Rows 305712 to 305719. -/
theorem rows070 : run test 305712 8 = true := by decide +kernel
/-- Rows 305720 to 305727. -/
theorem rows071 : run test 305720 8 = true := by decide +kernel
/-- Rows 305728 to 305735. -/
theorem rows072 : run test 305728 8 = true := by decide +kernel
/-- Rows 305736 to 305743. -/
theorem rows073 : run test 305736 8 = true := by decide +kernel
/-- Rows 305744 to 305751. -/
theorem rows074 : run test 305744 8 = true := by decide +kernel
/-- Rows 305752 to 305759. -/
theorem rows075 : run test 305752 8 = true := by decide +kernel
/-- Rows 305760 to 305767. -/
theorem rows076 : run test 305760 8 = true := by decide +kernel
/-- Rows 305768 to 305775. -/
theorem rows077 : run test 305768 8 = true := by decide +kernel
/-- Rows 305776 to 305783. -/
theorem rows078 : run test 305776 8 = true := by decide +kernel
/-- Rows 305784 to 305791. -/
theorem rows079 : run test 305784 8 = true := by decide +kernel
/-- Rows 305792 to 305799. -/
theorem rows080 : run test 305792 8 = true := by decide +kernel
/-- Rows 305800 to 305807. -/
theorem rows081 : run test 305800 8 = true := by decide +kernel
/-- Rows 305808 to 305815. -/
theorem rows082 : run test 305808 8 = true := by decide +kernel
/-- Rows 305816 to 305823. -/
theorem rows083 : run test 305816 8 = true := by decide +kernel
/-- Rows 305824 to 305831. -/
theorem rows084 : run test 305824 8 = true := by decide +kernel
/-- Rows 305832 to 305839. -/
theorem rows085 : run test 305832 8 = true := by decide +kernel
/-- Rows 305840 to 305847. -/
theorem rows086 : run test 305840 8 = true := by decide +kernel
/-- Rows 305848 to 305855. -/
theorem rows087 : run test 305848 8 = true := by decide +kernel
/-- Rows 305856 to 305863. -/
theorem rows088 : run test 305856 8 = true := by decide +kernel
/-- Rows 305864 to 305871. -/
theorem rows089 : run test 305864 8 = true := by decide +kernel
/-- Rows 305872 to 305879. -/
theorem rows090 : run test 305872 8 = true := by decide +kernel
/-- Rows 305880 to 305887. -/
theorem rows091 : run test 305880 8 = true := by decide +kernel
/-- Rows 305888 to 305895. -/
theorem rows092 : run test 305888 8 = true := by decide +kernel
/-- Rows 305896 to 305903. -/
theorem rows093 : run test 305896 8 = true := by decide +kernel
/-- Rows 305904 to 305911. -/
theorem rows094 : run test 305904 8 = true := by decide +kernel
/-- Rows 305912 to 305919. -/
theorem rows095 : run test 305912 8 = true := by decide +kernel
/-- Rows 305920 to 305927. -/
theorem rows096 : run test 305920 8 = true := by decide +kernel
/-- Rows 305928 to 305935. -/
theorem rows097 : run test 305928 8 = true := by decide +kernel
/-- Rows 305936 to 305943. -/
theorem rows098 : run test 305936 8 = true := by decide +kernel
/-- Rows 305944 to 305951. -/
theorem rows099 : run test 305944 8 = true := by decide +kernel
/-- Rows 305952 to 305959. -/
theorem rows100 : run test 305952 8 = true := by decide +kernel
/-- Rows 305960 to 305967. -/
theorem rows101 : run test 305960 8 = true := by decide +kernel
/-- Rows 305968 to 305975. -/
theorem rows102 : run test 305968 8 = true := by decide +kernel
/-- Rows 305976 to 305983. -/
theorem rows103 : run test 305976 8 = true := by decide +kernel
/-- Rows 305984 to 305991. -/
theorem rows104 : run test 305984 8 = true := by decide +kernel
/-- Rows 305992 to 305999. -/
theorem rows105 : run test 305992 8 = true := by decide +kernel
/-- Rows 306000 to 306007. -/
theorem rows106 : run test 306000 8 = true := by decide +kernel
/-- Rows 306008 to 306015. -/
theorem rows107 : run test 306008 8 = true := by decide +kernel
/-- Rows 306016 to 306023. -/
theorem rows108 : run test 306016 8 = true := by decide +kernel
/-- Rows 306024 to 306031. -/
theorem rows109 : run test 306024 8 = true := by decide +kernel
/-- Rows 306032 to 306039. -/
theorem rows110 : run test 306032 8 = true := by decide +kernel
/-- Rows 306040 to 306047. -/
theorem rows111 : run test 306040 8 = true := by decide +kernel
/-- Rows 306048 to 306055. -/
theorem rows112 : run test 306048 8 = true := by decide +kernel
/-- Rows 306056 to 306063. -/
theorem rows113 : run test 306056 8 = true := by decide +kernel
/-- Rows 306064 to 306071. -/
theorem rows114 : run test 306064 8 = true := by decide +kernel
/-- Rows 306072 to 306079. -/
theorem rows115 : run test 306072 8 = true := by decide +kernel
/-- Rows 306080 to 306087. -/
theorem rows116 : run test 306080 8 = true := by decide +kernel
/-- Rows 306088 to 306095. -/
theorem rows117 : run test 306088 8 = true := by decide +kernel
/-- Rows 306096 to 306103. -/
theorem rows118 : run test 306096 8 = true := by decide +kernel
/-- Rows 306104 to 306111. -/
theorem rows119 : run test 306104 8 = true := by decide +kernel
/-- Rows 306112 to 306119. -/
theorem rows120 : run test 306112 8 = true := by decide +kernel
/-- Rows 306120 to 306127. -/
theorem rows121 : run test 306120 8 = true := by decide +kernel
/-- Rows 306128 to 306135. -/
theorem rows122 : run test 306128 8 = true := by decide +kernel
/-- Rows 306136 to 306143. -/
theorem rows123 : run test 306136 8 = true := by decide +kernel
/-- Rows 306144 to 306151. -/
theorem rows124 : run test 306144 8 = true := by decide +kernel
/-- Rows 306152 to 306159. -/
theorem rows125 : run test 306152 8 = true := by decide +kernel
/-- Rows 306160 to 306167. -/
theorem rows126 : run test 306160 8 = true := by decide +kernel
/-- Rows 306168 to 306175. -/
theorem rows127 : run test 306168 8 = true := by decide +kernel

/-- Rows 305152 to 305279 pass. -/
theorem upto0016 : Upto test 305152 128 :=
  Upto.nil (p := test) (a := 305152) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 305152 to 305407 pass. -/
theorem upto0032 : Upto test 305152 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 305152 to 305535 pass. -/
theorem upto0048 : Upto test 305152 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 305152 to 305663 pass. -/
theorem upto0064 : Upto test 305152 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 305152 to 305791 pass. -/
theorem upto0080 : Upto test 305152 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 305152 to 305919 pass. -/
theorem upto0096 : Upto test 305152 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 305152 to 306047 pass. -/
theorem upto0112 : Upto test 305152 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 305152 to 306175 pass. -/
theorem rows : Upto test 305152 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part298
