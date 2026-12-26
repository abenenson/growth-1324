import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135

/-! Rows 199680 to 200703 of the row test, window 195 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part195` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part195
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[502,503,504,505,506,737,738,779,780,781,782,783],[195],[62,63,92,97,
    98],[7246,7247,7248,7249,7250,7251,7253,7254,7255,7256,7257,7258,7259,7260,7261,7262,7263,7264,7265,7266,7267,
    7268,7269,7270,7271,7272,7273,7274,7275,7276,7277,7278,7279,7280,7281,7282,7283,7284,7285,7286,7287,7288,7289,
    7290,7291,7292,7293,7294,7295,7296,7297,7298,7299,7300,7301,7302,7303,7304,7305,7306,7307,7308,7309,7310,7311,
    7312,7313,7314,7315,7316,7317,7318,7319,7321,7322,7323,7324,7325,7326,7327,7328,7329,7331,7332,7333,7334,7335,
    7336,7337,7338,7339,7340,7341,7342,7343,7344,7345,7346,7347,7348,7349,7350,7351,7352,7353,7354,7355,7356,7357,
    7358,7359,7360,7361,7362,7363,7364,7365,7366,7367,7368,7369,7370,7371,7372,7373,7374,7375,10028,10030,10031,10032,
    10033,10034,10035,10036,10037,10038,10039,10040,10042,10043,10045,10046,10047,10048,10049,10050,10051,10528,10529,
    10530,10531,10532,10533,10534,10535,10536,10537,10538,10539,10540,10541,10542,10543,10544,10545,10546,10547,10548,
    10549,10550,10551,10552,10553,10554,10555,10556,10557,10558,10559,10560,10561,10562,10563,10564,10565,10566,10567,
    10568,10569,10570,10571,10572,10573,10574,10575,10576,10577],[62,63,92,97,98],[567,568,570,571,708,709,710,711,
    712,744,745,746],[32],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 737 (.fork 504 (.fork 503 (.fork 502 (.one 502 Edges.chunk00502) (.one 503
    Edges.chunk00503)) (.one 504 Edges.chunk00504)) (.fork 506 (.fork 505 (.one 505 Edges.chunk00505) (.one 506
    Edges.chunk00506)) (.one 737 Edges.chunk00737))) (.fork 780 (.fork 779 (.fork 738 (.one 738 Edges.chunk00738)
    (.one 779 Edges.chunk00779)) (.one 780 Edges.chunk00780)) (.fork 782 (.fork 781 (.one 781 Edges.chunk00781)
    (.one 782 Edges.chunk00782)) (.one 783 Edges.chunk00783))))
  gauge := ChunkTree.get (.one 195 Gauges.chunk00195)
  start := ChunkTree.get (.fork 92 (.fork 63 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63
    OutputStarts.chunk00063)) (.one 92 OutputStarts.chunk00092)) (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098)))
  out := ChunkTree.get (.fork 7347 (.fork 7296 (.fork 7271 (.fork 7259 (.fork 7253 (.fork 7249 (.fork 7247
    (.fork 7246 (.one 7246 Outputs.chunk07246) (.one 7247 Outputs.chunk07247)) (.fork 7248 (.one 7248
    Outputs.chunk07248) (.one 7249 Outputs.chunk07249))) (.fork 7251 (.fork 7250 (.one 7250 Outputs.chunk07250)
    (.one 7251 Outputs.chunk07251)) (.one 7253 Outputs.chunk07253))) (.fork 7256 (.fork 7255 (.fork 7254 (.one 7254
    Outputs.chunk07254) (.one 7255 Outputs.chunk07255)) (.one 7256 Outputs.chunk07256)) (.fork 7258 (.fork 7257
    (.one 7257 Outputs.chunk07257) (.one 7258 Outputs.chunk07258)) (.one 7259 Outputs.chunk07259)))) (.fork 7265
    (.fork 7262 (.fork 7261 (.fork 7260 (.one 7260 Outputs.chunk07260) (.one 7261 Outputs.chunk07261)) (.one 7262
    Outputs.chunk07262)) (.fork 7264 (.fork 7263 (.one 7263 Outputs.chunk07263) (.one 7264 Outputs.chunk07264))
    (.one 7265 Outputs.chunk07265))) (.fork 7268 (.fork 7267 (.fork 7266 (.one 7266 Outputs.chunk07266) (.one 7267
    Outputs.chunk07267)) (.one 7268 Outputs.chunk07268)) (.fork 7270 (.fork 7269 (.one 7269 Outputs.chunk07269)
    (.one 7270 Outputs.chunk07270)) (.one 7271 Outputs.chunk07271))))) (.fork 7284 (.fork 7278 (.fork 7275
    (.fork 7273 (.fork 7272 (.one 7272 Outputs.chunk07272) (.one 7273 Outputs.chunk07273)) (.fork 7274 (.one 7274
    Outputs.chunk07274) (.one 7275 Outputs.chunk07275))) (.fork 7277 (.fork 7276 (.one 7276 Outputs.chunk07276)
    (.one 7277 Outputs.chunk07277)) (.one 7278 Outputs.chunk07278))) (.fork 7281 (.fork 7280 (.fork 7279 (.one 7279
    Outputs.chunk07279) (.one 7280 Outputs.chunk07280)) (.one 7281 Outputs.chunk07281)) (.fork 7283 (.fork 7282
    (.one 7282 Outputs.chunk07282) (.one 7283 Outputs.chunk07283)) (.one 7284 Outputs.chunk07284)))) (.fork 7290
    (.fork 7287 (.fork 7286 (.fork 7285 (.one 7285 Outputs.chunk07285) (.one 7286 Outputs.chunk07286)) (.one 7287
    Outputs.chunk07287)) (.fork 7289 (.fork 7288 (.one 7288 Outputs.chunk07288) (.one 7289 Outputs.chunk07289))
    (.one 7290 Outputs.chunk07290))) (.fork 7293 (.fork 7292 (.fork 7291 (.one 7291 Outputs.chunk07291) (.one 7292
    Outputs.chunk07292)) (.one 7293 Outputs.chunk07293)) (.fork 7295 (.fork 7294 (.one 7294 Outputs.chunk07294)
    (.one 7295 Outputs.chunk07295)) (.one 7296 Outputs.chunk07296)))))) (.fork 7322 (.fork 7309 (.fork 7303
    (.fork 7300 (.fork 7298 (.fork 7297 (.one 7297 Outputs.chunk07297) (.one 7298 Outputs.chunk07298)) (.fork 7299
    (.one 7299 Outputs.chunk07299) (.one 7300 Outputs.chunk07300))) (.fork 7302 (.fork 7301 (.one 7301
    Outputs.chunk07301) (.one 7302 Outputs.chunk07302)) (.one 7303 Outputs.chunk07303))) (.fork 7306 (.fork 7305
    (.fork 7304 (.one 7304 Outputs.chunk07304) (.one 7305 Outputs.chunk07305)) (.one 7306 Outputs.chunk07306))
    (.fork 7308 (.fork 7307 (.one 7307 Outputs.chunk07307) (.one 7308 Outputs.chunk07308)) (.one 7309
    Outputs.chunk07309)))) (.fork 7315 (.fork 7312 (.fork 7311 (.fork 7310 (.one 7310 Outputs.chunk07310) (.one 7311
    Outputs.chunk07311)) (.one 7312 Outputs.chunk07312)) (.fork 7314 (.fork 7313 (.one 7313 Outputs.chunk07313)
    (.one 7314 Outputs.chunk07314)) (.one 7315 Outputs.chunk07315))) (.fork 7318 (.fork 7317 (.fork 7316 (.one 7316
    Outputs.chunk07316) (.one 7317 Outputs.chunk07317)) (.one 7318 Outputs.chunk07318)) (.fork 7321 (.fork 7319
    (.one 7319 Outputs.chunk07319) (.one 7321 Outputs.chunk07321)) (.one 7322 Outputs.chunk07322))))) (.fork 7335
    (.fork 7328 (.fork 7325 (.fork 7324 (.fork 7323 (.one 7323 Outputs.chunk07323) (.one 7324 Outputs.chunk07324))
    (.one 7325 Outputs.chunk07325)) (.fork 7327 (.fork 7326 (.one 7326 Outputs.chunk07326) (.one 7327
    Outputs.chunk07327)) (.one 7328 Outputs.chunk07328))) (.fork 7332 (.fork 7331 (.fork 7329 (.one 7329
    Outputs.chunk07329) (.one 7331 Outputs.chunk07331)) (.one 7332 Outputs.chunk07332)) (.fork 7334 (.fork 7333
    (.one 7333 Outputs.chunk07333) (.one 7334 Outputs.chunk07334)) (.one 7335 Outputs.chunk07335)))) (.fork 7341
    (.fork 7338 (.fork 7337 (.fork 7336 (.one 7336 Outputs.chunk07336) (.one 7337 Outputs.chunk07337)) (.one 7338
    Outputs.chunk07338)) (.fork 7340 (.fork 7339 (.one 7339 Outputs.chunk07339) (.one 7340 Outputs.chunk07340))
    (.one 7341 Outputs.chunk07341))) (.fork 7344 (.fork 7343 (.fork 7342 (.one 7342 Outputs.chunk07342) (.one 7343
    Outputs.chunk07343)) (.one 7344 Outputs.chunk07344)) (.fork 7346 (.fork 7345 (.one 7345 Outputs.chunk07345)
    (.one 7346 Outputs.chunk07346)) (.one 7347 Outputs.chunk07347))))))) (.fork 10528 (.fork 7372 (.fork 7360
    (.fork 7354 (.fork 7351 (.fork 7349 (.fork 7348 (.one 7348 Outputs.chunk07348) (.one 7349 Outputs.chunk07349))
    (.fork 7350 (.one 7350 Outputs.chunk07350) (.one 7351 Outputs.chunk07351))) (.fork 7353 (.fork 7352 (.one 7352
    Outputs.chunk07352) (.one 7353 Outputs.chunk07353)) (.one 7354 Outputs.chunk07354))) (.fork 7357 (.fork 7356
    (.fork 7355 (.one 7355 Outputs.chunk07355) (.one 7356 Outputs.chunk07356)) (.one 7357 Outputs.chunk07357))
    (.fork 7359 (.fork 7358 (.one 7358 Outputs.chunk07358) (.one 7359 Outputs.chunk07359)) (.one 7360
    Outputs.chunk07360)))) (.fork 7366 (.fork 7363 (.fork 7362 (.fork 7361 (.one 7361 Outputs.chunk07361) (.one 7362
    Outputs.chunk07362)) (.one 7363 Outputs.chunk07363)) (.fork 7365 (.fork 7364 (.one 7364 Outputs.chunk07364)
    (.one 7365 Outputs.chunk07365)) (.one 7366 Outputs.chunk07366))) (.fork 7369 (.fork 7368 (.fork 7367 (.one 7367
    Outputs.chunk07367) (.one 7368 Outputs.chunk07368)) (.one 7369 Outputs.chunk07369)) (.fork 7371 (.fork 7370
    (.one 7370 Outputs.chunk07370) (.one 7371 Outputs.chunk07371)) (.one 7372 Outputs.chunk07372))))) (.fork 10038
    (.fork 10032 (.fork 10028 (.fork 7374 (.fork 7373 (.one 7373 Outputs.chunk07373) (.one 7374 Outputs.chunk07374))
    (.fork 7375 (.one 7375 Outputs.chunk07375) (.one 10028 Outputs.chunk10028))) (.fork 10031 (.fork 10030
    (.one 10030 Outputs.chunk10030) (.one 10031 Outputs.chunk10031)) (.one 10032 Outputs.chunk10032))) (.fork 10035
    (.fork 10034 (.fork 10033 (.one 10033 Outputs.chunk10033) (.one 10034 Outputs.chunk10034)) (.one 10035
    Outputs.chunk10035)) (.fork 10037 (.fork 10036 (.one 10036 Outputs.chunk10036) (.one 10037 Outputs.chunk10037))
    (.one 10038 Outputs.chunk10038)))) (.fork 10046 (.fork 10042 (.fork 10040 (.fork 10039 (.one 10039
    Outputs.chunk10039) (.one 10040 Outputs.chunk10040)) (.one 10042 Outputs.chunk10042)) (.fork 10045 (.fork 10043
    (.one 10043 Outputs.chunk10043) (.one 10045 Outputs.chunk10045)) (.one 10046 Outputs.chunk10046))) (.fork 10049
    (.fork 10048 (.fork 10047 (.one 10047 Outputs.chunk10047) (.one 10048 Outputs.chunk10048)) (.one 10049
    Outputs.chunk10049)) (.fork 10051 (.fork 10050 (.one 10050 Outputs.chunk10050) (.one 10051 Outputs.chunk10051))
    (.one 10528 Outputs.chunk10528)))))) (.fork 10553 (.fork 10541 (.fork 10535 (.fork 10532 (.fork 10530
    (.fork 10529 (.one 10529 Outputs.chunk10529) (.one 10530 Outputs.chunk10530)) (.fork 10531 (.one 10531
    Outputs.chunk10531) (.one 10532 Outputs.chunk10532))) (.fork 10534 (.fork 10533 (.one 10533 Outputs.chunk10533)
    (.one 10534 Outputs.chunk10534)) (.one 10535 Outputs.chunk10535))) (.fork 10538 (.fork 10537 (.fork 10536
    (.one 10536 Outputs.chunk10536) (.one 10537 Outputs.chunk10537)) (.one 10538 Outputs.chunk10538)) (.fork 10540
    (.fork 10539 (.one 10539 Outputs.chunk10539) (.one 10540 Outputs.chunk10540)) (.one 10541 Outputs.chunk10541))))
    (.fork 10547 (.fork 10544 (.fork 10543 (.fork 10542 (.one 10542 Outputs.chunk10542) (.one 10543
    Outputs.chunk10543)) (.one 10544 Outputs.chunk10544)) (.fork 10546 (.fork 10545 (.one 10545 Outputs.chunk10545)
    (.one 10546 Outputs.chunk10546)) (.one 10547 Outputs.chunk10547))) (.fork 10550 (.fork 10549 (.fork 10548
    (.one 10548 Outputs.chunk10548) (.one 10549 Outputs.chunk10549)) (.one 10550 Outputs.chunk10550)) (.fork 10552
    (.fork 10551 (.one 10551 Outputs.chunk10551) (.one 10552 Outputs.chunk10552)) (.one 10553 Outputs.chunk10553)))))
    (.fork 10565 (.fork 10559 (.fork 10556 (.fork 10555 (.fork 10554 (.one 10554 Outputs.chunk10554) (.one 10555
    Outputs.chunk10555)) (.one 10556 Outputs.chunk10556)) (.fork 10558 (.fork 10557 (.one 10557 Outputs.chunk10557)
    (.one 10558 Outputs.chunk10558)) (.one 10559 Outputs.chunk10559))) (.fork 10562 (.fork 10561 (.fork 10560
    (.one 10560 Outputs.chunk10560) (.one 10561 Outputs.chunk10561)) (.one 10562 Outputs.chunk10562)) (.fork 10564
    (.fork 10563 (.one 10563 Outputs.chunk10563) (.one 10564 Outputs.chunk10564)) (.one 10565 Outputs.chunk10565))))
    (.fork 10571 (.fork 10568 (.fork 10567 (.fork 10566 (.one 10566 Outputs.chunk10566) (.one 10567
    Outputs.chunk10567)) (.one 10568 Outputs.chunk10568)) (.fork 10570 (.fork 10569 (.one 10569 Outputs.chunk10569)
    (.one 10570 Outputs.chunk10570)) (.one 10571 Outputs.chunk10571))) (.fork 10574 (.fork 10573 (.fork 10572
    (.one 10572 Outputs.chunk10572) (.one 10573 Outputs.chunk10573)) (.one 10574 Outputs.chunk10574)) (.fork 10576
    (.fork 10575 (.one 10575 Outputs.chunk10575) (.one 10576 Outputs.chunk10576)) (.one 10577
    Outputs.chunk10577))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 63 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63
    CopyStarts.chunk00063)) (.one 92 CopyStarts.chunk00092)) (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 98
    CopyStarts.chunk00098)))
  copy := ChunkTree.get (.fork 709 (.fork 570 (.fork 568 (.fork 567 (.one 567 Copies.chunk00567) (.one 568
    Copies.chunk00568)) (.one 570 Copies.chunk00570)) (.fork 708 (.fork 571 (.one 571 Copies.chunk00571) (.one 708
    Copies.chunk00708)) (.one 709 Copies.chunk00709))) (.fork 712 (.fork 711 (.fork 710 (.one 710 Copies.chunk00710)
    (.one 711 Copies.chunk00711)) (.one 712 Copies.chunk00712)) (.fork 745 (.fork 744 (.one 744 Copies.chunk00744)
    (.one 745 Copies.chunk00745)) (.one 746 Copies.chunk00746))))
  label := ChunkTree.get (.one 32 Labels.chunk00032)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 199680 to 199687. -/
theorem rows000 : run test 199680 8 = true := by decide +kernel
/-- Rows 199688 to 199695. -/
theorem rows001 : run test 199688 8 = true := by decide +kernel
/-- Rows 199696 to 199703. -/
theorem rows002 : run test 199696 8 = true := by decide +kernel
/-- Rows 199704 to 199711. -/
theorem rows003 : run test 199704 8 = true := by decide +kernel
/-- Rows 199712 to 199719. -/
theorem rows004 : run test 199712 8 = true := by decide +kernel
/-- Rows 199720 to 199727. -/
theorem rows005 : run test 199720 8 = true := by decide +kernel
/-- Rows 199728 to 199735. -/
theorem rows006 : run test 199728 8 = true := by decide +kernel
/-- Rows 199736 to 199743. -/
theorem rows007 : run test 199736 8 = true := by decide +kernel
/-- Rows 199744 to 199751. -/
theorem rows008 : run test 199744 8 = true := by decide +kernel
/-- Rows 199752 to 199759. -/
theorem rows009 : run test 199752 8 = true := by decide +kernel
/-- Rows 199760 to 199767. -/
theorem rows010 : run test 199760 8 = true := by decide +kernel
/-- Rows 199768 to 199775. -/
theorem rows011 : run test 199768 8 = true := by decide +kernel
/-- Rows 199776 to 199783. -/
theorem rows012 : run test 199776 8 = true := by decide +kernel
/-- Rows 199784 to 199791. -/
theorem rows013 : run test 199784 8 = true := by decide +kernel
/-- Rows 199792 to 199799. -/
theorem rows014 : run test 199792 8 = true := by decide +kernel
/-- Rows 199800 to 199807. -/
theorem rows015 : run test 199800 8 = true := by decide +kernel
/-- Rows 199808 to 199815. -/
theorem rows016 : run test 199808 8 = true := by decide +kernel
/-- Rows 199816 to 199823. -/
theorem rows017 : run test 199816 8 = true := by decide +kernel
/-- Rows 199824 to 199831. -/
theorem rows018 : run test 199824 8 = true := by decide +kernel
/-- Rows 199832 to 199839. -/
theorem rows019 : run test 199832 8 = true := by decide +kernel
/-- Rows 199840 to 199847. -/
theorem rows020 : run test 199840 8 = true := by decide +kernel
/-- Rows 199848 to 199855. -/
theorem rows021 : run test 199848 8 = true := by decide +kernel
/-- Rows 199856 to 199863. -/
theorem rows022 : run test 199856 8 = true := by decide +kernel
/-- Rows 199864 to 199871. -/
theorem rows023 : run test 199864 8 = true := by decide +kernel
/-- Rows 199872 to 199879. -/
theorem rows024 : run test 199872 8 = true := by decide +kernel
/-- Rows 199880 to 199887. -/
theorem rows025 : run test 199880 8 = true := by decide +kernel
/-- Rows 199888 to 199895. -/
theorem rows026 : run test 199888 8 = true := by decide +kernel
/-- Rows 199896 to 199903. -/
theorem rows027 : run test 199896 8 = true := by decide +kernel
/-- Rows 199904 to 199911. -/
theorem rows028 : run test 199904 8 = true := by decide +kernel
/-- Rows 199912 to 199919. -/
theorem rows029 : run test 199912 8 = true := by decide +kernel
/-- Rows 199920 to 199927. -/
theorem rows030 : run test 199920 8 = true := by decide +kernel
/-- Rows 199928 to 199935. -/
theorem rows031 : run test 199928 8 = true := by decide +kernel
/-- Rows 199936 to 199943. -/
theorem rows032 : run test 199936 8 = true := by decide +kernel
/-- Rows 199944 to 199951. -/
theorem rows033 : run test 199944 8 = true := by decide +kernel
/-- Rows 199952 to 199959. -/
theorem rows034 : run test 199952 8 = true := by decide +kernel
/-- Rows 199960 to 199967. -/
theorem rows035 : run test 199960 8 = true := by decide +kernel
/-- Rows 199968 to 199975. -/
theorem rows036 : run test 199968 8 = true := by decide +kernel
/-- Rows 199976 to 199983. -/
theorem rows037 : run test 199976 8 = true := by decide +kernel
/-- Rows 199984 to 199991. -/
theorem rows038 : run test 199984 8 = true := by decide +kernel
/-- Rows 199992 to 199999. -/
theorem rows039 : run test 199992 8 = true := by decide +kernel
/-- Rows 200000 to 200007. -/
theorem rows040 : run test 200000 8 = true := by decide +kernel
/-- Rows 200008 to 200015. -/
theorem rows041 : run test 200008 8 = true := by decide +kernel
/-- Rows 200016 to 200023. -/
theorem rows042 : run test 200016 8 = true := by decide +kernel
/-- Rows 200024 to 200031. -/
theorem rows043 : run test 200024 8 = true := by decide +kernel
/-- Rows 200032 to 200039. -/
theorem rows044 : run test 200032 8 = true := by decide +kernel
/-- Rows 200040 to 200047. -/
theorem rows045 : run test 200040 8 = true := by decide +kernel
/-- Rows 200048 to 200055. -/
theorem rows046 : run test 200048 8 = true := by decide +kernel
/-- Rows 200056 to 200063. -/
theorem rows047 : run test 200056 8 = true := by decide +kernel
/-- Rows 200064 to 200071. -/
theorem rows048 : run test 200064 8 = true := by decide +kernel
/-- Rows 200072 to 200079. -/
theorem rows049 : run test 200072 8 = true := by decide +kernel
/-- Rows 200080 to 200087. -/
theorem rows050 : run test 200080 8 = true := by decide +kernel
/-- Rows 200088 to 200095. -/
theorem rows051 : run test 200088 8 = true := by decide +kernel
/-- Rows 200096 to 200103. -/
theorem rows052 : run test 200096 8 = true := by decide +kernel
/-- Rows 200104 to 200111. -/
theorem rows053 : run test 200104 8 = true := by decide +kernel
/-- Rows 200112 to 200119. -/
theorem rows054 : run test 200112 8 = true := by decide +kernel
/-- Rows 200120 to 200127. -/
theorem rows055 : run test 200120 8 = true := by decide +kernel
/-- Rows 200128 to 200135. -/
theorem rows056 : run test 200128 8 = true := by decide +kernel
/-- Rows 200136 to 200143. -/
theorem rows057 : run test 200136 8 = true := by decide +kernel
/-- Rows 200144 to 200151. -/
theorem rows058 : run test 200144 8 = true := by decide +kernel
/-- Rows 200152 to 200159. -/
theorem rows059 : run test 200152 8 = true := by decide +kernel
/-- Rows 200160 to 200167. -/
theorem rows060 : run test 200160 8 = true := by decide +kernel
/-- Rows 200168 to 200175. -/
theorem rows061 : run test 200168 8 = true := by decide +kernel
/-- Rows 200176 to 200183. -/
theorem rows062 : run test 200176 8 = true := by decide +kernel
/-- Rows 200184 to 200191. -/
theorem rows063 : run test 200184 8 = true := by decide +kernel
/-- Rows 200192 to 200199. -/
theorem rows064 : run test 200192 8 = true := by decide +kernel
/-- Rows 200200 to 200207. -/
theorem rows065 : run test 200200 8 = true := by decide +kernel
/-- Rows 200208 to 200215. -/
theorem rows066 : run test 200208 8 = true := by decide +kernel
/-- Rows 200216 to 200223. -/
theorem rows067 : run test 200216 8 = true := by decide +kernel
/-- Rows 200224 to 200231. -/
theorem rows068 : run test 200224 8 = true := by decide +kernel
/-- Rows 200232 to 200239. -/
theorem rows069 : run test 200232 8 = true := by decide +kernel
/-- Rows 200240 to 200247. -/
theorem rows070 : run test 200240 8 = true := by decide +kernel
/-- Rows 200248 to 200255. -/
theorem rows071 : run test 200248 8 = true := by decide +kernel
/-- Rows 200256 to 200263. -/
theorem rows072 : run test 200256 8 = true := by decide +kernel
/-- Rows 200264 to 200271. -/
theorem rows073 : run test 200264 8 = true := by decide +kernel
/-- Rows 200272 to 200279. -/
theorem rows074 : run test 200272 8 = true := by decide +kernel
/-- Rows 200280 to 200287. -/
theorem rows075 : run test 200280 8 = true := by decide +kernel
/-- Rows 200288 to 200295. -/
theorem rows076 : run test 200288 8 = true := by decide +kernel
/-- Rows 200296 to 200303. -/
theorem rows077 : run test 200296 8 = true := by decide +kernel
/-- Rows 200304 to 200311. -/
theorem rows078 : run test 200304 8 = true := by decide +kernel
/-- Rows 200312 to 200319. -/
theorem rows079 : run test 200312 8 = true := by decide +kernel
/-- Rows 200320 to 200327. -/
theorem rows080 : run test 200320 8 = true := by decide +kernel
/-- Rows 200328 to 200335. -/
theorem rows081 : run test 200328 8 = true := by decide +kernel
/-- Rows 200336 to 200343. -/
theorem rows082 : run test 200336 8 = true := by decide +kernel
/-- Rows 200344 to 200351. -/
theorem rows083 : run test 200344 8 = true := by decide +kernel
/-- Rows 200352 to 200359. -/
theorem rows084 : run test 200352 8 = true := by decide +kernel
/-- Rows 200360 to 200367. -/
theorem rows085 : run test 200360 8 = true := by decide +kernel
/-- Rows 200368 to 200375. -/
theorem rows086 : run test 200368 8 = true := by decide +kernel
/-- Rows 200376 to 200383. -/
theorem rows087 : run test 200376 8 = true := by decide +kernel
/-- Rows 200384 to 200391. -/
theorem rows088 : run test 200384 8 = true := by decide +kernel
/-- Rows 200392 to 200399. -/
theorem rows089 : run test 200392 8 = true := by decide +kernel
/-- Rows 200400 to 200407. -/
theorem rows090 : run test 200400 8 = true := by decide +kernel
/-- Rows 200408 to 200415. -/
theorem rows091 : run test 200408 8 = true := by decide +kernel
/-- Rows 200416 to 200423. -/
theorem rows092 : run test 200416 8 = true := by decide +kernel
/-- Rows 200424 to 200431. -/
theorem rows093 : run test 200424 8 = true := by decide +kernel
/-- Rows 200432 to 200439. -/
theorem rows094 : run test 200432 8 = true := by decide +kernel
/-- Rows 200440 to 200447. -/
theorem rows095 : run test 200440 8 = true := by decide +kernel
/-- Rows 200448 to 200455. -/
theorem rows096 : run test 200448 8 = true := by decide +kernel
/-- Rows 200456 to 200463. -/
theorem rows097 : run test 200456 8 = true := by decide +kernel
/-- Rows 200464 to 200471. -/
theorem rows098 : run test 200464 8 = true := by decide +kernel
/-- Rows 200472 to 200479. -/
theorem rows099 : run test 200472 8 = true := by decide +kernel
/-- Rows 200480 to 200487. -/
theorem rows100 : run test 200480 8 = true := by decide +kernel
/-- Rows 200488 to 200495. -/
theorem rows101 : run test 200488 8 = true := by decide +kernel
/-- Rows 200496 to 200503. -/
theorem rows102 : run test 200496 8 = true := by decide +kernel
/-- Rows 200504 to 200511. -/
theorem rows103 : run test 200504 8 = true := by decide +kernel
/-- Rows 200512 to 200519. -/
theorem rows104 : run test 200512 8 = true := by decide +kernel
/-- Rows 200520 to 200527. -/
theorem rows105 : run test 200520 8 = true := by decide +kernel
/-- Rows 200528 to 200535. -/
theorem rows106 : run test 200528 8 = true := by decide +kernel
/-- Rows 200536 to 200543. -/
theorem rows107 : run test 200536 8 = true := by decide +kernel
/-- Rows 200544 to 200551. -/
theorem rows108 : run test 200544 8 = true := by decide +kernel
/-- Rows 200552 to 200559. -/
theorem rows109 : run test 200552 8 = true := by decide +kernel
/-- Rows 200560 to 200567. -/
theorem rows110 : run test 200560 8 = true := by decide +kernel
/-- Rows 200568 to 200575. -/
theorem rows111 : run test 200568 8 = true := by decide +kernel
/-- Rows 200576 to 200583. -/
theorem rows112 : run test 200576 8 = true := by decide +kernel
/-- Rows 200584 to 200591. -/
theorem rows113 : run test 200584 8 = true := by decide +kernel
/-- Rows 200592 to 200599. -/
theorem rows114 : run test 200592 8 = true := by decide +kernel
/-- Rows 200600 to 200607. -/
theorem rows115 : run test 200600 8 = true := by decide +kernel
/-- Rows 200608 to 200615. -/
theorem rows116 : run test 200608 8 = true := by decide +kernel
/-- Rows 200616 to 200623. -/
theorem rows117 : run test 200616 8 = true := by decide +kernel
/-- Rows 200624 to 200631. -/
theorem rows118 : run test 200624 8 = true := by decide +kernel
/-- Rows 200632 to 200639. -/
theorem rows119 : run test 200632 8 = true := by decide +kernel
/-- Rows 200640 to 200647. -/
theorem rows120 : run test 200640 8 = true := by decide +kernel
/-- Rows 200648 to 200655. -/
theorem rows121 : run test 200648 8 = true := by decide +kernel
/-- Rows 200656 to 200663. -/
theorem rows122 : run test 200656 8 = true := by decide +kernel
/-- Rows 200664 to 200671. -/
theorem rows123 : run test 200664 8 = true := by decide +kernel
/-- Rows 200672 to 200679. -/
theorem rows124 : run test 200672 8 = true := by decide +kernel
/-- Rows 200680 to 200687. -/
theorem rows125 : run test 200680 8 = true := by decide +kernel
/-- Rows 200688 to 200695. -/
theorem rows126 : run test 200688 8 = true := by decide +kernel
/-- Rows 200696 to 200703. -/
theorem rows127 : run test 200696 8 = true := by decide +kernel

/-- Rows 199680 to 199807 pass. -/
theorem upto0016 : Upto test 199680 128 :=
  Upto.nil (p := test) (a := 199680) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 199680 to 199935 pass. -/
theorem upto0032 : Upto test 199680 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 199680 to 200063 pass. -/
theorem upto0048 : Upto test 199680 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 199680 to 200191 pass. -/
theorem upto0064 : Upto test 199680 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 199680 to 200319 pass. -/
theorem upto0080 : Upto test 199680 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 199680 to 200447 pass. -/
theorem upto0096 : Upto test 199680 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 199680 to 200575 pass. -/
theorem upto0112 : Upto test 199680 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 199680 to 200703 pass. -/
theorem rows : Upto test 199680 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part195
