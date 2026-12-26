import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095

/-! Rows 129024 to 130047 of the row test, window 126 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part126` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part126
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[316,317,318,416,417,418,502,503,504,505,506,507],[126],[39,52,62,63],
    [3672,3673,3674,3675,3676,3698,3702,3703,3704,3705,3706,3707,3708,3709,3710,3712,3713,3714,3715,3716,5746,5747,
    5748,5749,5761,5764,5765,5766,5767,5768,5769,5770,5771,5772,5773,5774,5775,5776,5777,7244,7247,7248,7249,7250,
    7251,7254,7258,7259,7260,7261,7263,7264,7265,7266,7267,7268,7269,7270,7271,7272,7273,7274,7275,7276,7277,7278,
    7279,7280,7281,7282,7283,7284,7285,7286,7287,7288,7289,7290,7291,7292,7293,7294,7295,7296,7297,7298,7299,7300,
    7301,7302,7303,7304,7305,7306,7307,7308,7309,7310,7311,7312,7313,7314,7315,7316,7317,7318,7319,7320,7321,7322,
    7323,7324,7325,7326,7327,7328,7329,7330,7331,7332,7333,7334,7335,7336,7337,7338,7339,7340,7341,7342,7343,7344,
    7345,7346,7347,7348,7349,7350,7351,7352,7353,7354,7355,7356,7357,7358,7359,7360,7361,7362,7363,7364,7365,7366,
    7367,7368,7369,7370,7371,7372,7373,7374,7375,7376,7377,7378,7379,7380,7381,7382,7383,7384,7385,7386,7387,7388,
    7389,7390,7391,7392,7393,7394,7395,7396,7397,7398,7399,7400,7401,7402,7403,7404,7405,7406,7407,7408,7409,7410,
    7411,7412],[39,52,62,63],[358,360,361,362,363,494,495,496,497,566,567,568,569,570,571],[17],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 418 (.fork 318 (.fork 317 (.fork 316 (.one 316 Edges.chunk00316) (.one 317
    Edges.chunk00317)) (.one 318 Edges.chunk00318)) (.fork 417 (.fork 416 (.one 416 Edges.chunk00416) (.one 417
    Edges.chunk00417)) (.one 418 Edges.chunk00418))) (.fork 504 (.fork 503 (.fork 502 (.one 502 Edges.chunk00502)
    (.one 503 Edges.chunk00503)) (.one 504 Edges.chunk00504)) (.fork 506 (.fork 505 (.one 505 Edges.chunk00505)
    (.one 506 Edges.chunk00506)) (.one 507 Edges.chunk00507))))
  gauge := ChunkTree.get (.one 126 Gauges.chunk00126)
  start := ChunkTree.get (.fork 52 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 52 OutputStarts.chunk00052))
    (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63 OutputStarts.chunk00063)))
  out := ChunkTree.get (.fork 7312 (.fork 7261 (.fork 5761 (.fork 3708 (.fork 3702 (.fork 3675 (.fork 3673
    (.fork 3672 (.one 3672 Outputs.chunk03672) (.one 3673 Outputs.chunk03673)) (.fork 3674 (.one 3674
    Outputs.chunk03674) (.one 3675 Outputs.chunk03675))) (.fork 3698 (.fork 3676 (.one 3676 Outputs.chunk03676)
    (.one 3698 Outputs.chunk03698)) (.one 3702 Outputs.chunk03702))) (.fork 3705 (.fork 3704 (.fork 3703 (.one 3703
    Outputs.chunk03703) (.one 3704 Outputs.chunk03704)) (.one 3705 Outputs.chunk03705)) (.fork 3707 (.fork 3706
    (.one 3706 Outputs.chunk03706) (.one 3707 Outputs.chunk03707)) (.one 3708 Outputs.chunk03708)))) (.fork 3715
    (.fork 3712 (.fork 3710 (.fork 3709 (.one 3709 Outputs.chunk03709) (.one 3710 Outputs.chunk03710)) (.one 3712
    Outputs.chunk03712)) (.fork 3714 (.fork 3713 (.one 3713 Outputs.chunk03713) (.one 3714 Outputs.chunk03714))
    (.one 3715 Outputs.chunk03715))) (.fork 5747 (.fork 5746 (.fork 3716 (.one 3716 Outputs.chunk03716) (.one 5746
    Outputs.chunk05746)) (.one 5747 Outputs.chunk05747)) (.fork 5749 (.fork 5748 (.one 5748 Outputs.chunk05748)
    (.one 5749 Outputs.chunk05749)) (.one 5761 Outputs.chunk05761))))) (.fork 5776 (.fork 5770 (.fork 5767
    (.fork 5765 (.fork 5764 (.one 5764 Outputs.chunk05764) (.one 5765 Outputs.chunk05765)) (.fork 5766 (.one 5766
    Outputs.chunk05766) (.one 5767 Outputs.chunk05767))) (.fork 5769 (.fork 5768 (.one 5768 Outputs.chunk05768)
    (.one 5769 Outputs.chunk05769)) (.one 5770 Outputs.chunk05770))) (.fork 5773 (.fork 5772 (.fork 5771 (.one 5771
    Outputs.chunk05771) (.one 5772 Outputs.chunk05772)) (.one 5773 Outputs.chunk05773)) (.fork 5775 (.fork 5774
    (.one 5774 Outputs.chunk05774) (.one 5775 Outputs.chunk05775)) (.one 5776 Outputs.chunk05776)))) (.fork 7250
    (.fork 7247 (.fork 7244 (.fork 5777 (.one 5777 Outputs.chunk05777) (.one 7244 Outputs.chunk07244)) (.one 7247
    Outputs.chunk07247)) (.fork 7249 (.fork 7248 (.one 7248 Outputs.chunk07248) (.one 7249 Outputs.chunk07249))
    (.one 7250 Outputs.chunk07250))) (.fork 7258 (.fork 7254 (.fork 7251 (.one 7251 Outputs.chunk07251) (.one 7254
    Outputs.chunk07254)) (.one 7258 Outputs.chunk07258)) (.fork 7260 (.fork 7259 (.one 7259 Outputs.chunk07259)
    (.one 7260 Outputs.chunk07260)) (.one 7261 Outputs.chunk07261)))))) (.fork 7287 (.fork 7275 (.fork 7269
    (.fork 7266 (.fork 7264 (.fork 7263 (.one 7263 Outputs.chunk07263) (.one 7264 Outputs.chunk07264)) (.fork 7265
    (.one 7265 Outputs.chunk07265) (.one 7266 Outputs.chunk07266))) (.fork 7268 (.fork 7267 (.one 7267
    Outputs.chunk07267) (.one 7268 Outputs.chunk07268)) (.one 7269 Outputs.chunk07269))) (.fork 7272 (.fork 7271
    (.fork 7270 (.one 7270 Outputs.chunk07270) (.one 7271 Outputs.chunk07271)) (.one 7272 Outputs.chunk07272))
    (.fork 7274 (.fork 7273 (.one 7273 Outputs.chunk07273) (.one 7274 Outputs.chunk07274)) (.one 7275
    Outputs.chunk07275)))) (.fork 7281 (.fork 7278 (.fork 7277 (.fork 7276 (.one 7276 Outputs.chunk07276) (.one 7277
    Outputs.chunk07277)) (.one 7278 Outputs.chunk07278)) (.fork 7280 (.fork 7279 (.one 7279 Outputs.chunk07279)
    (.one 7280 Outputs.chunk07280)) (.one 7281 Outputs.chunk07281))) (.fork 7284 (.fork 7283 (.fork 7282 (.one 7282
    Outputs.chunk07282) (.one 7283 Outputs.chunk07283)) (.one 7284 Outputs.chunk07284)) (.fork 7286 (.fork 7285
    (.one 7285 Outputs.chunk07285) (.one 7286 Outputs.chunk07286)) (.one 7287 Outputs.chunk07287))))) (.fork 7300
    (.fork 7294 (.fork 7291 (.fork 7289 (.fork 7288 (.one 7288 Outputs.chunk07288) (.one 7289 Outputs.chunk07289))
    (.fork 7290 (.one 7290 Outputs.chunk07290) (.one 7291 Outputs.chunk07291))) (.fork 7293 (.fork 7292 (.one 7292
    Outputs.chunk07292) (.one 7293 Outputs.chunk07293)) (.one 7294 Outputs.chunk07294))) (.fork 7297 (.fork 7296
    (.fork 7295 (.one 7295 Outputs.chunk07295) (.one 7296 Outputs.chunk07296)) (.one 7297 Outputs.chunk07297))
    (.fork 7299 (.fork 7298 (.one 7298 Outputs.chunk07298) (.one 7299 Outputs.chunk07299)) (.one 7300
    Outputs.chunk07300)))) (.fork 7306 (.fork 7303 (.fork 7302 (.fork 7301 (.one 7301 Outputs.chunk07301) (.one 7302
    Outputs.chunk07302)) (.one 7303 Outputs.chunk07303)) (.fork 7305 (.fork 7304 (.one 7304 Outputs.chunk07304)
    (.one 7305 Outputs.chunk07305)) (.one 7306 Outputs.chunk07306))) (.fork 7309 (.fork 7308 (.fork 7307 (.one 7307
    Outputs.chunk07307) (.one 7308 Outputs.chunk07308)) (.one 7309 Outputs.chunk07309)) (.fork 7311 (.fork 7310
    (.one 7310 Outputs.chunk07310) (.one 7311 Outputs.chunk07311)) (.one 7312 Outputs.chunk07312))))))) (.fork 7362
    (.fork 7337 (.fork 7325 (.fork 7319 (.fork 7316 (.fork 7314 (.fork 7313 (.one 7313 Outputs.chunk07313) (.one 7314
    Outputs.chunk07314)) (.fork 7315 (.one 7315 Outputs.chunk07315) (.one 7316 Outputs.chunk07316))) (.fork 7318
    (.fork 7317 (.one 7317 Outputs.chunk07317) (.one 7318 Outputs.chunk07318)) (.one 7319 Outputs.chunk07319)))
    (.fork 7322 (.fork 7321 (.fork 7320 (.one 7320 Outputs.chunk07320) (.one 7321 Outputs.chunk07321)) (.one 7322
    Outputs.chunk07322)) (.fork 7324 (.fork 7323 (.one 7323 Outputs.chunk07323) (.one 7324 Outputs.chunk07324))
    (.one 7325 Outputs.chunk07325)))) (.fork 7331 (.fork 7328 (.fork 7327 (.fork 7326 (.one 7326 Outputs.chunk07326)
    (.one 7327 Outputs.chunk07327)) (.one 7328 Outputs.chunk07328)) (.fork 7330 (.fork 7329 (.one 7329
    Outputs.chunk07329) (.one 7330 Outputs.chunk07330)) (.one 7331 Outputs.chunk07331))) (.fork 7334 (.fork 7333
    (.fork 7332 (.one 7332 Outputs.chunk07332) (.one 7333 Outputs.chunk07333)) (.one 7334 Outputs.chunk07334))
    (.fork 7336 (.fork 7335 (.one 7335 Outputs.chunk07335) (.one 7336 Outputs.chunk07336)) (.one 7337
    Outputs.chunk07337))))) (.fork 7350 (.fork 7344 (.fork 7341 (.fork 7339 (.fork 7338 (.one 7338
    Outputs.chunk07338) (.one 7339 Outputs.chunk07339)) (.fork 7340 (.one 7340 Outputs.chunk07340) (.one 7341
    Outputs.chunk07341))) (.fork 7343 (.fork 7342 (.one 7342 Outputs.chunk07342) (.one 7343 Outputs.chunk07343))
    (.one 7344 Outputs.chunk07344))) (.fork 7347 (.fork 7346 (.fork 7345 (.one 7345 Outputs.chunk07345) (.one 7346
    Outputs.chunk07346)) (.one 7347 Outputs.chunk07347)) (.fork 7349 (.fork 7348 (.one 7348 Outputs.chunk07348)
    (.one 7349 Outputs.chunk07349)) (.one 7350 Outputs.chunk07350)))) (.fork 7356 (.fork 7353 (.fork 7352 (.fork 7351
    (.one 7351 Outputs.chunk07351) (.one 7352 Outputs.chunk07352)) (.one 7353 Outputs.chunk07353)) (.fork 7355
    (.fork 7354 (.one 7354 Outputs.chunk07354) (.one 7355 Outputs.chunk07355)) (.one 7356 Outputs.chunk07356)))
    (.fork 7359 (.fork 7358 (.fork 7357 (.one 7357 Outputs.chunk07357) (.one 7358 Outputs.chunk07358)) (.one 7359
    Outputs.chunk07359)) (.fork 7361 (.fork 7360 (.one 7360 Outputs.chunk07360) (.one 7361 Outputs.chunk07361))
    (.one 7362 Outputs.chunk07362)))))) (.fork 7387 (.fork 7375 (.fork 7369 (.fork 7366 (.fork 7364 (.fork 7363
    (.one 7363 Outputs.chunk07363) (.one 7364 Outputs.chunk07364)) (.fork 7365 (.one 7365 Outputs.chunk07365)
    (.one 7366 Outputs.chunk07366))) (.fork 7368 (.fork 7367 (.one 7367 Outputs.chunk07367) (.one 7368
    Outputs.chunk07368)) (.one 7369 Outputs.chunk07369))) (.fork 7372 (.fork 7371 (.fork 7370 (.one 7370
    Outputs.chunk07370) (.one 7371 Outputs.chunk07371)) (.one 7372 Outputs.chunk07372)) (.fork 7374 (.fork 7373
    (.one 7373 Outputs.chunk07373) (.one 7374 Outputs.chunk07374)) (.one 7375 Outputs.chunk07375)))) (.fork 7381
    (.fork 7378 (.fork 7377 (.fork 7376 (.one 7376 Outputs.chunk07376) (.one 7377 Outputs.chunk07377)) (.one 7378
    Outputs.chunk07378)) (.fork 7380 (.fork 7379 (.one 7379 Outputs.chunk07379) (.one 7380 Outputs.chunk07380))
    (.one 7381 Outputs.chunk07381))) (.fork 7384 (.fork 7383 (.fork 7382 (.one 7382 Outputs.chunk07382) (.one 7383
    Outputs.chunk07383)) (.one 7384 Outputs.chunk07384)) (.fork 7386 (.fork 7385 (.one 7385 Outputs.chunk07385)
    (.one 7386 Outputs.chunk07386)) (.one 7387 Outputs.chunk07387))))) (.fork 7400 (.fork 7394 (.fork 7391
    (.fork 7389 (.fork 7388 (.one 7388 Outputs.chunk07388) (.one 7389 Outputs.chunk07389)) (.fork 7390 (.one 7390
    Outputs.chunk07390) (.one 7391 Outputs.chunk07391))) (.fork 7393 (.fork 7392 (.one 7392 Outputs.chunk07392)
    (.one 7393 Outputs.chunk07393)) (.one 7394 Outputs.chunk07394))) (.fork 7397 (.fork 7396 (.fork 7395 (.one 7395
    Outputs.chunk07395) (.one 7396 Outputs.chunk07396)) (.one 7397 Outputs.chunk07397)) (.fork 7399 (.fork 7398
    (.one 7398 Outputs.chunk07398) (.one 7399 Outputs.chunk07399)) (.one 7400 Outputs.chunk07400)))) (.fork 7406
    (.fork 7403 (.fork 7402 (.fork 7401 (.one 7401 Outputs.chunk07401) (.one 7402 Outputs.chunk07402)) (.one 7403
    Outputs.chunk07403)) (.fork 7405 (.fork 7404 (.one 7404 Outputs.chunk07404) (.one 7405 Outputs.chunk07405))
    (.one 7406 Outputs.chunk07406))) (.fork 7409 (.fork 7408 (.fork 7407 (.one 7407 Outputs.chunk07407) (.one 7408
    Outputs.chunk07408)) (.one 7409 Outputs.chunk07409)) (.fork 7411 (.fork 7410 (.one 7410 Outputs.chunk07410)
    (.one 7411 Outputs.chunk07411)) (.one 7412 Outputs.chunk07412))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 52 CopyStarts.chunk00052))
    (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63 CopyStarts.chunk00063)))
  copy := ChunkTree.get (.fork 496 (.fork 362 (.fork 360 (.fork 358 (.one 358 Copies.chunk00358) (.one 360
    Copies.chunk00360)) (.fork 361 (.one 361 Copies.chunk00361) (.one 362 Copies.chunk00362))) (.fork 494 (.fork 363
    (.one 363 Copies.chunk00363) (.one 494 Copies.chunk00494)) (.fork 495 (.one 495 Copies.chunk00495) (.one 496
    Copies.chunk00496)))) (.fork 568 (.fork 566 (.fork 497 (.one 497 Copies.chunk00497) (.one 566 Copies.chunk00566))
    (.fork 567 (.one 567 Copies.chunk00567) (.one 568 Copies.chunk00568))) (.fork 570 (.fork 569 (.one 569
    Copies.chunk00569) (.one 570 Copies.chunk00570)) (.one 571 Copies.chunk00571))))
  label := ChunkTree.get (.one 17 Labels.chunk00017)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 129024 to 129031. -/
theorem rows000 : run test 129024 8 = true := by decide +kernel
/-- Rows 129032 to 129039. -/
theorem rows001 : run test 129032 8 = true := by decide +kernel
/-- Rows 129040 to 129047. -/
theorem rows002 : run test 129040 8 = true := by decide +kernel
/-- Rows 129048 to 129055. -/
theorem rows003 : run test 129048 8 = true := by decide +kernel
/-- Rows 129056 to 129063. -/
theorem rows004 : run test 129056 8 = true := by decide +kernel
/-- Rows 129064 to 129071. -/
theorem rows005 : run test 129064 8 = true := by decide +kernel
/-- Rows 129072 to 129079. -/
theorem rows006 : run test 129072 8 = true := by decide +kernel
/-- Rows 129080 to 129087. -/
theorem rows007 : run test 129080 8 = true := by decide +kernel
/-- Rows 129088 to 129095. -/
theorem rows008 : run test 129088 8 = true := by decide +kernel
/-- Rows 129096 to 129103. -/
theorem rows009 : run test 129096 8 = true := by decide +kernel
/-- Rows 129104 to 129111. -/
theorem rows010 : run test 129104 8 = true := by decide +kernel
/-- Rows 129112 to 129119. -/
theorem rows011 : run test 129112 8 = true := by decide +kernel
/-- Rows 129120 to 129127. -/
theorem rows012 : run test 129120 8 = true := by decide +kernel
/-- Rows 129128 to 129135. -/
theorem rows013 : run test 129128 8 = true := by decide +kernel
/-- Rows 129136 to 129143. -/
theorem rows014 : run test 129136 8 = true := by decide +kernel
/-- Rows 129144 to 129151. -/
theorem rows015 : run test 129144 8 = true := by decide +kernel
/-- Rows 129152 to 129159. -/
theorem rows016 : run test 129152 8 = true := by decide +kernel
/-- Rows 129160 to 129167. -/
theorem rows017 : run test 129160 8 = true := by decide +kernel
/-- Rows 129168 to 129175. -/
theorem rows018 : run test 129168 8 = true := by decide +kernel
/-- Rows 129176 to 129183. -/
theorem rows019 : run test 129176 8 = true := by decide +kernel
/-- Rows 129184 to 129191. -/
theorem rows020 : run test 129184 8 = true := by decide +kernel
/-- Rows 129192 to 129199. -/
theorem rows021 : run test 129192 8 = true := by decide +kernel
/-- Rows 129200 to 129207. -/
theorem rows022 : run test 129200 8 = true := by decide +kernel
/-- Rows 129208 to 129215. -/
theorem rows023 : run test 129208 8 = true := by decide +kernel
/-- Rows 129216 to 129223. -/
theorem rows024 : run test 129216 8 = true := by decide +kernel
/-- Rows 129224 to 129231. -/
theorem rows025 : run test 129224 8 = true := by decide +kernel
/-- Rows 129232 to 129239. -/
theorem rows026 : run test 129232 8 = true := by decide +kernel
/-- Rows 129240 to 129247. -/
theorem rows027 : run test 129240 8 = true := by decide +kernel
/-- Rows 129248 to 129255. -/
theorem rows028 : run test 129248 8 = true := by decide +kernel
/-- Rows 129256 to 129263. -/
theorem rows029 : run test 129256 8 = true := by decide +kernel
/-- Rows 129264 to 129271. -/
theorem rows030 : run test 129264 8 = true := by decide +kernel
/-- Rows 129272 to 129279. -/
theorem rows031 : run test 129272 8 = true := by decide +kernel
/-- Rows 129280 to 129287. -/
theorem rows032 : run test 129280 8 = true := by decide +kernel
/-- Rows 129288 to 129295. -/
theorem rows033 : run test 129288 8 = true := by decide +kernel
/-- Rows 129296 to 129303. -/
theorem rows034 : run test 129296 8 = true := by decide +kernel
/-- Rows 129304 to 129311. -/
theorem rows035 : run test 129304 8 = true := by decide +kernel
/-- Rows 129312 to 129319. -/
theorem rows036 : run test 129312 8 = true := by decide +kernel
/-- Rows 129320 to 129327. -/
theorem rows037 : run test 129320 8 = true := by decide +kernel
/-- Rows 129328 to 129335. -/
theorem rows038 : run test 129328 8 = true := by decide +kernel
/-- Rows 129336 to 129343. -/
theorem rows039 : run test 129336 8 = true := by decide +kernel
/-- Rows 129344 to 129351. -/
theorem rows040 : run test 129344 8 = true := by decide +kernel
/-- Rows 129352 to 129359. -/
theorem rows041 : run test 129352 8 = true := by decide +kernel
/-- Rows 129360 to 129367. -/
theorem rows042 : run test 129360 8 = true := by decide +kernel
/-- Rows 129368 to 129375. -/
theorem rows043 : run test 129368 8 = true := by decide +kernel
/-- Rows 129376 to 129383. -/
theorem rows044 : run test 129376 8 = true := by decide +kernel
/-- Rows 129384 to 129391. -/
theorem rows045 : run test 129384 8 = true := by decide +kernel
/-- Rows 129392 to 129399. -/
theorem rows046 : run test 129392 8 = true := by decide +kernel
/-- Rows 129400 to 129407. -/
theorem rows047 : run test 129400 8 = true := by decide +kernel
/-- Rows 129408 to 129415. -/
theorem rows048 : run test 129408 8 = true := by decide +kernel
/-- Rows 129416 to 129423. -/
theorem rows049 : run test 129416 8 = true := by decide +kernel
/-- Rows 129424 to 129431. -/
theorem rows050 : run test 129424 8 = true := by decide +kernel
/-- Rows 129432 to 129439. -/
theorem rows051 : run test 129432 8 = true := by decide +kernel
/-- Rows 129440 to 129447. -/
theorem rows052 : run test 129440 8 = true := by decide +kernel
/-- Rows 129448 to 129455. -/
theorem rows053 : run test 129448 8 = true := by decide +kernel
/-- Rows 129456 to 129463. -/
theorem rows054 : run test 129456 8 = true := by decide +kernel
/-- Rows 129464 to 129471. -/
theorem rows055 : run test 129464 8 = true := by decide +kernel
/-- Rows 129472 to 129479. -/
theorem rows056 : run test 129472 8 = true := by decide +kernel
/-- Rows 129480 to 129487. -/
theorem rows057 : run test 129480 8 = true := by decide +kernel
/-- Rows 129488 to 129495. -/
theorem rows058 : run test 129488 8 = true := by decide +kernel
/-- Rows 129496 to 129503. -/
theorem rows059 : run test 129496 8 = true := by decide +kernel
/-- Rows 129504 to 129511. -/
theorem rows060 : run test 129504 8 = true := by decide +kernel
/-- Rows 129512 to 129519. -/
theorem rows061 : run test 129512 8 = true := by decide +kernel
/-- Rows 129520 to 129527. -/
theorem rows062 : run test 129520 8 = true := by decide +kernel
/-- Rows 129528 to 129535. -/
theorem rows063 : run test 129528 8 = true := by decide +kernel
/-- Rows 129536 to 129543. -/
theorem rows064 : run test 129536 8 = true := by decide +kernel
/-- Rows 129544 to 129551. -/
theorem rows065 : run test 129544 8 = true := by decide +kernel
/-- Rows 129552 to 129559. -/
theorem rows066 : run test 129552 8 = true := by decide +kernel
/-- Rows 129560 to 129567. -/
theorem rows067 : run test 129560 8 = true := by decide +kernel
/-- Rows 129568 to 129575. -/
theorem rows068 : run test 129568 8 = true := by decide +kernel
/-- Rows 129576 to 129583. -/
theorem rows069 : run test 129576 8 = true := by decide +kernel
/-- Rows 129584 to 129591. -/
theorem rows070 : run test 129584 8 = true := by decide +kernel
/-- Rows 129592 to 129599. -/
theorem rows071 : run test 129592 8 = true := by decide +kernel
/-- Rows 129600 to 129607. -/
theorem rows072 : run test 129600 8 = true := by decide +kernel
/-- Rows 129608 to 129615. -/
theorem rows073 : run test 129608 8 = true := by decide +kernel
/-- Rows 129616 to 129623. -/
theorem rows074 : run test 129616 8 = true := by decide +kernel
/-- Rows 129624 to 129631. -/
theorem rows075 : run test 129624 8 = true := by decide +kernel
/-- Rows 129632 to 129639. -/
theorem rows076 : run test 129632 8 = true := by decide +kernel
/-- Rows 129640 to 129647. -/
theorem rows077 : run test 129640 8 = true := by decide +kernel
/-- Rows 129648 to 129655. -/
theorem rows078 : run test 129648 8 = true := by decide +kernel
/-- Rows 129656 to 129663. -/
theorem rows079 : run test 129656 8 = true := by decide +kernel
/-- Rows 129664 to 129671. -/
theorem rows080 : run test 129664 8 = true := by decide +kernel
/-- Rows 129672 to 129679. -/
theorem rows081 : run test 129672 8 = true := by decide +kernel
/-- Rows 129680 to 129687. -/
theorem rows082 : run test 129680 8 = true := by decide +kernel
/-- Rows 129688 to 129695. -/
theorem rows083 : run test 129688 8 = true := by decide +kernel
/-- Rows 129696 to 129703. -/
theorem rows084 : run test 129696 8 = true := by decide +kernel
/-- Rows 129704 to 129711. -/
theorem rows085 : run test 129704 8 = true := by decide +kernel
/-- Rows 129712 to 129719. -/
theorem rows086 : run test 129712 8 = true := by decide +kernel
/-- Rows 129720 to 129727. -/
theorem rows087 : run test 129720 8 = true := by decide +kernel
/-- Rows 129728 to 129735. -/
theorem rows088 : run test 129728 8 = true := by decide +kernel
/-- Rows 129736 to 129743. -/
theorem rows089 : run test 129736 8 = true := by decide +kernel
/-- Rows 129744 to 129751. -/
theorem rows090 : run test 129744 8 = true := by decide +kernel
/-- Rows 129752 to 129759. -/
theorem rows091 : run test 129752 8 = true := by decide +kernel
/-- Rows 129760 to 129767. -/
theorem rows092 : run test 129760 8 = true := by decide +kernel
/-- Rows 129768 to 129775. -/
theorem rows093 : run test 129768 8 = true := by decide +kernel
/-- Rows 129776 to 129783. -/
theorem rows094 : run test 129776 8 = true := by decide +kernel
/-- Rows 129784 to 129791. -/
theorem rows095 : run test 129784 8 = true := by decide +kernel
/-- Rows 129792 to 129799. -/
theorem rows096 : run test 129792 8 = true := by decide +kernel
/-- Rows 129800 to 129807. -/
theorem rows097 : run test 129800 8 = true := by decide +kernel
/-- Rows 129808 to 129815. -/
theorem rows098 : run test 129808 8 = true := by decide +kernel
/-- Rows 129816 to 129823. -/
theorem rows099 : run test 129816 8 = true := by decide +kernel
/-- Rows 129824 to 129831. -/
theorem rows100 : run test 129824 8 = true := by decide +kernel
/-- Rows 129832 to 129839. -/
theorem rows101 : run test 129832 8 = true := by decide +kernel
/-- Rows 129840 to 129847. -/
theorem rows102 : run test 129840 8 = true := by decide +kernel
/-- Rows 129848 to 129855. -/
theorem rows103 : run test 129848 8 = true := by decide +kernel
/-- Rows 129856 to 129863. -/
theorem rows104 : run test 129856 8 = true := by decide +kernel
/-- Rows 129864 to 129871. -/
theorem rows105 : run test 129864 8 = true := by decide +kernel
/-- Rows 129872 to 129879. -/
theorem rows106 : run test 129872 8 = true := by decide +kernel
/-- Rows 129880 to 129887. -/
theorem rows107 : run test 129880 8 = true := by decide +kernel
/-- Rows 129888 to 129895. -/
theorem rows108 : run test 129888 8 = true := by decide +kernel
/-- Rows 129896 to 129903. -/
theorem rows109 : run test 129896 8 = true := by decide +kernel
/-- Rows 129904 to 129911. -/
theorem rows110 : run test 129904 8 = true := by decide +kernel
/-- Rows 129912 to 129919. -/
theorem rows111 : run test 129912 8 = true := by decide +kernel
/-- Rows 129920 to 129927. -/
theorem rows112 : run test 129920 8 = true := by decide +kernel
/-- Rows 129928 to 129935. -/
theorem rows113 : run test 129928 8 = true := by decide +kernel
/-- Rows 129936 to 129943. -/
theorem rows114 : run test 129936 8 = true := by decide +kernel
/-- Rows 129944 to 129951. -/
theorem rows115 : run test 129944 8 = true := by decide +kernel
/-- Rows 129952 to 129959. -/
theorem rows116 : run test 129952 8 = true := by decide +kernel
/-- Rows 129960 to 129967. -/
theorem rows117 : run test 129960 8 = true := by decide +kernel
/-- Rows 129968 to 129975. -/
theorem rows118 : run test 129968 8 = true := by decide +kernel
/-- Rows 129976 to 129983. -/
theorem rows119 : run test 129976 8 = true := by decide +kernel
/-- Rows 129984 to 129991. -/
theorem rows120 : run test 129984 8 = true := by decide +kernel
/-- Rows 129992 to 129999. -/
theorem rows121 : run test 129992 8 = true := by decide +kernel
/-- Rows 130000 to 130007. -/
theorem rows122 : run test 130000 8 = true := by decide +kernel
/-- Rows 130008 to 130015. -/
theorem rows123 : run test 130008 8 = true := by decide +kernel
/-- Rows 130016 to 130023. -/
theorem rows124 : run test 130016 8 = true := by decide +kernel
/-- Rows 130024 to 130031. -/
theorem rows125 : run test 130024 8 = true := by decide +kernel
/-- Rows 130032 to 130039. -/
theorem rows126 : run test 130032 8 = true := by decide +kernel
/-- Rows 130040 to 130047. -/
theorem rows127 : run test 130040 8 = true := by decide +kernel

/-- Rows 129024 to 129151 pass. -/
theorem upto0016 : Upto test 129024 128 :=
  Upto.nil (p := test) (a := 129024) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 129024 to 129279 pass. -/
theorem upto0032 : Upto test 129024 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 129024 to 129407 pass. -/
theorem upto0048 : Upto test 129024 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 129024 to 129535 pass. -/
theorem upto0064 : Upto test 129024 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 129024 to 129663 pass. -/
theorem upto0080 : Upto test 129024 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 129024 to 129791 pass. -/
theorem upto0096 : Upto test 129024 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 129024 to 129919 pass. -/
theorem upto0112 : Upto test 129024 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 129024 to 130047 pass. -/
theorem rows : Upto test 129024 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part126
