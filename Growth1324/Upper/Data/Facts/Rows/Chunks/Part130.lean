import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097

/-! Rows 133120 to 134143 of the row test, window 130 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part130` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part130
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[320,321,419,420,504,505,506,507,508,509,510,512,513,515,516,518,519,
    520,521,522,523],[130],[40,52,63,64,65],[3773,3774,3775,3776,3777,3778,3779,3791,3792,3793,3794,3795,3796,3797,
    3798,3799,5833,5834,5835,5836,5837,5838,5839,5842,5843,5844,5845,5846,5847,5848,5849,5850,7313,7314,7315,7316,
    7317,7318,7319,7322,7323,7327,7328,7329,7332,7333,7334,7335,7336,7337,7338,7339,7340,7341,7342,7343,7344,7345,
    7346,7347,7348,7349,7350,7351,7352,7353,7354,7355,7356,7357,7358,7359,7360,7361,7362,7363,7364,7365,7366,7367,
    7368,7369,7370,7371,7372,7373,7374,7375,7376,7377,7378,7379,7380,7381,7382,7383,7384,7385,7386,7387,7388,7389,
    7390,7391,7392,7393,7394,7395,7396,7397,7398,7399,7400,7401,7402,7403,7404,7405,7406,7407,7408,7409,7410,7411,
    7412,7413,7414,7415,7416,7417,7418,7419,7420,7421,7422,7423,7424,7425,7426,7427,7428,7429,7430,7431,7432,7433,
    7434,7435,7436,7437,7438,7439,7440,7441,7442,7443,7444,7445,7459,7466,7474,7481,7488,7495,7501,7508,7514,7520,
    7526,7527,7528,7529,7530,7531,7532,7533,7534,7535,7536,7537,7538,7539,7540,7541,7542,7543,7544,7545,7546,7547,
    7548,7549,7550,7551,7552,7553,7554,7555,7556,7557,7558,7559,7560,7561,7562,7563,7564,7565,7566,7567,7568,7569,
    7570,7571,7572,7573,7574,7575,7576,7577,7578,7579,7580,7581,7582,7583,7584,7585,7586,7587,7588,7589,7590,7591,
    7592,7593,7594,7595,7596,7597,7598,7599,7600,7601],[40,52,63,65],[367,368,369,499,570,571,573,574],[17],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 510 (.fork 505 (.fork 419 (.fork 321 (.fork 320 (.one 320 Edges.chunk00320) (.one 321
    Edges.chunk00321)) (.one 419 Edges.chunk00419)) (.fork 504 (.fork 420 (.one 420 Edges.chunk00420) (.one 504
    Edges.chunk00504)) (.one 505 Edges.chunk00505))) (.fork 508 (.fork 507 (.fork 506 (.one 506 Edges.chunk00506)
    (.one 507 Edges.chunk00507)) (.one 508 Edges.chunk00508)) (.fork 509 (.one 509 Edges.chunk00509) (.one 510
    Edges.chunk00510)))) (.fork 518 (.fork 515 (.fork 513 (.fork 512 (.one 512 Edges.chunk00512) (.one 513
    Edges.chunk00513)) (.one 515 Edges.chunk00515)) (.fork 516 (.one 516 Edges.chunk00516) (.one 518
    Edges.chunk00518))) (.fork 521 (.fork 520 (.fork 519 (.one 519 Edges.chunk00519) (.one 520 Edges.chunk00520))
    (.one 521 Edges.chunk00521)) (.fork 522 (.one 522 Edges.chunk00522) (.one 523 Edges.chunk00523)))))
  gauge := ChunkTree.get (.one 130 Gauges.chunk00130)
  start := ChunkTree.get (.fork 63 (.fork 52 (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 52
    OutputStarts.chunk00052)) (.one 63 OutputStarts.chunk00063)) (.fork 64 (.one 64 OutputStarts.chunk00064) (.one 65
    OutputStarts.chunk00065)))
  out := ChunkTree.get (.fork 7409 (.fork 7348 (.fork 5849 (.fork 3799 (.fork 3791 (.fork 3776 (.fork 3774
    (.fork 3773 (.one 3773 Outputs.chunk03773) (.one 3774 Outputs.chunk03774)) (.fork 3775 (.one 3775
    Outputs.chunk03775) (.one 3776 Outputs.chunk03776))) (.fork 3778 (.fork 3777 (.one 3777 Outputs.chunk03777)
    (.one 3778 Outputs.chunk03778)) (.fork 3779 (.one 3779 Outputs.chunk03779) (.one 3791 Outputs.chunk03791))))
    (.fork 3795 (.fork 3793 (.fork 3792 (.one 3792 Outputs.chunk03792) (.one 3793 Outputs.chunk03793)) (.fork 3794
    (.one 3794 Outputs.chunk03794) (.one 3795 Outputs.chunk03795))) (.fork 3797 (.fork 3796 (.one 3796
    Outputs.chunk03796) (.one 3797 Outputs.chunk03797)) (.fork 3798 (.one 3798 Outputs.chunk03798) (.one 3799
    Outputs.chunk03799))))) (.fork 5842 (.fork 5836 (.fork 5834 (.fork 5833 (.one 5833 Outputs.chunk05833) (.one 5834
    Outputs.chunk05834)) (.fork 5835 (.one 5835 Outputs.chunk05835) (.one 5836 Outputs.chunk05836))) (.fork 5838
    (.fork 5837 (.one 5837 Outputs.chunk05837) (.one 5838 Outputs.chunk05838)) (.fork 5839 (.one 5839
    Outputs.chunk05839) (.one 5842 Outputs.chunk05842)))) (.fork 5846 (.fork 5844 (.fork 5843 (.one 5843
    Outputs.chunk05843) (.one 5844 Outputs.chunk05844)) (.fork 5845 (.one 5845 Outputs.chunk05845) (.one 5846
    Outputs.chunk05846))) (.fork 5848 (.fork 5847 (.one 5847 Outputs.chunk05847) (.one 5848 Outputs.chunk05848))
    (.one 5849 Outputs.chunk05849))))) (.fork 7333 (.fork 7319 (.fork 7315 (.fork 7313 (.fork 5850 (.one 5850
    Outputs.chunk05850) (.one 7313 Outputs.chunk07313)) (.fork 7314 (.one 7314 Outputs.chunk07314) (.one 7315
    Outputs.chunk07315))) (.fork 7317 (.fork 7316 (.one 7316 Outputs.chunk07316) (.one 7317 Outputs.chunk07317))
    (.fork 7318 (.one 7318 Outputs.chunk07318) (.one 7319 Outputs.chunk07319)))) (.fork 7328 (.fork 7323 (.fork 7322
    (.one 7322 Outputs.chunk07322) (.one 7323 Outputs.chunk07323)) (.fork 7327 (.one 7327 Outputs.chunk07327)
    (.one 7328 Outputs.chunk07328))) (.fork 7332 (.fork 7329 (.one 7329 Outputs.chunk07329) (.one 7332
    Outputs.chunk07332)) (.one 7333 Outputs.chunk07333)))) (.fork 7341 (.fork 7337 (.fork 7335 (.fork 7334 (.one 7334
    Outputs.chunk07334) (.one 7335 Outputs.chunk07335)) (.fork 7336 (.one 7336 Outputs.chunk07336) (.one 7337
    Outputs.chunk07337))) (.fork 7339 (.fork 7338 (.one 7338 Outputs.chunk07338) (.one 7339 Outputs.chunk07339))
    (.fork 7340 (.one 7340 Outputs.chunk07340) (.one 7341 Outputs.chunk07341)))) (.fork 7345 (.fork 7343 (.fork 7342
    (.one 7342 Outputs.chunk07342) (.one 7343 Outputs.chunk07343)) (.fork 7344 (.one 7344 Outputs.chunk07344)
    (.one 7345 Outputs.chunk07345))) (.fork 7347 (.fork 7346 (.one 7346 Outputs.chunk07346) (.one 7347
    Outputs.chunk07347)) (.one 7348 Outputs.chunk07348)))))) (.fork 7379 (.fork 7364 (.fork 7356 (.fork 7352
    (.fork 7350 (.fork 7349 (.one 7349 Outputs.chunk07349) (.one 7350 Outputs.chunk07350)) (.fork 7351 (.one 7351
    Outputs.chunk07351) (.one 7352 Outputs.chunk07352))) (.fork 7354 (.fork 7353 (.one 7353 Outputs.chunk07353)
    (.one 7354 Outputs.chunk07354)) (.fork 7355 (.one 7355 Outputs.chunk07355) (.one 7356 Outputs.chunk07356))))
    (.fork 7360 (.fork 7358 (.fork 7357 (.one 7357 Outputs.chunk07357) (.one 7358 Outputs.chunk07358)) (.fork 7359
    (.one 7359 Outputs.chunk07359) (.one 7360 Outputs.chunk07360))) (.fork 7362 (.fork 7361 (.one 7361
    Outputs.chunk07361) (.one 7362 Outputs.chunk07362)) (.fork 7363 (.one 7363 Outputs.chunk07363) (.one 7364
    Outputs.chunk07364))))) (.fork 7372 (.fork 7368 (.fork 7366 (.fork 7365 (.one 7365 Outputs.chunk07365) (.one 7366
    Outputs.chunk07366)) (.fork 7367 (.one 7367 Outputs.chunk07367) (.one 7368 Outputs.chunk07368))) (.fork 7370
    (.fork 7369 (.one 7369 Outputs.chunk07369) (.one 7370 Outputs.chunk07370)) (.fork 7371 (.one 7371
    Outputs.chunk07371) (.one 7372 Outputs.chunk07372)))) (.fork 7376 (.fork 7374 (.fork 7373 (.one 7373
    Outputs.chunk07373) (.one 7374 Outputs.chunk07374)) (.fork 7375 (.one 7375 Outputs.chunk07375) (.one 7376
    Outputs.chunk07376))) (.fork 7378 (.fork 7377 (.one 7377 Outputs.chunk07377) (.one 7378 Outputs.chunk07378))
    (.one 7379 Outputs.chunk07379))))) (.fork 7394 (.fork 7387 (.fork 7383 (.fork 7381 (.fork 7380 (.one 7380
    Outputs.chunk07380) (.one 7381 Outputs.chunk07381)) (.fork 7382 (.one 7382 Outputs.chunk07382) (.one 7383
    Outputs.chunk07383))) (.fork 7385 (.fork 7384 (.one 7384 Outputs.chunk07384) (.one 7385 Outputs.chunk07385))
    (.fork 7386 (.one 7386 Outputs.chunk07386) (.one 7387 Outputs.chunk07387)))) (.fork 7391 (.fork 7389 (.fork 7388
    (.one 7388 Outputs.chunk07388) (.one 7389 Outputs.chunk07389)) (.fork 7390 (.one 7390 Outputs.chunk07390)
    (.one 7391 Outputs.chunk07391))) (.fork 7393 (.fork 7392 (.one 7392 Outputs.chunk07392) (.one 7393
    Outputs.chunk07393)) (.one 7394 Outputs.chunk07394)))) (.fork 7402 (.fork 7398 (.fork 7396 (.fork 7395 (.one 7395
    Outputs.chunk07395) (.one 7396 Outputs.chunk07396)) (.fork 7397 (.one 7397 Outputs.chunk07397) (.one 7398
    Outputs.chunk07398))) (.fork 7400 (.fork 7399 (.one 7399 Outputs.chunk07399) (.one 7400 Outputs.chunk07400))
    (.fork 7401 (.one 7401 Outputs.chunk07401) (.one 7402 Outputs.chunk07402)))) (.fork 7406 (.fork 7404 (.fork 7403
    (.one 7403 Outputs.chunk07403) (.one 7404 Outputs.chunk07404)) (.fork 7405 (.one 7405 Outputs.chunk07405)
    (.one 7406 Outputs.chunk07406))) (.fork 7408 (.fork 7407 (.one 7407 Outputs.chunk07407) (.one 7408
    Outputs.chunk07408)) (.one 7409 Outputs.chunk07409))))))) (.fork 7540 (.fork 7440 (.fork 7425 (.fork 7417
    (.fork 7413 (.fork 7411 (.fork 7410 (.one 7410 Outputs.chunk07410) (.one 7411 Outputs.chunk07411)) (.fork 7412
    (.one 7412 Outputs.chunk07412) (.one 7413 Outputs.chunk07413))) (.fork 7415 (.fork 7414 (.one 7414
    Outputs.chunk07414) (.one 7415 Outputs.chunk07415)) (.fork 7416 (.one 7416 Outputs.chunk07416) (.one 7417
    Outputs.chunk07417)))) (.fork 7421 (.fork 7419 (.fork 7418 (.one 7418 Outputs.chunk07418) (.one 7419
    Outputs.chunk07419)) (.fork 7420 (.one 7420 Outputs.chunk07420) (.one 7421 Outputs.chunk07421))) (.fork 7423
    (.fork 7422 (.one 7422 Outputs.chunk07422) (.one 7423 Outputs.chunk07423)) (.fork 7424 (.one 7424
    Outputs.chunk07424) (.one 7425 Outputs.chunk07425))))) (.fork 7433 (.fork 7429 (.fork 7427 (.fork 7426 (.one 7426
    Outputs.chunk07426) (.one 7427 Outputs.chunk07427)) (.fork 7428 (.one 7428 Outputs.chunk07428) (.one 7429
    Outputs.chunk07429))) (.fork 7431 (.fork 7430 (.one 7430 Outputs.chunk07430) (.one 7431 Outputs.chunk07431))
    (.fork 7432 (.one 7432 Outputs.chunk07432) (.one 7433 Outputs.chunk07433)))) (.fork 7437 (.fork 7435 (.fork 7434
    (.one 7434 Outputs.chunk07434) (.one 7435 Outputs.chunk07435)) (.fork 7436 (.one 7436 Outputs.chunk07436)
    (.one 7437 Outputs.chunk07437))) (.fork 7439 (.fork 7438 (.one 7438 Outputs.chunk07438) (.one 7439
    Outputs.chunk07439)) (.one 7440 Outputs.chunk07440))))) (.fork 7520 (.fork 7474 (.fork 7444 (.fork 7442
    (.fork 7441 (.one 7441 Outputs.chunk07441) (.one 7442 Outputs.chunk07442)) (.fork 7443 (.one 7443
    Outputs.chunk07443) (.one 7444 Outputs.chunk07444))) (.fork 7459 (.fork 7445 (.one 7445 Outputs.chunk07445)
    (.one 7459 Outputs.chunk07459)) (.fork 7466 (.one 7466 Outputs.chunk07466) (.one 7474 Outputs.chunk07474))))
    (.fork 7501 (.fork 7488 (.fork 7481 (.one 7481 Outputs.chunk07481) (.one 7488 Outputs.chunk07488)) (.fork 7495
    (.one 7495 Outputs.chunk07495) (.one 7501 Outputs.chunk07501))) (.fork 7514 (.fork 7508 (.one 7508
    Outputs.chunk07508) (.one 7514 Outputs.chunk07514)) (.one 7520 Outputs.chunk07520)))) (.fork 7533 (.fork 7529
    (.fork 7527 (.fork 7526 (.one 7526 Outputs.chunk07526) (.one 7527 Outputs.chunk07527)) (.fork 7528 (.one 7528
    Outputs.chunk07528) (.one 7529 Outputs.chunk07529))) (.fork 7531 (.fork 7530 (.one 7530 Outputs.chunk07530)
    (.one 7531 Outputs.chunk07531)) (.fork 7532 (.one 7532 Outputs.chunk07532) (.one 7533 Outputs.chunk07533))))
    (.fork 7537 (.fork 7535 (.fork 7534 (.one 7534 Outputs.chunk07534) (.one 7535 Outputs.chunk07535)) (.fork 7536
    (.one 7536 Outputs.chunk07536) (.one 7537 Outputs.chunk07537))) (.fork 7539 (.fork 7538 (.one 7538
    Outputs.chunk07538) (.one 7539 Outputs.chunk07539)) (.one 7540 Outputs.chunk07540)))))) (.fork 7571 (.fork 7556
    (.fork 7548 (.fork 7544 (.fork 7542 (.fork 7541 (.one 7541 Outputs.chunk07541) (.one 7542 Outputs.chunk07542))
    (.fork 7543 (.one 7543 Outputs.chunk07543) (.one 7544 Outputs.chunk07544))) (.fork 7546 (.fork 7545 (.one 7545
    Outputs.chunk07545) (.one 7546 Outputs.chunk07546)) (.fork 7547 (.one 7547 Outputs.chunk07547) (.one 7548
    Outputs.chunk07548)))) (.fork 7552 (.fork 7550 (.fork 7549 (.one 7549 Outputs.chunk07549) (.one 7550
    Outputs.chunk07550)) (.fork 7551 (.one 7551 Outputs.chunk07551) (.one 7552 Outputs.chunk07552))) (.fork 7554
    (.fork 7553 (.one 7553 Outputs.chunk07553) (.one 7554 Outputs.chunk07554)) (.fork 7555 (.one 7555
    Outputs.chunk07555) (.one 7556 Outputs.chunk07556))))) (.fork 7564 (.fork 7560 (.fork 7558 (.fork 7557 (.one 7557
    Outputs.chunk07557) (.one 7558 Outputs.chunk07558)) (.fork 7559 (.one 7559 Outputs.chunk07559) (.one 7560
    Outputs.chunk07560))) (.fork 7562 (.fork 7561 (.one 7561 Outputs.chunk07561) (.one 7562 Outputs.chunk07562))
    (.fork 7563 (.one 7563 Outputs.chunk07563) (.one 7564 Outputs.chunk07564)))) (.fork 7568 (.fork 7566 (.fork 7565
    (.one 7565 Outputs.chunk07565) (.one 7566 Outputs.chunk07566)) (.fork 7567 (.one 7567 Outputs.chunk07567)
    (.one 7568 Outputs.chunk07568))) (.fork 7570 (.fork 7569 (.one 7569 Outputs.chunk07569) (.one 7570
    Outputs.chunk07570)) (.one 7571 Outputs.chunk07571))))) (.fork 7586 (.fork 7579 (.fork 7575 (.fork 7573
    (.fork 7572 (.one 7572 Outputs.chunk07572) (.one 7573 Outputs.chunk07573)) (.fork 7574 (.one 7574
    Outputs.chunk07574) (.one 7575 Outputs.chunk07575))) (.fork 7577 (.fork 7576 (.one 7576 Outputs.chunk07576)
    (.one 7577 Outputs.chunk07577)) (.fork 7578 (.one 7578 Outputs.chunk07578) (.one 7579 Outputs.chunk07579))))
    (.fork 7583 (.fork 7581 (.fork 7580 (.one 7580 Outputs.chunk07580) (.one 7581 Outputs.chunk07581)) (.fork 7582
    (.one 7582 Outputs.chunk07582) (.one 7583 Outputs.chunk07583))) (.fork 7585 (.fork 7584 (.one 7584
    Outputs.chunk07584) (.one 7585 Outputs.chunk07585)) (.one 7586 Outputs.chunk07586)))) (.fork 7594 (.fork 7590
    (.fork 7588 (.fork 7587 (.one 7587 Outputs.chunk07587) (.one 7588 Outputs.chunk07588)) (.fork 7589 (.one 7589
    Outputs.chunk07589) (.one 7590 Outputs.chunk07590))) (.fork 7592 (.fork 7591 (.one 7591 Outputs.chunk07591)
    (.one 7592 Outputs.chunk07592)) (.fork 7593 (.one 7593 Outputs.chunk07593) (.one 7594 Outputs.chunk07594))))
    (.fork 7598 (.fork 7596 (.fork 7595 (.one 7595 Outputs.chunk07595) (.one 7596 Outputs.chunk07596)) (.fork 7597
    (.one 7597 Outputs.chunk07597) (.one 7598 Outputs.chunk07598))) (.fork 7600 (.fork 7599 (.one 7599
    Outputs.chunk07599) (.one 7600 Outputs.chunk07600)) (.one 7601 Outputs.chunk07601))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 52 CopyStarts.chunk00052))
    (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 65 CopyStarts.chunk00065)))
  copy := ChunkTree.get (.fork 499 (.fork 368 (.fork 367 (.one 367 Copies.chunk00367) (.one 368 Copies.chunk00368))
    (.fork 369 (.one 369 Copies.chunk00369) (.one 499 Copies.chunk00499))) (.fork 571 (.fork 570 (.one 570
    Copies.chunk00570) (.one 571 Copies.chunk00571)) (.fork 573 (.one 573 Copies.chunk00573) (.one 574
    Copies.chunk00574))))
  label := ChunkTree.get (.one 17 Labels.chunk00017)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 133120 to 133127. -/
theorem rows000 : run test 133120 8 = true := by decide +kernel
/-- Rows 133128 to 133135. -/
theorem rows001 : run test 133128 8 = true := by decide +kernel
/-- Rows 133136 to 133143. -/
theorem rows002 : run test 133136 8 = true := by decide +kernel
/-- Rows 133144 to 133151. -/
theorem rows003 : run test 133144 8 = true := by decide +kernel
/-- Rows 133152 to 133159. -/
theorem rows004 : run test 133152 8 = true := by decide +kernel
/-- Rows 133160 to 133167. -/
theorem rows005 : run test 133160 8 = true := by decide +kernel
/-- Rows 133168 to 133175. -/
theorem rows006 : run test 133168 8 = true := by decide +kernel
/-- Rows 133176 to 133183. -/
theorem rows007 : run test 133176 8 = true := by decide +kernel
/-- Rows 133184 to 133191. -/
theorem rows008 : run test 133184 8 = true := by decide +kernel
/-- Rows 133192 to 133199. -/
theorem rows009 : run test 133192 8 = true := by decide +kernel
/-- Rows 133200 to 133207. -/
theorem rows010 : run test 133200 8 = true := by decide +kernel
/-- Rows 133208 to 133215. -/
theorem rows011 : run test 133208 8 = true := by decide +kernel
/-- Rows 133216 to 133223. -/
theorem rows012 : run test 133216 8 = true := by decide +kernel
/-- Rows 133224 to 133231. -/
theorem rows013 : run test 133224 8 = true := by decide +kernel
/-- Rows 133232 to 133239. -/
theorem rows014 : run test 133232 8 = true := by decide +kernel
/-- Rows 133240 to 133247. -/
theorem rows015 : run test 133240 8 = true := by decide +kernel
/-- Rows 133248 to 133255. -/
theorem rows016 : run test 133248 8 = true := by decide +kernel
/-- Rows 133256 to 133263. -/
theorem rows017 : run test 133256 8 = true := by decide +kernel
/-- Rows 133264 to 133271. -/
theorem rows018 : run test 133264 8 = true := by decide +kernel
/-- Rows 133272 to 133279. -/
theorem rows019 : run test 133272 8 = true := by decide +kernel
/-- Rows 133280 to 133287. -/
theorem rows020 : run test 133280 8 = true := by decide +kernel
/-- Rows 133288 to 133295. -/
theorem rows021 : run test 133288 8 = true := by decide +kernel
/-- Rows 133296 to 133303. -/
theorem rows022 : run test 133296 8 = true := by decide +kernel
/-- Rows 133304 to 133311. -/
theorem rows023 : run test 133304 8 = true := by decide +kernel
/-- Rows 133312 to 133319. -/
theorem rows024 : run test 133312 8 = true := by decide +kernel
/-- Rows 133320 to 133327. -/
theorem rows025 : run test 133320 8 = true := by decide +kernel
/-- Rows 133328 to 133335. -/
theorem rows026 : run test 133328 8 = true := by decide +kernel
/-- Rows 133336 to 133343. -/
theorem rows027 : run test 133336 8 = true := by decide +kernel
/-- Rows 133344 to 133351. -/
theorem rows028 : run test 133344 8 = true := by decide +kernel
/-- Rows 133352 to 133359. -/
theorem rows029 : run test 133352 8 = true := by decide +kernel
/-- Rows 133360 to 133367. -/
theorem rows030 : run test 133360 8 = true := by decide +kernel
/-- Rows 133368 to 133375. -/
theorem rows031 : run test 133368 8 = true := by decide +kernel
/-- Rows 133376 to 133383. -/
theorem rows032 : run test 133376 8 = true := by decide +kernel
/-- Rows 133384 to 133391. -/
theorem rows033 : run test 133384 8 = true := by decide +kernel
/-- Rows 133392 to 133399. -/
theorem rows034 : run test 133392 8 = true := by decide +kernel
/-- Rows 133400 to 133407. -/
theorem rows035 : run test 133400 8 = true := by decide +kernel
/-- Rows 133408 to 133415. -/
theorem rows036 : run test 133408 8 = true := by decide +kernel
/-- Rows 133416 to 133423. -/
theorem rows037 : run test 133416 8 = true := by decide +kernel
/-- Rows 133424 to 133431. -/
theorem rows038 : run test 133424 8 = true := by decide +kernel
/-- Rows 133432 to 133439. -/
theorem rows039 : run test 133432 8 = true := by decide +kernel
/-- Rows 133440 to 133447. -/
theorem rows040 : run test 133440 8 = true := by decide +kernel
/-- Rows 133448 to 133455. -/
theorem rows041 : run test 133448 8 = true := by decide +kernel
/-- Rows 133456 to 133463. -/
theorem rows042 : run test 133456 8 = true := by decide +kernel
/-- Rows 133464 to 133471. -/
theorem rows043 : run test 133464 8 = true := by decide +kernel
/-- Rows 133472 to 133479. -/
theorem rows044 : run test 133472 8 = true := by decide +kernel
/-- Rows 133480 to 133487. -/
theorem rows045 : run test 133480 8 = true := by decide +kernel
/-- Rows 133488 to 133495. -/
theorem rows046 : run test 133488 8 = true := by decide +kernel
/-- Rows 133496 to 133503. -/
theorem rows047 : run test 133496 8 = true := by decide +kernel
/-- Rows 133504 to 133511. -/
theorem rows048 : run test 133504 8 = true := by decide +kernel
/-- Rows 133512 to 133519. -/
theorem rows049 : run test 133512 8 = true := by decide +kernel
/-- Rows 133520 to 133527. -/
theorem rows050 : run test 133520 8 = true := by decide +kernel
/-- Rows 133528 to 133535. -/
theorem rows051 : run test 133528 8 = true := by decide +kernel
/-- Rows 133536 to 133543. -/
theorem rows052 : run test 133536 8 = true := by decide +kernel
/-- Rows 133544 to 133551. -/
theorem rows053 : run test 133544 8 = true := by decide +kernel
/-- Rows 133552 to 133559. -/
theorem rows054 : run test 133552 8 = true := by decide +kernel
/-- Rows 133560 to 133567. -/
theorem rows055 : run test 133560 8 = true := by decide +kernel
/-- Rows 133568 to 133575. -/
theorem rows056 : run test 133568 8 = true := by decide +kernel
/-- Rows 133576 to 133583. -/
theorem rows057 : run test 133576 8 = true := by decide +kernel
/-- Rows 133584 to 133591. -/
theorem rows058 : run test 133584 8 = true := by decide +kernel
/-- Rows 133592 to 133599. -/
theorem rows059 : run test 133592 8 = true := by decide +kernel
/-- Rows 133600 to 133607. -/
theorem rows060 : run test 133600 8 = true := by decide +kernel
/-- Rows 133608 to 133615. -/
theorem rows061 : run test 133608 8 = true := by decide +kernel
/-- Rows 133616 to 133623. -/
theorem rows062 : run test 133616 8 = true := by decide +kernel
/-- Rows 133624 to 133631. -/
theorem rows063 : run test 133624 8 = true := by decide +kernel
/-- Rows 133632 to 133639. -/
theorem rows064 : run test 133632 8 = true := by decide +kernel
/-- Rows 133640 to 133647. -/
theorem rows065 : run test 133640 8 = true := by decide +kernel
/-- Rows 133648 to 133655. -/
theorem rows066 : run test 133648 8 = true := by decide +kernel
/-- Rows 133656 to 133663. -/
theorem rows067 : run test 133656 8 = true := by decide +kernel
/-- Rows 133664 to 133671. -/
theorem rows068 : run test 133664 8 = true := by decide +kernel
/-- Rows 133672 to 133679. -/
theorem rows069 : run test 133672 8 = true := by decide +kernel
/-- Rows 133680 to 133687. -/
theorem rows070 : run test 133680 8 = true := by decide +kernel
/-- Rows 133688 to 133695. -/
theorem rows071 : run test 133688 8 = true := by decide +kernel
/-- Rows 133696 to 133703. -/
theorem rows072 : run test 133696 8 = true := by decide +kernel
/-- Rows 133704 to 133711. -/
theorem rows073 : run test 133704 8 = true := by decide +kernel
/-- Rows 133712 to 133719. -/
theorem rows074 : run test 133712 8 = true := by decide +kernel
/-- Rows 133720 to 133727. -/
theorem rows075 : run test 133720 8 = true := by decide +kernel
/-- Rows 133728 to 133735. -/
theorem rows076 : run test 133728 8 = true := by decide +kernel
/-- Rows 133736 to 133743. -/
theorem rows077 : run test 133736 8 = true := by decide +kernel
/-- Rows 133744 to 133751. -/
theorem rows078 : run test 133744 8 = true := by decide +kernel
/-- Rows 133752 to 133759. -/
theorem rows079 : run test 133752 8 = true := by decide +kernel
/-- Rows 133760 to 133767. -/
theorem rows080 : run test 133760 8 = true := by decide +kernel
/-- Rows 133768 to 133775. -/
theorem rows081 : run test 133768 8 = true := by decide +kernel
/-- Rows 133776 to 133783. -/
theorem rows082 : run test 133776 8 = true := by decide +kernel
/-- Rows 133784 to 133791. -/
theorem rows083 : run test 133784 8 = true := by decide +kernel
/-- Rows 133792 to 133799. -/
theorem rows084 : run test 133792 8 = true := by decide +kernel
/-- Rows 133800 to 133807. -/
theorem rows085 : run test 133800 8 = true := by decide +kernel
/-- Rows 133808 to 133815. -/
theorem rows086 : run test 133808 8 = true := by decide +kernel
/-- Rows 133816 to 133823. -/
theorem rows087 : run test 133816 8 = true := by decide +kernel
/-- Rows 133824 to 133831. -/
theorem rows088 : run test 133824 8 = true := by decide +kernel
/-- Rows 133832 to 133839. -/
theorem rows089 : run test 133832 8 = true := by decide +kernel
/-- Rows 133840 to 133847. -/
theorem rows090 : run test 133840 8 = true := by decide +kernel
/-- Rows 133848 to 133855. -/
theorem rows091 : run test 133848 8 = true := by decide +kernel
/-- Rows 133856 to 133863. -/
theorem rows092 : run test 133856 8 = true := by decide +kernel
/-- Rows 133864 to 133871. -/
theorem rows093 : run test 133864 8 = true := by decide +kernel
/-- Rows 133872 to 133879. -/
theorem rows094 : run test 133872 8 = true := by decide +kernel
/-- Rows 133880 to 133887. -/
theorem rows095 : run test 133880 8 = true := by decide +kernel
/-- Rows 133888 to 133895. -/
theorem rows096 : run test 133888 8 = true := by decide +kernel
/-- Rows 133896 to 133903. -/
theorem rows097 : run test 133896 8 = true := by decide +kernel
/-- Rows 133904 to 133911. -/
theorem rows098 : run test 133904 8 = true := by decide +kernel
/-- Rows 133912 to 133919. -/
theorem rows099 : run test 133912 8 = true := by decide +kernel
/-- Rows 133920 to 133927. -/
theorem rows100 : run test 133920 8 = true := by decide +kernel
/-- Rows 133928 to 133935. -/
theorem rows101 : run test 133928 8 = true := by decide +kernel
/-- Rows 133936 to 133943. -/
theorem rows102 : run test 133936 8 = true := by decide +kernel
/-- Rows 133944 to 133951. -/
theorem rows103 : run test 133944 8 = true := by decide +kernel
/-- Rows 133952 to 133959. -/
theorem rows104 : run test 133952 8 = true := by decide +kernel
/-- Rows 133960 to 133967. -/
theorem rows105 : run test 133960 8 = true := by decide +kernel
/-- Rows 133968 to 133975. -/
theorem rows106 : run test 133968 8 = true := by decide +kernel
/-- Rows 133976 to 133983. -/
theorem rows107 : run test 133976 8 = true := by decide +kernel
/-- Rows 133984 to 133991. -/
theorem rows108 : run test 133984 8 = true := by decide +kernel
/-- Rows 133992 to 133999. -/
theorem rows109 : run test 133992 8 = true := by decide +kernel
/-- Rows 134000 to 134007. -/
theorem rows110 : run test 134000 8 = true := by decide +kernel
/-- Rows 134008 to 134015. -/
theorem rows111 : run test 134008 8 = true := by decide +kernel
/-- Rows 134016 to 134023. -/
theorem rows112 : run test 134016 8 = true := by decide +kernel
/-- Rows 134024 to 134031. -/
theorem rows113 : run test 134024 8 = true := by decide +kernel
/-- Rows 134032 to 134039. -/
theorem rows114 : run test 134032 8 = true := by decide +kernel
/-- Rows 134040 to 134047. -/
theorem rows115 : run test 134040 8 = true := by decide +kernel
/-- Rows 134048 to 134055. -/
theorem rows116 : run test 134048 8 = true := by decide +kernel
/-- Rows 134056 to 134063. -/
theorem rows117 : run test 134056 8 = true := by decide +kernel
/-- Rows 134064 to 134071. -/
theorem rows118 : run test 134064 8 = true := by decide +kernel
/-- Rows 134072 to 134079. -/
theorem rows119 : run test 134072 8 = true := by decide +kernel
/-- Rows 134080 to 134087. -/
theorem rows120 : run test 134080 8 = true := by decide +kernel
/-- Rows 134088 to 134095. -/
theorem rows121 : run test 134088 8 = true := by decide +kernel
/-- Rows 134096 to 134103. -/
theorem rows122 : run test 134096 8 = true := by decide +kernel
/-- Rows 134104 to 134111. -/
theorem rows123 : run test 134104 8 = true := by decide +kernel
/-- Rows 134112 to 134119. -/
theorem rows124 : run test 134112 8 = true := by decide +kernel
/-- Rows 134120 to 134127. -/
theorem rows125 : run test 134120 8 = true := by decide +kernel
/-- Rows 134128 to 134135. -/
theorem rows126 : run test 134128 8 = true := by decide +kernel
/-- Rows 134136 to 134143. -/
theorem rows127 : run test 134136 8 = true := by decide +kernel

/-- Rows 133120 to 133247 pass. -/
theorem upto0016 : Upto test 133120 128 :=
  Upto.nil (p := test) (a := 133120) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 133120 to 133375 pass. -/
theorem upto0032 : Upto test 133120 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 133120 to 133503 pass. -/
theorem upto0048 : Upto test 133120 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 133120 to 133631 pass. -/
theorem upto0064 : Upto test 133120 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 133120 to 133759 pass. -/
theorem upto0080 : Upto test 133120 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 133120 to 133887 pass. -/
theorem upto0096 : Upto test 133120 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 133120 to 134015 pass. -/
theorem upto0112 : Upto test 133120 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 133120 to 134143 pass. -/
theorem rows : Upto test 133120 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part130
