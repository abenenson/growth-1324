import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116

/-! Rows 164864 to 165887 of the row test, window 161 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part161` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part161
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[506,507,508,509,521,522,523,640,642,643,644,645,646,647],[161],[63,
    65,80,81],[7366,7367,7368,7369,7370,7371,7372,7373,7374,7375,7376,7377,7378,7379,7380,7381,7382,7383,7384,7385,
    7386,7387,7388,7389,7390,7391,7392,7393,7394,7395,7396,7397,7398,7399,7400,7401,7402,7403,7404,7405,7406,7407,
    7408,7409,7410,7411,7412,7413,7414,7415,7416,7417,7418,7419,7420,7421,7422,7423,7424,7425,7426,7427,7428,7429,
    7430,7431,7432,7433,7434,7435,7436,7437,7438,7439,7440,7441,7442,7443,7444,7445,7539,7540,7541,7542,7543,7544,
    7545,7546,7547,7548,7549,7550,7551,7552,7553,7554,7555,7556,7557,7558,7559,7560,7561,7562,7563,7564,7565,7566,
    7567,7568,7569,7570,7571,7572,7573,7574,7575,7576,7577,7578,7579,7580,7581,7582,7583,7584,7585,7586,7587,7588,
    8975,8976,8977,8978,8979,8981,8982,8983,8984,8985,8986,9001,9003,9004,9005,9006,9016,9017,9018,9019,9020,9021,
    9022,9023,9024,9025,9026,9027,9028,9029,9030,9031,9032,9033,9034,9035,9036,9037,9038,9039,9040,9041,9042,9043,
    9044,9045,9046,9047,9048],[63,65,80,81],[572,573,574,611,613],[20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 523 (.fork 509 (.fork 507 (.fork 506 (.one 506 Edges.chunk00506) (.one 507
    Edges.chunk00507)) (.fork 508 (.one 508 Edges.chunk00508) (.one 509 Edges.chunk00509))) (.fork 522 (.fork 521
    (.one 521 Edges.chunk00521) (.one 522 Edges.chunk00522)) (.one 523 Edges.chunk00523))) (.fork 644 (.fork 642
    (.fork 640 (.one 640 Edges.chunk00640) (.one 642 Edges.chunk00642)) (.fork 643 (.one 643 Edges.chunk00643)
    (.one 644 Edges.chunk00644))) (.fork 646 (.fork 645 (.one 645 Edges.chunk00645) (.one 646 Edges.chunk00646))
    (.one 647 Edges.chunk00647))))
  gauge := ChunkTree.get (.one 161 Gauges.chunk00161)
  start := ChunkTree.get (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65 OutputStarts.chunk00065))
    (.fork 80 (.one 80 OutputStarts.chunk00080) (.one 81 OutputStarts.chunk00081)))
  out := ChunkTree.get (.fork 7548 (.fork 7410 (.fork 7388 (.fork 7377 (.fork 7371 (.fork 7368 (.fork 7367
    (.fork 7366 (.one 7366 Outputs.chunk07366) (.one 7367 Outputs.chunk07367)) (.one 7368 Outputs.chunk07368))
    (.fork 7370 (.fork 7369 (.one 7369 Outputs.chunk07369) (.one 7370 Outputs.chunk07370)) (.one 7371
    Outputs.chunk07371))) (.fork 7374 (.fork 7373 (.fork 7372 (.one 7372 Outputs.chunk07372) (.one 7373
    Outputs.chunk07373)) (.one 7374 Outputs.chunk07374)) (.fork 7376 (.fork 7375 (.one 7375 Outputs.chunk07375)
    (.one 7376 Outputs.chunk07376)) (.one 7377 Outputs.chunk07377)))) (.fork 7383 (.fork 7380 (.fork 7379 (.fork 7378
    (.one 7378 Outputs.chunk07378) (.one 7379 Outputs.chunk07379)) (.one 7380 Outputs.chunk07380)) (.fork 7382
    (.fork 7381 (.one 7381 Outputs.chunk07381) (.one 7382 Outputs.chunk07382)) (.one 7383 Outputs.chunk07383)))
    (.fork 7386 (.fork 7385 (.fork 7384 (.one 7384 Outputs.chunk07384) (.one 7385 Outputs.chunk07385)) (.one 7386
    Outputs.chunk07386)) (.fork 7387 (.one 7387 Outputs.chunk07387) (.one 7388 Outputs.chunk07388))))) (.fork 7399
    (.fork 7394 (.fork 7391 (.fork 7390 (.fork 7389 (.one 7389 Outputs.chunk07389) (.one 7390 Outputs.chunk07390))
    (.one 7391 Outputs.chunk07391)) (.fork 7393 (.fork 7392 (.one 7392 Outputs.chunk07392) (.one 7393
    Outputs.chunk07393)) (.one 7394 Outputs.chunk07394))) (.fork 7397 (.fork 7396 (.fork 7395 (.one 7395
    Outputs.chunk07395) (.one 7396 Outputs.chunk07396)) (.one 7397 Outputs.chunk07397)) (.fork 7398 (.one 7398
    Outputs.chunk07398) (.one 7399 Outputs.chunk07399)))) (.fork 7405 (.fork 7402 (.fork 7401 (.fork 7400 (.one 7400
    Outputs.chunk07400) (.one 7401 Outputs.chunk07401)) (.one 7402 Outputs.chunk07402)) (.fork 7404 (.fork 7403
    (.one 7403 Outputs.chunk07403) (.one 7404 Outputs.chunk07404)) (.one 7405 Outputs.chunk07405))) (.fork 7408
    (.fork 7407 (.fork 7406 (.one 7406 Outputs.chunk07406) (.one 7407 Outputs.chunk07407)) (.one 7408
    Outputs.chunk07408)) (.fork 7409 (.one 7409 Outputs.chunk07409) (.one 7410 Outputs.chunk07410)))))) (.fork 7433
    (.fork 7422 (.fork 7416 (.fork 7413 (.fork 7412 (.fork 7411 (.one 7411 Outputs.chunk07411) (.one 7412
    Outputs.chunk07412)) (.one 7413 Outputs.chunk07413)) (.fork 7415 (.fork 7414 (.one 7414 Outputs.chunk07414)
    (.one 7415 Outputs.chunk07415)) (.one 7416 Outputs.chunk07416))) (.fork 7419 (.fork 7418 (.fork 7417 (.one 7417
    Outputs.chunk07417) (.one 7418 Outputs.chunk07418)) (.one 7419 Outputs.chunk07419)) (.fork 7421 (.fork 7420
    (.one 7420 Outputs.chunk07420) (.one 7421 Outputs.chunk07421)) (.one 7422 Outputs.chunk07422)))) (.fork 7428
    (.fork 7425 (.fork 7424 (.fork 7423 (.one 7423 Outputs.chunk07423) (.one 7424 Outputs.chunk07424)) (.one 7425
    Outputs.chunk07425)) (.fork 7427 (.fork 7426 (.one 7426 Outputs.chunk07426) (.one 7427 Outputs.chunk07427))
    (.one 7428 Outputs.chunk07428))) (.fork 7431 (.fork 7430 (.fork 7429 (.one 7429 Outputs.chunk07429) (.one 7430
    Outputs.chunk07430)) (.one 7431 Outputs.chunk07431)) (.fork 7432 (.one 7432 Outputs.chunk07432) (.one 7433
    Outputs.chunk07433))))) (.fork 7444 (.fork 7439 (.fork 7436 (.fork 7435 (.fork 7434 (.one 7434
    Outputs.chunk07434) (.one 7435 Outputs.chunk07435)) (.one 7436 Outputs.chunk07436)) (.fork 7438 (.fork 7437
    (.one 7437 Outputs.chunk07437) (.one 7438 Outputs.chunk07438)) (.one 7439 Outputs.chunk07439))) (.fork 7442
    (.fork 7441 (.fork 7440 (.one 7440 Outputs.chunk07440) (.one 7441 Outputs.chunk07441)) (.one 7442
    Outputs.chunk07442)) (.fork 7443 (.one 7443 Outputs.chunk07443) (.one 7444 Outputs.chunk07444)))) (.fork 7543
    (.fork 7540 (.fork 7539 (.fork 7445 (.one 7445 Outputs.chunk07445) (.one 7539 Outputs.chunk07539)) (.one 7540
    Outputs.chunk07540)) (.fork 7542 (.fork 7541 (.one 7541 Outputs.chunk07541) (.one 7542 Outputs.chunk07542))
    (.one 7543 Outputs.chunk07543))) (.fork 7546 (.fork 7545 (.fork 7544 (.one 7544 Outputs.chunk07544) (.one 7545
    Outputs.chunk07545)) (.one 7546 Outputs.chunk07546)) (.fork 7547 (.one 7547 Outputs.chunk07547) (.one 7548
    Outputs.chunk07548))))))) (.fork 8979 (.fork 7571 (.fork 7560 (.fork 7554 (.fork 7551 (.fork 7550 (.fork 7549
    (.one 7549 Outputs.chunk07549) (.one 7550 Outputs.chunk07550)) (.one 7551 Outputs.chunk07551)) (.fork 7553
    (.fork 7552 (.one 7552 Outputs.chunk07552) (.one 7553 Outputs.chunk07553)) (.one 7554 Outputs.chunk07554)))
    (.fork 7557 (.fork 7556 (.fork 7555 (.one 7555 Outputs.chunk07555) (.one 7556 Outputs.chunk07556)) (.one 7557
    Outputs.chunk07557)) (.fork 7559 (.fork 7558 (.one 7558 Outputs.chunk07558) (.one 7559 Outputs.chunk07559))
    (.one 7560 Outputs.chunk07560)))) (.fork 7566 (.fork 7563 (.fork 7562 (.fork 7561 (.one 7561 Outputs.chunk07561)
    (.one 7562 Outputs.chunk07562)) (.one 7563 Outputs.chunk07563)) (.fork 7565 (.fork 7564 (.one 7564
    Outputs.chunk07564) (.one 7565 Outputs.chunk07565)) (.one 7566 Outputs.chunk07566))) (.fork 7569 (.fork 7568
    (.fork 7567 (.one 7567 Outputs.chunk07567) (.one 7568 Outputs.chunk07568)) (.one 7569 Outputs.chunk07569))
    (.fork 7570 (.one 7570 Outputs.chunk07570) (.one 7571 Outputs.chunk07571))))) (.fork 7582 (.fork 7577 (.fork 7574
    (.fork 7573 (.fork 7572 (.one 7572 Outputs.chunk07572) (.one 7573 Outputs.chunk07573)) (.one 7574
    Outputs.chunk07574)) (.fork 7576 (.fork 7575 (.one 7575 Outputs.chunk07575) (.one 7576 Outputs.chunk07576))
    (.one 7577 Outputs.chunk07577))) (.fork 7580 (.fork 7579 (.fork 7578 (.one 7578 Outputs.chunk07578) (.one 7579
    Outputs.chunk07579)) (.one 7580 Outputs.chunk07580)) (.fork 7581 (.one 7581 Outputs.chunk07581) (.one 7582
    Outputs.chunk07582)))) (.fork 7588 (.fork 7585 (.fork 7584 (.fork 7583 (.one 7583 Outputs.chunk07583) (.one 7584
    Outputs.chunk07584)) (.one 7585 Outputs.chunk07585)) (.fork 7587 (.fork 7586 (.one 7586 Outputs.chunk07586)
    (.one 7587 Outputs.chunk07587)) (.one 7588 Outputs.chunk07588))) (.fork 8977 (.fork 8976 (.fork 8975 (.one 8975
    Outputs.chunk08975) (.one 8976 Outputs.chunk08976)) (.one 8977 Outputs.chunk08977)) (.fork 8978 (.one 8978
    Outputs.chunk08978) (.one 8979 Outputs.chunk08979)))))) (.fork 9026 (.fork 9006 (.fork 8986 (.fork 8983
    (.fork 8982 (.fork 8981 (.one 8981 Outputs.chunk08981) (.one 8982 Outputs.chunk08982)) (.one 8983
    Outputs.chunk08983)) (.fork 8985 (.fork 8984 (.one 8984 Outputs.chunk08984) (.one 8985 Outputs.chunk08985))
    (.one 8986 Outputs.chunk08986))) (.fork 9004 (.fork 9003 (.fork 9001 (.one 9001 Outputs.chunk09001) (.one 9003
    Outputs.chunk09003)) (.one 9004 Outputs.chunk09004)) (.fork 9005 (.one 9005 Outputs.chunk09005) (.one 9006
    Outputs.chunk09006)))) (.fork 9021 (.fork 9018 (.fork 9017 (.fork 9016 (.one 9016 Outputs.chunk09016) (.one 9017
    Outputs.chunk09017)) (.one 9018 Outputs.chunk09018)) (.fork 9020 (.fork 9019 (.one 9019 Outputs.chunk09019)
    (.one 9020 Outputs.chunk09020)) (.one 9021 Outputs.chunk09021))) (.fork 9024 (.fork 9023 (.fork 9022 (.one 9022
    Outputs.chunk09022) (.one 9023 Outputs.chunk09023)) (.one 9024 Outputs.chunk09024)) (.fork 9025 (.one 9025
    Outputs.chunk09025) (.one 9026 Outputs.chunk09026))))) (.fork 9037 (.fork 9032 (.fork 9029 (.fork 9028
    (.fork 9027 (.one 9027 Outputs.chunk09027) (.one 9028 Outputs.chunk09028)) (.one 9029 Outputs.chunk09029))
    (.fork 9031 (.fork 9030 (.one 9030 Outputs.chunk09030) (.one 9031 Outputs.chunk09031)) (.one 9032
    Outputs.chunk09032))) (.fork 9035 (.fork 9034 (.fork 9033 (.one 9033 Outputs.chunk09033) (.one 9034
    Outputs.chunk09034)) (.one 9035 Outputs.chunk09035)) (.fork 9036 (.one 9036 Outputs.chunk09036) (.one 9037
    Outputs.chunk09037)))) (.fork 9043 (.fork 9040 (.fork 9039 (.fork 9038 (.one 9038 Outputs.chunk09038) (.one 9039
    Outputs.chunk09039)) (.one 9040 Outputs.chunk09040)) (.fork 9042 (.fork 9041 (.one 9041 Outputs.chunk09041)
    (.one 9042 Outputs.chunk09042)) (.one 9043 Outputs.chunk09043))) (.fork 9046 (.fork 9045 (.fork 9044 (.one 9044
    Outputs.chunk09044) (.one 9045 Outputs.chunk09045)) (.one 9046 Outputs.chunk09046)) (.fork 9047 (.one 9047
    Outputs.chunk09047) (.one 9048 Outputs.chunk09048))))))))
  cstart := ChunkTree.get (.fork 65 (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 65 CopyStarts.chunk00065))
    (.fork 80 (.one 80 CopyStarts.chunk00080) (.one 81 CopyStarts.chunk00081)))
  copy := ChunkTree.get (.fork 574 (.fork 573 (.fork 572 (.one 572 Copies.chunk00572) (.one 573 Copies.chunk00573))
    (.one 574 Copies.chunk00574)) (.fork 611 (.one 611 Copies.chunk00611) (.one 613 Copies.chunk00613)))
  label := ChunkTree.get (.one 20 Labels.chunk00020)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 164864 to 164871. -/
theorem rows000 : run test 164864 8 = true := by decide +kernel
/-- Rows 164872 to 164879. -/
theorem rows001 : run test 164872 8 = true := by decide +kernel
/-- Rows 164880 to 164887. -/
theorem rows002 : run test 164880 8 = true := by decide +kernel
/-- Rows 164888 to 164895. -/
theorem rows003 : run test 164888 8 = true := by decide +kernel
/-- Rows 164896 to 164903. -/
theorem rows004 : run test 164896 8 = true := by decide +kernel
/-- Rows 164904 to 164911. -/
theorem rows005 : run test 164904 8 = true := by decide +kernel
/-- Rows 164912 to 164919. -/
theorem rows006 : run test 164912 8 = true := by decide +kernel
/-- Rows 164920 to 164927. -/
theorem rows007 : run test 164920 8 = true := by decide +kernel
/-- Rows 164928 to 164935. -/
theorem rows008 : run test 164928 8 = true := by decide +kernel
/-- Rows 164936 to 164943. -/
theorem rows009 : run test 164936 8 = true := by decide +kernel
/-- Rows 164944 to 164951. -/
theorem rows010 : run test 164944 8 = true := by decide +kernel
/-- Rows 164952 to 164959. -/
theorem rows011 : run test 164952 8 = true := by decide +kernel
/-- Rows 164960 to 164967. -/
theorem rows012 : run test 164960 8 = true := by decide +kernel
/-- Rows 164968 to 164975. -/
theorem rows013 : run test 164968 8 = true := by decide +kernel
/-- Rows 164976 to 164983. -/
theorem rows014 : run test 164976 8 = true := by decide +kernel
/-- Rows 164984 to 164991. -/
theorem rows015 : run test 164984 8 = true := by decide +kernel
/-- Rows 164992 to 164999. -/
theorem rows016 : run test 164992 8 = true := by decide +kernel
/-- Rows 165000 to 165007. -/
theorem rows017 : run test 165000 8 = true := by decide +kernel
/-- Rows 165008 to 165015. -/
theorem rows018 : run test 165008 8 = true := by decide +kernel
/-- Rows 165016 to 165023. -/
theorem rows019 : run test 165016 8 = true := by decide +kernel
/-- Rows 165024 to 165031. -/
theorem rows020 : run test 165024 8 = true := by decide +kernel
/-- Rows 165032 to 165039. -/
theorem rows021 : run test 165032 8 = true := by decide +kernel
/-- Rows 165040 to 165047. -/
theorem rows022 : run test 165040 8 = true := by decide +kernel
/-- Rows 165048 to 165055. -/
theorem rows023 : run test 165048 8 = true := by decide +kernel
/-- Rows 165056 to 165063. -/
theorem rows024 : run test 165056 8 = true := by decide +kernel
/-- Rows 165064 to 165071. -/
theorem rows025 : run test 165064 8 = true := by decide +kernel
/-- Rows 165072 to 165079. -/
theorem rows026 : run test 165072 8 = true := by decide +kernel
/-- Rows 165080 to 165087. -/
theorem rows027 : run test 165080 8 = true := by decide +kernel
/-- Rows 165088 to 165095. -/
theorem rows028 : run test 165088 8 = true := by decide +kernel
/-- Rows 165096 to 165103. -/
theorem rows029 : run test 165096 8 = true := by decide +kernel
/-- Rows 165104 to 165111. -/
theorem rows030 : run test 165104 8 = true := by decide +kernel
/-- Rows 165112 to 165119. -/
theorem rows031 : run test 165112 8 = true := by decide +kernel
/-- Rows 165120 to 165127. -/
theorem rows032 : run test 165120 8 = true := by decide +kernel
/-- Rows 165128 to 165135. -/
theorem rows033 : run test 165128 8 = true := by decide +kernel
/-- Rows 165136 to 165143. -/
theorem rows034 : run test 165136 8 = true := by decide +kernel
/-- Rows 165144 to 165151. -/
theorem rows035 : run test 165144 8 = true := by decide +kernel
/-- Rows 165152 to 165159. -/
theorem rows036 : run test 165152 8 = true := by decide +kernel
/-- Rows 165160 to 165167. -/
theorem rows037 : run test 165160 8 = true := by decide +kernel
/-- Rows 165168 to 165175. -/
theorem rows038 : run test 165168 8 = true := by decide +kernel
/-- Rows 165176 to 165183. -/
theorem rows039 : run test 165176 8 = true := by decide +kernel
/-- Rows 165184 to 165191. -/
theorem rows040 : run test 165184 8 = true := by decide +kernel
/-- Rows 165192 to 165199. -/
theorem rows041 : run test 165192 8 = true := by decide +kernel
/-- Rows 165200 to 165207. -/
theorem rows042 : run test 165200 8 = true := by decide +kernel
/-- Rows 165208 to 165215. -/
theorem rows043 : run test 165208 8 = true := by decide +kernel
/-- Rows 165216 to 165223. -/
theorem rows044 : run test 165216 8 = true := by decide +kernel
/-- Rows 165224 to 165231. -/
theorem rows045 : run test 165224 8 = true := by decide +kernel
/-- Rows 165232 to 165239. -/
theorem rows046 : run test 165232 8 = true := by decide +kernel
/-- Rows 165240 to 165247. -/
theorem rows047 : run test 165240 8 = true := by decide +kernel
/-- Rows 165248 to 165255. -/
theorem rows048 : run test 165248 8 = true := by decide +kernel
/-- Rows 165256 to 165263. -/
theorem rows049 : run test 165256 8 = true := by decide +kernel
/-- Rows 165264 to 165271. -/
theorem rows050 : run test 165264 8 = true := by decide +kernel
/-- Rows 165272 to 165279. -/
theorem rows051 : run test 165272 8 = true := by decide +kernel
/-- Rows 165280 to 165287. -/
theorem rows052 : run test 165280 8 = true := by decide +kernel
/-- Rows 165288 to 165295. -/
theorem rows053 : run test 165288 8 = true := by decide +kernel
/-- Rows 165296 to 165303. -/
theorem rows054 : run test 165296 8 = true := by decide +kernel
/-- Rows 165304 to 165311. -/
theorem rows055 : run test 165304 8 = true := by decide +kernel
/-- Rows 165312 to 165319. -/
theorem rows056 : run test 165312 8 = true := by decide +kernel
/-- Rows 165320 to 165327. -/
theorem rows057 : run test 165320 8 = true := by decide +kernel
/-- Rows 165328 to 165335. -/
theorem rows058 : run test 165328 8 = true := by decide +kernel
/-- Rows 165336 to 165343. -/
theorem rows059 : run test 165336 8 = true := by decide +kernel
/-- Rows 165344 to 165351. -/
theorem rows060 : run test 165344 8 = true := by decide +kernel
/-- Rows 165352 to 165359. -/
theorem rows061 : run test 165352 8 = true := by decide +kernel
/-- Rows 165360 to 165367. -/
theorem rows062 : run test 165360 8 = true := by decide +kernel
/-- Rows 165368 to 165375. -/
theorem rows063 : run test 165368 8 = true := by decide +kernel
/-- Rows 165376 to 165383. -/
theorem rows064 : run test 165376 8 = true := by decide +kernel
/-- Rows 165384 to 165391. -/
theorem rows065 : run test 165384 8 = true := by decide +kernel
/-- Rows 165392 to 165399. -/
theorem rows066 : run test 165392 8 = true := by decide +kernel
/-- Rows 165400 to 165407. -/
theorem rows067 : run test 165400 8 = true := by decide +kernel
/-- Rows 165408 to 165415. -/
theorem rows068 : run test 165408 8 = true := by decide +kernel
/-- Rows 165416 to 165423. -/
theorem rows069 : run test 165416 8 = true := by decide +kernel
/-- Rows 165424 to 165431. -/
theorem rows070 : run test 165424 8 = true := by decide +kernel
/-- Rows 165432 to 165439. -/
theorem rows071 : run test 165432 8 = true := by decide +kernel
/-- Rows 165440 to 165447. -/
theorem rows072 : run test 165440 8 = true := by decide +kernel
/-- Rows 165448 to 165455. -/
theorem rows073 : run test 165448 8 = true := by decide +kernel
/-- Rows 165456 to 165463. -/
theorem rows074 : run test 165456 8 = true := by decide +kernel
/-- Rows 165464 to 165471. -/
theorem rows075 : run test 165464 8 = true := by decide +kernel
/-- Rows 165472 to 165479. -/
theorem rows076 : run test 165472 8 = true := by decide +kernel
/-- Rows 165480 to 165487. -/
theorem rows077 : run test 165480 8 = true := by decide +kernel
/-- Rows 165488 to 165495. -/
theorem rows078 : run test 165488 8 = true := by decide +kernel
/-- Rows 165496 to 165503. -/
theorem rows079 : run test 165496 8 = true := by decide +kernel
/-- Rows 165504 to 165511. -/
theorem rows080 : run test 165504 8 = true := by decide +kernel
/-- Rows 165512 to 165519. -/
theorem rows081 : run test 165512 8 = true := by decide +kernel
/-- Rows 165520 to 165527. -/
theorem rows082 : run test 165520 8 = true := by decide +kernel
/-- Rows 165528 to 165535. -/
theorem rows083 : run test 165528 8 = true := by decide +kernel
/-- Rows 165536 to 165543. -/
theorem rows084 : run test 165536 8 = true := by decide +kernel
/-- Rows 165544 to 165551. -/
theorem rows085 : run test 165544 8 = true := by decide +kernel
/-- Rows 165552 to 165559. -/
theorem rows086 : run test 165552 8 = true := by decide +kernel
/-- Rows 165560 to 165567. -/
theorem rows087 : run test 165560 8 = true := by decide +kernel
/-- Rows 165568 to 165575. -/
theorem rows088 : run test 165568 8 = true := by decide +kernel
/-- Rows 165576 to 165583. -/
theorem rows089 : run test 165576 8 = true := by decide +kernel
/-- Rows 165584 to 165591. -/
theorem rows090 : run test 165584 8 = true := by decide +kernel
/-- Rows 165592 to 165599. -/
theorem rows091 : run test 165592 8 = true := by decide +kernel
/-- Rows 165600 to 165607. -/
theorem rows092 : run test 165600 8 = true := by decide +kernel
/-- Rows 165608 to 165615. -/
theorem rows093 : run test 165608 8 = true := by decide +kernel
/-- Rows 165616 to 165623. -/
theorem rows094 : run test 165616 8 = true := by decide +kernel
/-- Rows 165624 to 165631. -/
theorem rows095 : run test 165624 8 = true := by decide +kernel
/-- Rows 165632 to 165639. -/
theorem rows096 : run test 165632 8 = true := by decide +kernel
/-- Rows 165640 to 165647. -/
theorem rows097 : run test 165640 8 = true := by decide +kernel
/-- Rows 165648 to 165655. -/
theorem rows098 : run test 165648 8 = true := by decide +kernel
/-- Rows 165656 to 165663. -/
theorem rows099 : run test 165656 8 = true := by decide +kernel
/-- Rows 165664 to 165671. -/
theorem rows100 : run test 165664 8 = true := by decide +kernel
/-- Rows 165672 to 165679. -/
theorem rows101 : run test 165672 8 = true := by decide +kernel
/-- Rows 165680 to 165687. -/
theorem rows102 : run test 165680 8 = true := by decide +kernel
/-- Rows 165688 to 165695. -/
theorem rows103 : run test 165688 8 = true := by decide +kernel
/-- Rows 165696 to 165703. -/
theorem rows104 : run test 165696 8 = true := by decide +kernel
/-- Rows 165704 to 165711. -/
theorem rows105 : run test 165704 8 = true := by decide +kernel
/-- Rows 165712 to 165719. -/
theorem rows106 : run test 165712 8 = true := by decide +kernel
/-- Rows 165720 to 165727. -/
theorem rows107 : run test 165720 8 = true := by decide +kernel
/-- Rows 165728 to 165735. -/
theorem rows108 : run test 165728 8 = true := by decide +kernel
/-- Rows 165736 to 165743. -/
theorem rows109 : run test 165736 8 = true := by decide +kernel
/-- Rows 165744 to 165751. -/
theorem rows110 : run test 165744 8 = true := by decide +kernel
/-- Rows 165752 to 165759. -/
theorem rows111 : run test 165752 8 = true := by decide +kernel
/-- Rows 165760 to 165767. -/
theorem rows112 : run test 165760 8 = true := by decide +kernel
/-- Rows 165768 to 165775. -/
theorem rows113 : run test 165768 8 = true := by decide +kernel
/-- Rows 165776 to 165783. -/
theorem rows114 : run test 165776 8 = true := by decide +kernel
/-- Rows 165784 to 165791. -/
theorem rows115 : run test 165784 8 = true := by decide +kernel
/-- Rows 165792 to 165799. -/
theorem rows116 : run test 165792 8 = true := by decide +kernel
/-- Rows 165800 to 165807. -/
theorem rows117 : run test 165800 8 = true := by decide +kernel
/-- Rows 165808 to 165815. -/
theorem rows118 : run test 165808 8 = true := by decide +kernel
/-- Rows 165816 to 165823. -/
theorem rows119 : run test 165816 8 = true := by decide +kernel
/-- Rows 165824 to 165831. -/
theorem rows120 : run test 165824 8 = true := by decide +kernel
/-- Rows 165832 to 165839. -/
theorem rows121 : run test 165832 8 = true := by decide +kernel
/-- Rows 165840 to 165847. -/
theorem rows122 : run test 165840 8 = true := by decide +kernel
/-- Rows 165848 to 165855. -/
theorem rows123 : run test 165848 8 = true := by decide +kernel
/-- Rows 165856 to 165863. -/
theorem rows124 : run test 165856 8 = true := by decide +kernel
/-- Rows 165864 to 165871. -/
theorem rows125 : run test 165864 8 = true := by decide +kernel
/-- Rows 165872 to 165879. -/
theorem rows126 : run test 165872 8 = true := by decide +kernel
/-- Rows 165880 to 165887. -/
theorem rows127 : run test 165880 8 = true := by decide +kernel

/-- Rows 164864 to 164991 pass. -/
theorem upto0016 : Upto test 164864 128 :=
  Upto.nil (p := test) (a := 164864) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 164864 to 165119 pass. -/
theorem upto0032 : Upto test 164864 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 164864 to 165247 pass. -/
theorem upto0048 : Upto test 164864 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 164864 to 165375 pass. -/
theorem upto0064 : Upto test 164864 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 164864 to 165503 pass. -/
theorem upto0080 : Upto test 164864 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 164864 to 165631 pass. -/
theorem upto0096 : Upto test 164864 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 164864 to 165759 pass. -/
theorem upto0112 : Upto test 164864 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 164864 to 165887 pass. -/
theorem rows : Upto test 164864 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part161
