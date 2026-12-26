import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part198

/-! Rows 359424 to 360447 of the row test, window 351 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part351` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part351
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[678,679,680,681,682,683,684,685,690,691,692,693,694,695,697,698,699,
    700,701,702,704,705,706,707,708,710,711,1401,1402,1403,1404,1405,1406,1407],[351],[84,85,86,87,88,175,176],[9281,
    9283,9285,9286,9288,9289,9290,9292,9293,9294,9295,9298,9299,9300,9301,9302,9303,9304,9305,9307,9308,9309,9310,
    9311,9312,9314,9316,9320,9321,9322,9323,9324,9325,9327,9329,9389,9390,9392,9393,9394,9395,9396,9397,9399,9400,
    9401,9402,9403,9404,9405,9406,9407,9408,9409,9411,9412,9414,9415,9416,9417,9418,9419,9421,9422,9423,9424,9425,
    9426,9427,9428,9429,9430,9431,9433,9434,9436,9437,9438,9439,9440,9441,9442,9443,9444,9445,9446,9447,9448,9449,
    9450,9451,9453,9454,9455,9456,9457,9458,9460,9461,9462,9463,9464,9465,9466,9467,9468,9470,9471,9472,9473,9474,
    9475,9476,9477,9478,9479,9480,9481,9482,9483,9484,9485,9486,9487,9488,9490,9491,9492,9493,9494,9495,9502,9503,
    9504,9505,9506,9507,9508,9509,9510,9511,9512,9514,9517,9518,9520,9521,9522,9523,9525,9526,9527,9528,9529,9530,
    9531,9532,9533,9534,9535,9536,9537,9538,9539,9540,9542,9543,9544,9545,9547,9549,9550,9551,9552,9553,9554,9555,
    9556,9557,9558,9559,9561,9562,9564,9565,9566,9567,9568,9569,9570,9571,9572,9573,9574,9575,9576,9579,9580,9581,
    9582,9583,9584,9585,9586,9587,9588,9589,9590,9591,9592,9593,9594,9595,9596,9598,9599,9600,9601,9602,9603,9604,
    9611,9612,9613,9614,9615,9616,9617,9618,9619,9621,9622,9623,9626,9627,9628,9629,9631,9632,9633,9634,9636,9637,
    9638,9639,9640,9641,9642,9643,9644,9645,9646,9648,9649,9650,9651,9653,9654,9655,9656,9657,9658,9659,9660,9661,
    9662,9663,9665,9666,9668,9669,9670,9671,9672,9673,9674,9675,9676,9677,9678,9679,9680,9681,9682,9683,9685,9686,
    9687,9688,9689,9690,9698,9700,9701,9702,9703,9704,9705,9706,9709,9710,9713,9714,9715,9716,15450,15451,15452,15453,
    15454,15455,15456,15457,15462,15463,15464,15465,15466,15467,15468,15469,15470,15471,15472,15473,15474,15475,15476,
    15477,15478,15479,15480,15481,15482,15483,15484,15485],[84,85,86,87,88,175,176],[621,622,623,624,625,626,647,648,
    651,652,654,656,658,659,660,661,663,665,667,669,670,671,672,674,676,678,679,680,681,1120],[88,89,90,91],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 699 (.fork 690 (.fork 682 (.fork 680 (.fork 679 (.fork 678 (.one 678 Edges.chunk00678)
    (.one 679 Edges.chunk00679)) (.one 680 Edges.chunk00680)) (.fork 681 (.one 681 Edges.chunk00681) (.one 682
    Edges.chunk00682))) (.fork 684 (.fork 683 (.one 683 Edges.chunk00683) (.one 684 Edges.chunk00684)) (.fork 685
    (.one 685 Edges.chunk00685) (.one 690 Edges.chunk00690)))) (.fork 694 (.fork 692 (.fork 691 (.one 691
    Edges.chunk00691) (.one 692 Edges.chunk00692)) (.fork 693 (.one 693 Edges.chunk00693) (.one 694
    Edges.chunk00694))) (.fork 697 (.fork 695 (.one 695 Edges.chunk00695) (.one 697 Edges.chunk00697)) (.fork 698
    (.one 698 Edges.chunk00698) (.one 699 Edges.chunk00699))))) (.fork 710 (.fork 705 (.fork 702 (.fork 701
    (.fork 700 (.one 700 Edges.chunk00700) (.one 701 Edges.chunk00701)) (.one 702 Edges.chunk00702)) (.fork 704
    (.one 704 Edges.chunk00704) (.one 705 Edges.chunk00705))) (.fork 707 (.fork 706 (.one 706 Edges.chunk00706)
    (.one 707 Edges.chunk00707)) (.fork 708 (.one 708 Edges.chunk00708) (.one 710 Edges.chunk00710)))) (.fork 1403
    (.fork 1401 (.fork 711 (.one 711 Edges.chunk00711) (.one 1401 Edges.chunk01401)) (.fork 1402 (.one 1402
    Edges.chunk01402) (.one 1403 Edges.chunk01403))) (.fork 1405 (.fork 1404 (.one 1404 Edges.chunk01404) (.one 1405
    Edges.chunk01405)) (.fork 1406 (.one 1406 Edges.chunk01406) (.one 1407 Edges.chunk01407))))))
  gauge := ChunkTree.get (.one 351 Gauges.chunk00351)
  start := ChunkTree.get (.fork 87 (.fork 85 (.fork 84 (.one 84 OutputStarts.chunk00084) (.one 85
    OutputStarts.chunk00085)) (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 87 OutputStarts.chunk00087)))
    (.fork 175 (.fork 88 (.one 88 OutputStarts.chunk00088) (.one 175 OutputStarts.chunk00175)) (.one 176
    OutputStarts.chunk00176)))
  out := ChunkTree.get (.fork 9545 (.fork 9445 (.fork 9397 (.fork 9309 (.fork 9295 (.fork 9289 (.fork 9285
    (.fork 9283 (.fork 9281 (.one 9281 Outputs.chunk09281) (.one 9283 Outputs.chunk09283)) (.one 9285
    Outputs.chunk09285)) (.fork 9288 (.fork 9286 (.one 9286 Outputs.chunk09286) (.one 9288 Outputs.chunk09288))
    (.one 9289 Outputs.chunk09289))) (.fork 9293 (.fork 9292 (.fork 9290 (.one 9290 Outputs.chunk09290) (.one 9292
    Outputs.chunk09292)) (.one 9293 Outputs.chunk09293)) (.fork 9294 (.one 9294 Outputs.chunk09294) (.one 9295
    Outputs.chunk09295)))) (.fork 9303 (.fork 9300 (.fork 9299 (.fork 9298 (.one 9298 Outputs.chunk09298) (.one 9299
    Outputs.chunk09299)) (.one 9300 Outputs.chunk09300)) (.fork 9302 (.fork 9301 (.one 9301 Outputs.chunk09301)
    (.one 9302 Outputs.chunk09302)) (.one 9303 Outputs.chunk09303))) (.fork 9307 (.fork 9305 (.fork 9304 (.one 9304
    Outputs.chunk09304) (.one 9305 Outputs.chunk09305)) (.one 9307 Outputs.chunk09307)) (.fork 9308 (.one 9308
    Outputs.chunk09308) (.one 9309 Outputs.chunk09309))))) (.fork 9325 (.fork 9320 (.fork 9312 (.fork 9311
    (.fork 9310 (.one 9310 Outputs.chunk09310) (.one 9311 Outputs.chunk09311)) (.one 9312 Outputs.chunk09312))
    (.fork 9316 (.fork 9314 (.one 9314 Outputs.chunk09314) (.one 9316 Outputs.chunk09316)) (.one 9320
    Outputs.chunk09320))) (.fork 9323 (.fork 9322 (.fork 9321 (.one 9321 Outputs.chunk09321) (.one 9322
    Outputs.chunk09322)) (.one 9323 Outputs.chunk09323)) (.fork 9324 (.one 9324 Outputs.chunk09324) (.one 9325
    Outputs.chunk09325)))) (.fork 9392 (.fork 9389 (.fork 9329 (.fork 9327 (.one 9327 Outputs.chunk09327) (.one 9329
    Outputs.chunk09329)) (.one 9389 Outputs.chunk09389)) (.fork 9390 (.one 9390 Outputs.chunk09390) (.one 9392
    Outputs.chunk09392))) (.fork 9395 (.fork 9394 (.fork 9393 (.one 9393 Outputs.chunk09393) (.one 9394
    Outputs.chunk09394)) (.one 9395 Outputs.chunk09395)) (.fork 9396 (.one 9396 Outputs.chunk09396) (.one 9397
    Outputs.chunk09397)))))) (.fork 9422 (.fork 9409 (.fork 9404 (.fork 9401 (.fork 9400 (.fork 9399 (.one 9399
    Outputs.chunk09399) (.one 9400 Outputs.chunk09400)) (.one 9401 Outputs.chunk09401)) (.fork 9403 (.fork 9402
    (.one 9402 Outputs.chunk09402) (.one 9403 Outputs.chunk09403)) (.one 9404 Outputs.chunk09404))) (.fork 9407
    (.fork 9406 (.fork 9405 (.one 9405 Outputs.chunk09405) (.one 9406 Outputs.chunk09406)) (.one 9407
    Outputs.chunk09407)) (.fork 9408 (.one 9408 Outputs.chunk09408) (.one 9409 Outputs.chunk09409)))) (.fork 9416
    (.fork 9414 (.fork 9412 (.fork 9411 (.one 9411 Outputs.chunk09411) (.one 9412 Outputs.chunk09412)) (.one 9414
    Outputs.chunk09414)) (.fork 9415 (.one 9415 Outputs.chunk09415) (.one 9416 Outputs.chunk09416))) (.fork 9419
    (.fork 9418 (.fork 9417 (.one 9417 Outputs.chunk09417) (.one 9418 Outputs.chunk09418)) (.one 9419
    Outputs.chunk09419)) (.fork 9421 (.one 9421 Outputs.chunk09421) (.one 9422 Outputs.chunk09422))))) (.fork 9434
    (.fork 9428 (.fork 9425 (.fork 9424 (.fork 9423 (.one 9423 Outputs.chunk09423) (.one 9424 Outputs.chunk09424))
    (.one 9425 Outputs.chunk09425)) (.fork 9427 (.fork 9426 (.one 9426 Outputs.chunk09426) (.one 9427
    Outputs.chunk09427)) (.one 9428 Outputs.chunk09428))) (.fork 9431 (.fork 9430 (.fork 9429 (.one 9429
    Outputs.chunk09429) (.one 9430 Outputs.chunk09430)) (.one 9431 Outputs.chunk09431)) (.fork 9433 (.one 9433
    Outputs.chunk09433) (.one 9434 Outputs.chunk09434)))) (.fork 9440 (.fork 9438 (.fork 9437 (.fork 9436 (.one 9436
    Outputs.chunk09436) (.one 9437 Outputs.chunk09437)) (.one 9438 Outputs.chunk09438)) (.fork 9439 (.one 9439
    Outputs.chunk09439) (.one 9440 Outputs.chunk09440))) (.fork 9443 (.fork 9442 (.fork 9441 (.one 9441
    Outputs.chunk09441) (.one 9442 Outputs.chunk09442)) (.one 9443 Outputs.chunk09443)) (.fork 9444 (.one 9444
    Outputs.chunk09444) (.one 9445 Outputs.chunk09445))))))) (.fork 9491 (.fork 9468 (.fork 9457 (.fork 9451
    (.fork 9448 (.fork 9447 (.fork 9446 (.one 9446 Outputs.chunk09446) (.one 9447 Outputs.chunk09447)) (.one 9448
    Outputs.chunk09448)) (.fork 9450 (.fork 9449 (.one 9449 Outputs.chunk09449) (.one 9450 Outputs.chunk09450))
    (.one 9451 Outputs.chunk09451))) (.fork 9455 (.fork 9454 (.fork 9453 (.one 9453 Outputs.chunk09453) (.one 9454
    Outputs.chunk09454)) (.one 9455 Outputs.chunk09455)) (.fork 9456 (.one 9456 Outputs.chunk09456) (.one 9457
    Outputs.chunk09457)))) (.fork 9463 (.fork 9461 (.fork 9460 (.fork 9458 (.one 9458 Outputs.chunk09458) (.one 9460
    Outputs.chunk09460)) (.one 9461 Outputs.chunk09461)) (.fork 9462 (.one 9462 Outputs.chunk09462) (.one 9463
    Outputs.chunk09463))) (.fork 9466 (.fork 9465 (.fork 9464 (.one 9464 Outputs.chunk09464) (.one 9465
    Outputs.chunk09465)) (.one 9466 Outputs.chunk09466)) (.fork 9467 (.one 9467 Outputs.chunk09467) (.one 9468
    Outputs.chunk09468))))) (.fork 9480 (.fork 9475 (.fork 9472 (.fork 9471 (.fork 9470 (.one 9470
    Outputs.chunk09470) (.one 9471 Outputs.chunk09471)) (.one 9472 Outputs.chunk09472)) (.fork 9474 (.fork 9473
    (.one 9473 Outputs.chunk09473) (.one 9474 Outputs.chunk09474)) (.one 9475 Outputs.chunk09475))) (.fork 9478
    (.fork 9477 (.fork 9476 (.one 9476 Outputs.chunk09476) (.one 9477 Outputs.chunk09477)) (.one 9478
    Outputs.chunk09478)) (.fork 9479 (.one 9479 Outputs.chunk09479) (.one 9480 Outputs.chunk09480)))) (.fork 9485
    (.fork 9483 (.fork 9482 (.fork 9481 (.one 9481 Outputs.chunk09481) (.one 9482 Outputs.chunk09482)) (.one 9483
    Outputs.chunk09483)) (.fork 9484 (.one 9484 Outputs.chunk09484) (.one 9485 Outputs.chunk09485))) (.fork 9488
    (.fork 9487 (.fork 9486 (.one 9486 Outputs.chunk09486) (.one 9487 Outputs.chunk09487)) (.one 9488
    Outputs.chunk09488)) (.fork 9490 (.one 9490 Outputs.chunk09490) (.one 9491 Outputs.chunk09491)))))) (.fork 9522
    (.fork 9508 (.fork 9503 (.fork 9494 (.fork 9493 (.fork 9492 (.one 9492 Outputs.chunk09492) (.one 9493
    Outputs.chunk09493)) (.one 9494 Outputs.chunk09494)) (.fork 9502 (.fork 9495 (.one 9495 Outputs.chunk09495)
    (.one 9502 Outputs.chunk09502)) (.one 9503 Outputs.chunk09503))) (.fork 9506 (.fork 9505 (.fork 9504 (.one 9504
    Outputs.chunk09504) (.one 9505 Outputs.chunk09505)) (.one 9506 Outputs.chunk09506)) (.fork 9507 (.one 9507
    Outputs.chunk09507) (.one 9508 Outputs.chunk09508)))) (.fork 9514 (.fork 9511 (.fork 9510 (.fork 9509 (.one 9509
    Outputs.chunk09509) (.one 9510 Outputs.chunk09510)) (.one 9511 Outputs.chunk09511)) (.fork 9512 (.one 9512
    Outputs.chunk09512) (.one 9514 Outputs.chunk09514))) (.fork 9520 (.fork 9518 (.fork 9517 (.one 9517
    Outputs.chunk09517) (.one 9518 Outputs.chunk09518)) (.one 9520 Outputs.chunk09520)) (.fork 9521 (.one 9521
    Outputs.chunk09521) (.one 9522 Outputs.chunk09522))))) (.fork 9534 (.fork 9529 (.fork 9526 (.fork 9525
    (.fork 9523 (.one 9523 Outputs.chunk09523) (.one 9525 Outputs.chunk09525)) (.one 9526 Outputs.chunk09526))
    (.fork 9528 (.fork 9527 (.one 9527 Outputs.chunk09527) (.one 9528 Outputs.chunk09528)) (.one 9529
    Outputs.chunk09529))) (.fork 9532 (.fork 9531 (.fork 9530 (.one 9530 Outputs.chunk09530) (.one 9531
    Outputs.chunk09531)) (.one 9532 Outputs.chunk09532)) (.fork 9533 (.one 9533 Outputs.chunk09533) (.one 9534
    Outputs.chunk09534)))) (.fork 9539 (.fork 9537 (.fork 9536 (.fork 9535 (.one 9535 Outputs.chunk09535) (.one 9536
    Outputs.chunk09536)) (.one 9537 Outputs.chunk09537)) (.fork 9538 (.one 9538 Outputs.chunk09538) (.one 9539
    Outputs.chunk09539))) (.fork 9543 (.fork 9542 (.fork 9540 (.one 9540 Outputs.chunk09540) (.one 9542
    Outputs.chunk09542)) (.one 9543 Outputs.chunk09543)) (.fork 9544 (.one 9544 Outputs.chunk09544) (.one 9545
    Outputs.chunk09545)))))))) (.fork 9648 (.fork 9593 (.fork 9570 (.fork 9558 (.fork 9553 (.fork 9550 (.fork 9549
    (.fork 9547 (.one 9547 Outputs.chunk09547) (.one 9549 Outputs.chunk09549)) (.one 9550 Outputs.chunk09550))
    (.fork 9552 (.fork 9551 (.one 9551 Outputs.chunk09551) (.one 9552 Outputs.chunk09552)) (.one 9553
    Outputs.chunk09553))) (.fork 9556 (.fork 9555 (.fork 9554 (.one 9554 Outputs.chunk09554) (.one 9555
    Outputs.chunk09555)) (.one 9556 Outputs.chunk09556)) (.fork 9557 (.one 9557 Outputs.chunk09557) (.one 9558
    Outputs.chunk09558)))) (.fork 9565 (.fork 9562 (.fork 9561 (.fork 9559 (.one 9559 Outputs.chunk09559) (.one 9561
    Outputs.chunk09561)) (.one 9562 Outputs.chunk09562)) (.fork 9564 (.one 9564 Outputs.chunk09564) (.one 9565
    Outputs.chunk09565))) (.fork 9568 (.fork 9567 (.fork 9566 (.one 9566 Outputs.chunk09566) (.one 9567
    Outputs.chunk09567)) (.one 9568 Outputs.chunk09568)) (.fork 9569 (.one 9569 Outputs.chunk09569) (.one 9570
    Outputs.chunk09570))))) (.fork 9583 (.fork 9576 (.fork 9573 (.fork 9572 (.fork 9571 (.one 9571
    Outputs.chunk09571) (.one 9572 Outputs.chunk09572)) (.one 9573 Outputs.chunk09573)) (.fork 9575 (.fork 9574
    (.one 9574 Outputs.chunk09574) (.one 9575 Outputs.chunk09575)) (.one 9576 Outputs.chunk09576))) (.fork 9581
    (.fork 9580 (.fork 9579 (.one 9579 Outputs.chunk09579) (.one 9580 Outputs.chunk09580)) (.one 9581
    Outputs.chunk09581)) (.fork 9582 (.one 9582 Outputs.chunk09582) (.one 9583 Outputs.chunk09583)))) (.fork 9588
    (.fork 9586 (.fork 9585 (.fork 9584 (.one 9584 Outputs.chunk09584) (.one 9585 Outputs.chunk09585)) (.one 9586
    Outputs.chunk09586)) (.fork 9587 (.one 9587 Outputs.chunk09587) (.one 9588 Outputs.chunk09588))) (.fork 9591
    (.fork 9590 (.fork 9589 (.one 9589 Outputs.chunk09589) (.one 9590 Outputs.chunk09590)) (.one 9591
    Outputs.chunk09591)) (.fork 9592 (.one 9592 Outputs.chunk09592) (.one 9593 Outputs.chunk09593)))))) (.fork 9622
    (.fork 9611 (.fork 9600 (.fork 9596 (.fork 9595 (.fork 9594 (.one 9594 Outputs.chunk09594) (.one 9595
    Outputs.chunk09595)) (.one 9596 Outputs.chunk09596)) (.fork 9599 (.fork 9598 (.one 9598 Outputs.chunk09598)
    (.one 9599 Outputs.chunk09599)) (.one 9600 Outputs.chunk09600))) (.fork 9603 (.fork 9602 (.fork 9601 (.one 9601
    Outputs.chunk09601) (.one 9602 Outputs.chunk09602)) (.one 9603 Outputs.chunk09603)) (.fork 9604 (.one 9604
    Outputs.chunk09604) (.one 9611 Outputs.chunk09611)))) (.fork 9616 (.fork 9614 (.fork 9613 (.fork 9612 (.one 9612
    Outputs.chunk09612) (.one 9613 Outputs.chunk09613)) (.one 9614 Outputs.chunk09614)) (.fork 9615 (.one 9615
    Outputs.chunk09615) (.one 9616 Outputs.chunk09616))) (.fork 9619 (.fork 9618 (.fork 9617 (.one 9617
    Outputs.chunk09617) (.one 9618 Outputs.chunk09618)) (.one 9619 Outputs.chunk09619)) (.fork 9621 (.one 9621
    Outputs.chunk09621) (.one 9622 Outputs.chunk09622))))) (.fork 9637 (.fork 9631 (.fork 9627 (.fork 9626
    (.fork 9623 (.one 9623 Outputs.chunk09623) (.one 9626 Outputs.chunk09626)) (.one 9627 Outputs.chunk09627))
    (.fork 9629 (.fork 9628 (.one 9628 Outputs.chunk09628) (.one 9629 Outputs.chunk09629)) (.one 9631
    Outputs.chunk09631))) (.fork 9634 (.fork 9633 (.fork 9632 (.one 9632 Outputs.chunk09632) (.one 9633
    Outputs.chunk09633)) (.one 9634 Outputs.chunk09634)) (.fork 9636 (.one 9636 Outputs.chunk09636) (.one 9637
    Outputs.chunk09637)))) (.fork 9642 (.fork 9640 (.fork 9639 (.fork 9638 (.one 9638 Outputs.chunk09638) (.one 9639
    Outputs.chunk09639)) (.one 9640 Outputs.chunk09640)) (.fork 9641 (.one 9641 Outputs.chunk09641) (.one 9642
    Outputs.chunk09642))) (.fork 9645 (.fork 9644 (.fork 9643 (.one 9643 Outputs.chunk09643) (.one 9644
    Outputs.chunk09644)) (.one 9645 Outputs.chunk09645)) (.fork 9646 (.one 9646 Outputs.chunk09646) (.one 9648
    Outputs.chunk09648))))))) (.fork 9702 (.fork 9672 (.fork 9660 (.fork 9655 (.fork 9651 (.fork 9650 (.fork 9649
    (.one 9649 Outputs.chunk09649) (.one 9650 Outputs.chunk09650)) (.one 9651 Outputs.chunk09651)) (.fork 9654
    (.fork 9653 (.one 9653 Outputs.chunk09653) (.one 9654 Outputs.chunk09654)) (.one 9655 Outputs.chunk09655)))
    (.fork 9658 (.fork 9657 (.fork 9656 (.one 9656 Outputs.chunk09656) (.one 9657 Outputs.chunk09657)) (.one 9658
    Outputs.chunk09658)) (.fork 9659 (.one 9659 Outputs.chunk09659) (.one 9660 Outputs.chunk09660)))) (.fork 9666
    (.fork 9663 (.fork 9662 (.fork 9661 (.one 9661 Outputs.chunk09661) (.one 9662 Outputs.chunk09662)) (.one 9663
    Outputs.chunk09663)) (.fork 9665 (.one 9665 Outputs.chunk09665) (.one 9666 Outputs.chunk09666))) (.fork 9670
    (.fork 9669 (.fork 9668 (.one 9668 Outputs.chunk09668) (.one 9669 Outputs.chunk09669)) (.one 9670
    Outputs.chunk09670)) (.fork 9671 (.one 9671 Outputs.chunk09671) (.one 9672 Outputs.chunk09672))))) (.fork 9683
    (.fork 9678 (.fork 9675 (.fork 9674 (.fork 9673 (.one 9673 Outputs.chunk09673) (.one 9674 Outputs.chunk09674))
    (.one 9675 Outputs.chunk09675)) (.fork 9677 (.fork 9676 (.one 9676 Outputs.chunk09676) (.one 9677
    Outputs.chunk09677)) (.one 9678 Outputs.chunk09678))) (.fork 9681 (.fork 9680 (.fork 9679 (.one 9679
    Outputs.chunk09679) (.one 9680 Outputs.chunk09680)) (.one 9681 Outputs.chunk09681)) (.fork 9682 (.one 9682
    Outputs.chunk09682) (.one 9683 Outputs.chunk09683)))) (.fork 9689 (.fork 9687 (.fork 9686 (.fork 9685 (.one 9685
    Outputs.chunk09685) (.one 9686 Outputs.chunk09686)) (.one 9687 Outputs.chunk09687)) (.fork 9688 (.one 9688
    Outputs.chunk09688) (.one 9689 Outputs.chunk09689))) (.fork 9700 (.fork 9698 (.fork 9690 (.one 9690
    Outputs.chunk09690) (.one 9698 Outputs.chunk09698)) (.one 9700 Outputs.chunk09700)) (.fork 9701 (.one 9701
    Outputs.chunk09701) (.one 9702 Outputs.chunk09702)))))) (.fork 15464 (.fork 15450 (.fork 9710 (.fork 9705
    (.fork 9704 (.fork 9703 (.one 9703 Outputs.chunk09703) (.one 9704 Outputs.chunk09704)) (.one 9705
    Outputs.chunk09705)) (.fork 9709 (.fork 9706 (.one 9706 Outputs.chunk09706) (.one 9709 Outputs.chunk09709))
    (.one 9710 Outputs.chunk09710))) (.fork 9715 (.fork 9714 (.fork 9713 (.one 9713 Outputs.chunk09713) (.one 9714
    Outputs.chunk09714)) (.one 9715 Outputs.chunk09715)) (.fork 9716 (.one 9716 Outputs.chunk09716) (.one 15450
    Outputs.chunk15450)))) (.fork 15455 (.fork 15453 (.fork 15452 (.fork 15451 (.one 15451 Outputs.chunk15451)
    (.one 15452 Outputs.chunk15452)) (.one 15453 Outputs.chunk15453)) (.fork 15454 (.one 15454 Outputs.chunk15454)
    (.one 15455 Outputs.chunk15455))) (.fork 15462 (.fork 15457 (.fork 15456 (.one 15456 Outputs.chunk15456)
    (.one 15457 Outputs.chunk15457)) (.one 15462 Outputs.chunk15462)) (.fork 15463 (.one 15463 Outputs.chunk15463)
    (.one 15464 Outputs.chunk15464))))) (.fork 15475 (.fork 15470 (.fork 15467 (.fork 15466 (.fork 15465 (.one 15465
    Outputs.chunk15465) (.one 15466 Outputs.chunk15466)) (.one 15467 Outputs.chunk15467)) (.fork 15469 (.fork 15468
    (.one 15468 Outputs.chunk15468) (.one 15469 Outputs.chunk15469)) (.one 15470 Outputs.chunk15470))) (.fork 15473
    (.fork 15472 (.fork 15471 (.one 15471 Outputs.chunk15471) (.one 15472 Outputs.chunk15472)) (.one 15473
    Outputs.chunk15473)) (.fork 15474 (.one 15474 Outputs.chunk15474) (.one 15475 Outputs.chunk15475)))) (.fork 15480
    (.fork 15478 (.fork 15477 (.fork 15476 (.one 15476 Outputs.chunk15476) (.one 15477 Outputs.chunk15477))
    (.one 15478 Outputs.chunk15478)) (.fork 15479 (.one 15479 Outputs.chunk15479) (.one 15480 Outputs.chunk15480)))
    (.fork 15483 (.fork 15482 (.fork 15481 (.one 15481 Outputs.chunk15481) (.one 15482 Outputs.chunk15482))
    (.one 15483 Outputs.chunk15483)) (.fork 15484 (.one 15484 Outputs.chunk15484) (.one 15485
    Outputs.chunk15485)))))))))
  cstart := ChunkTree.get (.fork 87 (.fork 85 (.fork 84 (.one 84 CopyStarts.chunk00084) (.one 85
    CopyStarts.chunk00085)) (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 87 CopyStarts.chunk00087))) (.fork 175
    (.fork 88 (.one 88 CopyStarts.chunk00088) (.one 175 CopyStarts.chunk00175)) (.one 176 CopyStarts.chunk00176)))
  copy := ChunkTree.get (.fork 660 (.fork 648 (.fork 624 (.fork 622 (.fork 621 (.one 621 Copies.chunk00621) (.one 622
    Copies.chunk00622)) (.fork 623 (.one 623 Copies.chunk00623) (.one 624 Copies.chunk00624))) (.fork 626 (.fork 625
    (.one 625 Copies.chunk00625) (.one 626 Copies.chunk00626)) (.fork 647 (.one 647 Copies.chunk00647) (.one 648
    Copies.chunk00648)))) (.fork 656 (.fork 652 (.fork 651 (.one 651 Copies.chunk00651) (.one 652 Copies.chunk00652))
    (.fork 654 (.one 654 Copies.chunk00654) (.one 656 Copies.chunk00656))) (.fork 659 (.fork 658 (.one 658
    Copies.chunk00658) (.one 659 Copies.chunk00659)) (.one 660 Copies.chunk00660)))) (.fork 672 (.fork 667 (.fork 663
    (.fork 661 (.one 661 Copies.chunk00661) (.one 663 Copies.chunk00663)) (.fork 665 (.one 665 Copies.chunk00665)
    (.one 667 Copies.chunk00667))) (.fork 670 (.fork 669 (.one 669 Copies.chunk00669) (.one 670 Copies.chunk00670))
    (.fork 671 (.one 671 Copies.chunk00671) (.one 672 Copies.chunk00672)))) (.fork 679 (.fork 676 (.fork 674
    (.one 674 Copies.chunk00674) (.one 676 Copies.chunk00676)) (.fork 678 (.one 678 Copies.chunk00678) (.one 679
    Copies.chunk00679))) (.fork 681 (.fork 680 (.one 680 Copies.chunk00680) (.one 681 Copies.chunk00681)) (.one 1120
    Copies.chunk01120)))))
  label := ChunkTree.get (.fork 89 (.fork 88 (.one 88 Labels.chunk00088) (.one 89 Labels.chunk00089)) (.fork 90
    (.one 90 Labels.chunk00090) (.one 91 Labels.chunk00091)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 359424 to 359431. -/
theorem rows000 : run test 359424 8 = true := by decide +kernel
/-- Rows 359432 to 359439. -/
theorem rows001 : run test 359432 8 = true := by decide +kernel
/-- Rows 359440 to 359447. -/
theorem rows002 : run test 359440 8 = true := by decide +kernel
/-- Rows 359448 to 359455. -/
theorem rows003 : run test 359448 8 = true := by decide +kernel
/-- Rows 359456 to 359463. -/
theorem rows004 : run test 359456 8 = true := by decide +kernel
/-- Rows 359464 to 359471. -/
theorem rows005 : run test 359464 8 = true := by decide +kernel
/-- Rows 359472 to 359479. -/
theorem rows006 : run test 359472 8 = true := by decide +kernel
/-- Rows 359480 to 359487. -/
theorem rows007 : run test 359480 8 = true := by decide +kernel
/-- Rows 359488 to 359495. -/
theorem rows008 : run test 359488 8 = true := by decide +kernel
/-- Rows 359496 to 359503. -/
theorem rows009 : run test 359496 8 = true := by decide +kernel
/-- Rows 359504 to 359511. -/
theorem rows010 : run test 359504 8 = true := by decide +kernel
/-- Rows 359512 to 359519. -/
theorem rows011 : run test 359512 8 = true := by decide +kernel
/-- Rows 359520 to 359527. -/
theorem rows012 : run test 359520 8 = true := by decide +kernel
/-- Rows 359528 to 359535. -/
theorem rows013 : run test 359528 8 = true := by decide +kernel
/-- Rows 359536 to 359543. -/
theorem rows014 : run test 359536 8 = true := by decide +kernel
/-- Rows 359544 to 359551. -/
theorem rows015 : run test 359544 8 = true := by decide +kernel
/-- Rows 359552 to 359559. -/
theorem rows016 : run test 359552 8 = true := by decide +kernel
/-- Rows 359560 to 359567. -/
theorem rows017 : run test 359560 8 = true := by decide +kernel
/-- Rows 359568 to 359575. -/
theorem rows018 : run test 359568 8 = true := by decide +kernel
/-- Rows 359576 to 359583. -/
theorem rows019 : run test 359576 8 = true := by decide +kernel
/-- Rows 359584 to 359591. -/
theorem rows020 : run test 359584 8 = true := by decide +kernel
/-- Rows 359592 to 359599. -/
theorem rows021 : run test 359592 8 = true := by decide +kernel
/-- Rows 359600 to 359607. -/
theorem rows022 : run test 359600 8 = true := by decide +kernel
/-- Rows 359608 to 359615. -/
theorem rows023 : run test 359608 8 = true := by decide +kernel
/-- Rows 359616 to 359623. -/
theorem rows024 : run test 359616 8 = true := by decide +kernel
/-- Rows 359624 to 359631. -/
theorem rows025 : run test 359624 8 = true := by decide +kernel
/-- Rows 359632 to 359639. -/
theorem rows026 : run test 359632 8 = true := by decide +kernel
/-- Rows 359640 to 359647. -/
theorem rows027 : run test 359640 8 = true := by decide +kernel
/-- Rows 359648 to 359655. -/
theorem rows028 : run test 359648 8 = true := by decide +kernel
/-- Rows 359656 to 359663. -/
theorem rows029 : run test 359656 8 = true := by decide +kernel
/-- Rows 359664 to 359671. -/
theorem rows030 : run test 359664 8 = true := by decide +kernel
/-- Rows 359672 to 359679. -/
theorem rows031 : run test 359672 8 = true := by decide +kernel
/-- Rows 359680 to 359687. -/
theorem rows032 : run test 359680 8 = true := by decide +kernel
/-- Rows 359688 to 359695. -/
theorem rows033 : run test 359688 8 = true := by decide +kernel
/-- Rows 359696 to 359703. -/
theorem rows034 : run test 359696 8 = true := by decide +kernel
/-- Rows 359704 to 359711. -/
theorem rows035 : run test 359704 8 = true := by decide +kernel
/-- Rows 359712 to 359719. -/
theorem rows036 : run test 359712 8 = true := by decide +kernel
/-- Rows 359720 to 359727. -/
theorem rows037 : run test 359720 8 = true := by decide +kernel
/-- Rows 359728 to 359735. -/
theorem rows038 : run test 359728 8 = true := by decide +kernel
/-- Rows 359736 to 359743. -/
theorem rows039 : run test 359736 8 = true := by decide +kernel
/-- Rows 359744 to 359751. -/
theorem rows040 : run test 359744 8 = true := by decide +kernel
/-- Rows 359752 to 359759. -/
theorem rows041 : run test 359752 8 = true := by decide +kernel
/-- Rows 359760 to 359767. -/
theorem rows042 : run test 359760 8 = true := by decide +kernel
/-- Rows 359768 to 359775. -/
theorem rows043 : run test 359768 8 = true := by decide +kernel
/-- Rows 359776 to 359783. -/
theorem rows044 : run test 359776 8 = true := by decide +kernel
/-- Rows 359784 to 359791. -/
theorem rows045 : run test 359784 8 = true := by decide +kernel
/-- Rows 359792 to 359799. -/
theorem rows046 : run test 359792 8 = true := by decide +kernel
/-- Rows 359800 to 359807. -/
theorem rows047 : run test 359800 8 = true := by decide +kernel
/-- Rows 359808 to 359815. -/
theorem rows048 : run test 359808 8 = true := by decide +kernel
/-- Rows 359816 to 359823. -/
theorem rows049 : run test 359816 8 = true := by decide +kernel
/-- Rows 359824 to 359831. -/
theorem rows050 : run test 359824 8 = true := by decide +kernel
/-- Rows 359832 to 359839. -/
theorem rows051 : run test 359832 8 = true := by decide +kernel
/-- Rows 359840 to 359847. -/
theorem rows052 : run test 359840 8 = true := by decide +kernel
/-- Rows 359848 to 359855. -/
theorem rows053 : run test 359848 8 = true := by decide +kernel
/-- Rows 359856 to 359863. -/
theorem rows054 : run test 359856 8 = true := by decide +kernel
/-- Rows 359864 to 359871. -/
theorem rows055 : run test 359864 8 = true := by decide +kernel
/-- Rows 359872 to 359879. -/
theorem rows056 : run test 359872 8 = true := by decide +kernel
/-- Rows 359880 to 359887. -/
theorem rows057 : run test 359880 8 = true := by decide +kernel
/-- Rows 359888 to 359895. -/
theorem rows058 : run test 359888 8 = true := by decide +kernel
/-- Rows 359896 to 359903. -/
theorem rows059 : run test 359896 8 = true := by decide +kernel
/-- Rows 359904 to 359911. -/
theorem rows060 : run test 359904 8 = true := by decide +kernel
/-- Rows 359912 to 359919. -/
theorem rows061 : run test 359912 8 = true := by decide +kernel
/-- Rows 359920 to 359927. -/
theorem rows062 : run test 359920 8 = true := by decide +kernel
/-- Rows 359928 to 359935. -/
theorem rows063 : run test 359928 8 = true := by decide +kernel
/-- Rows 359936 to 359943. -/
theorem rows064 : run test 359936 8 = true := by decide +kernel
/-- Rows 359944 to 359951. -/
theorem rows065 : run test 359944 8 = true := by decide +kernel
/-- Rows 359952 to 359959. -/
theorem rows066 : run test 359952 8 = true := by decide +kernel
/-- Rows 359960 to 359967. -/
theorem rows067 : run test 359960 8 = true := by decide +kernel
/-- Rows 359968 to 359975. -/
theorem rows068 : run test 359968 8 = true := by decide +kernel
/-- Rows 359976 to 359983. -/
theorem rows069 : run test 359976 8 = true := by decide +kernel
/-- Rows 359984 to 359991. -/
theorem rows070 : run test 359984 8 = true := by decide +kernel
/-- Rows 359992 to 359999. -/
theorem rows071 : run test 359992 8 = true := by decide +kernel
/-- Rows 360000 to 360007. -/
theorem rows072 : run test 360000 8 = true := by decide +kernel
/-- Rows 360008 to 360015. -/
theorem rows073 : run test 360008 8 = true := by decide +kernel
/-- Rows 360016 to 360023. -/
theorem rows074 : run test 360016 8 = true := by decide +kernel
/-- Rows 360024 to 360031. -/
theorem rows075 : run test 360024 8 = true := by decide +kernel
/-- Rows 360032 to 360039. -/
theorem rows076 : run test 360032 8 = true := by decide +kernel
/-- Rows 360040 to 360047. -/
theorem rows077 : run test 360040 8 = true := by decide +kernel
/-- Rows 360048 to 360055. -/
theorem rows078 : run test 360048 8 = true := by decide +kernel
/-- Rows 360056 to 360063. -/
theorem rows079 : run test 360056 8 = true := by decide +kernel
/-- Rows 360064 to 360071. -/
theorem rows080 : run test 360064 8 = true := by decide +kernel
/-- Rows 360072 to 360079. -/
theorem rows081 : run test 360072 8 = true := by decide +kernel
/-- Rows 360080 to 360087. -/
theorem rows082 : run test 360080 8 = true := by decide +kernel
/-- Rows 360088 to 360095. -/
theorem rows083 : run test 360088 8 = true := by decide +kernel
/-- Rows 360096 to 360103. -/
theorem rows084 : run test 360096 8 = true := by decide +kernel
/-- Rows 360104 to 360111. -/
theorem rows085 : run test 360104 8 = true := by decide +kernel
/-- Rows 360112 to 360119. -/
theorem rows086 : run test 360112 8 = true := by decide +kernel
/-- Rows 360120 to 360127. -/
theorem rows087 : run test 360120 8 = true := by decide +kernel
/-- Rows 360128 to 360135. -/
theorem rows088 : run test 360128 8 = true := by decide +kernel
/-- Rows 360136 to 360143. -/
theorem rows089 : run test 360136 8 = true := by decide +kernel
/-- Rows 360144 to 360151. -/
theorem rows090 : run test 360144 8 = true := by decide +kernel
/-- Rows 360152 to 360159. -/
theorem rows091 : run test 360152 8 = true := by decide +kernel
/-- Rows 360160 to 360167. -/
theorem rows092 : run test 360160 8 = true := by decide +kernel
/-- Rows 360168 to 360175. -/
theorem rows093 : run test 360168 8 = true := by decide +kernel
/-- Rows 360176 to 360183. -/
theorem rows094 : run test 360176 8 = true := by decide +kernel
/-- Rows 360184 to 360191. -/
theorem rows095 : run test 360184 8 = true := by decide +kernel
/-- Rows 360192 to 360199. -/
theorem rows096 : run test 360192 8 = true := by decide +kernel
/-- Rows 360200 to 360207. -/
theorem rows097 : run test 360200 8 = true := by decide +kernel
/-- Rows 360208 to 360215. -/
theorem rows098 : run test 360208 8 = true := by decide +kernel
/-- Rows 360216 to 360223. -/
theorem rows099 : run test 360216 8 = true := by decide +kernel
/-- Rows 360224 to 360231. -/
theorem rows100 : run test 360224 8 = true := by decide +kernel
/-- Rows 360232 to 360239. -/
theorem rows101 : run test 360232 8 = true := by decide +kernel
/-- Rows 360240 to 360247. -/
theorem rows102 : run test 360240 8 = true := by decide +kernel
/-- Rows 360248 to 360255. -/
theorem rows103 : run test 360248 8 = true := by decide +kernel
/-- Rows 360256 to 360263. -/
theorem rows104 : run test 360256 8 = true := by decide +kernel
/-- Rows 360264 to 360271. -/
theorem rows105 : run test 360264 8 = true := by decide +kernel
/-- Rows 360272 to 360279. -/
theorem rows106 : run test 360272 8 = true := by decide +kernel
/-- Rows 360280 to 360287. -/
theorem rows107 : run test 360280 8 = true := by decide +kernel
/-- Rows 360288 to 360295. -/
theorem rows108 : run test 360288 8 = true := by decide +kernel
/-- Rows 360296 to 360303. -/
theorem rows109 : run test 360296 8 = true := by decide +kernel
/-- Rows 360304 to 360311. -/
theorem rows110 : run test 360304 8 = true := by decide +kernel
/-- Rows 360312 to 360319. -/
theorem rows111 : run test 360312 8 = true := by decide +kernel
/-- Rows 360320 to 360327. -/
theorem rows112 : run test 360320 8 = true := by decide +kernel
/-- Rows 360328 to 360335. -/
theorem rows113 : run test 360328 8 = true := by decide +kernel
/-- Rows 360336 to 360343. -/
theorem rows114 : run test 360336 8 = true := by decide +kernel
/-- Rows 360344 to 360351. -/
theorem rows115 : run test 360344 8 = true := by decide +kernel
/-- Rows 360352 to 360359. -/
theorem rows116 : run test 360352 8 = true := by decide +kernel
/-- Rows 360360 to 360367. -/
theorem rows117 : run test 360360 8 = true := by decide +kernel
/-- Rows 360368 to 360375. -/
theorem rows118 : run test 360368 8 = true := by decide +kernel
/-- Rows 360376 to 360383. -/
theorem rows119 : run test 360376 8 = true := by decide +kernel
/-- Rows 360384 to 360391. -/
theorem rows120 : run test 360384 8 = true := by decide +kernel
/-- Rows 360392 to 360399. -/
theorem rows121 : run test 360392 8 = true := by decide +kernel
/-- Rows 360400 to 360407. -/
theorem rows122 : run test 360400 8 = true := by decide +kernel
/-- Rows 360408 to 360415. -/
theorem rows123 : run test 360408 8 = true := by decide +kernel
/-- Rows 360416 to 360423. -/
theorem rows124 : run test 360416 8 = true := by decide +kernel
/-- Rows 360424 to 360431. -/
theorem rows125 : run test 360424 8 = true := by decide +kernel
/-- Rows 360432 to 360439. -/
theorem rows126 : run test 360432 8 = true := by decide +kernel
/-- Rows 360440 to 360447. -/
theorem rows127 : run test 360440 8 = true := by decide +kernel

/-- Rows 359424 to 359551 pass. -/
theorem upto0016 : Upto test 359424 128 :=
  Upto.nil (p := test) (a := 359424) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 359424 to 359679 pass. -/
theorem upto0032 : Upto test 359424 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 359424 to 359807 pass. -/
theorem upto0048 : Upto test 359424 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 359424 to 359935 pass. -/
theorem upto0064 : Upto test 359424 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 359424 to 360063 pass. -/
theorem upto0080 : Upto test 359424 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 359424 to 360191 pass. -/
theorem upto0096 : Upto test 359424 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 359424 to 360319 pass. -/
theorem upto0112 : Upto test 359424 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 359424 to 360447 pass. -/
theorem rows : Upto test 359424 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part351
