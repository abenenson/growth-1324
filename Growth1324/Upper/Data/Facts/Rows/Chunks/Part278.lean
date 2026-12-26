import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172

/-! Rows 284672 to 285695 of the row test, window 278 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part278` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part278
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[392,402,403,404,405,406,407,408,409,410,411,413,1107,1108,1109,1110,
    1111,1112,1113,1114,1115],[278],[49,50,51,138,139],[5372,5373,5374,5375,5376,5443,5444,5447,5448,5451,5452,5456,
    5457,5460,5461,5465,5466,5468,5469,5471,5472,5475,5476,5478,5481,5482,5483,5484,5485,5486,5487,5488,5489,5490,
    5491,5492,5493,5494,5497,5498,5501,5502,5504,5505,5508,5509,5511,5514,5515,5516,5517,5518,5519,5520,5521,5522,
    5523,5524,5525,5526,5527,5530,5531,5534,5535,5537,5538,5540,5543,5544,5545,5546,5547,5549,5550,5551,5552,5553,
    5554,5555,5556,5557,5560,5561,5563,5566,5567,5568,5569,5570,5573,5576,5577,5578,5579,5580,5582,5585,5586,5587,
    5588,5589,5590,5591,5592,5593,5594,5595,5596,5597,5598,5599,5600,5601,5602,5603,5604,5605,5606,5607,5608,5609,
    5610,5611,5612,5613,5614,5615,5616,5617,5618,5619,5620,5621,5622,5623,5624,5625,5626,5627,5628,5629,5630,5631,
    5632,5633,5634,5635,5636,5637,5638,5641,5642,5644,5645,5646,5647,5648,5650,5651,5652,5653,5654,5655,5656,5657,
    5658,5659,5660,5661,5662,5663,5664,5665,5666,5680,5681,5682,5683,13398,13399,13406,13408,13410,13411,13412,13414,
    13415,13416,13417,13418,13419,13421,13422,13423,13426,13427,13428,13429,13430,13431,13432,13433,13434,13435,13436,
    13437,13438,13439,13440,13441,13442,13443,13444,13445,13446,13447,13448,13449,13450,13451,13452,13453,13454,13455,
    13456,13457,13458,13459,13460,13461,13462,13463,13464,13465,13466,13467,13468,13469,13470,13471],[50,51,138,139],
    [445,446,448,450,452,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,
    478,479,480,912,913,914,915,916,917,918],[49,50,51],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 411 (.fork 406 (.fork 403 (.fork 402 (.fork 392 (.one 392 Edges.chunk00392) (.one 402
    Edges.chunk00402)) (.one 403 Edges.chunk00403)) (.fork 405 (.fork 404 (.one 404 Edges.chunk00404) (.one 405
    Edges.chunk00405)) (.one 406 Edges.chunk00406))) (.fork 409 (.fork 408 (.fork 407 (.one 407 Edges.chunk00407)
    (.one 408 Edges.chunk00408)) (.one 409 Edges.chunk00409)) (.fork 410 (.one 410 Edges.chunk00410) (.one 411
    Edges.chunk00411)))) (.fork 1110 (.fork 1108 (.fork 1107 (.fork 413 (.one 413 Edges.chunk00413) (.one 1107
    Edges.chunk01107)) (.one 1108 Edges.chunk01108)) (.fork 1109 (.one 1109 Edges.chunk01109) (.one 1110
    Edges.chunk01110))) (.fork 1113 (.fork 1112 (.fork 1111 (.one 1111 Edges.chunk01111) (.one 1112
    Edges.chunk01112)) (.one 1113 Edges.chunk01113)) (.fork 1114 (.one 1114 Edges.chunk01114) (.one 1115
    Edges.chunk01115)))))
  gauge := ChunkTree.get (.one 278 Gauges.chunk00278)
  start := ChunkTree.get (.fork 51 (.fork 50 (.fork 49 (.one 49 OutputStarts.chunk00049) (.one 50
    OutputStarts.chunk00050)) (.one 51 OutputStarts.chunk00051)) (.fork 138 (.one 138 OutputStarts.chunk00138)
    (.one 139 OutputStarts.chunk00139)))
  out := ChunkTree.get (.fork 5608 (.fork 5527 (.fork 5487 (.fork 5465 (.fork 5447 (.fork 5375 (.fork 5373
    (.fork 5372 (.one 5372 Outputs.chunk05372) (.one 5373 Outputs.chunk05373)) (.fork 5374 (.one 5374
    Outputs.chunk05374) (.one 5375 Outputs.chunk05375))) (.fork 5443 (.fork 5376 (.one 5376 Outputs.chunk05376)
    (.one 5443 Outputs.chunk05443)) (.fork 5444 (.one 5444 Outputs.chunk05444) (.one 5447 Outputs.chunk05447))))
    (.fork 5456 (.fork 5451 (.fork 5448 (.one 5448 Outputs.chunk05448) (.one 5451 Outputs.chunk05451)) (.fork 5452
    (.one 5452 Outputs.chunk05452) (.one 5456 Outputs.chunk05456))) (.fork 5460 (.fork 5457 (.one 5457
    Outputs.chunk05457) (.one 5460 Outputs.chunk05460)) (.fork 5461 (.one 5461 Outputs.chunk05461) (.one 5465
    Outputs.chunk05465))))) (.fork 5478 (.fork 5471 (.fork 5468 (.fork 5466 (.one 5466 Outputs.chunk05466) (.one 5468
    Outputs.chunk05468)) (.fork 5469 (.one 5469 Outputs.chunk05469) (.one 5471 Outputs.chunk05471))) (.fork 5475
    (.fork 5472 (.one 5472 Outputs.chunk05472) (.one 5475 Outputs.chunk05475)) (.fork 5476 (.one 5476
    Outputs.chunk05476) (.one 5478 Outputs.chunk05478)))) (.fork 5484 (.fork 5482 (.fork 5481 (.one 5481
    Outputs.chunk05481) (.one 5482 Outputs.chunk05482)) (.fork 5483 (.one 5483 Outputs.chunk05483) (.one 5484
    Outputs.chunk05484))) (.fork 5486 (.fork 5485 (.one 5485 Outputs.chunk05485) (.one 5486 Outputs.chunk05486))
    (.one 5487 Outputs.chunk05487))))) (.fork 5509 (.fork 5497 (.fork 5491 (.fork 5489 (.fork 5488 (.one 5488
    Outputs.chunk05488) (.one 5489 Outputs.chunk05489)) (.fork 5490 (.one 5490 Outputs.chunk05490) (.one 5491
    Outputs.chunk05491))) (.fork 5493 (.fork 5492 (.one 5492 Outputs.chunk05492) (.one 5493 Outputs.chunk05493))
    (.fork 5494 (.one 5494 Outputs.chunk05494) (.one 5497 Outputs.chunk05497)))) (.fork 5504 (.fork 5501 (.fork 5498
    (.one 5498 Outputs.chunk05498) (.one 5501 Outputs.chunk05501)) (.fork 5502 (.one 5502 Outputs.chunk05502)
    (.one 5504 Outputs.chunk05504))) (.fork 5508 (.fork 5505 (.one 5505 Outputs.chunk05505) (.one 5508
    Outputs.chunk05508)) (.one 5509 Outputs.chunk05509)))) (.fork 5520 (.fork 5516 (.fork 5514 (.fork 5511 (.one 5511
    Outputs.chunk05511) (.one 5514 Outputs.chunk05514)) (.fork 5515 (.one 5515 Outputs.chunk05515) (.one 5516
    Outputs.chunk05516))) (.fork 5518 (.fork 5517 (.one 5517 Outputs.chunk05517) (.one 5518 Outputs.chunk05518))
    (.fork 5519 (.one 5519 Outputs.chunk05519) (.one 5520 Outputs.chunk05520)))) (.fork 5524 (.fork 5522 (.fork 5521
    (.one 5521 Outputs.chunk05521) (.one 5522 Outputs.chunk05522)) (.fork 5523 (.one 5523 Outputs.chunk05523)
    (.one 5524 Outputs.chunk05524))) (.fork 5526 (.fork 5525 (.one 5525 Outputs.chunk05525) (.one 5526
    Outputs.chunk05526)) (.one 5527 Outputs.chunk05527)))))) (.fork 5573 (.fork 5551 (.fork 5543 (.fork 5535
    (.fork 5531 (.fork 5530 (.one 5530 Outputs.chunk05530) (.one 5531 Outputs.chunk05531)) (.fork 5534 (.one 5534
    Outputs.chunk05534) (.one 5535 Outputs.chunk05535))) (.fork 5538 (.fork 5537 (.one 5537 Outputs.chunk05537)
    (.one 5538 Outputs.chunk05538)) (.fork 5540 (.one 5540 Outputs.chunk05540) (.one 5543 Outputs.chunk05543))))
    (.fork 5547 (.fork 5545 (.fork 5544 (.one 5544 Outputs.chunk05544) (.one 5545 Outputs.chunk05545)) (.fork 5546
    (.one 5546 Outputs.chunk05546) (.one 5547 Outputs.chunk05547))) (.fork 5550 (.fork 5549 (.one 5549
    Outputs.chunk05549) (.one 5550 Outputs.chunk05550)) (.one 5551 Outputs.chunk05551)))) (.fork 5561 (.fork 5555
    (.fork 5553 (.fork 5552 (.one 5552 Outputs.chunk05552) (.one 5553 Outputs.chunk05553)) (.fork 5554 (.one 5554
    Outputs.chunk05554) (.one 5555 Outputs.chunk05555))) (.fork 5557 (.fork 5556 (.one 5556 Outputs.chunk05556)
    (.one 5557 Outputs.chunk05557)) (.fork 5560 (.one 5560 Outputs.chunk05560) (.one 5561 Outputs.chunk05561))))
    (.fork 5568 (.fork 5566 (.fork 5563 (.one 5563 Outputs.chunk05563) (.one 5566 Outputs.chunk05566)) (.fork 5567
    (.one 5567 Outputs.chunk05567) (.one 5568 Outputs.chunk05568))) (.fork 5570 (.fork 5569 (.one 5569
    Outputs.chunk05569) (.one 5570 Outputs.chunk05570)) (.one 5573 Outputs.chunk05573))))) (.fork 5593 (.fork 5586
    (.fork 5579 (.fork 5577 (.fork 5576 (.one 5576 Outputs.chunk05576) (.one 5577 Outputs.chunk05577)) (.fork 5578
    (.one 5578 Outputs.chunk05578) (.one 5579 Outputs.chunk05579))) (.fork 5582 (.fork 5580 (.one 5580
    Outputs.chunk05580) (.one 5582 Outputs.chunk05582)) (.fork 5585 (.one 5585 Outputs.chunk05585) (.one 5586
    Outputs.chunk05586)))) (.fork 5590 (.fork 5588 (.fork 5587 (.one 5587 Outputs.chunk05587) (.one 5588
    Outputs.chunk05588)) (.fork 5589 (.one 5589 Outputs.chunk05589) (.one 5590 Outputs.chunk05590))) (.fork 5592
    (.fork 5591 (.one 5591 Outputs.chunk05591) (.one 5592 Outputs.chunk05592)) (.one 5593 Outputs.chunk05593))))
    (.fork 5601 (.fork 5597 (.fork 5595 (.fork 5594 (.one 5594 Outputs.chunk05594) (.one 5595 Outputs.chunk05595))
    (.fork 5596 (.one 5596 Outputs.chunk05596) (.one 5597 Outputs.chunk05597))) (.fork 5599 (.fork 5598 (.one 5598
    Outputs.chunk05598) (.one 5599 Outputs.chunk05599)) (.fork 5600 (.one 5600 Outputs.chunk05600) (.one 5601
    Outputs.chunk05601)))) (.fork 5605 (.fork 5603 (.fork 5602 (.one 5602 Outputs.chunk05602) (.one 5603
    Outputs.chunk05603)) (.fork 5604 (.one 5604 Outputs.chunk05604) (.one 5605 Outputs.chunk05605))) (.fork 5607
    (.fork 5606 (.one 5606 Outputs.chunk05606) (.one 5607 Outputs.chunk05607)) (.one 5608 Outputs.chunk05608)))))))
    (.fork 13399 (.fork 5638 (.fork 5623 (.fork 5616 (.fork 5612 (.fork 5610 (.fork 5609 (.one 5609
    Outputs.chunk05609) (.one 5610 Outputs.chunk05610)) (.fork 5611 (.one 5611 Outputs.chunk05611) (.one 5612
    Outputs.chunk05612))) (.fork 5614 (.fork 5613 (.one 5613 Outputs.chunk05613) (.one 5614 Outputs.chunk05614))
    (.fork 5615 (.one 5615 Outputs.chunk05615) (.one 5616 Outputs.chunk05616)))) (.fork 5620 (.fork 5618 (.fork 5617
    (.one 5617 Outputs.chunk05617) (.one 5618 Outputs.chunk05618)) (.fork 5619 (.one 5619 Outputs.chunk05619)
    (.one 5620 Outputs.chunk05620))) (.fork 5622 (.fork 5621 (.one 5621 Outputs.chunk05621) (.one 5622
    Outputs.chunk05622)) (.one 5623 Outputs.chunk05623)))) (.fork 5631 (.fork 5627 (.fork 5625 (.fork 5624 (.one 5624
    Outputs.chunk05624) (.one 5625 Outputs.chunk05625)) (.fork 5626 (.one 5626 Outputs.chunk05626) (.one 5627
    Outputs.chunk05627))) (.fork 5629 (.fork 5628 (.one 5628 Outputs.chunk05628) (.one 5629 Outputs.chunk05629))
    (.fork 5630 (.one 5630 Outputs.chunk05630) (.one 5631 Outputs.chunk05631)))) (.fork 5635 (.fork 5633 (.fork 5632
    (.one 5632 Outputs.chunk05632) (.one 5633 Outputs.chunk05633)) (.fork 5634 (.one 5634 Outputs.chunk05634)
    (.one 5635 Outputs.chunk05635))) (.fork 5637 (.fork 5636 (.one 5636 Outputs.chunk05636) (.one 5637
    Outputs.chunk05637)) (.one 5638 Outputs.chunk05638))))) (.fork 5657 (.fork 5650 (.fork 5645 (.fork 5642
    (.fork 5641 (.one 5641 Outputs.chunk05641) (.one 5642 Outputs.chunk05642)) (.fork 5644 (.one 5644
    Outputs.chunk05644) (.one 5645 Outputs.chunk05645))) (.fork 5647 (.fork 5646 (.one 5646 Outputs.chunk05646)
    (.one 5647 Outputs.chunk05647)) (.fork 5648 (.one 5648 Outputs.chunk05648) (.one 5650 Outputs.chunk05650))))
    (.fork 5654 (.fork 5652 (.fork 5651 (.one 5651 Outputs.chunk05651) (.one 5652 Outputs.chunk05652)) (.fork 5653
    (.one 5653 Outputs.chunk05653) (.one 5654 Outputs.chunk05654))) (.fork 5656 (.fork 5655 (.one 5655
    Outputs.chunk05655) (.one 5656 Outputs.chunk05656)) (.one 5657 Outputs.chunk05657)))) (.fork 5665 (.fork 5661
    (.fork 5659 (.fork 5658 (.one 5658 Outputs.chunk05658) (.one 5659 Outputs.chunk05659)) (.fork 5660 (.one 5660
    Outputs.chunk05660) (.one 5661 Outputs.chunk05661))) (.fork 5663 (.fork 5662 (.one 5662 Outputs.chunk05662)
    (.one 5663 Outputs.chunk05663)) (.fork 5664 (.one 5664 Outputs.chunk05664) (.one 5665 Outputs.chunk05665))))
    (.fork 5682 (.fork 5680 (.fork 5666 (.one 5666 Outputs.chunk05666) (.one 5680 Outputs.chunk05680)) (.fork 5681
    (.one 5681 Outputs.chunk05681) (.one 5682 Outputs.chunk05682))) (.fork 13398 (.fork 5683 (.one 5683
    Outputs.chunk05683) (.one 13398 Outputs.chunk13398)) (.one 13399 Outputs.chunk13399)))))) (.fork 13441
    (.fork 13426 (.fork 13416 (.fork 13411 (.fork 13408 (.fork 13406 (.one 13406 Outputs.chunk13406) (.one 13408
    Outputs.chunk13408)) (.fork 13410 (.one 13410 Outputs.chunk13410) (.one 13411 Outputs.chunk13411))) (.fork 13414
    (.fork 13412 (.one 13412 Outputs.chunk13412) (.one 13414 Outputs.chunk13414)) (.fork 13415 (.one 13415
    Outputs.chunk13415) (.one 13416 Outputs.chunk13416)))) (.fork 13421 (.fork 13418 (.fork 13417 (.one 13417
    Outputs.chunk13417) (.one 13418 Outputs.chunk13418)) (.fork 13419 (.one 13419 Outputs.chunk13419) (.one 13421
    Outputs.chunk13421))) (.fork 13423 (.fork 13422 (.one 13422 Outputs.chunk13422) (.one 13423 Outputs.chunk13423))
    (.one 13426 Outputs.chunk13426)))) (.fork 13434 (.fork 13430 (.fork 13428 (.fork 13427 (.one 13427
    Outputs.chunk13427) (.one 13428 Outputs.chunk13428)) (.fork 13429 (.one 13429 Outputs.chunk13429) (.one 13430
    Outputs.chunk13430))) (.fork 13432 (.fork 13431 (.one 13431 Outputs.chunk13431) (.one 13432 Outputs.chunk13432))
    (.fork 13433 (.one 13433 Outputs.chunk13433) (.one 13434 Outputs.chunk13434)))) (.fork 13438 (.fork 13436
    (.fork 13435 (.one 13435 Outputs.chunk13435) (.one 13436 Outputs.chunk13436)) (.fork 13437 (.one 13437
    Outputs.chunk13437) (.one 13438 Outputs.chunk13438))) (.fork 13440 (.fork 13439 (.one 13439 Outputs.chunk13439)
    (.one 13440 Outputs.chunk13440)) (.one 13441 Outputs.chunk13441))))) (.fork 13456 (.fork 13449 (.fork 13445
    (.fork 13443 (.fork 13442 (.one 13442 Outputs.chunk13442) (.one 13443 Outputs.chunk13443)) (.fork 13444
    (.one 13444 Outputs.chunk13444) (.one 13445 Outputs.chunk13445))) (.fork 13447 (.fork 13446 (.one 13446
    Outputs.chunk13446) (.one 13447 Outputs.chunk13447)) (.fork 13448 (.one 13448 Outputs.chunk13448) (.one 13449
    Outputs.chunk13449)))) (.fork 13453 (.fork 13451 (.fork 13450 (.one 13450 Outputs.chunk13450) (.one 13451
    Outputs.chunk13451)) (.fork 13452 (.one 13452 Outputs.chunk13452) (.one 13453 Outputs.chunk13453))) (.fork 13455
    (.fork 13454 (.one 13454 Outputs.chunk13454) (.one 13455 Outputs.chunk13455)) (.one 13456 Outputs.chunk13456))))
    (.fork 13464 (.fork 13460 (.fork 13458 (.fork 13457 (.one 13457 Outputs.chunk13457) (.one 13458
    Outputs.chunk13458)) (.fork 13459 (.one 13459 Outputs.chunk13459) (.one 13460 Outputs.chunk13460))) (.fork 13462
    (.fork 13461 (.one 13461 Outputs.chunk13461) (.one 13462 Outputs.chunk13462)) (.fork 13463 (.one 13463
    Outputs.chunk13463) (.one 13464 Outputs.chunk13464)))) (.fork 13468 (.fork 13466 (.fork 13465 (.one 13465
    Outputs.chunk13465) (.one 13466 Outputs.chunk13466)) (.fork 13467 (.one 13467 Outputs.chunk13467) (.one 13468
    Outputs.chunk13468))) (.fork 13470 (.fork 13469 (.one 13469 Outputs.chunk13469) (.one 13470 Outputs.chunk13470))
    (.one 13471 Outputs.chunk13471))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 51 CopyStarts.chunk00051))
    (.fork 138 (.one 138 CopyStarts.chunk00138) (.one 139 CopyStarts.chunk00139)))
  copy := ChunkTree.get (.fork 467 (.fork 458 (.fork 452 (.fork 448 (.fork 446 (.fork 445 (.one 445
    Copies.chunk00445) (.one 446 Copies.chunk00446)) (.one 448 Copies.chunk00448)) (.fork 450 (.one 450
    Copies.chunk00450) (.one 452 Copies.chunk00452))) (.fork 456 (.fork 455 (.fork 454 (.one 454 Copies.chunk00454)
    (.one 455 Copies.chunk00455)) (.one 456 Copies.chunk00456)) (.fork 457 (.one 457 Copies.chunk00457) (.one 458
    Copies.chunk00458)))) (.fork 463 (.fork 461 (.fork 460 (.fork 459 (.one 459 Copies.chunk00459) (.one 460
    Copies.chunk00460)) (.one 461 Copies.chunk00461)) (.fork 462 (.one 462 Copies.chunk00462) (.one 463
    Copies.chunk00463))) (.fork 465 (.fork 464 (.one 464 Copies.chunk00464) (.one 465 Copies.chunk00465)) (.fork 466
    (.one 466 Copies.chunk00466) (.one 467 Copies.chunk00467))))) (.fork 478 (.fork 472 (.fork 470 (.fork 469
    (.fork 468 (.one 468 Copies.chunk00468) (.one 469 Copies.chunk00469)) (.one 470 Copies.chunk00470)) (.fork 471
    (.one 471 Copies.chunk00471) (.one 472 Copies.chunk00472))) (.fork 475 (.fork 474 (.fork 473 (.one 473
    Copies.chunk00473) (.one 474 Copies.chunk00474)) (.one 475 Copies.chunk00475)) (.fork 476 (.one 476
    Copies.chunk00476) (.one 478 Copies.chunk00478)))) (.fork 914 (.fork 912 (.fork 480 (.fork 479 (.one 479
    Copies.chunk00479) (.one 480 Copies.chunk00480)) (.one 912 Copies.chunk00912)) (.fork 913 (.one 913
    Copies.chunk00913) (.one 914 Copies.chunk00914))) (.fork 916 (.fork 915 (.one 915 Copies.chunk00915) (.one 916
    Copies.chunk00916)) (.fork 917 (.one 917 Copies.chunk00917) (.one 918 Copies.chunk00918))))))
  label := ChunkTree.get (.fork 50 (.fork 49 (.one 49 Labels.chunk00049) (.one 50 Labels.chunk00050)) (.one 51
    Labels.chunk00051))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 284672 to 284679. -/
theorem rows000 : run test 284672 8 = true := by decide +kernel
/-- Rows 284680 to 284687. -/
theorem rows001 : run test 284680 8 = true := by decide +kernel
/-- Rows 284688 to 284695. -/
theorem rows002 : run test 284688 8 = true := by decide +kernel
/-- Rows 284696 to 284703. -/
theorem rows003 : run test 284696 8 = true := by decide +kernel
/-- Rows 284704 to 284711. -/
theorem rows004 : run test 284704 8 = true := by decide +kernel
/-- Rows 284712 to 284719. -/
theorem rows005 : run test 284712 8 = true := by decide +kernel
/-- Rows 284720 to 284727. -/
theorem rows006 : run test 284720 8 = true := by decide +kernel
/-- Rows 284728 to 284735. -/
theorem rows007 : run test 284728 8 = true := by decide +kernel
/-- Rows 284736 to 284743. -/
theorem rows008 : run test 284736 8 = true := by decide +kernel
/-- Rows 284744 to 284751. -/
theorem rows009 : run test 284744 8 = true := by decide +kernel
/-- Rows 284752 to 284759. -/
theorem rows010 : run test 284752 8 = true := by decide +kernel
/-- Rows 284760 to 284767. -/
theorem rows011 : run test 284760 8 = true := by decide +kernel
/-- Rows 284768 to 284775. -/
theorem rows012 : run test 284768 8 = true := by decide +kernel
/-- Rows 284776 to 284783. -/
theorem rows013 : run test 284776 8 = true := by decide +kernel
/-- Rows 284784 to 284791. -/
theorem rows014 : run test 284784 8 = true := by decide +kernel
/-- Rows 284792 to 284799. -/
theorem rows015 : run test 284792 8 = true := by decide +kernel
/-- Rows 284800 to 284807. -/
theorem rows016 : run test 284800 8 = true := by decide +kernel
/-- Rows 284808 to 284815. -/
theorem rows017 : run test 284808 8 = true := by decide +kernel
/-- Rows 284816 to 284823. -/
theorem rows018 : run test 284816 8 = true := by decide +kernel
/-- Rows 284824 to 284831. -/
theorem rows019 : run test 284824 8 = true := by decide +kernel
/-- Rows 284832 to 284839. -/
theorem rows020 : run test 284832 8 = true := by decide +kernel
/-- Rows 284840 to 284847. -/
theorem rows021 : run test 284840 8 = true := by decide +kernel
/-- Rows 284848 to 284855. -/
theorem rows022 : run test 284848 8 = true := by decide +kernel
/-- Rows 284856 to 284863. -/
theorem rows023 : run test 284856 8 = true := by decide +kernel
/-- Rows 284864 to 284871. -/
theorem rows024 : run test 284864 8 = true := by decide +kernel
/-- Rows 284872 to 284879. -/
theorem rows025 : run test 284872 8 = true := by decide +kernel
/-- Rows 284880 to 284887. -/
theorem rows026 : run test 284880 8 = true := by decide +kernel
/-- Rows 284888 to 284895. -/
theorem rows027 : run test 284888 8 = true := by decide +kernel
/-- Rows 284896 to 284903. -/
theorem rows028 : run test 284896 8 = true := by decide +kernel
/-- Rows 284904 to 284911. -/
theorem rows029 : run test 284904 8 = true := by decide +kernel
/-- Rows 284912 to 284919. -/
theorem rows030 : run test 284912 8 = true := by decide +kernel
/-- Rows 284920 to 284927. -/
theorem rows031 : run test 284920 8 = true := by decide +kernel
/-- Rows 284928 to 284935. -/
theorem rows032 : run test 284928 8 = true := by decide +kernel
/-- Rows 284936 to 284943. -/
theorem rows033 : run test 284936 8 = true := by decide +kernel
/-- Rows 284944 to 284951. -/
theorem rows034 : run test 284944 8 = true := by decide +kernel
/-- Rows 284952 to 284959. -/
theorem rows035 : run test 284952 8 = true := by decide +kernel
/-- Rows 284960 to 284967. -/
theorem rows036 : run test 284960 8 = true := by decide +kernel
/-- Rows 284968 to 284975. -/
theorem rows037 : run test 284968 8 = true := by decide +kernel
/-- Rows 284976 to 284983. -/
theorem rows038 : run test 284976 8 = true := by decide +kernel
/-- Rows 284984 to 284991. -/
theorem rows039 : run test 284984 8 = true := by decide +kernel
/-- Rows 284992 to 284999. -/
theorem rows040 : run test 284992 8 = true := by decide +kernel
/-- Rows 285000 to 285007. -/
theorem rows041 : run test 285000 8 = true := by decide +kernel
/-- Rows 285008 to 285015. -/
theorem rows042 : run test 285008 8 = true := by decide +kernel
/-- Rows 285016 to 285023. -/
theorem rows043 : run test 285016 8 = true := by decide +kernel
/-- Rows 285024 to 285031. -/
theorem rows044 : run test 285024 8 = true := by decide +kernel
/-- Rows 285032 to 285039. -/
theorem rows045 : run test 285032 8 = true := by decide +kernel
/-- Rows 285040 to 285047. -/
theorem rows046 : run test 285040 8 = true := by decide +kernel
/-- Rows 285048 to 285055. -/
theorem rows047 : run test 285048 8 = true := by decide +kernel
/-- Rows 285056 to 285063. -/
theorem rows048 : run test 285056 8 = true := by decide +kernel
/-- Rows 285064 to 285071. -/
theorem rows049 : run test 285064 8 = true := by decide +kernel
/-- Rows 285072 to 285079. -/
theorem rows050 : run test 285072 8 = true := by decide +kernel
/-- Rows 285080 to 285087. -/
theorem rows051 : run test 285080 8 = true := by decide +kernel
/-- Rows 285088 to 285095. -/
theorem rows052 : run test 285088 8 = true := by decide +kernel
/-- Rows 285096 to 285103. -/
theorem rows053 : run test 285096 8 = true := by decide +kernel
/-- Rows 285104 to 285111. -/
theorem rows054 : run test 285104 8 = true := by decide +kernel
/-- Rows 285112 to 285119. -/
theorem rows055 : run test 285112 8 = true := by decide +kernel
/-- Rows 285120 to 285127. -/
theorem rows056 : run test 285120 8 = true := by decide +kernel
/-- Rows 285128 to 285135. -/
theorem rows057 : run test 285128 8 = true := by decide +kernel
/-- Rows 285136 to 285143. -/
theorem rows058 : run test 285136 8 = true := by decide +kernel
/-- Rows 285144 to 285151. -/
theorem rows059 : run test 285144 8 = true := by decide +kernel
/-- Rows 285152 to 285159. -/
theorem rows060 : run test 285152 8 = true := by decide +kernel
/-- Rows 285160 to 285167. -/
theorem rows061 : run test 285160 8 = true := by decide +kernel
/-- Rows 285168 to 285175. -/
theorem rows062 : run test 285168 8 = true := by decide +kernel
/-- Rows 285176 to 285183. -/
theorem rows063 : run test 285176 8 = true := by decide +kernel
/-- Rows 285184 to 285191. -/
theorem rows064 : run test 285184 8 = true := by decide +kernel
/-- Rows 285192 to 285199. -/
theorem rows065 : run test 285192 8 = true := by decide +kernel
/-- Rows 285200 to 285207. -/
theorem rows066 : run test 285200 8 = true := by decide +kernel
/-- Rows 285208 to 285215. -/
theorem rows067 : run test 285208 8 = true := by decide +kernel
/-- Rows 285216 to 285223. -/
theorem rows068 : run test 285216 8 = true := by decide +kernel
/-- Rows 285224 to 285231. -/
theorem rows069 : run test 285224 8 = true := by decide +kernel
/-- Rows 285232 to 285239. -/
theorem rows070 : run test 285232 8 = true := by decide +kernel
/-- Rows 285240 to 285247. -/
theorem rows071 : run test 285240 8 = true := by decide +kernel
/-- Rows 285248 to 285255. -/
theorem rows072 : run test 285248 8 = true := by decide +kernel
/-- Rows 285256 to 285263. -/
theorem rows073 : run test 285256 8 = true := by decide +kernel
/-- Rows 285264 to 285271. -/
theorem rows074 : run test 285264 8 = true := by decide +kernel
/-- Rows 285272 to 285279. -/
theorem rows075 : run test 285272 8 = true := by decide +kernel
/-- Rows 285280 to 285287. -/
theorem rows076 : run test 285280 8 = true := by decide +kernel
/-- Rows 285288 to 285295. -/
theorem rows077 : run test 285288 8 = true := by decide +kernel
/-- Rows 285296 to 285303. -/
theorem rows078 : run test 285296 8 = true := by decide +kernel
/-- Rows 285304 to 285311. -/
theorem rows079 : run test 285304 8 = true := by decide +kernel
/-- Rows 285312 to 285319. -/
theorem rows080 : run test 285312 8 = true := by decide +kernel
/-- Rows 285320 to 285327. -/
theorem rows081 : run test 285320 8 = true := by decide +kernel
/-- Rows 285328 to 285335. -/
theorem rows082 : run test 285328 8 = true := by decide +kernel
/-- Rows 285336 to 285343. -/
theorem rows083 : run test 285336 8 = true := by decide +kernel
/-- Rows 285344 to 285351. -/
theorem rows084 : run test 285344 8 = true := by decide +kernel
/-- Rows 285352 to 285359. -/
theorem rows085 : run test 285352 8 = true := by decide +kernel
/-- Rows 285360 to 285367. -/
theorem rows086 : run test 285360 8 = true := by decide +kernel
/-- Rows 285368 to 285375. -/
theorem rows087 : run test 285368 8 = true := by decide +kernel
/-- Rows 285376 to 285383. -/
theorem rows088 : run test 285376 8 = true := by decide +kernel
/-- Rows 285384 to 285391. -/
theorem rows089 : run test 285384 8 = true := by decide +kernel
/-- Rows 285392 to 285399. -/
theorem rows090 : run test 285392 8 = true := by decide +kernel
/-- Rows 285400 to 285407. -/
theorem rows091 : run test 285400 8 = true := by decide +kernel
/-- Rows 285408 to 285415. -/
theorem rows092 : run test 285408 8 = true := by decide +kernel
/-- Rows 285416 to 285423. -/
theorem rows093 : run test 285416 8 = true := by decide +kernel
/-- Rows 285424 to 285431. -/
theorem rows094 : run test 285424 8 = true := by decide +kernel
/-- Rows 285432 to 285439. -/
theorem rows095 : run test 285432 8 = true := by decide +kernel
/-- Rows 285440 to 285447. -/
theorem rows096 : run test 285440 8 = true := by decide +kernel
/-- Rows 285448 to 285455. -/
theorem rows097 : run test 285448 8 = true := by decide +kernel
/-- Rows 285456 to 285463. -/
theorem rows098 : run test 285456 8 = true := by decide +kernel
/-- Rows 285464 to 285471. -/
theorem rows099 : run test 285464 8 = true := by decide +kernel
/-- Rows 285472 to 285479. -/
theorem rows100 : run test 285472 8 = true := by decide +kernel
/-- Rows 285480 to 285487. -/
theorem rows101 : run test 285480 8 = true := by decide +kernel
/-- Rows 285488 to 285495. -/
theorem rows102 : run test 285488 8 = true := by decide +kernel
/-- Rows 285496 to 285503. -/
theorem rows103 : run test 285496 8 = true := by decide +kernel
/-- Rows 285504 to 285511. -/
theorem rows104 : run test 285504 8 = true := by decide +kernel
/-- Rows 285512 to 285519. -/
theorem rows105 : run test 285512 8 = true := by decide +kernel
/-- Rows 285520 to 285527. -/
theorem rows106 : run test 285520 8 = true := by decide +kernel
/-- Rows 285528 to 285535. -/
theorem rows107 : run test 285528 8 = true := by decide +kernel
/-- Rows 285536 to 285543. -/
theorem rows108 : run test 285536 8 = true := by decide +kernel
/-- Rows 285544 to 285551. -/
theorem rows109 : run test 285544 8 = true := by decide +kernel
/-- Rows 285552 to 285559. -/
theorem rows110 : run test 285552 8 = true := by decide +kernel
/-- Rows 285560 to 285567. -/
theorem rows111 : run test 285560 8 = true := by decide +kernel
/-- Rows 285568 to 285575. -/
theorem rows112 : run test 285568 8 = true := by decide +kernel
/-- Rows 285576 to 285583. -/
theorem rows113 : run test 285576 8 = true := by decide +kernel
/-- Rows 285584 to 285591. -/
theorem rows114 : run test 285584 8 = true := by decide +kernel
/-- Rows 285592 to 285599. -/
theorem rows115 : run test 285592 8 = true := by decide +kernel
/-- Rows 285600 to 285607. -/
theorem rows116 : run test 285600 8 = true := by decide +kernel
/-- Rows 285608 to 285615. -/
theorem rows117 : run test 285608 8 = true := by decide +kernel
/-- Rows 285616 to 285623. -/
theorem rows118 : run test 285616 8 = true := by decide +kernel
/-- Rows 285624 to 285631. -/
theorem rows119 : run test 285624 8 = true := by decide +kernel
/-- Rows 285632 to 285639. -/
theorem rows120 : run test 285632 8 = true := by decide +kernel
/-- Rows 285640 to 285647. -/
theorem rows121 : run test 285640 8 = true := by decide +kernel
/-- Rows 285648 to 285655. -/
theorem rows122 : run test 285648 8 = true := by decide +kernel
/-- Rows 285656 to 285663. -/
theorem rows123 : run test 285656 8 = true := by decide +kernel
/-- Rows 285664 to 285671. -/
theorem rows124 : run test 285664 8 = true := by decide +kernel
/-- Rows 285672 to 285679. -/
theorem rows125 : run test 285672 8 = true := by decide +kernel
/-- Rows 285680 to 285687. -/
theorem rows126 : run test 285680 8 = true := by decide +kernel
/-- Rows 285688 to 285695. -/
theorem rows127 : run test 285688 8 = true := by decide +kernel

/-- Rows 284672 to 284799 pass. -/
theorem upto0016 : Upto test 284672 128 :=
  Upto.nil (p := test) (a := 284672) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 284672 to 284927 pass. -/
theorem upto0032 : Upto test 284672 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 284672 to 285055 pass. -/
theorem upto0048 : Upto test 284672 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 284672 to 285183 pass. -/
theorem upto0064 : Upto test 284672 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 284672 to 285311 pass. -/
theorem upto0080 : Upto test 284672 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 284672 to 285439 pass. -/
theorem upto0096 : Upto test 284672 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 284672 to 285567 pass. -/
theorem upto0112 : Upto test 284672 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 284672 to 285695 pass. -/
theorem rows : Upto test 284672 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part278
