import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028

/-! Rows 17408 to 18431 of the row test, window 17 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part017` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part017
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,68,69,70,71],[17],[0,1,2,
    8,9],[128,129,130,131,132,139,140,141,142,143,144,145,146,153,154,155,156,157,158,208,209,210,218,225,232,239,240,
    241,242,243,244,245,246,247,248,249,256,257,258,259,260,261,268,269,270,271,278,285,292,299,300,301,302,303,304,
    305,312,320,327,334,341,342,349,356,363,370,377,385,392,399,406,407,408,409,410,411,412,413,414,415,416,417,418,
    419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,
    447,448,449,450,451,453,454,455,456,457,458,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,
    477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,
    505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,
    533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,
    561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,
    589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,
    617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,
    645,646,647,648,649,656,663,2176,2177,2178,2179,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,
    2193,2194,2195,2196,2197,2198,2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,2211,2212,2213,2214,
    2215,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,2226,2227,2228,2229,2230,2231,2232,2233,2234,2235,2236,
    2237],[1,2,8,9],[125,128,173,174,175],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 14 (.fork 9 (.fork 7 (.fork 6 (.fork 4 (.one 4 Edges.chunk00004) (.one 6
    Edges.chunk00006)) (.one 7 Edges.chunk00007)) (.fork 8 (.one 8 Edges.chunk00008) (.one 9 Edges.chunk00009)))
    (.fork 12 (.fork 11 (.fork 10 (.one 10 Edges.chunk00010) (.one 11 Edges.chunk00011)) (.one 12 Edges.chunk00012))
    (.fork 13 (.one 13 Edges.chunk00013) (.one 14 Edges.chunk00014)))) (.fork 19 (.fork 17 (.fork 16 (.fork 15
    (.one 15 Edges.chunk00015) (.one 16 Edges.chunk00016)) (.one 17 Edges.chunk00017)) (.fork 18 (.one 18
    Edges.chunk00018) (.one 19 Edges.chunk00019))) (.fork 69 (.fork 68 (.fork 20 (.one 20 Edges.chunk00020) (.one 68
    Edges.chunk00068)) (.one 69 Edges.chunk00069)) (.fork 70 (.one 70 Edges.chunk00070) (.one 71 Edges.chunk00071)))))
  gauge := ChunkTree.get (.one 17 Gauges.chunk00017)
  start := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 2 OutputStarts.chunk00002)) (.fork 8 (.one 8 OutputStarts.chunk00008) (.one 9
    OutputStarts.chunk00009)))
  out := ChunkTree.get (.fork 525 (.fork 429 (.fork 278 (.fork 225 (.fork 145 (.fork 139 (.fork 130 (.fork 129
    (.fork 128 (.one 128 Outputs.chunk00128) (.one 129 Outputs.chunk00129)) (.one 130 Outputs.chunk00130)) (.fork 132
    (.fork 131 (.one 131 Outputs.chunk00131) (.one 132 Outputs.chunk00132)) (.one 139 Outputs.chunk00139)))
    (.fork 142 (.fork 141 (.fork 140 (.one 140 Outputs.chunk00140) (.one 141 Outputs.chunk00141)) (.one 142
    Outputs.chunk00142)) (.fork 144 (.fork 143 (.one 143 Outputs.chunk00143) (.one 144 Outputs.chunk00144)) (.one 145
    Outputs.chunk00145)))) (.fork 157 (.fork 154 (.fork 153 (.fork 146 (.one 146 Outputs.chunk00146) (.one 153
    Outputs.chunk00153)) (.one 154 Outputs.chunk00154)) (.fork 156 (.fork 155 (.one 155 Outputs.chunk00155) (.one 156
    Outputs.chunk00156)) (.one 157 Outputs.chunk00157))) (.fork 209 (.fork 208 (.fork 158 (.one 158
    Outputs.chunk00158) (.one 208 Outputs.chunk00208)) (.one 209 Outputs.chunk00209)) (.fork 218 (.fork 210 (.one 210
    Outputs.chunk00210) (.one 218 Outputs.chunk00218)) (.one 225 Outputs.chunk00225))))) (.fork 249 (.fork 243
    (.fork 240 (.fork 239 (.fork 232 (.one 232 Outputs.chunk00232) (.one 239 Outputs.chunk00239)) (.one 240
    Outputs.chunk00240)) (.fork 242 (.fork 241 (.one 241 Outputs.chunk00241) (.one 242 Outputs.chunk00242)) (.one 243
    Outputs.chunk00243))) (.fork 246 (.fork 245 (.fork 244 (.one 244 Outputs.chunk00244) (.one 245
    Outputs.chunk00245)) (.one 246 Outputs.chunk00246)) (.fork 248 (.fork 247 (.one 247 Outputs.chunk00247) (.one 248
    Outputs.chunk00248)) (.one 249 Outputs.chunk00249)))) (.fork 261 (.fork 258 (.fork 257 (.fork 256 (.one 256
    Outputs.chunk00256) (.one 257 Outputs.chunk00257)) (.one 258 Outputs.chunk00258)) (.fork 260 (.fork 259 (.one 259
    Outputs.chunk00259) (.one 260 Outputs.chunk00260)) (.one 261 Outputs.chunk00261))) (.fork 270 (.fork 269
    (.fork 268 (.one 268 Outputs.chunk00268) (.one 269 Outputs.chunk00269)) (.one 270 Outputs.chunk00270)) (.fork 271
    (.one 271 Outputs.chunk00271) (.one 278 Outputs.chunk00278)))))) (.fork 406 (.fork 327 (.fork 302 (.fork 299
    (.fork 292 (.fork 285 (.one 285 Outputs.chunk00285) (.one 292 Outputs.chunk00292)) (.one 299 Outputs.chunk00299))
    (.fork 301 (.fork 300 (.one 300 Outputs.chunk00300) (.one 301 Outputs.chunk00301)) (.one 302
    Outputs.chunk00302))) (.fork 305 (.fork 304 (.fork 303 (.one 303 Outputs.chunk00303) (.one 304
    Outputs.chunk00304)) (.one 305 Outputs.chunk00305)) (.fork 320 (.fork 312 (.one 312 Outputs.chunk00312) (.one 320
    Outputs.chunk00320)) (.one 327 Outputs.chunk00327)))) (.fork 363 (.fork 342 (.fork 341 (.fork 334 (.one 334
    Outputs.chunk00334) (.one 341 Outputs.chunk00341)) (.one 342 Outputs.chunk00342)) (.fork 356 (.fork 349 (.one 349
    Outputs.chunk00349) (.one 356 Outputs.chunk00356)) (.one 363 Outputs.chunk00363))) (.fork 385 (.fork 377
    (.fork 370 (.one 370 Outputs.chunk00370) (.one 377 Outputs.chunk00377)) (.one 385 Outputs.chunk00385)) (.fork 399
    (.fork 392 (.one 392 Outputs.chunk00392) (.one 399 Outputs.chunk00399)) (.one 406 Outputs.chunk00406)))))
    (.fork 418 (.fork 412 (.fork 409 (.fork 408 (.fork 407 (.one 407 Outputs.chunk00407) (.one 408
    Outputs.chunk00408)) (.one 409 Outputs.chunk00409)) (.fork 411 (.fork 410 (.one 410 Outputs.chunk00410) (.one 411
    Outputs.chunk00411)) (.one 412 Outputs.chunk00412))) (.fork 415 (.fork 414 (.fork 413 (.one 413
    Outputs.chunk00413) (.one 414 Outputs.chunk00414)) (.one 415 Outputs.chunk00415)) (.fork 417 (.fork 416 (.one 416
    Outputs.chunk00416) (.one 417 Outputs.chunk00417)) (.one 418 Outputs.chunk00418)))) (.fork 424 (.fork 421
    (.fork 420 (.fork 419 (.one 419 Outputs.chunk00419) (.one 420 Outputs.chunk00420)) (.one 421 Outputs.chunk00421))
    (.fork 423 (.fork 422 (.one 422 Outputs.chunk00422) (.one 423 Outputs.chunk00423)) (.one 424
    Outputs.chunk00424))) (.fork 427 (.fork 426 (.fork 425 (.one 425 Outputs.chunk00425) (.one 426
    Outputs.chunk00426)) (.one 427 Outputs.chunk00427)) (.fork 428 (.one 428 Outputs.chunk00428) (.one 429
    Outputs.chunk00429))))))) (.fork 478 (.fork 454 (.fork 441 (.fork 435 (.fork 432 (.fork 431 (.fork 430 (.one 430
    Outputs.chunk00430) (.one 431 Outputs.chunk00431)) (.one 432 Outputs.chunk00432)) (.fork 434 (.fork 433 (.one 433
    Outputs.chunk00433) (.one 434 Outputs.chunk00434)) (.one 435 Outputs.chunk00435))) (.fork 438 (.fork 437
    (.fork 436 (.one 436 Outputs.chunk00436) (.one 437 Outputs.chunk00437)) (.one 438 Outputs.chunk00438)) (.fork 440
    (.fork 439 (.one 439 Outputs.chunk00439) (.one 440 Outputs.chunk00440)) (.one 441 Outputs.chunk00441))))
    (.fork 447 (.fork 444 (.fork 443 (.fork 442 (.one 442 Outputs.chunk00442) (.one 443 Outputs.chunk00443))
    (.one 444 Outputs.chunk00444)) (.fork 446 (.fork 445 (.one 445 Outputs.chunk00445) (.one 446 Outputs.chunk00446))
    (.one 447 Outputs.chunk00447))) (.fork 450 (.fork 449 (.fork 448 (.one 448 Outputs.chunk00448) (.one 449
    Outputs.chunk00449)) (.one 450 Outputs.chunk00450)) (.fork 453 (.fork 451 (.one 451 Outputs.chunk00451) (.one 453
    Outputs.chunk00453)) (.one 454 Outputs.chunk00454))))) (.fork 467 (.fork 461 (.fork 457 (.fork 456 (.fork 455
    (.one 455 Outputs.chunk00455) (.one 456 Outputs.chunk00456)) (.one 457 Outputs.chunk00457)) (.fork 460 (.fork 458
    (.one 458 Outputs.chunk00458) (.one 460 Outputs.chunk00460)) (.one 461 Outputs.chunk00461))) (.fork 464
    (.fork 463 (.fork 462 (.one 462 Outputs.chunk00462) (.one 463 Outputs.chunk00463)) (.one 464 Outputs.chunk00464))
    (.fork 466 (.fork 465 (.one 465 Outputs.chunk00465) (.one 466 Outputs.chunk00466)) (.one 467
    Outputs.chunk00467)))) (.fork 473 (.fork 470 (.fork 469 (.fork 468 (.one 468 Outputs.chunk00468) (.one 469
    Outputs.chunk00469)) (.one 470 Outputs.chunk00470)) (.fork 472 (.fork 471 (.one 471 Outputs.chunk00471) (.one 472
    Outputs.chunk00472)) (.one 473 Outputs.chunk00473))) (.fork 476 (.fork 475 (.fork 474 (.one 474
    Outputs.chunk00474) (.one 475 Outputs.chunk00475)) (.one 476 Outputs.chunk00476)) (.fork 477 (.one 477
    Outputs.chunk00477) (.one 478 Outputs.chunk00478)))))) (.fork 502 (.fork 490 (.fork 484 (.fork 481 (.fork 480
    (.fork 479 (.one 479 Outputs.chunk00479) (.one 480 Outputs.chunk00480)) (.one 481 Outputs.chunk00481)) (.fork 483
    (.fork 482 (.one 482 Outputs.chunk00482) (.one 483 Outputs.chunk00483)) (.one 484 Outputs.chunk00484)))
    (.fork 487 (.fork 486 (.fork 485 (.one 485 Outputs.chunk00485) (.one 486 Outputs.chunk00486)) (.one 487
    Outputs.chunk00487)) (.fork 489 (.fork 488 (.one 488 Outputs.chunk00488) (.one 489 Outputs.chunk00489)) (.one 490
    Outputs.chunk00490)))) (.fork 496 (.fork 493 (.fork 492 (.fork 491 (.one 491 Outputs.chunk00491) (.one 492
    Outputs.chunk00492)) (.one 493 Outputs.chunk00493)) (.fork 495 (.fork 494 (.one 494 Outputs.chunk00494) (.one 495
    Outputs.chunk00495)) (.one 496 Outputs.chunk00496))) (.fork 499 (.fork 498 (.fork 497 (.one 497
    Outputs.chunk00497) (.one 498 Outputs.chunk00498)) (.one 499 Outputs.chunk00499)) (.fork 501 (.fork 500 (.one 500
    Outputs.chunk00500) (.one 501 Outputs.chunk00501)) (.one 502 Outputs.chunk00502))))) (.fork 514 (.fork 508
    (.fork 505 (.fork 504 (.fork 503 (.one 503 Outputs.chunk00503) (.one 504 Outputs.chunk00504)) (.one 505
    Outputs.chunk00505)) (.fork 507 (.fork 506 (.one 506 Outputs.chunk00506) (.one 507 Outputs.chunk00507)) (.one 508
    Outputs.chunk00508))) (.fork 511 (.fork 510 (.fork 509 (.one 509 Outputs.chunk00509) (.one 510
    Outputs.chunk00510)) (.one 511 Outputs.chunk00511)) (.fork 513 (.fork 512 (.one 512 Outputs.chunk00512) (.one 513
    Outputs.chunk00513)) (.one 514 Outputs.chunk00514)))) (.fork 520 (.fork 517 (.fork 516 (.fork 515 (.one 515
    Outputs.chunk00515) (.one 516 Outputs.chunk00516)) (.one 517 Outputs.chunk00517)) (.fork 519 (.fork 518 (.one 518
    Outputs.chunk00518) (.one 519 Outputs.chunk00519)) (.one 520 Outputs.chunk00520))) (.fork 523 (.fork 522
    (.fork 521 (.one 521 Outputs.chunk00521) (.one 522 Outputs.chunk00522)) (.one 523 Outputs.chunk00523)) (.fork 524
    (.one 524 Outputs.chunk00524) (.one 525 Outputs.chunk00525)))))))) (.fork 619 (.fork 572 (.fork 549 (.fork 537
    (.fork 531 (.fork 528 (.fork 527 (.fork 526 (.one 526 Outputs.chunk00526) (.one 527 Outputs.chunk00527))
    (.one 528 Outputs.chunk00528)) (.fork 530 (.fork 529 (.one 529 Outputs.chunk00529) (.one 530 Outputs.chunk00530))
    (.one 531 Outputs.chunk00531))) (.fork 534 (.fork 533 (.fork 532 (.one 532 Outputs.chunk00532) (.one 533
    Outputs.chunk00533)) (.one 534 Outputs.chunk00534)) (.fork 536 (.fork 535 (.one 535 Outputs.chunk00535) (.one 536
    Outputs.chunk00536)) (.one 537 Outputs.chunk00537)))) (.fork 543 (.fork 540 (.fork 539 (.fork 538 (.one 538
    Outputs.chunk00538) (.one 539 Outputs.chunk00539)) (.one 540 Outputs.chunk00540)) (.fork 542 (.fork 541 (.one 541
    Outputs.chunk00541) (.one 542 Outputs.chunk00542)) (.one 543 Outputs.chunk00543))) (.fork 546 (.fork 545
    (.fork 544 (.one 544 Outputs.chunk00544) (.one 545 Outputs.chunk00545)) (.one 546 Outputs.chunk00546)) (.fork 548
    (.fork 547 (.one 547 Outputs.chunk00547) (.one 548 Outputs.chunk00548)) (.one 549 Outputs.chunk00549)))))
    (.fork 561 (.fork 555 (.fork 552 (.fork 551 (.fork 550 (.one 550 Outputs.chunk00550) (.one 551
    Outputs.chunk00551)) (.one 552 Outputs.chunk00552)) (.fork 554 (.fork 553 (.one 553 Outputs.chunk00553) (.one 554
    Outputs.chunk00554)) (.one 555 Outputs.chunk00555))) (.fork 558 (.fork 557 (.fork 556 (.one 556
    Outputs.chunk00556) (.one 557 Outputs.chunk00557)) (.one 558 Outputs.chunk00558)) (.fork 560 (.fork 559 (.one 559
    Outputs.chunk00559) (.one 560 Outputs.chunk00560)) (.one 561 Outputs.chunk00561)))) (.fork 567 (.fork 564
    (.fork 563 (.fork 562 (.one 562 Outputs.chunk00562) (.one 563 Outputs.chunk00563)) (.one 564 Outputs.chunk00564))
    (.fork 566 (.fork 565 (.one 565 Outputs.chunk00565) (.one 566 Outputs.chunk00566)) (.one 567
    Outputs.chunk00567))) (.fork 570 (.fork 569 (.fork 568 (.one 568 Outputs.chunk00568) (.one 569
    Outputs.chunk00569)) (.one 570 Outputs.chunk00570)) (.fork 571 (.one 571 Outputs.chunk00571) (.one 572
    Outputs.chunk00572)))))) (.fork 596 (.fork 584 (.fork 578 (.fork 575 (.fork 574 (.fork 573 (.one 573
    Outputs.chunk00573) (.one 574 Outputs.chunk00574)) (.one 575 Outputs.chunk00575)) (.fork 577 (.fork 576 (.one 576
    Outputs.chunk00576) (.one 577 Outputs.chunk00577)) (.one 578 Outputs.chunk00578))) (.fork 581 (.fork 580
    (.fork 579 (.one 579 Outputs.chunk00579) (.one 580 Outputs.chunk00580)) (.one 581 Outputs.chunk00581)) (.fork 583
    (.fork 582 (.one 582 Outputs.chunk00582) (.one 583 Outputs.chunk00583)) (.one 584 Outputs.chunk00584))))
    (.fork 590 (.fork 587 (.fork 586 (.fork 585 (.one 585 Outputs.chunk00585) (.one 586 Outputs.chunk00586))
    (.one 587 Outputs.chunk00587)) (.fork 589 (.fork 588 (.one 588 Outputs.chunk00588) (.one 589 Outputs.chunk00589))
    (.one 590 Outputs.chunk00590))) (.fork 593 (.fork 592 (.fork 591 (.one 591 Outputs.chunk00591) (.one 592
    Outputs.chunk00592)) (.one 593 Outputs.chunk00593)) (.fork 595 (.fork 594 (.one 594 Outputs.chunk00594) (.one 595
    Outputs.chunk00595)) (.one 596 Outputs.chunk00596))))) (.fork 608 (.fork 602 (.fork 599 (.fork 598 (.fork 597
    (.one 597 Outputs.chunk00597) (.one 598 Outputs.chunk00598)) (.one 599 Outputs.chunk00599)) (.fork 601 (.fork 600
    (.one 600 Outputs.chunk00600) (.one 601 Outputs.chunk00601)) (.one 602 Outputs.chunk00602))) (.fork 605
    (.fork 604 (.fork 603 (.one 603 Outputs.chunk00603) (.one 604 Outputs.chunk00604)) (.one 605 Outputs.chunk00605))
    (.fork 607 (.fork 606 (.one 606 Outputs.chunk00606) (.one 607 Outputs.chunk00607)) (.one 608
    Outputs.chunk00608)))) (.fork 614 (.fork 611 (.fork 610 (.fork 609 (.one 609 Outputs.chunk00609) (.one 610
    Outputs.chunk00610)) (.one 611 Outputs.chunk00611)) (.fork 613 (.fork 612 (.one 612 Outputs.chunk00612) (.one 613
    Outputs.chunk00613)) (.one 614 Outputs.chunk00614))) (.fork 617 (.fork 616 (.fork 615 (.one 615
    Outputs.chunk00615) (.one 616 Outputs.chunk00616)) (.one 617 Outputs.chunk00617)) (.fork 618 (.one 618
    Outputs.chunk00618) (.one 619 Outputs.chunk00619))))))) (.fork 2190 (.fork 643 (.fork 631 (.fork 625 (.fork 622
    (.fork 621 (.fork 620 (.one 620 Outputs.chunk00620) (.one 621 Outputs.chunk00621)) (.one 622 Outputs.chunk00622))
    (.fork 624 (.fork 623 (.one 623 Outputs.chunk00623) (.one 624 Outputs.chunk00624)) (.one 625
    Outputs.chunk00625))) (.fork 628 (.fork 627 (.fork 626 (.one 626 Outputs.chunk00626) (.one 627
    Outputs.chunk00627)) (.one 628 Outputs.chunk00628)) (.fork 630 (.fork 629 (.one 629 Outputs.chunk00629) (.one 630
    Outputs.chunk00630)) (.one 631 Outputs.chunk00631)))) (.fork 637 (.fork 634 (.fork 633 (.fork 632 (.one 632
    Outputs.chunk00632) (.one 633 Outputs.chunk00633)) (.one 634 Outputs.chunk00634)) (.fork 636 (.fork 635 (.one 635
    Outputs.chunk00635) (.one 636 Outputs.chunk00636)) (.one 637 Outputs.chunk00637))) (.fork 640 (.fork 639
    (.fork 638 (.one 638 Outputs.chunk00638) (.one 639 Outputs.chunk00639)) (.one 640 Outputs.chunk00640)) (.fork 642
    (.fork 641 (.one 641 Outputs.chunk00641) (.one 642 Outputs.chunk00642)) (.one 643 Outputs.chunk00643)))))
    (.fork 2179 (.fork 649 (.fork 646 (.fork 645 (.fork 644 (.one 644 Outputs.chunk00644) (.one 645
    Outputs.chunk00645)) (.one 646 Outputs.chunk00646)) (.fork 648 (.fork 647 (.one 647 Outputs.chunk00647) (.one 648
    Outputs.chunk00648)) (.one 649 Outputs.chunk00649))) (.fork 2176 (.fork 663 (.fork 656 (.one 656
    Outputs.chunk00656) (.one 663 Outputs.chunk00663)) (.one 2176 Outputs.chunk02176)) (.fork 2178 (.fork 2177
    (.one 2177 Outputs.chunk02177) (.one 2178 Outputs.chunk02178)) (.one 2179 Outputs.chunk02179)))) (.fork 2185
    (.fork 2182 (.fork 2181 (.fork 2180 (.one 2180 Outputs.chunk02180) (.one 2181 Outputs.chunk02181)) (.one 2182
    Outputs.chunk02182)) (.fork 2184 (.fork 2183 (.one 2183 Outputs.chunk02183) (.one 2184 Outputs.chunk02184))
    (.one 2185 Outputs.chunk02185))) (.fork 2188 (.fork 2187 (.fork 2186 (.one 2186 Outputs.chunk02186) (.one 2187
    Outputs.chunk02187)) (.one 2188 Outputs.chunk02188)) (.fork 2189 (.one 2189 Outputs.chunk02189) (.one 2190
    Outputs.chunk02190)))))) (.fork 2214 (.fork 2202 (.fork 2196 (.fork 2193 (.fork 2192 (.fork 2191 (.one 2191
    Outputs.chunk02191) (.one 2192 Outputs.chunk02192)) (.one 2193 Outputs.chunk02193)) (.fork 2195 (.fork 2194
    (.one 2194 Outputs.chunk02194) (.one 2195 Outputs.chunk02195)) (.one 2196 Outputs.chunk02196))) (.fork 2199
    (.fork 2198 (.fork 2197 (.one 2197 Outputs.chunk02197) (.one 2198 Outputs.chunk02198)) (.one 2199
    Outputs.chunk02199)) (.fork 2201 (.fork 2200 (.one 2200 Outputs.chunk02200) (.one 2201 Outputs.chunk02201))
    (.one 2202 Outputs.chunk02202)))) (.fork 2208 (.fork 2205 (.fork 2204 (.fork 2203 (.one 2203 Outputs.chunk02203)
    (.one 2204 Outputs.chunk02204)) (.one 2205 Outputs.chunk02205)) (.fork 2207 (.fork 2206 (.one 2206
    Outputs.chunk02206) (.one 2207 Outputs.chunk02207)) (.one 2208 Outputs.chunk02208))) (.fork 2211 (.fork 2210
    (.fork 2209 (.one 2209 Outputs.chunk02209) (.one 2210 Outputs.chunk02210)) (.one 2211 Outputs.chunk02211))
    (.fork 2213 (.fork 2212 (.one 2212 Outputs.chunk02212) (.one 2213 Outputs.chunk02213)) (.one 2214
    Outputs.chunk02214))))) (.fork 2226 (.fork 2220 (.fork 2217 (.fork 2216 (.fork 2215 (.one 2215
    Outputs.chunk02215) (.one 2216 Outputs.chunk02216)) (.one 2217 Outputs.chunk02217)) (.fork 2219 (.fork 2218
    (.one 2218 Outputs.chunk02218) (.one 2219 Outputs.chunk02219)) (.one 2220 Outputs.chunk02220))) (.fork 2223
    (.fork 2222 (.fork 2221 (.one 2221 Outputs.chunk02221) (.one 2222 Outputs.chunk02222)) (.one 2223
    Outputs.chunk02223)) (.fork 2225 (.fork 2224 (.one 2224 Outputs.chunk02224) (.one 2225 Outputs.chunk02225))
    (.one 2226 Outputs.chunk02226)))) (.fork 2232 (.fork 2229 (.fork 2228 (.fork 2227 (.one 2227 Outputs.chunk02227)
    (.one 2228 Outputs.chunk02228)) (.one 2229 Outputs.chunk02229)) (.fork 2231 (.fork 2230 (.one 2230
    Outputs.chunk02230) (.one 2231 Outputs.chunk02231)) (.one 2232 Outputs.chunk02232))) (.fork 2235 (.fork 2234
    (.fork 2233 (.one 2233 Outputs.chunk02233) (.one 2234 Outputs.chunk02234)) (.one 2235 Outputs.chunk02235))
    (.fork 2236 (.one 2236 Outputs.chunk02236) (.one 2237 Outputs.chunk02237)))))))))
  cstart := ChunkTree.get (.fork 2 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 2 CopyStarts.chunk00002)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 9 CopyStarts.chunk00009)))
  copy := ChunkTree.get (.fork 173 (.fork 128 (.fork 125 (.one 125 Copies.chunk00125) (.one 128 Copies.chunk00128))
    (.one 173 Copies.chunk00173)) (.fork 174 (.one 174 Copies.chunk00174) (.one 175 Copies.chunk00175)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 17408 to 17415. -/
theorem rows000 : run test 17408 8 = true := by decide +kernel
/-- Rows 17416 to 17423. -/
theorem rows001 : run test 17416 8 = true := by decide +kernel
/-- Rows 17424 to 17431. -/
theorem rows002 : run test 17424 8 = true := by decide +kernel
/-- Rows 17432 to 17439. -/
theorem rows003 : run test 17432 8 = true := by decide +kernel
/-- Rows 17440 to 17447. -/
theorem rows004 : run test 17440 8 = true := by decide +kernel
/-- Rows 17448 to 17455. -/
theorem rows005 : run test 17448 8 = true := by decide +kernel
/-- Rows 17456 to 17463. -/
theorem rows006 : run test 17456 8 = true := by decide +kernel
/-- Rows 17464 to 17471. -/
theorem rows007 : run test 17464 8 = true := by decide +kernel
/-- Rows 17472 to 17479. -/
theorem rows008 : run test 17472 8 = true := by decide +kernel
/-- Rows 17480 to 17487. -/
theorem rows009 : run test 17480 8 = true := by decide +kernel
/-- Rows 17488 to 17495. -/
theorem rows010 : run test 17488 8 = true := by decide +kernel
/-- Rows 17496 to 17503. -/
theorem rows011 : run test 17496 8 = true := by decide +kernel
/-- Rows 17504 to 17511. -/
theorem rows012 : run test 17504 8 = true := by decide +kernel
/-- Rows 17512 to 17519. -/
theorem rows013 : run test 17512 8 = true := by decide +kernel
/-- Rows 17520 to 17527. -/
theorem rows014 : run test 17520 8 = true := by decide +kernel
/-- Rows 17528 to 17535. -/
theorem rows015 : run test 17528 8 = true := by decide +kernel
/-- Rows 17536 to 17543. -/
theorem rows016 : run test 17536 8 = true := by decide +kernel
/-- Rows 17544 to 17551. -/
theorem rows017 : run test 17544 8 = true := by decide +kernel
/-- Rows 17552 to 17559. -/
theorem rows018 : run test 17552 8 = true := by decide +kernel
/-- Rows 17560 to 17567. -/
theorem rows019 : run test 17560 8 = true := by decide +kernel
/-- Rows 17568 to 17575. -/
theorem rows020 : run test 17568 8 = true := by decide +kernel
/-- Rows 17576 to 17583. -/
theorem rows021 : run test 17576 8 = true := by decide +kernel
/-- Rows 17584 to 17591. -/
theorem rows022 : run test 17584 8 = true := by decide +kernel
/-- Rows 17592 to 17599. -/
theorem rows023 : run test 17592 8 = true := by decide +kernel
/-- Rows 17600 to 17607. -/
theorem rows024 : run test 17600 8 = true := by decide +kernel
/-- Rows 17608 to 17615. -/
theorem rows025 : run test 17608 8 = true := by decide +kernel
/-- Rows 17616 to 17623. -/
theorem rows026 : run test 17616 8 = true := by decide +kernel
/-- Rows 17624 to 17631. -/
theorem rows027 : run test 17624 8 = true := by decide +kernel
/-- Rows 17632 to 17639. -/
theorem rows028 : run test 17632 8 = true := by decide +kernel
/-- Rows 17640 to 17647. -/
theorem rows029 : run test 17640 8 = true := by decide +kernel
/-- Rows 17648 to 17655. -/
theorem rows030 : run test 17648 8 = true := by decide +kernel
/-- Rows 17656 to 17663. -/
theorem rows031 : run test 17656 8 = true := by decide +kernel
/-- Rows 17664 to 17671. -/
theorem rows032 : run test 17664 8 = true := by decide +kernel
/-- Rows 17672 to 17679. -/
theorem rows033 : run test 17672 8 = true := by decide +kernel
/-- Rows 17680 to 17687. -/
theorem rows034 : run test 17680 8 = true := by decide +kernel
/-- Rows 17688 to 17695. -/
theorem rows035 : run test 17688 8 = true := by decide +kernel
/-- Rows 17696 to 17703. -/
theorem rows036 : run test 17696 8 = true := by decide +kernel
/-- Rows 17704 to 17711. -/
theorem rows037 : run test 17704 8 = true := by decide +kernel
/-- Rows 17712 to 17719. -/
theorem rows038 : run test 17712 8 = true := by decide +kernel
/-- Rows 17720 to 17727. -/
theorem rows039 : run test 17720 8 = true := by decide +kernel
/-- Rows 17728 to 17735. -/
theorem rows040 : run test 17728 8 = true := by decide +kernel
/-- Rows 17736 to 17743. -/
theorem rows041 : run test 17736 8 = true := by decide +kernel
/-- Rows 17744 to 17751. -/
theorem rows042 : run test 17744 8 = true := by decide +kernel
/-- Rows 17752 to 17759. -/
theorem rows043 : run test 17752 8 = true := by decide +kernel
/-- Rows 17760 to 17767. -/
theorem rows044 : run test 17760 8 = true := by decide +kernel
/-- Rows 17768 to 17775. -/
theorem rows045 : run test 17768 8 = true := by decide +kernel
/-- Rows 17776 to 17783. -/
theorem rows046 : run test 17776 8 = true := by decide +kernel
/-- Rows 17784 to 17791. -/
theorem rows047 : run test 17784 8 = true := by decide +kernel
/-- Rows 17792 to 17799. -/
theorem rows048 : run test 17792 8 = true := by decide +kernel
/-- Rows 17800 to 17807. -/
theorem rows049 : run test 17800 8 = true := by decide +kernel
/-- Rows 17808 to 17815. -/
theorem rows050 : run test 17808 8 = true := by decide +kernel
/-- Rows 17816 to 17823. -/
theorem rows051 : run test 17816 8 = true := by decide +kernel
/-- Rows 17824 to 17831. -/
theorem rows052 : run test 17824 8 = true := by decide +kernel
/-- Rows 17832 to 17839. -/
theorem rows053 : run test 17832 8 = true := by decide +kernel
/-- Rows 17840 to 17847. -/
theorem rows054 : run test 17840 8 = true := by decide +kernel
/-- Rows 17848 to 17855. -/
theorem rows055 : run test 17848 8 = true := by decide +kernel
/-- Rows 17856 to 17863. -/
theorem rows056 : run test 17856 8 = true := by decide +kernel
/-- Rows 17864 to 17871. -/
theorem rows057 : run test 17864 8 = true := by decide +kernel
/-- Rows 17872 to 17879. -/
theorem rows058 : run test 17872 8 = true := by decide +kernel
/-- Rows 17880 to 17887. -/
theorem rows059 : run test 17880 8 = true := by decide +kernel
/-- Rows 17888 to 17895. -/
theorem rows060 : run test 17888 8 = true := by decide +kernel
/-- Rows 17896 to 17903. -/
theorem rows061 : run test 17896 8 = true := by decide +kernel
/-- Rows 17904 to 17911. -/
theorem rows062 : run test 17904 8 = true := by decide +kernel
/-- Rows 17912 to 17919. -/
theorem rows063 : run test 17912 8 = true := by decide +kernel
/-- Rows 17920 to 17927. -/
theorem rows064 : run test 17920 8 = true := by decide +kernel
/-- Rows 17928 to 17935. -/
theorem rows065 : run test 17928 8 = true := by decide +kernel
/-- Rows 17936 to 17943. -/
theorem rows066 : run test 17936 8 = true := by decide +kernel
/-- Rows 17944 to 17951. -/
theorem rows067 : run test 17944 8 = true := by decide +kernel
/-- Rows 17952 to 17959. -/
theorem rows068 : run test 17952 8 = true := by decide +kernel
/-- Rows 17960 to 17967. -/
theorem rows069 : run test 17960 8 = true := by decide +kernel
/-- Rows 17968 to 17975. -/
theorem rows070 : run test 17968 8 = true := by decide +kernel
/-- Rows 17976 to 17983. -/
theorem rows071 : run test 17976 8 = true := by decide +kernel
/-- Rows 17984 to 17991. -/
theorem rows072 : run test 17984 8 = true := by decide +kernel
/-- Rows 17992 to 17999. -/
theorem rows073 : run test 17992 8 = true := by decide +kernel
/-- Rows 18000 to 18007. -/
theorem rows074 : run test 18000 8 = true := by decide +kernel
/-- Rows 18008 to 18015. -/
theorem rows075 : run test 18008 8 = true := by decide +kernel
/-- Rows 18016 to 18023. -/
theorem rows076 : run test 18016 8 = true := by decide +kernel
/-- Rows 18024 to 18031. -/
theorem rows077 : run test 18024 8 = true := by decide +kernel
/-- Rows 18032 to 18039. -/
theorem rows078 : run test 18032 8 = true := by decide +kernel
/-- Rows 18040 to 18047. -/
theorem rows079 : run test 18040 8 = true := by decide +kernel
/-- Rows 18048 to 18055. -/
theorem rows080 : run test 18048 8 = true := by decide +kernel
/-- Rows 18056 to 18063. -/
theorem rows081 : run test 18056 8 = true := by decide +kernel
/-- Rows 18064 to 18071. -/
theorem rows082 : run test 18064 8 = true := by decide +kernel
/-- Rows 18072 to 18079. -/
theorem rows083 : run test 18072 8 = true := by decide +kernel
/-- Rows 18080 to 18087. -/
theorem rows084 : run test 18080 8 = true := by decide +kernel
/-- Rows 18088 to 18095. -/
theorem rows085 : run test 18088 8 = true := by decide +kernel
/-- Rows 18096 to 18103. -/
theorem rows086 : run test 18096 8 = true := by decide +kernel
/-- Rows 18104 to 18111. -/
theorem rows087 : run test 18104 8 = true := by decide +kernel
/-- Rows 18112 to 18119. -/
theorem rows088 : run test 18112 8 = true := by decide +kernel
/-- Rows 18120 to 18127. -/
theorem rows089 : run test 18120 8 = true := by decide +kernel
/-- Rows 18128 to 18135. -/
theorem rows090 : run test 18128 8 = true := by decide +kernel
/-- Rows 18136 to 18143. -/
theorem rows091 : run test 18136 8 = true := by decide +kernel
/-- Rows 18144 to 18151. -/
theorem rows092 : run test 18144 8 = true := by decide +kernel
/-- Rows 18152 to 18159. -/
theorem rows093 : run test 18152 8 = true := by decide +kernel
/-- Rows 18160 to 18167. -/
theorem rows094 : run test 18160 8 = true := by decide +kernel
/-- Rows 18168 to 18175. -/
theorem rows095 : run test 18168 8 = true := by decide +kernel
/-- Rows 18176 to 18183. -/
theorem rows096 : run test 18176 8 = true := by decide +kernel
/-- Rows 18184 to 18191. -/
theorem rows097 : run test 18184 8 = true := by decide +kernel
/-- Rows 18192 to 18199. -/
theorem rows098 : run test 18192 8 = true := by decide +kernel
/-- Rows 18200 to 18207. -/
theorem rows099 : run test 18200 8 = true := by decide +kernel
/-- Rows 18208 to 18215. -/
theorem rows100 : run test 18208 8 = true := by decide +kernel
/-- Rows 18216 to 18223. -/
theorem rows101 : run test 18216 8 = true := by decide +kernel
/-- Rows 18224 to 18231. -/
theorem rows102 : run test 18224 8 = true := by decide +kernel
/-- Rows 18232 to 18239. -/
theorem rows103 : run test 18232 8 = true := by decide +kernel
/-- Rows 18240 to 18247. -/
theorem rows104 : run test 18240 8 = true := by decide +kernel
/-- Rows 18248 to 18255. -/
theorem rows105 : run test 18248 8 = true := by decide +kernel
/-- Rows 18256 to 18263. -/
theorem rows106 : run test 18256 8 = true := by decide +kernel
/-- Rows 18264 to 18271. -/
theorem rows107 : run test 18264 8 = true := by decide +kernel
/-- Rows 18272 to 18279. -/
theorem rows108 : run test 18272 8 = true := by decide +kernel
/-- Rows 18280 to 18287. -/
theorem rows109 : run test 18280 8 = true := by decide +kernel
/-- Rows 18288 to 18295. -/
theorem rows110 : run test 18288 8 = true := by decide +kernel
/-- Rows 18296 to 18303. -/
theorem rows111 : run test 18296 8 = true := by decide +kernel
/-- Rows 18304 to 18311. -/
theorem rows112 : run test 18304 8 = true := by decide +kernel
/-- Rows 18312 to 18319. -/
theorem rows113 : run test 18312 8 = true := by decide +kernel
/-- Rows 18320 to 18327. -/
theorem rows114 : run test 18320 8 = true := by decide +kernel
/-- Rows 18328 to 18335. -/
theorem rows115 : run test 18328 8 = true := by decide +kernel
/-- Rows 18336 to 18343. -/
theorem rows116 : run test 18336 8 = true := by decide +kernel
/-- Rows 18344 to 18351. -/
theorem rows117 : run test 18344 8 = true := by decide +kernel
/-- Rows 18352 to 18359. -/
theorem rows118 : run test 18352 8 = true := by decide +kernel
/-- Rows 18360 to 18367. -/
theorem rows119 : run test 18360 8 = true := by decide +kernel
/-- Rows 18368 to 18375. -/
theorem rows120 : run test 18368 8 = true := by decide +kernel
/-- Rows 18376 to 18383. -/
theorem rows121 : run test 18376 8 = true := by decide +kernel
/-- Rows 18384 to 18391. -/
theorem rows122 : run test 18384 8 = true := by decide +kernel
/-- Rows 18392 to 18399. -/
theorem rows123 : run test 18392 8 = true := by decide +kernel
/-- Rows 18400 to 18407. -/
theorem rows124 : run test 18400 8 = true := by decide +kernel
/-- Rows 18408 to 18415. -/
theorem rows125 : run test 18408 8 = true := by decide +kernel
/-- Rows 18416 to 18423. -/
theorem rows126 : run test 18416 8 = true := by decide +kernel
/-- Rows 18424 to 18431. -/
theorem rows127 : run test 18424 8 = true := by decide +kernel

/-- Rows 17408 to 17535 pass. -/
theorem upto0016 : Upto test 17408 128 :=
  Upto.nil (p := test) (a := 17408) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 17408 to 17663 pass. -/
theorem upto0032 : Upto test 17408 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 17408 to 17791 pass. -/
theorem upto0048 : Upto test 17408 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 17408 to 17919 pass. -/
theorem upto0064 : Upto test 17408 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 17408 to 18047 pass. -/
theorem upto0080 : Upto test 17408 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 17408 to 18175 pass. -/
theorem upto0096 : Upto test 17408 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 17408 to 18303 pass. -/
theorem upto0112 : Upto test 17408 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 17408 to 18431 pass. -/
theorem rows : Upto test 17408 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part017
