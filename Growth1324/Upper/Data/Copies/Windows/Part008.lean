module
public import Growth1324.Upper.Data.Copies.Records.Part007
public import Growth1324.Upper.Data.Copies.Starts.Part000
public import Growth1324.Upper.Data.Rows.Blocks.Part005
public import Growth1324.Upper.Data.Rows.Blocks.Part006
public import Growth1324.Upper.Data.Rows.OutputStarts.Part000
public import Growth1324.Upper.Data.Rows.Outputs.Part088
public import Growth1324.Upper.Data.Rows.Outputs.Part089
public import Growth1324.Upper.Data.Rows.Outputs.Part090
public import Growth1324.Upper.Data.Rows.Outputs.Part091
public import Growth1324.Upper.Data.Rows.Outputs.Part092
public import Growth1324.Upper.Data.Rows.Outputs.Part093
public import Growth1324.Upper.Data.Rows.Outputs.Part094
public import Growth1324.Upper.Data.Rows.Outputs.Part095
public import Growth1324.Upper.Data.Rows.Outputs.Part096
public import Growth1324.Upper.Data.Rows.Outputs.Part097
public import Growth1324.Upper.Data.Rows.Outputs.Part098
public import Growth1324.Upper.Data.Rows.Outputs.Part099
public import Growth1324.Upper.Data.Rows.Outputs.Part100
public import Growth1324.Upper.Data.Rows.Outputs.Part101
public import Growth1324.Upper.Data.Rows.Outputs.Part102
public import Growth1324.Upper.Data.Rows.Outputs.Part103

/-! Records that the copy windows 30 to 34 read, at the fixed chunk sizes.
Each one is a name of a chunk of the record files and holds no second copy. -/

@[expose] public section
namespace WindowRaw
open Growth1324.Upper.Data.Decode

noncomputable def edge00480 : Nat := Edges.chunk00480
noncomputable def edge00481 : Nat := Edges.chunk00481
noncomputable def edge00482 : Nat := Edges.chunk00482
noncomputable def edge00483 : Nat := Edges.chunk00483
noncomputable def edge00484 : Nat := Edges.chunk00484
noncomputable def edge00485 : Nat := Edges.chunk00485
noncomputable def edge00486 : Nat := Edges.chunk00486
noncomputable def edge00487 : Nat := Edges.chunk00487
noncomputable def edge00488 : Nat := Edges.chunk00488
noncomputable def edge00489 : Nat := Edges.chunk00489
noncomputable def edge00490 : Nat := Edges.chunk00490
noncomputable def edge00491 : Nat := Edges.chunk00491
noncomputable def edge00492 : Nat := Edges.chunk00492
noncomputable def edge00493 : Nat := Edges.chunk00493
noncomputable def edge00494 : Nat := Edges.chunk00494
noncomputable def edge00495 : Nat := Edges.chunk00495
noncomputable def start00060 : Nat := OutputStarts.chunk00060
noncomputable def start00061 : Nat := OutputStarts.chunk00061
noncomputable def cstart00060 : Nat := CopyStarts.chunk00060
noncomputable def cstart00061 : Nat := CopyStarts.chunk00061
noncomputable def out06913 : Nat := Outputs.chunk06913
noncomputable def out06914 : Nat := Outputs.chunk06914
noncomputable def out06915 : Nat := Outputs.chunk06915
noncomputable def out06916 : Nat := Outputs.chunk06916
noncomputable def out06917 : Nat := Outputs.chunk06917
noncomputable def out06918 : Nat := Outputs.chunk06918
noncomputable def out06920 : Nat := Outputs.chunk06920
noncomputable def out06977 : Nat := Outputs.chunk06977
noncomputable def out07064 : Nat := Outputs.chunk07064
noncomputable def out07065 : Nat := Outputs.chunk07065
noncomputable def out07066 : Nat := Outputs.chunk07066
noncomputable def out07067 : Nat := Outputs.chunk07067
noncomputable def out07068 : Nat := Outputs.chunk07068
noncomputable def out07071 : Nat := Outputs.chunk07071
noncomputable def copy00555 : Nat := Copies.chunk00555
noncomputable def copy00556 : Nat := Copies.chunk00556
noncomputable def edge00496 : Nat := Edges.chunk00496
noncomputable def edge00497 : Nat := Edges.chunk00497
noncomputable def edge00498 : Nat := Edges.chunk00498
noncomputable def edge00499 : Nat := Edges.chunk00499
noncomputable def edge00500 : Nat := Edges.chunk00500
noncomputable def edge00501 : Nat := Edges.chunk00501
noncomputable def edge00502 : Nat := Edges.chunk00502
noncomputable def edge00503 : Nat := Edges.chunk00503
noncomputable def edge00504 : Nat := Edges.chunk00504
noncomputable def edge00505 : Nat := Edges.chunk00505
noncomputable def edge00506 : Nat := Edges.chunk00506
noncomputable def edge00507 : Nat := Edges.chunk00507
noncomputable def edge00508 : Nat := Edges.chunk00508
noncomputable def edge00509 : Nat := Edges.chunk00509
noncomputable def edge00510 : Nat := Edges.chunk00510
noncomputable def edge00511 : Nat := Edges.chunk00511
noncomputable def start00062 : Nat := OutputStarts.chunk00062
noncomputable def start00063 : Nat := OutputStarts.chunk00063
noncomputable def cstart00062 : Nat := CopyStarts.chunk00062
noncomputable def cstart00063 : Nat := CopyStarts.chunk00063
noncomputable def out07121 : Nat := Outputs.chunk07121
noncomputable def out07123 : Nat := Outputs.chunk07123
noncomputable def out07124 : Nat := Outputs.chunk07124
noncomputable def out07125 : Nat := Outputs.chunk07125
noncomputable def out07128 : Nat := Outputs.chunk07128
noncomputable def out07129 : Nat := Outputs.chunk07129
noncomputable def out07130 : Nat := Outputs.chunk07130
noncomputable def out07131 : Nat := Outputs.chunk07131
noncomputable def out07132 : Nat := Outputs.chunk07132
noncomputable def out07136 : Nat := Outputs.chunk07136
noncomputable def out07137 : Nat := Outputs.chunk07137
noncomputable def out07138 : Nat := Outputs.chunk07138
noncomputable def out07139 : Nat := Outputs.chunk07139
noncomputable def out07140 : Nat := Outputs.chunk07140
noncomputable def out07141 : Nat := Outputs.chunk07141
noncomputable def out07145 : Nat := Outputs.chunk07145
noncomputable def out07147 : Nat := Outputs.chunk07147
noncomputable def out07148 : Nat := Outputs.chunk07148
noncomputable def out07149 : Nat := Outputs.chunk07149
noncomputable def out07150 : Nat := Outputs.chunk07150
noncomputable def out07155 : Nat := Outputs.chunk07155
noncomputable def out07156 : Nat := Outputs.chunk07156
noncomputable def out07157 : Nat := Outputs.chunk07157
noncomputable def out07158 : Nat := Outputs.chunk07158
noncomputable def out07159 : Nat := Outputs.chunk07159
noncomputable def out07164 : Nat := Outputs.chunk07164
noncomputable def out07166 : Nat := Outputs.chunk07166
noncomputable def out07167 : Nat := Outputs.chunk07167
noncomputable def out07168 : Nat := Outputs.chunk07168
noncomputable def out07169 : Nat := Outputs.chunk07169
noncomputable def out07174 : Nat := Outputs.chunk07174
noncomputable def out07175 : Nat := Outputs.chunk07175
noncomputable def out07176 : Nat := Outputs.chunk07176
noncomputable def out07177 : Nat := Outputs.chunk07177
noncomputable def out07178 : Nat := Outputs.chunk07178
noncomputable def out07179 : Nat := Outputs.chunk07179
noncomputable def out07182 : Nat := Outputs.chunk07182
noncomputable def out07232 : Nat := Outputs.chunk07232
noncomputable def out07234 : Nat := Outputs.chunk07234
noncomputable def out07235 : Nat := Outputs.chunk07235
noncomputable def out07236 : Nat := Outputs.chunk07236
noncomputable def out07237 : Nat := Outputs.chunk07237
noncomputable def out07238 : Nat := Outputs.chunk07238
noncomputable def out07242 : Nat := Outputs.chunk07242
noncomputable def out07243 : Nat := Outputs.chunk07243
noncomputable def out07244 : Nat := Outputs.chunk07244
noncomputable def out07245 : Nat := Outputs.chunk07245
noncomputable def out07246 : Nat := Outputs.chunk07246
noncomputable def out07251 : Nat := Outputs.chunk07251
noncomputable def out07252 : Nat := Outputs.chunk07252
noncomputable def out07253 : Nat := Outputs.chunk07253
noncomputable def out07254 : Nat := Outputs.chunk07254
noncomputable def out07255 : Nat := Outputs.chunk07255
noncomputable def out07256 : Nat := Outputs.chunk07256
noncomputable def out07257 : Nat := Outputs.chunk07257
noncomputable def out07261 : Nat := Outputs.chunk07261
noncomputable def out07262 : Nat := Outputs.chunk07262
noncomputable def out07263 : Nat := Outputs.chunk07263
noncomputable def out07264 : Nat := Outputs.chunk07264
noncomputable def out07265 : Nat := Outputs.chunk07265
noncomputable def out07266 : Nat := Outputs.chunk07266
noncomputable def out07269 : Nat := Outputs.chunk07269
noncomputable def out07319 : Nat := Outputs.chunk07319
noncomputable def out07321 : Nat := Outputs.chunk07321
noncomputable def out07322 : Nat := Outputs.chunk07322
noncomputable def out07323 : Nat := Outputs.chunk07323
noncomputable def out07324 : Nat := Outputs.chunk07324
noncomputable def out07325 : Nat := Outputs.chunk07325
noncomputable def out07326 : Nat := Outputs.chunk07326
noncomputable def out07329 : Nat := Outputs.chunk07329
noncomputable def out07331 : Nat := Outputs.chunk07331
noncomputable def out07332 : Nat := Outputs.chunk07332
noncomputable def out07333 : Nat := Outputs.chunk07333
noncomputable def out07334 : Nat := Outputs.chunk07334
noncomputable def out07335 : Nat := Outputs.chunk07335
noncomputable def out07338 : Nat := Outputs.chunk07338
noncomputable def out07388 : Nat := Outputs.chunk07388
noncomputable def out07389 : Nat := Outputs.chunk07389
noncomputable def out07390 : Nat := Outputs.chunk07390
noncomputable def out07391 : Nat := Outputs.chunk07391
noncomputable def out07392 : Nat := Outputs.chunk07392
noncomputable def out07393 : Nat := Outputs.chunk07393
noncomputable def out07395 : Nat := Outputs.chunk07395
noncomputable def out07452 : Nat := Outputs.chunk07452
noncomputable def copy00557 : Nat := Copies.chunk00557
noncomputable def copy00558 : Nat := Copies.chunk00558
noncomputable def copy00559 : Nat := Copies.chunk00559
noncomputable def copy00560 : Nat := Copies.chunk00560
noncomputable def copy00561 : Nat := Copies.chunk00561
noncomputable def copy00562 : Nat := Copies.chunk00562
noncomputable def copy00563 : Nat := Copies.chunk00563
noncomputable def copy00564 : Nat := Copies.chunk00564
noncomputable def copy00565 : Nat := Copies.chunk00565
noncomputable def copy00566 : Nat := Copies.chunk00566
noncomputable def copy00567 : Nat := Copies.chunk00567
noncomputable def copy00568 : Nat := Copies.chunk00568
noncomputable def copy00569 : Nat := Copies.chunk00569
noncomputable def copy00570 : Nat := Copies.chunk00570
noncomputable def copy00571 : Nat := Copies.chunk00571
noncomputable def copy00572 : Nat := Copies.chunk00572
noncomputable def copy00573 : Nat := Copies.chunk00573
noncomputable def edge00512 : Nat := Edges.chunk00512
noncomputable def edge00513 : Nat := Edges.chunk00513
noncomputable def edge00514 : Nat := Edges.chunk00514
noncomputable def edge00515 : Nat := Edges.chunk00515
noncomputable def edge00516 : Nat := Edges.chunk00516
noncomputable def edge00517 : Nat := Edges.chunk00517
noncomputable def edge00518 : Nat := Edges.chunk00518
noncomputable def edge00519 : Nat := Edges.chunk00519
noncomputable def edge00520 : Nat := Edges.chunk00520
noncomputable def edge00521 : Nat := Edges.chunk00521
noncomputable def edge00522 : Nat := Edges.chunk00522
noncomputable def edge00523 : Nat := Edges.chunk00523
noncomputable def edge00524 : Nat := Edges.chunk00524
noncomputable def edge00525 : Nat := Edges.chunk00525
noncomputable def edge00526 : Nat := Edges.chunk00526
noncomputable def edge00527 : Nat := Edges.chunk00527
noncomputable def start00065 : Nat := OutputStarts.chunk00065
noncomputable def cstart00065 : Nat := CopyStarts.chunk00065
noncomputable def out07539 : Nat := Outputs.chunk07539
noncomputable def out07540 : Nat := Outputs.chunk07540
noncomputable def out07541 : Nat := Outputs.chunk07541
noncomputable def out07542 : Nat := Outputs.chunk07542
noncomputable def out07543 : Nat := Outputs.chunk07543
noncomputable def out07546 : Nat := Outputs.chunk07546
noncomputable def out07553 : Nat := Outputs.chunk07553
noncomputable def out07596 : Nat := Outputs.chunk07596
noncomputable def out07597 : Nat := Outputs.chunk07597
noncomputable def out07598 : Nat := Outputs.chunk07598
noncomputable def out07599 : Nat := Outputs.chunk07599
noncomputable def out07600 : Nat := Outputs.chunk07600
noncomputable def out07603 : Nat := Outputs.chunk07603
noncomputable def out07604 : Nat := Outputs.chunk07604
noncomputable def out07605 : Nat := Outputs.chunk07605
noncomputable def out07606 : Nat := Outputs.chunk07606
noncomputable def out07607 : Nat := Outputs.chunk07607
noncomputable def out07611 : Nat := Outputs.chunk07611
noncomputable def out07612 : Nat := Outputs.chunk07612
noncomputable def out07613 : Nat := Outputs.chunk07613
noncomputable def out07614 : Nat := Outputs.chunk07614
noncomputable def out07615 : Nat := Outputs.chunk07615
noncomputable def out07616 : Nat := Outputs.chunk07616
noncomputable def out07620 : Nat := Outputs.chunk07620
noncomputable def out07621 : Nat := Outputs.chunk07621
noncomputable def out07622 : Nat := Outputs.chunk07622
noncomputable def out07623 : Nat := Outputs.chunk07623
noncomputable def out07624 : Nat := Outputs.chunk07624
noncomputable def out07625 : Nat := Outputs.chunk07625
noncomputable def out07629 : Nat := Outputs.chunk07629
noncomputable def out07679 : Nat := Outputs.chunk07679
noncomputable def out07680 : Nat := Outputs.chunk07680
noncomputable def out07681 : Nat := Outputs.chunk07681
noncomputable def out07682 : Nat := Outputs.chunk07682
noncomputable def out07686 : Nat := Outputs.chunk07686
noncomputable def copy00574 : Nat := Copies.chunk00574
noncomputable def copy00575 : Nat := Copies.chunk00575
noncomputable def copy00576 : Nat := Copies.chunk00576
noncomputable def copy00577 : Nat := Copies.chunk00577
noncomputable def copy00578 : Nat := Copies.chunk00578
noncomputable def copy00579 : Nat := Copies.chunk00579
noncomputable def edge00528 : Nat := Edges.chunk00528
noncomputable def edge00529 : Nat := Edges.chunk00529
noncomputable def edge00530 : Nat := Edges.chunk00530
noncomputable def edge00531 : Nat := Edges.chunk00531
noncomputable def edge00532 : Nat := Edges.chunk00532
noncomputable def edge00533 : Nat := Edges.chunk00533
noncomputable def edge00534 : Nat := Edges.chunk00534
noncomputable def edge00535 : Nat := Edges.chunk00535
noncomputable def edge00536 : Nat := Edges.chunk00536
noncomputable def edge00537 : Nat := Edges.chunk00537
noncomputable def edge00538 : Nat := Edges.chunk00538
noncomputable def edge00539 : Nat := Edges.chunk00539
noncomputable def edge00540 : Nat := Edges.chunk00540
noncomputable def edge00541 : Nat := Edges.chunk00541
noncomputable def edge00542 : Nat := Edges.chunk00542
noncomputable def edge00543 : Nat := Edges.chunk00543
noncomputable def start00066 : Nat := OutputStarts.chunk00066
noncomputable def start00067 : Nat := OutputStarts.chunk00067
noncomputable def cstart00066 : Nat := CopyStarts.chunk00066
noncomputable def cstart00067 : Nat := CopyStarts.chunk00067
noncomputable def out07737 : Nat := Outputs.chunk07737
noncomputable def out07738 : Nat := Outputs.chunk07738
noncomputable def out07739 : Nat := Outputs.chunk07739
noncomputable def out07740 : Nat := Outputs.chunk07740
noncomputable def out07741 : Nat := Outputs.chunk07741
noncomputable def out07743 : Nat := Outputs.chunk07743
noncomputable def out07744 : Nat := Outputs.chunk07744
noncomputable def out07801 : Nat := Outputs.chunk07801
noncomputable def out07888 : Nat := Outputs.chunk07888
noncomputable def out07889 : Nat := Outputs.chunk07889
noncomputable def out07890 : Nat := Outputs.chunk07890
noncomputable def out07891 : Nat := Outputs.chunk07891
noncomputable def out07895 : Nat := Outputs.chunk07895
noncomputable def copy00580 : Nat := Copies.chunk00580
noncomputable def copy00581 : Nat := Copies.chunk00581
noncomputable def edge00544 : Nat := Edges.chunk00544
noncomputable def edge00545 : Nat := Edges.chunk00545
noncomputable def edge00546 : Nat := Edges.chunk00546
noncomputable def edge00547 : Nat := Edges.chunk00547
noncomputable def edge00548 : Nat := Edges.chunk00548
noncomputable def edge00549 : Nat := Edges.chunk00549
noncomputable def edge00550 : Nat := Edges.chunk00550
noncomputable def edge00551 : Nat := Edges.chunk00551
noncomputable def edge00552 : Nat := Edges.chunk00552
noncomputable def edge00553 : Nat := Edges.chunk00553
noncomputable def edge00554 : Nat := Edges.chunk00554
noncomputable def edge00555 : Nat := Edges.chunk00555
noncomputable def edge00556 : Nat := Edges.chunk00556
noncomputable def edge00557 : Nat := Edges.chunk00557
noncomputable def edge00558 : Nat := Edges.chunk00558
noncomputable def edge00559 : Nat := Edges.chunk00559
noncomputable def start00068 : Nat := OutputStarts.chunk00068
noncomputable def cstart00068 : Nat := CopyStarts.chunk00068
noncomputable def out07945 : Nat := Outputs.chunk07945
noncomputable def out07946 : Nat := Outputs.chunk07946
noncomputable def out07947 : Nat := Outputs.chunk07947
noncomputable def out07948 : Nat := Outputs.chunk07948
noncomputable def out07949 : Nat := Outputs.chunk07949
noncomputable def out07952 : Nat := Outputs.chunk07952
noncomputable def out08002 : Nat := Outputs.chunk08002
noncomputable def out08003 : Nat := Outputs.chunk08003
noncomputable def out08004 : Nat := Outputs.chunk08004
noncomputable def out08005 : Nat := Outputs.chunk08005
noncomputable def out08006 : Nat := Outputs.chunk08006
noncomputable def out08007 : Nat := Outputs.chunk08007
noncomputable def out08008 : Nat := Outputs.chunk08008
noncomputable def out08009 : Nat := Outputs.chunk08009
noncomputable def out08016 : Nat := Outputs.chunk08016
noncomputable def out08017 : Nat := Outputs.chunk08017
noncomputable def out08067 : Nat := Outputs.chunk08067
noncomputable def copy00582 : Nat := Copies.chunk00582
noncomputable def copy00583 : Nat := Copies.chunk00583
noncomputable def copy00584 : Nat := Copies.chunk00584
noncomputable def copy00585 : Nat := Copies.chunk00585

end WindowRaw
