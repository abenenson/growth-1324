import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part057
import Growth1324.Upper.Data.Rows.Outputs.Part058
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part061

/-! Rows 91136 to 92159 of the row test, window 89 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part089` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part089
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[313,328,329,347,348,349,350,351,352,353,354,355,356,357,358,359],
    [89],[39,41,43,44,45],[3601,3606,3607,3934,3935,3938,3939,3943,3944,3945,3946,3947,3948,3949,3950,3953,3954,3955,
    3956,3957,3958,3959,3960,3961,3963,3964,3965,3966,3967,3968,3969,3970,3971,3974,3975,3976,3977,4503,4504,4505,
    4506,4507,4508,4509,4510,4511,4512,4513,4514,4515,4516,4517,4518,4519,4520,4521,4522,4523,4524,4525,4526,4527,
    4528,4529,4530,4531,4532,4533,4534,4535,4536,4537,4538,4539,4540,4541,4542,4543,4544,4545,4546,4547,4548,4549,
    4550,4551,4552,4553,4554,4555,4556,4557,4558,4559,4560,4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,
    4572,4573,4574,4575,4576,4577,4578,4579,4580,4581,4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592,4593,
    4594,4595,4596,4597,4598,4599,4600,4601,4602,4603,4604,4605,4606,4607,4608,4609,4610,4611,4612,4613,4614,4615,
    4616,4617,4618,4619,4620,4621,4622,4623,4624,4625,4626,4627,4628,4629,4630,4631,4632,4633,4634,4635,4636,4637,
    4638,4639,4640,4641,4642,4643,4644,4645,4646,4647,4648,4649,4650,4651,4652,4653,4654,4655,4656,4657,4658,4659,
    4660,4661,4662,4663,4664,4665,4666,4667,4668,4669,4672,4673,4674,4675,4676,4677,4678,4679,4680,4681,4682,4683,
    4684,4685,4686,4687,4688,4689,4690,4691,4692,4693,4694,4695,4696,4697,4698,4699,4700,4701,4702,4703,4704,4705,
    4706,4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719,4720,4721,4722,4723,4724,4725,4726,4727,
    4728,4729,4730,4731,4732,4733,4734,4735,4736,4737,4738,4739,4740,4741,4742,4743,4744,4745,4746,4747,4748,4749,
    4750,4751,4752,4753,4754,4755,4756,4757,4758,4759,4760,4761,4762,4763,4764,4765,4766,4767,4768,4769,4770,4771,
    4772,4773,4774,4775,4776,4777,4778,4779,4780,4781,4782,4783,4784,4785,4786,4787,4788,4789,4790,4791,4792,4793,
    4794,4795,4796,4797,4798,4799,4800,4801,4802,4803,4804,4805,4806,4807,4808,4809,4810,4811,4812,4813,4814,4815,
    4816,4817,4818,4819,4820,4821,4822,4823,4824,4825,4826,4827],[39,41,44,45],[331,332,334,335,377,379,381,382,383,
    384,385,386,387,388,389,411,412,413,414,416,419,420,421,422,423],[6,7],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 351 (.fork 347 (.fork 328 (.fork 313 (.one 313 Edges.chunk00313) (.one 328
    Edges.chunk00328)) (.fork 329 (.one 329 Edges.chunk00329) (.one 347 Edges.chunk00347))) (.fork 349 (.fork 348
    (.one 348 Edges.chunk00348) (.one 349 Edges.chunk00349)) (.fork 350 (.one 350 Edges.chunk00350) (.one 351
    Edges.chunk00351)))) (.fork 355 (.fork 353 (.fork 352 (.one 352 Edges.chunk00352) (.one 353 Edges.chunk00353))
    (.fork 354 (.one 354 Edges.chunk00354) (.one 355 Edges.chunk00355))) (.fork 357 (.fork 356 (.one 356
    Edges.chunk00356) (.one 357 Edges.chunk00357)) (.fork 358 (.one 358 Edges.chunk00358) (.one 359
    Edges.chunk00359)))))
  gauge := ChunkTree.get (.one 89 Gauges.chunk00089)
  start := ChunkTree.get (.fork 43 (.fork 41 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 41
    OutputStarts.chunk00041)) (.one 43 OutputStarts.chunk00043)) (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 45
    OutputStarts.chunk00045)))
  out := ChunkTree.get (.fork 4645 (.fork 4555 (.fork 4510 (.fork 3960 (.fork 3947 (.fork 3938 (.fork 3607
    (.fork 3606 (.fork 3601 (.one 3601 Outputs.chunk03601) (.one 3606 Outputs.chunk03606)) (.one 3607
    Outputs.chunk03607)) (.fork 3935 (.fork 3934 (.one 3934 Outputs.chunk03934) (.one 3935 Outputs.chunk03935))
    (.one 3938 Outputs.chunk03938))) (.fork 3944 (.fork 3943 (.fork 3939 (.one 3939 Outputs.chunk03939) (.one 3943
    Outputs.chunk03943)) (.one 3944 Outputs.chunk03944)) (.fork 3946 (.fork 3945 (.one 3945 Outputs.chunk03945)
    (.one 3946 Outputs.chunk03946)) (.one 3947 Outputs.chunk03947)))) (.fork 3955 (.fork 3950 (.fork 3949 (.fork 3948
    (.one 3948 Outputs.chunk03948) (.one 3949 Outputs.chunk03949)) (.one 3950 Outputs.chunk03950)) (.fork 3954
    (.fork 3953 (.one 3953 Outputs.chunk03953) (.one 3954 Outputs.chunk03954)) (.one 3955 Outputs.chunk03955)))
    (.fork 3958 (.fork 3957 (.fork 3956 (.one 3956 Outputs.chunk03956) (.one 3957 Outputs.chunk03957)) (.one 3958
    Outputs.chunk03958)) (.fork 3959 (.one 3959 Outputs.chunk03959) (.one 3960 Outputs.chunk03960))))) (.fork 3974
    (.fork 3967 (.fork 3964 (.fork 3963 (.fork 3961 (.one 3961 Outputs.chunk03961) (.one 3963 Outputs.chunk03963))
    (.one 3964 Outputs.chunk03964)) (.fork 3966 (.fork 3965 (.one 3965 Outputs.chunk03965) (.one 3966
    Outputs.chunk03966)) (.one 3967 Outputs.chunk03967))) (.fork 3970 (.fork 3969 (.fork 3968 (.one 3968
    Outputs.chunk03968) (.one 3969 Outputs.chunk03969)) (.one 3970 Outputs.chunk03970)) (.fork 3971 (.one 3971
    Outputs.chunk03971) (.one 3974 Outputs.chunk03974)))) (.fork 4505 (.fork 3977 (.fork 3976 (.fork 3975 (.one 3975
    Outputs.chunk03975) (.one 3976 Outputs.chunk03976)) (.one 3977 Outputs.chunk03977)) (.fork 4504 (.fork 4503
    (.one 4503 Outputs.chunk04503) (.one 4504 Outputs.chunk04504)) (.one 4505 Outputs.chunk04505))) (.fork 4508
    (.fork 4507 (.fork 4506 (.one 4506 Outputs.chunk04506) (.one 4507 Outputs.chunk04507)) (.one 4508
    Outputs.chunk04508)) (.fork 4509 (.one 4509 Outputs.chunk04509) (.one 4510 Outputs.chunk04510)))))) (.fork 4533
    (.fork 4522 (.fork 4516 (.fork 4513 (.fork 4512 (.fork 4511 (.one 4511 Outputs.chunk04511) (.one 4512
    Outputs.chunk04512)) (.one 4513 Outputs.chunk04513)) (.fork 4515 (.fork 4514 (.one 4514 Outputs.chunk04514)
    (.one 4515 Outputs.chunk04515)) (.one 4516 Outputs.chunk04516))) (.fork 4519 (.fork 4518 (.fork 4517 (.one 4517
    Outputs.chunk04517) (.one 4518 Outputs.chunk04518)) (.one 4519 Outputs.chunk04519)) (.fork 4521 (.fork 4520
    (.one 4520 Outputs.chunk04520) (.one 4521 Outputs.chunk04521)) (.one 4522 Outputs.chunk04522)))) (.fork 4528
    (.fork 4525 (.fork 4524 (.fork 4523 (.one 4523 Outputs.chunk04523) (.one 4524 Outputs.chunk04524)) (.one 4525
    Outputs.chunk04525)) (.fork 4527 (.fork 4526 (.one 4526 Outputs.chunk04526) (.one 4527 Outputs.chunk04527))
    (.one 4528 Outputs.chunk04528))) (.fork 4531 (.fork 4530 (.fork 4529 (.one 4529 Outputs.chunk04529) (.one 4530
    Outputs.chunk04530)) (.one 4531 Outputs.chunk04531)) (.fork 4532 (.one 4532 Outputs.chunk04532) (.one 4533
    Outputs.chunk04533))))) (.fork 4544 (.fork 4539 (.fork 4536 (.fork 4535 (.fork 4534 (.one 4534
    Outputs.chunk04534) (.one 4535 Outputs.chunk04535)) (.one 4536 Outputs.chunk04536)) (.fork 4538 (.fork 4537
    (.one 4537 Outputs.chunk04537) (.one 4538 Outputs.chunk04538)) (.one 4539 Outputs.chunk04539))) (.fork 4542
    (.fork 4541 (.fork 4540 (.one 4540 Outputs.chunk04540) (.one 4541 Outputs.chunk04541)) (.one 4542
    Outputs.chunk04542)) (.fork 4543 (.one 4543 Outputs.chunk04543) (.one 4544 Outputs.chunk04544)))) (.fork 4550
    (.fork 4547 (.fork 4546 (.fork 4545 (.one 4545 Outputs.chunk04545) (.one 4546 Outputs.chunk04546)) (.one 4547
    Outputs.chunk04547)) (.fork 4549 (.fork 4548 (.one 4548 Outputs.chunk04548) (.one 4549 Outputs.chunk04549))
    (.one 4550 Outputs.chunk04550))) (.fork 4553 (.fork 4552 (.fork 4551 (.one 4551 Outputs.chunk04551) (.one 4552
    Outputs.chunk04552)) (.one 4553 Outputs.chunk04553)) (.fork 4554 (.one 4554 Outputs.chunk04554) (.one 4555
    Outputs.chunk04555))))))) (.fork 4600 (.fork 4578 (.fork 4567 (.fork 4561 (.fork 4558 (.fork 4557 (.fork 4556
    (.one 4556 Outputs.chunk04556) (.one 4557 Outputs.chunk04557)) (.one 4558 Outputs.chunk04558)) (.fork 4560
    (.fork 4559 (.one 4559 Outputs.chunk04559) (.one 4560 Outputs.chunk04560)) (.one 4561 Outputs.chunk04561)))
    (.fork 4564 (.fork 4563 (.fork 4562 (.one 4562 Outputs.chunk04562) (.one 4563 Outputs.chunk04563)) (.one 4564
    Outputs.chunk04564)) (.fork 4566 (.fork 4565 (.one 4565 Outputs.chunk04565) (.one 4566 Outputs.chunk04566))
    (.one 4567 Outputs.chunk04567)))) (.fork 4573 (.fork 4570 (.fork 4569 (.fork 4568 (.one 4568 Outputs.chunk04568)
    (.one 4569 Outputs.chunk04569)) (.one 4570 Outputs.chunk04570)) (.fork 4572 (.fork 4571 (.one 4571
    Outputs.chunk04571) (.one 4572 Outputs.chunk04572)) (.one 4573 Outputs.chunk04573))) (.fork 4576 (.fork 4575
    (.fork 4574 (.one 4574 Outputs.chunk04574) (.one 4575 Outputs.chunk04575)) (.one 4576 Outputs.chunk04576))
    (.fork 4577 (.one 4577 Outputs.chunk04577) (.one 4578 Outputs.chunk04578))))) (.fork 4589 (.fork 4584 (.fork 4581
    (.fork 4580 (.fork 4579 (.one 4579 Outputs.chunk04579) (.one 4580 Outputs.chunk04580)) (.one 4581
    Outputs.chunk04581)) (.fork 4583 (.fork 4582 (.one 4582 Outputs.chunk04582) (.one 4583 Outputs.chunk04583))
    (.one 4584 Outputs.chunk04584))) (.fork 4587 (.fork 4586 (.fork 4585 (.one 4585 Outputs.chunk04585) (.one 4586
    Outputs.chunk04586)) (.one 4587 Outputs.chunk04587)) (.fork 4588 (.one 4588 Outputs.chunk04588) (.one 4589
    Outputs.chunk04589)))) (.fork 4595 (.fork 4592 (.fork 4591 (.fork 4590 (.one 4590 Outputs.chunk04590) (.one 4591
    Outputs.chunk04591)) (.one 4592 Outputs.chunk04592)) (.fork 4594 (.fork 4593 (.one 4593 Outputs.chunk04593)
    (.one 4594 Outputs.chunk04594)) (.one 4595 Outputs.chunk04595))) (.fork 4598 (.fork 4597 (.fork 4596 (.one 4596
    Outputs.chunk04596) (.one 4597 Outputs.chunk04597)) (.one 4598 Outputs.chunk04598)) (.fork 4599 (.one 4599
    Outputs.chunk04599) (.one 4600 Outputs.chunk04600)))))) (.fork 4623 (.fork 4612 (.fork 4606 (.fork 4603
    (.fork 4602 (.fork 4601 (.one 4601 Outputs.chunk04601) (.one 4602 Outputs.chunk04602)) (.one 4603
    Outputs.chunk04603)) (.fork 4605 (.fork 4604 (.one 4604 Outputs.chunk04604) (.one 4605 Outputs.chunk04605))
    (.one 4606 Outputs.chunk04606))) (.fork 4609 (.fork 4608 (.fork 4607 (.one 4607 Outputs.chunk04607) (.one 4608
    Outputs.chunk04608)) (.one 4609 Outputs.chunk04609)) (.fork 4611 (.fork 4610 (.one 4610 Outputs.chunk04610)
    (.one 4611 Outputs.chunk04611)) (.one 4612 Outputs.chunk04612)))) (.fork 4618 (.fork 4615 (.fork 4614 (.fork 4613
    (.one 4613 Outputs.chunk04613) (.one 4614 Outputs.chunk04614)) (.one 4615 Outputs.chunk04615)) (.fork 4617
    (.fork 4616 (.one 4616 Outputs.chunk04616) (.one 4617 Outputs.chunk04617)) (.one 4618 Outputs.chunk04618)))
    (.fork 4621 (.fork 4620 (.fork 4619 (.one 4619 Outputs.chunk04619) (.one 4620 Outputs.chunk04620)) (.one 4621
    Outputs.chunk04621)) (.fork 4622 (.one 4622 Outputs.chunk04622) (.one 4623 Outputs.chunk04623))))) (.fork 4634
    (.fork 4629 (.fork 4626 (.fork 4625 (.fork 4624 (.one 4624 Outputs.chunk04624) (.one 4625 Outputs.chunk04625))
    (.one 4626 Outputs.chunk04626)) (.fork 4628 (.fork 4627 (.one 4627 Outputs.chunk04627) (.one 4628
    Outputs.chunk04628)) (.one 4629 Outputs.chunk04629))) (.fork 4632 (.fork 4631 (.fork 4630 (.one 4630
    Outputs.chunk04630) (.one 4631 Outputs.chunk04631)) (.one 4632 Outputs.chunk04632)) (.fork 4633 (.one 4633
    Outputs.chunk04633) (.one 4634 Outputs.chunk04634)))) (.fork 4640 (.fork 4637 (.fork 4636 (.fork 4635 (.one 4635
    Outputs.chunk04635) (.one 4636 Outputs.chunk04636)) (.one 4637 Outputs.chunk04637)) (.fork 4639 (.fork 4638
    (.one 4638 Outputs.chunk04638) (.one 4639 Outputs.chunk04639)) (.one 4640 Outputs.chunk04640))) (.fork 4643
    (.fork 4642 (.fork 4641 (.one 4641 Outputs.chunk04641) (.one 4642 Outputs.chunk04642)) (.one 4643
    Outputs.chunk04643)) (.fork 4644 (.one 4644 Outputs.chunk04644) (.one 4645 Outputs.chunk04645)))))))) (.fork 4737
    (.fork 4692 (.fork 4668 (.fork 4657 (.fork 4651 (.fork 4648 (.fork 4647 (.fork 4646 (.one 4646
    Outputs.chunk04646) (.one 4647 Outputs.chunk04647)) (.one 4648 Outputs.chunk04648)) (.fork 4650 (.fork 4649
    (.one 4649 Outputs.chunk04649) (.one 4650 Outputs.chunk04650)) (.one 4651 Outputs.chunk04651))) (.fork 4654
    (.fork 4653 (.fork 4652 (.one 4652 Outputs.chunk04652) (.one 4653 Outputs.chunk04653)) (.one 4654
    Outputs.chunk04654)) (.fork 4656 (.fork 4655 (.one 4655 Outputs.chunk04655) (.one 4656 Outputs.chunk04656))
    (.one 4657 Outputs.chunk04657)))) (.fork 4663 (.fork 4660 (.fork 4659 (.fork 4658 (.one 4658 Outputs.chunk04658)
    (.one 4659 Outputs.chunk04659)) (.one 4660 Outputs.chunk04660)) (.fork 4662 (.fork 4661 (.one 4661
    Outputs.chunk04661) (.one 4662 Outputs.chunk04662)) (.one 4663 Outputs.chunk04663))) (.fork 4666 (.fork 4665
    (.fork 4664 (.one 4664 Outputs.chunk04664) (.one 4665 Outputs.chunk04665)) (.one 4666 Outputs.chunk04666))
    (.fork 4667 (.one 4667 Outputs.chunk04667) (.one 4668 Outputs.chunk04668))))) (.fork 4681 (.fork 4676 (.fork 4673
    (.fork 4672 (.fork 4669 (.one 4669 Outputs.chunk04669) (.one 4672 Outputs.chunk04672)) (.one 4673
    Outputs.chunk04673)) (.fork 4675 (.fork 4674 (.one 4674 Outputs.chunk04674) (.one 4675 Outputs.chunk04675))
    (.one 4676 Outputs.chunk04676))) (.fork 4679 (.fork 4678 (.fork 4677 (.one 4677 Outputs.chunk04677) (.one 4678
    Outputs.chunk04678)) (.one 4679 Outputs.chunk04679)) (.fork 4680 (.one 4680 Outputs.chunk04680) (.one 4681
    Outputs.chunk04681)))) (.fork 4687 (.fork 4684 (.fork 4683 (.fork 4682 (.one 4682 Outputs.chunk04682) (.one 4683
    Outputs.chunk04683)) (.one 4684 Outputs.chunk04684)) (.fork 4686 (.fork 4685 (.one 4685 Outputs.chunk04685)
    (.one 4686 Outputs.chunk04686)) (.one 4687 Outputs.chunk04687))) (.fork 4690 (.fork 4689 (.fork 4688 (.one 4688
    Outputs.chunk04688) (.one 4689 Outputs.chunk04689)) (.one 4690 Outputs.chunk04690)) (.fork 4691 (.one 4691
    Outputs.chunk04691) (.one 4692 Outputs.chunk04692)))))) (.fork 4715 (.fork 4704 (.fork 4698 (.fork 4695
    (.fork 4694 (.fork 4693 (.one 4693 Outputs.chunk04693) (.one 4694 Outputs.chunk04694)) (.one 4695
    Outputs.chunk04695)) (.fork 4697 (.fork 4696 (.one 4696 Outputs.chunk04696) (.one 4697 Outputs.chunk04697))
    (.one 4698 Outputs.chunk04698))) (.fork 4701 (.fork 4700 (.fork 4699 (.one 4699 Outputs.chunk04699) (.one 4700
    Outputs.chunk04700)) (.one 4701 Outputs.chunk04701)) (.fork 4703 (.fork 4702 (.one 4702 Outputs.chunk04702)
    (.one 4703 Outputs.chunk04703)) (.one 4704 Outputs.chunk04704)))) (.fork 4710 (.fork 4707 (.fork 4706 (.fork 4705
    (.one 4705 Outputs.chunk04705) (.one 4706 Outputs.chunk04706)) (.one 4707 Outputs.chunk04707)) (.fork 4709
    (.fork 4708 (.one 4708 Outputs.chunk04708) (.one 4709 Outputs.chunk04709)) (.one 4710 Outputs.chunk04710)))
    (.fork 4713 (.fork 4712 (.fork 4711 (.one 4711 Outputs.chunk04711) (.one 4712 Outputs.chunk04712)) (.one 4713
    Outputs.chunk04713)) (.fork 4714 (.one 4714 Outputs.chunk04714) (.one 4715 Outputs.chunk04715))))) (.fork 4726
    (.fork 4721 (.fork 4718 (.fork 4717 (.fork 4716 (.one 4716 Outputs.chunk04716) (.one 4717 Outputs.chunk04717))
    (.one 4718 Outputs.chunk04718)) (.fork 4720 (.fork 4719 (.one 4719 Outputs.chunk04719) (.one 4720
    Outputs.chunk04720)) (.one 4721 Outputs.chunk04721))) (.fork 4724 (.fork 4723 (.fork 4722 (.one 4722
    Outputs.chunk04722) (.one 4723 Outputs.chunk04723)) (.one 4724 Outputs.chunk04724)) (.fork 4725 (.one 4725
    Outputs.chunk04725) (.one 4726 Outputs.chunk04726)))) (.fork 4732 (.fork 4729 (.fork 4728 (.fork 4727 (.one 4727
    Outputs.chunk04727) (.one 4728 Outputs.chunk04728)) (.one 4729 Outputs.chunk04729)) (.fork 4731 (.fork 4730
    (.one 4730 Outputs.chunk04730) (.one 4731 Outputs.chunk04731)) (.one 4732 Outputs.chunk04732))) (.fork 4735
    (.fork 4734 (.fork 4733 (.one 4733 Outputs.chunk04733) (.one 4734 Outputs.chunk04734)) (.one 4735
    Outputs.chunk04735)) (.fork 4736 (.one 4736 Outputs.chunk04736) (.one 4737 Outputs.chunk04737))))))) (.fork 4782
    (.fork 4760 (.fork 4749 (.fork 4743 (.fork 4740 (.fork 4739 (.fork 4738 (.one 4738 Outputs.chunk04738) (.one 4739
    Outputs.chunk04739)) (.one 4740 Outputs.chunk04740)) (.fork 4742 (.fork 4741 (.one 4741 Outputs.chunk04741)
    (.one 4742 Outputs.chunk04742)) (.one 4743 Outputs.chunk04743))) (.fork 4746 (.fork 4745 (.fork 4744 (.one 4744
    Outputs.chunk04744) (.one 4745 Outputs.chunk04745)) (.one 4746 Outputs.chunk04746)) (.fork 4748 (.fork 4747
    (.one 4747 Outputs.chunk04747) (.one 4748 Outputs.chunk04748)) (.one 4749 Outputs.chunk04749)))) (.fork 4755
    (.fork 4752 (.fork 4751 (.fork 4750 (.one 4750 Outputs.chunk04750) (.one 4751 Outputs.chunk04751)) (.one 4752
    Outputs.chunk04752)) (.fork 4754 (.fork 4753 (.one 4753 Outputs.chunk04753) (.one 4754 Outputs.chunk04754))
    (.one 4755 Outputs.chunk04755))) (.fork 4758 (.fork 4757 (.fork 4756 (.one 4756 Outputs.chunk04756) (.one 4757
    Outputs.chunk04757)) (.one 4758 Outputs.chunk04758)) (.fork 4759 (.one 4759 Outputs.chunk04759) (.one 4760
    Outputs.chunk04760))))) (.fork 4771 (.fork 4766 (.fork 4763 (.fork 4762 (.fork 4761 (.one 4761
    Outputs.chunk04761) (.one 4762 Outputs.chunk04762)) (.one 4763 Outputs.chunk04763)) (.fork 4765 (.fork 4764
    (.one 4764 Outputs.chunk04764) (.one 4765 Outputs.chunk04765)) (.one 4766 Outputs.chunk04766))) (.fork 4769
    (.fork 4768 (.fork 4767 (.one 4767 Outputs.chunk04767) (.one 4768 Outputs.chunk04768)) (.one 4769
    Outputs.chunk04769)) (.fork 4770 (.one 4770 Outputs.chunk04770) (.one 4771 Outputs.chunk04771)))) (.fork 4777
    (.fork 4774 (.fork 4773 (.fork 4772 (.one 4772 Outputs.chunk04772) (.one 4773 Outputs.chunk04773)) (.one 4774
    Outputs.chunk04774)) (.fork 4776 (.fork 4775 (.one 4775 Outputs.chunk04775) (.one 4776 Outputs.chunk04776))
    (.one 4777 Outputs.chunk04777))) (.fork 4780 (.fork 4779 (.fork 4778 (.one 4778 Outputs.chunk04778) (.one 4779
    Outputs.chunk04779)) (.one 4780 Outputs.chunk04780)) (.fork 4781 (.one 4781 Outputs.chunk04781) (.one 4782
    Outputs.chunk04782)))))) (.fork 4805 (.fork 4794 (.fork 4788 (.fork 4785 (.fork 4784 (.fork 4783 (.one 4783
    Outputs.chunk04783) (.one 4784 Outputs.chunk04784)) (.one 4785 Outputs.chunk04785)) (.fork 4787 (.fork 4786
    (.one 4786 Outputs.chunk04786) (.one 4787 Outputs.chunk04787)) (.one 4788 Outputs.chunk04788))) (.fork 4791
    (.fork 4790 (.fork 4789 (.one 4789 Outputs.chunk04789) (.one 4790 Outputs.chunk04790)) (.one 4791
    Outputs.chunk04791)) (.fork 4793 (.fork 4792 (.one 4792 Outputs.chunk04792) (.one 4793 Outputs.chunk04793))
    (.one 4794 Outputs.chunk04794)))) (.fork 4800 (.fork 4797 (.fork 4796 (.fork 4795 (.one 4795 Outputs.chunk04795)
    (.one 4796 Outputs.chunk04796)) (.one 4797 Outputs.chunk04797)) (.fork 4799 (.fork 4798 (.one 4798
    Outputs.chunk04798) (.one 4799 Outputs.chunk04799)) (.one 4800 Outputs.chunk04800))) (.fork 4803 (.fork 4802
    (.fork 4801 (.one 4801 Outputs.chunk04801) (.one 4802 Outputs.chunk04802)) (.one 4803 Outputs.chunk04803))
    (.fork 4804 (.one 4804 Outputs.chunk04804) (.one 4805 Outputs.chunk04805))))) (.fork 4816 (.fork 4811 (.fork 4808
    (.fork 4807 (.fork 4806 (.one 4806 Outputs.chunk04806) (.one 4807 Outputs.chunk04807)) (.one 4808
    Outputs.chunk04808)) (.fork 4810 (.fork 4809 (.one 4809 Outputs.chunk04809) (.one 4810 Outputs.chunk04810))
    (.one 4811 Outputs.chunk04811))) (.fork 4814 (.fork 4813 (.fork 4812 (.one 4812 Outputs.chunk04812) (.one 4813
    Outputs.chunk04813)) (.one 4814 Outputs.chunk04814)) (.fork 4815 (.one 4815 Outputs.chunk04815) (.one 4816
    Outputs.chunk04816)))) (.fork 4822 (.fork 4819 (.fork 4818 (.fork 4817 (.one 4817 Outputs.chunk04817) (.one 4818
    Outputs.chunk04818)) (.one 4819 Outputs.chunk04819)) (.fork 4821 (.fork 4820 (.one 4820 Outputs.chunk04820)
    (.one 4821 Outputs.chunk04821)) (.one 4822 Outputs.chunk04822))) (.fork 4825 (.fork 4824 (.fork 4823 (.one 4823
    Outputs.chunk04823) (.one 4824 Outputs.chunk04824)) (.one 4825 Outputs.chunk04825)) (.fork 4826 (.one 4826
    Outputs.chunk04826) (.one 4827 Outputs.chunk04827)))))))))
  cstart := ChunkTree.get (.fork 41 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 41 CopyStarts.chunk00041))
    (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 45 CopyStarts.chunk00045)))
  copy := ChunkTree.get (.fork 387 (.fork 381 (.fork 335 (.fork 332 (.fork 331 (.one 331 Copies.chunk00331) (.one 332
    Copies.chunk00332)) (.fork 334 (.one 334 Copies.chunk00334) (.one 335 Copies.chunk00335))) (.fork 379 (.fork 377
    (.one 377 Copies.chunk00377) (.one 379 Copies.chunk00379)) (.one 381 Copies.chunk00381))) (.fork 384 (.fork 383
    (.fork 382 (.one 382 Copies.chunk00382) (.one 383 Copies.chunk00383)) (.one 384 Copies.chunk00384)) (.fork 386
    (.fork 385 (.one 385 Copies.chunk00385) (.one 386 Copies.chunk00386)) (.one 387 Copies.chunk00387)))) (.fork 414
    (.fork 411 (.fork 389 (.fork 388 (.one 388 Copies.chunk00388) (.one 389 Copies.chunk00389)) (.one 411
    Copies.chunk00411)) (.fork 413 (.fork 412 (.one 412 Copies.chunk00412) (.one 413 Copies.chunk00413)) (.one 414
    Copies.chunk00414))) (.fork 420 (.fork 419 (.fork 416 (.one 416 Copies.chunk00416) (.one 419 Copies.chunk00419))
    (.one 420 Copies.chunk00420)) (.fork 422 (.fork 421 (.one 421 Copies.chunk00421) (.one 422 Copies.chunk00422))
    (.one 423 Copies.chunk00423)))))
  label := ChunkTree.get (.fork 6 (.one 6 Labels.chunk00006) (.one 7 Labels.chunk00007))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 91136 to 91143. -/
theorem rows000 : run test 91136 8 = true := by decide +kernel
/-- Rows 91144 to 91151. -/
theorem rows001 : run test 91144 8 = true := by decide +kernel
/-- Rows 91152 to 91159. -/
theorem rows002 : run test 91152 8 = true := by decide +kernel
/-- Rows 91160 to 91167. -/
theorem rows003 : run test 91160 8 = true := by decide +kernel
/-- Rows 91168 to 91175. -/
theorem rows004 : run test 91168 8 = true := by decide +kernel
/-- Rows 91176 to 91183. -/
theorem rows005 : run test 91176 8 = true := by decide +kernel
/-- Rows 91184 to 91191. -/
theorem rows006 : run test 91184 8 = true := by decide +kernel
/-- Rows 91192 to 91199. -/
theorem rows007 : run test 91192 8 = true := by decide +kernel
/-- Rows 91200 to 91207. -/
theorem rows008 : run test 91200 8 = true := by decide +kernel
/-- Rows 91208 to 91215. -/
theorem rows009 : run test 91208 8 = true := by decide +kernel
/-- Rows 91216 to 91223. -/
theorem rows010 : run test 91216 8 = true := by decide +kernel
/-- Rows 91224 to 91231. -/
theorem rows011 : run test 91224 8 = true := by decide +kernel
/-- Rows 91232 to 91239. -/
theorem rows012 : run test 91232 8 = true := by decide +kernel
/-- Rows 91240 to 91247. -/
theorem rows013 : run test 91240 8 = true := by decide +kernel
/-- Rows 91248 to 91255. -/
theorem rows014 : run test 91248 8 = true := by decide +kernel
/-- Rows 91256 to 91263. -/
theorem rows015 : run test 91256 8 = true := by decide +kernel
/-- Rows 91264 to 91271. -/
theorem rows016 : run test 91264 8 = true := by decide +kernel
/-- Rows 91272 to 91279. -/
theorem rows017 : run test 91272 8 = true := by decide +kernel
/-- Rows 91280 to 91287. -/
theorem rows018 : run test 91280 8 = true := by decide +kernel
/-- Rows 91288 to 91295. -/
theorem rows019 : run test 91288 8 = true := by decide +kernel
/-- Rows 91296 to 91303. -/
theorem rows020 : run test 91296 8 = true := by decide +kernel
/-- Rows 91304 to 91311. -/
theorem rows021 : run test 91304 8 = true := by decide +kernel
/-- Rows 91312 to 91319. -/
theorem rows022 : run test 91312 8 = true := by decide +kernel
/-- Rows 91320 to 91327. -/
theorem rows023 : run test 91320 8 = true := by decide +kernel
/-- Rows 91328 to 91335. -/
theorem rows024 : run test 91328 8 = true := by decide +kernel
/-- Rows 91336 to 91343. -/
theorem rows025 : run test 91336 8 = true := by decide +kernel
/-- Rows 91344 to 91351. -/
theorem rows026 : run test 91344 8 = true := by decide +kernel
/-- Rows 91352 to 91359. -/
theorem rows027 : run test 91352 8 = true := by decide +kernel
/-- Rows 91360 to 91367. -/
theorem rows028 : run test 91360 8 = true := by decide +kernel
/-- Rows 91368 to 91375. -/
theorem rows029 : run test 91368 8 = true := by decide +kernel
/-- Rows 91376 to 91383. -/
theorem rows030 : run test 91376 8 = true := by decide +kernel
/-- Rows 91384 to 91391. -/
theorem rows031 : run test 91384 8 = true := by decide +kernel
/-- Rows 91392 to 91399. -/
theorem rows032 : run test 91392 8 = true := by decide +kernel
/-- Rows 91400 to 91407. -/
theorem rows033 : run test 91400 8 = true := by decide +kernel
/-- Rows 91408 to 91415. -/
theorem rows034 : run test 91408 8 = true := by decide +kernel
/-- Rows 91416 to 91423. -/
theorem rows035 : run test 91416 8 = true := by decide +kernel
/-- Rows 91424 to 91431. -/
theorem rows036 : run test 91424 8 = true := by decide +kernel
/-- Rows 91432 to 91439. -/
theorem rows037 : run test 91432 8 = true := by decide +kernel
/-- Rows 91440 to 91447. -/
theorem rows038 : run test 91440 8 = true := by decide +kernel
/-- Rows 91448 to 91455. -/
theorem rows039 : run test 91448 8 = true := by decide +kernel
/-- Rows 91456 to 91463. -/
theorem rows040 : run test 91456 8 = true := by decide +kernel
/-- Rows 91464 to 91471. -/
theorem rows041 : run test 91464 8 = true := by decide +kernel
/-- Rows 91472 to 91479. -/
theorem rows042 : run test 91472 8 = true := by decide +kernel
/-- Rows 91480 to 91487. -/
theorem rows043 : run test 91480 8 = true := by decide +kernel
/-- Rows 91488 to 91495. -/
theorem rows044 : run test 91488 8 = true := by decide +kernel
/-- Rows 91496 to 91503. -/
theorem rows045 : run test 91496 8 = true := by decide +kernel
/-- Rows 91504 to 91511. -/
theorem rows046 : run test 91504 8 = true := by decide +kernel
/-- Rows 91512 to 91519. -/
theorem rows047 : run test 91512 8 = true := by decide +kernel
/-- Rows 91520 to 91527. -/
theorem rows048 : run test 91520 8 = true := by decide +kernel
/-- Rows 91528 to 91535. -/
theorem rows049 : run test 91528 8 = true := by decide +kernel
/-- Rows 91536 to 91543. -/
theorem rows050 : run test 91536 8 = true := by decide +kernel
/-- Rows 91544 to 91551. -/
theorem rows051 : run test 91544 8 = true := by decide +kernel
/-- Rows 91552 to 91559. -/
theorem rows052 : run test 91552 8 = true := by decide +kernel
/-- Rows 91560 to 91567. -/
theorem rows053 : run test 91560 8 = true := by decide +kernel
/-- Rows 91568 to 91575. -/
theorem rows054 : run test 91568 8 = true := by decide +kernel
/-- Rows 91576 to 91583. -/
theorem rows055 : run test 91576 8 = true := by decide +kernel
/-- Rows 91584 to 91591. -/
theorem rows056 : run test 91584 8 = true := by decide +kernel
/-- Rows 91592 to 91599. -/
theorem rows057 : run test 91592 8 = true := by decide +kernel
/-- Rows 91600 to 91607. -/
theorem rows058 : run test 91600 8 = true := by decide +kernel
/-- Rows 91608 to 91615. -/
theorem rows059 : run test 91608 8 = true := by decide +kernel
/-- Rows 91616 to 91623. -/
theorem rows060 : run test 91616 8 = true := by decide +kernel
/-- Rows 91624 to 91631. -/
theorem rows061 : run test 91624 8 = true := by decide +kernel
/-- Rows 91632 to 91639. -/
theorem rows062 : run test 91632 8 = true := by decide +kernel
/-- Rows 91640 to 91647. -/
theorem rows063 : run test 91640 8 = true := by decide +kernel
/-- Rows 91648 to 91655. -/
theorem rows064 : run test 91648 8 = true := by decide +kernel
/-- Rows 91656 to 91663. -/
theorem rows065 : run test 91656 8 = true := by decide +kernel
/-- Rows 91664 to 91671. -/
theorem rows066 : run test 91664 8 = true := by decide +kernel
/-- Rows 91672 to 91679. -/
theorem rows067 : run test 91672 8 = true := by decide +kernel
/-- Rows 91680 to 91687. -/
theorem rows068 : run test 91680 8 = true := by decide +kernel
/-- Rows 91688 to 91695. -/
theorem rows069 : run test 91688 8 = true := by decide +kernel
/-- Rows 91696 to 91703. -/
theorem rows070 : run test 91696 8 = true := by decide +kernel
/-- Rows 91704 to 91711. -/
theorem rows071 : run test 91704 8 = true := by decide +kernel
/-- Rows 91712 to 91719. -/
theorem rows072 : run test 91712 8 = true := by decide +kernel
/-- Rows 91720 to 91727. -/
theorem rows073 : run test 91720 8 = true := by decide +kernel
/-- Rows 91728 to 91735. -/
theorem rows074 : run test 91728 8 = true := by decide +kernel
/-- Rows 91736 to 91743. -/
theorem rows075 : run test 91736 8 = true := by decide +kernel
/-- Rows 91744 to 91751. -/
theorem rows076 : run test 91744 8 = true := by decide +kernel
/-- Rows 91752 to 91759. -/
theorem rows077 : run test 91752 8 = true := by decide +kernel
/-- Rows 91760 to 91767. -/
theorem rows078 : run test 91760 8 = true := by decide +kernel
/-- Rows 91768 to 91775. -/
theorem rows079 : run test 91768 8 = true := by decide +kernel
/-- Rows 91776 to 91783. -/
theorem rows080 : run test 91776 8 = true := by decide +kernel
/-- Rows 91784 to 91791. -/
theorem rows081 : run test 91784 8 = true := by decide +kernel
/-- Rows 91792 to 91799. -/
theorem rows082 : run test 91792 8 = true := by decide +kernel
/-- Rows 91800 to 91807. -/
theorem rows083 : run test 91800 8 = true := by decide +kernel
/-- Rows 91808 to 91815. -/
theorem rows084 : run test 91808 8 = true := by decide +kernel
/-- Rows 91816 to 91823. -/
theorem rows085 : run test 91816 8 = true := by decide +kernel
/-- Rows 91824 to 91831. -/
theorem rows086 : run test 91824 8 = true := by decide +kernel
/-- Rows 91832 to 91839. -/
theorem rows087 : run test 91832 8 = true := by decide +kernel
/-- Rows 91840 to 91847. -/
theorem rows088 : run test 91840 8 = true := by decide +kernel
/-- Rows 91848 to 91855. -/
theorem rows089 : run test 91848 8 = true := by decide +kernel
/-- Rows 91856 to 91863. -/
theorem rows090 : run test 91856 8 = true := by decide +kernel
/-- Rows 91864 to 91871. -/
theorem rows091 : run test 91864 8 = true := by decide +kernel
/-- Rows 91872 to 91879. -/
theorem rows092 : run test 91872 8 = true := by decide +kernel
/-- Rows 91880 to 91887. -/
theorem rows093 : run test 91880 8 = true := by decide +kernel
/-- Rows 91888 to 91895. -/
theorem rows094 : run test 91888 8 = true := by decide +kernel
/-- Rows 91896 to 91903. -/
theorem rows095 : run test 91896 8 = true := by decide +kernel
/-- Rows 91904 to 91911. -/
theorem rows096 : run test 91904 8 = true := by decide +kernel
/-- Rows 91912 to 91919. -/
theorem rows097 : run test 91912 8 = true := by decide +kernel
/-- Rows 91920 to 91927. -/
theorem rows098 : run test 91920 8 = true := by decide +kernel
/-- Rows 91928 to 91935. -/
theorem rows099 : run test 91928 8 = true := by decide +kernel
/-- Rows 91936 to 91943. -/
theorem rows100 : run test 91936 8 = true := by decide +kernel
/-- Rows 91944 to 91951. -/
theorem rows101 : run test 91944 8 = true := by decide +kernel
/-- Rows 91952 to 91959. -/
theorem rows102 : run test 91952 8 = true := by decide +kernel
/-- Rows 91960 to 91967. -/
theorem rows103 : run test 91960 8 = true := by decide +kernel
/-- Rows 91968 to 91975. -/
theorem rows104 : run test 91968 8 = true := by decide +kernel
/-- Rows 91976 to 91983. -/
theorem rows105 : run test 91976 8 = true := by decide +kernel
/-- Rows 91984 to 91991. -/
theorem rows106 : run test 91984 8 = true := by decide +kernel
/-- Rows 91992 to 91999. -/
theorem rows107 : run test 91992 8 = true := by decide +kernel
/-- Rows 92000 to 92007. -/
theorem rows108 : run test 92000 8 = true := by decide +kernel
/-- Rows 92008 to 92015. -/
theorem rows109 : run test 92008 8 = true := by decide +kernel
/-- Rows 92016 to 92023. -/
theorem rows110 : run test 92016 8 = true := by decide +kernel
/-- Rows 92024 to 92031. -/
theorem rows111 : run test 92024 8 = true := by decide +kernel
/-- Rows 92032 to 92039. -/
theorem rows112 : run test 92032 8 = true := by decide +kernel
/-- Rows 92040 to 92047. -/
theorem rows113 : run test 92040 8 = true := by decide +kernel
/-- Rows 92048 to 92055. -/
theorem rows114 : run test 92048 8 = true := by decide +kernel
/-- Rows 92056 to 92063. -/
theorem rows115 : run test 92056 8 = true := by decide +kernel
/-- Rows 92064 to 92071. -/
theorem rows116 : run test 92064 8 = true := by decide +kernel
/-- Rows 92072 to 92079. -/
theorem rows117 : run test 92072 8 = true := by decide +kernel
/-- Rows 92080 to 92087. -/
theorem rows118 : run test 92080 8 = true := by decide +kernel
/-- Rows 92088 to 92095. -/
theorem rows119 : run test 92088 8 = true := by decide +kernel
/-- Rows 92096 to 92103. -/
theorem rows120 : run test 92096 8 = true := by decide +kernel
/-- Rows 92104 to 92111. -/
theorem rows121 : run test 92104 8 = true := by decide +kernel
/-- Rows 92112 to 92119. -/
theorem rows122 : run test 92112 8 = true := by decide +kernel
/-- Rows 92120 to 92127. -/
theorem rows123 : run test 92120 8 = true := by decide +kernel
/-- Rows 92128 to 92135. -/
theorem rows124 : run test 92128 8 = true := by decide +kernel
/-- Rows 92136 to 92143. -/
theorem rows125 : run test 92136 8 = true := by decide +kernel
/-- Rows 92144 to 92151. -/
theorem rows126 : run test 92144 8 = true := by decide +kernel
/-- Rows 92152 to 92159. -/
theorem rows127 : run test 92152 8 = true := by decide +kernel

/-- Rows 91136 to 91263 pass. -/
theorem upto0016 : Upto test 91136 128 :=
  Upto.nil (p := test) (a := 91136) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 91136 to 91391 pass. -/
theorem upto0032 : Upto test 91136 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 91136 to 91519 pass. -/
theorem upto0048 : Upto test 91136 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 91136 to 91647 pass. -/
theorem upto0064 : Upto test 91136 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 91136 to 91775 pass. -/
theorem upto0080 : Upto test 91136 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 91136 to 91903 pass. -/
theorem upto0096 : Upto test 91136 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 91136 to 92031 pass. -/
theorem upto0112 : Upto test 91136 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 91136 to 92159 pass. -/
theorem rows : Upto test 91136 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part089
