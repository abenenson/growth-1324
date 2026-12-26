import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part058
import Growth1324.Upper.Data.Rows.Outputs.Part059

/-! Rows 89088 to 90111 of the row test, window 87 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part087` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part087
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[301,319,320,334,339,347,348,349,350,351],[87],[37,39,40,41,42,43,44],
    [3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,3328,3329,3330,3331,3332,3333,3334,3335,3760,3761,
    3762,3763,3764,3765,3766,3767,3768,3769,3770,3771,3772,3773,3774,3775,3776,3777,3778,3779,4112,4113,4114,4115,
    4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,4126,4127,4128,4129,4253,4260,4526,4533,4534,4535,4536,4537,
    4538,4539,4540,4541,4542,4543,4544,4545,4546,4547,4548,4549,4550,4551,4552,4553,4554,4555,4556,4557,4558,4559,
    4560,4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,4572,4573,4574,4575,4576,4577,4578,4579,4580,4581,
    4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592,4593,4594,4595,4596,4597,4598,4599,4600,4601,4602,4603,
    4604,4605,4606,4607,4608,4609,4610,4611,4612,4613,4614,4615,4616,4617,4618,4619,4620,4621,4622,4623,4624,4625,
    4626,4627,4628,4629,4630,4631,4632,4633,4634,4635,4636,4637,4638,4639,4640,4641,4642,4643,4644,4645,4646,4647,
    4648,4649,4650,4651,4652,4653,4654,4655,4656,4657,4658,4659,4660,4661,4662,4663],[43,44],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 339 (.fork 320 (.fork 319 (.fork 301 (.one 301 Edges.chunk00301) (.one 319
    Edges.chunk00319)) (.one 320 Edges.chunk00320)) (.fork 334 (.one 334 Edges.chunk00334) (.one 339
    Edges.chunk00339))) (.fork 349 (.fork 348 (.fork 347 (.one 347 Edges.chunk00347) (.one 348 Edges.chunk00348))
    (.one 349 Edges.chunk00349)) (.fork 350 (.one 350 Edges.chunk00350) (.one 351 Edges.chunk00351))))
  gauge := ChunkTree.get (.one 87 Gauges.chunk00087)
  start := ChunkTree.get (.fork 41 (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39
    OutputStarts.chunk00039)) (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 41 OutputStarts.chunk00041)))
    (.fork 43 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 43 OutputStarts.chunk00043)) (.one 44
    OutputStarts.chunk00044)))
  out := ChunkTree.get (.fork 4567 (.fork 4119 (.fork 3763 (.fork 3327 (.fork 3321 (.fork 3318 (.fork 3317
    (.fork 3316 (.one 3316 Outputs.chunk03316) (.one 3317 Outputs.chunk03317)) (.one 3318 Outputs.chunk03318))
    (.fork 3320 (.fork 3319 (.one 3319 Outputs.chunk03319) (.one 3320 Outputs.chunk03320)) (.one 3321
    Outputs.chunk03321))) (.fork 3324 (.fork 3323 (.fork 3322 (.one 3322 Outputs.chunk03322) (.one 3323
    Outputs.chunk03323)) (.one 3324 Outputs.chunk03324)) (.fork 3326 (.fork 3325 (.one 3325 Outputs.chunk03325)
    (.one 3326 Outputs.chunk03326)) (.one 3327 Outputs.chunk03327)))) (.fork 3333 (.fork 3330 (.fork 3329 (.fork 3328
    (.one 3328 Outputs.chunk03328) (.one 3329 Outputs.chunk03329)) (.one 3330 Outputs.chunk03330)) (.fork 3332
    (.fork 3331 (.one 3331 Outputs.chunk03331) (.one 3332 Outputs.chunk03332)) (.one 3333 Outputs.chunk03333)))
    (.fork 3760 (.fork 3335 (.fork 3334 (.one 3334 Outputs.chunk03334) (.one 3335 Outputs.chunk03335)) (.one 3760
    Outputs.chunk03760)) (.fork 3762 (.fork 3761 (.one 3761 Outputs.chunk03761) (.one 3762 Outputs.chunk03762))
    (.one 3763 Outputs.chunk03763))))) (.fork 3775 (.fork 3769 (.fork 3766 (.fork 3765 (.fork 3764 (.one 3764
    Outputs.chunk03764) (.one 3765 Outputs.chunk03765)) (.one 3766 Outputs.chunk03766)) (.fork 3768 (.fork 3767
    (.one 3767 Outputs.chunk03767) (.one 3768 Outputs.chunk03768)) (.one 3769 Outputs.chunk03769))) (.fork 3772
    (.fork 3771 (.fork 3770 (.one 3770 Outputs.chunk03770) (.one 3771 Outputs.chunk03771)) (.one 3772
    Outputs.chunk03772)) (.fork 3774 (.fork 3773 (.one 3773 Outputs.chunk03773) (.one 3774 Outputs.chunk03774))
    (.one 3775 Outputs.chunk03775)))) (.fork 4113 (.fork 3778 (.fork 3777 (.fork 3776 (.one 3776 Outputs.chunk03776)
    (.one 3777 Outputs.chunk03777)) (.one 3778 Outputs.chunk03778)) (.fork 4112 (.fork 3779 (.one 3779
    Outputs.chunk03779) (.one 4112 Outputs.chunk04112)) (.one 4113 Outputs.chunk04113))) (.fork 4116 (.fork 4115
    (.fork 4114 (.one 4114 Outputs.chunk04114) (.one 4115 Outputs.chunk04115)) (.one 4116 Outputs.chunk04116))
    (.fork 4118 (.fork 4117 (.one 4117 Outputs.chunk04117) (.one 4118 Outputs.chunk04118)) (.one 4119
    Outputs.chunk04119)))))) (.fork 4543 (.fork 4260 (.fork 4125 (.fork 4122 (.fork 4121 (.fork 4120 (.one 4120
    Outputs.chunk04120) (.one 4121 Outputs.chunk04121)) (.one 4122 Outputs.chunk04122)) (.fork 4124 (.fork 4123
    (.one 4123 Outputs.chunk04123) (.one 4124 Outputs.chunk04124)) (.one 4125 Outputs.chunk04125))) (.fork 4128
    (.fork 4127 (.fork 4126 (.one 4126 Outputs.chunk04126) (.one 4127 Outputs.chunk04127)) (.one 4128
    Outputs.chunk04128)) (.fork 4253 (.fork 4129 (.one 4129 Outputs.chunk04129) (.one 4253 Outputs.chunk04253))
    (.one 4260 Outputs.chunk04260)))) (.fork 4537 (.fork 4534 (.fork 4533 (.fork 4526 (.one 4526 Outputs.chunk04526)
    (.one 4533 Outputs.chunk04533)) (.one 4534 Outputs.chunk04534)) (.fork 4536 (.fork 4535 (.one 4535
    Outputs.chunk04535) (.one 4536 Outputs.chunk04536)) (.one 4537 Outputs.chunk04537))) (.fork 4540 (.fork 4539
    (.fork 4538 (.one 4538 Outputs.chunk04538) (.one 4539 Outputs.chunk04539)) (.one 4540 Outputs.chunk04540))
    (.fork 4542 (.fork 4541 (.one 4541 Outputs.chunk04541) (.one 4542 Outputs.chunk04542)) (.one 4543
    Outputs.chunk04543))))) (.fork 4555 (.fork 4549 (.fork 4546 (.fork 4545 (.fork 4544 (.one 4544
    Outputs.chunk04544) (.one 4545 Outputs.chunk04545)) (.one 4546 Outputs.chunk04546)) (.fork 4548 (.fork 4547
    (.one 4547 Outputs.chunk04547) (.one 4548 Outputs.chunk04548)) (.one 4549 Outputs.chunk04549))) (.fork 4552
    (.fork 4551 (.fork 4550 (.one 4550 Outputs.chunk04550) (.one 4551 Outputs.chunk04551)) (.one 4552
    Outputs.chunk04552)) (.fork 4554 (.fork 4553 (.one 4553 Outputs.chunk04553) (.one 4554 Outputs.chunk04554))
    (.one 4555 Outputs.chunk04555)))) (.fork 4561 (.fork 4558 (.fork 4557 (.fork 4556 (.one 4556 Outputs.chunk04556)
    (.one 4557 Outputs.chunk04557)) (.one 4558 Outputs.chunk04558)) (.fork 4560 (.fork 4559 (.one 4559
    Outputs.chunk04559) (.one 4560 Outputs.chunk04560)) (.one 4561 Outputs.chunk04561))) (.fork 4564 (.fork 4563
    (.fork 4562 (.one 4562 Outputs.chunk04562) (.one 4563 Outputs.chunk04563)) (.one 4564 Outputs.chunk04564))
    (.fork 4566 (.fork 4565 (.one 4565 Outputs.chunk04565) (.one 4566 Outputs.chunk04566)) (.one 4567
    Outputs.chunk04567))))))) (.fork 4615 (.fork 4591 (.fork 4579 (.fork 4573 (.fork 4570 (.fork 4569 (.fork 4568
    (.one 4568 Outputs.chunk04568) (.one 4569 Outputs.chunk04569)) (.one 4570 Outputs.chunk04570)) (.fork 4572
    (.fork 4571 (.one 4571 Outputs.chunk04571) (.one 4572 Outputs.chunk04572)) (.one 4573 Outputs.chunk04573)))
    (.fork 4576 (.fork 4575 (.fork 4574 (.one 4574 Outputs.chunk04574) (.one 4575 Outputs.chunk04575)) (.one 4576
    Outputs.chunk04576)) (.fork 4578 (.fork 4577 (.one 4577 Outputs.chunk04577) (.one 4578 Outputs.chunk04578))
    (.one 4579 Outputs.chunk04579)))) (.fork 4585 (.fork 4582 (.fork 4581 (.fork 4580 (.one 4580 Outputs.chunk04580)
    (.one 4581 Outputs.chunk04581)) (.one 4582 Outputs.chunk04582)) (.fork 4584 (.fork 4583 (.one 4583
    Outputs.chunk04583) (.one 4584 Outputs.chunk04584)) (.one 4585 Outputs.chunk04585))) (.fork 4588 (.fork 4587
    (.fork 4586 (.one 4586 Outputs.chunk04586) (.one 4587 Outputs.chunk04587)) (.one 4588 Outputs.chunk04588))
    (.fork 4590 (.fork 4589 (.one 4589 Outputs.chunk04589) (.one 4590 Outputs.chunk04590)) (.one 4591
    Outputs.chunk04591))))) (.fork 4603 (.fork 4597 (.fork 4594 (.fork 4593 (.fork 4592 (.one 4592
    Outputs.chunk04592) (.one 4593 Outputs.chunk04593)) (.one 4594 Outputs.chunk04594)) (.fork 4596 (.fork 4595
    (.one 4595 Outputs.chunk04595) (.one 4596 Outputs.chunk04596)) (.one 4597 Outputs.chunk04597))) (.fork 4600
    (.fork 4599 (.fork 4598 (.one 4598 Outputs.chunk04598) (.one 4599 Outputs.chunk04599)) (.one 4600
    Outputs.chunk04600)) (.fork 4602 (.fork 4601 (.one 4601 Outputs.chunk04601) (.one 4602 Outputs.chunk04602))
    (.one 4603 Outputs.chunk04603)))) (.fork 4609 (.fork 4606 (.fork 4605 (.fork 4604 (.one 4604 Outputs.chunk04604)
    (.one 4605 Outputs.chunk04605)) (.one 4606 Outputs.chunk04606)) (.fork 4608 (.fork 4607 (.one 4607
    Outputs.chunk04607) (.one 4608 Outputs.chunk04608)) (.one 4609 Outputs.chunk04609))) (.fork 4612 (.fork 4611
    (.fork 4610 (.one 4610 Outputs.chunk04610) (.one 4611 Outputs.chunk04611)) (.one 4612 Outputs.chunk04612))
    (.fork 4614 (.fork 4613 (.one 4613 Outputs.chunk04613) (.one 4614 Outputs.chunk04614)) (.one 4615
    Outputs.chunk04615)))))) (.fork 4639 (.fork 4627 (.fork 4621 (.fork 4618 (.fork 4617 (.fork 4616 (.one 4616
    Outputs.chunk04616) (.one 4617 Outputs.chunk04617)) (.one 4618 Outputs.chunk04618)) (.fork 4620 (.fork 4619
    (.one 4619 Outputs.chunk04619) (.one 4620 Outputs.chunk04620)) (.one 4621 Outputs.chunk04621))) (.fork 4624
    (.fork 4623 (.fork 4622 (.one 4622 Outputs.chunk04622) (.one 4623 Outputs.chunk04623)) (.one 4624
    Outputs.chunk04624)) (.fork 4626 (.fork 4625 (.one 4625 Outputs.chunk04625) (.one 4626 Outputs.chunk04626))
    (.one 4627 Outputs.chunk04627)))) (.fork 4633 (.fork 4630 (.fork 4629 (.fork 4628 (.one 4628 Outputs.chunk04628)
    (.one 4629 Outputs.chunk04629)) (.one 4630 Outputs.chunk04630)) (.fork 4632 (.fork 4631 (.one 4631
    Outputs.chunk04631) (.one 4632 Outputs.chunk04632)) (.one 4633 Outputs.chunk04633))) (.fork 4636 (.fork 4635
    (.fork 4634 (.one 4634 Outputs.chunk04634) (.one 4635 Outputs.chunk04635)) (.one 4636 Outputs.chunk04636))
    (.fork 4638 (.fork 4637 (.one 4637 Outputs.chunk04637) (.one 4638 Outputs.chunk04638)) (.one 4639
    Outputs.chunk04639))))) (.fork 4651 (.fork 4645 (.fork 4642 (.fork 4641 (.fork 4640 (.one 4640
    Outputs.chunk04640) (.one 4641 Outputs.chunk04641)) (.one 4642 Outputs.chunk04642)) (.fork 4644 (.fork 4643
    (.one 4643 Outputs.chunk04643) (.one 4644 Outputs.chunk04644)) (.one 4645 Outputs.chunk04645))) (.fork 4648
    (.fork 4647 (.fork 4646 (.one 4646 Outputs.chunk04646) (.one 4647 Outputs.chunk04647)) (.one 4648
    Outputs.chunk04648)) (.fork 4650 (.fork 4649 (.one 4649 Outputs.chunk04649) (.one 4650 Outputs.chunk04650))
    (.one 4651 Outputs.chunk04651)))) (.fork 4657 (.fork 4654 (.fork 4653 (.fork 4652 (.one 4652 Outputs.chunk04652)
    (.one 4653 Outputs.chunk04653)) (.one 4654 Outputs.chunk04654)) (.fork 4656 (.fork 4655 (.one 4655
    Outputs.chunk04655) (.one 4656 Outputs.chunk04656)) (.one 4657 Outputs.chunk04657))) (.fork 4660 (.fork 4659
    (.fork 4658 (.one 4658 Outputs.chunk04658) (.one 4659 Outputs.chunk04659)) (.one 4660 Outputs.chunk04660))
    (.fork 4662 (.fork 4661 (.one 4661 Outputs.chunk04661) (.one 4662 Outputs.chunk04662)) (.one 4663
    Outputs.chunk04663))))))))
  cstart := ChunkTree.get (.fork 43 (.one 43 CopyStarts.chunk00043) (.one 44 CopyStarts.chunk00044))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 89088 to 89095. -/
theorem rows000 : run test 89088 8 = true := by decide +kernel
/-- Rows 89096 to 89103. -/
theorem rows001 : run test 89096 8 = true := by decide +kernel
/-- Rows 89104 to 89111. -/
theorem rows002 : run test 89104 8 = true := by decide +kernel
/-- Rows 89112 to 89119. -/
theorem rows003 : run test 89112 8 = true := by decide +kernel
/-- Rows 89120 to 89127. -/
theorem rows004 : run test 89120 8 = true := by decide +kernel
/-- Rows 89128 to 89135. -/
theorem rows005 : run test 89128 8 = true := by decide +kernel
/-- Rows 89136 to 89143. -/
theorem rows006 : run test 89136 8 = true := by decide +kernel
/-- Rows 89144 to 89151. -/
theorem rows007 : run test 89144 8 = true := by decide +kernel
/-- Rows 89152 to 89159. -/
theorem rows008 : run test 89152 8 = true := by decide +kernel
/-- Rows 89160 to 89167. -/
theorem rows009 : run test 89160 8 = true := by decide +kernel
/-- Rows 89168 to 89175. -/
theorem rows010 : run test 89168 8 = true := by decide +kernel
/-- Rows 89176 to 89183. -/
theorem rows011 : run test 89176 8 = true := by decide +kernel
/-- Rows 89184 to 89191. -/
theorem rows012 : run test 89184 8 = true := by decide +kernel
/-- Rows 89192 to 89199. -/
theorem rows013 : run test 89192 8 = true := by decide +kernel
/-- Rows 89200 to 89207. -/
theorem rows014 : run test 89200 8 = true := by decide +kernel
/-- Rows 89208 to 89215. -/
theorem rows015 : run test 89208 8 = true := by decide +kernel
/-- Rows 89216 to 89223. -/
theorem rows016 : run test 89216 8 = true := by decide +kernel
/-- Rows 89224 to 89231. -/
theorem rows017 : run test 89224 8 = true := by decide +kernel
/-- Rows 89232 to 89239. -/
theorem rows018 : run test 89232 8 = true := by decide +kernel
/-- Rows 89240 to 89247. -/
theorem rows019 : run test 89240 8 = true := by decide +kernel
/-- Rows 89248 to 89255. -/
theorem rows020 : run test 89248 8 = true := by decide +kernel
/-- Rows 89256 to 89263. -/
theorem rows021 : run test 89256 8 = true := by decide +kernel
/-- Rows 89264 to 89271. -/
theorem rows022 : run test 89264 8 = true := by decide +kernel
/-- Rows 89272 to 89279. -/
theorem rows023 : run test 89272 8 = true := by decide +kernel
/-- Rows 89280 to 89287. -/
theorem rows024 : run test 89280 8 = true := by decide +kernel
/-- Rows 89288 to 89295. -/
theorem rows025 : run test 89288 8 = true := by decide +kernel
/-- Rows 89296 to 89303. -/
theorem rows026 : run test 89296 8 = true := by decide +kernel
/-- Rows 89304 to 89311. -/
theorem rows027 : run test 89304 8 = true := by decide +kernel
/-- Rows 89312 to 89319. -/
theorem rows028 : run test 89312 8 = true := by decide +kernel
/-- Rows 89320 to 89327. -/
theorem rows029 : run test 89320 8 = true := by decide +kernel
/-- Rows 89328 to 89335. -/
theorem rows030 : run test 89328 8 = true := by decide +kernel
/-- Rows 89336 to 89343. -/
theorem rows031 : run test 89336 8 = true := by decide +kernel
/-- Rows 89344 to 89351. -/
theorem rows032 : run test 89344 8 = true := by decide +kernel
/-- Rows 89352 to 89359. -/
theorem rows033 : run test 89352 8 = true := by decide +kernel
/-- Rows 89360 to 89367. -/
theorem rows034 : run test 89360 8 = true := by decide +kernel
/-- Rows 89368 to 89375. -/
theorem rows035 : run test 89368 8 = true := by decide +kernel
/-- Rows 89376 to 89383. -/
theorem rows036 : run test 89376 8 = true := by decide +kernel
/-- Rows 89384 to 89391. -/
theorem rows037 : run test 89384 8 = true := by decide +kernel
/-- Rows 89392 to 89399. -/
theorem rows038 : run test 89392 8 = true := by decide +kernel
/-- Rows 89400 to 89407. -/
theorem rows039 : run test 89400 8 = true := by decide +kernel
/-- Rows 89408 to 89415. -/
theorem rows040 : run test 89408 8 = true := by decide +kernel
/-- Rows 89416 to 89423. -/
theorem rows041 : run test 89416 8 = true := by decide +kernel
/-- Rows 89424 to 89431. -/
theorem rows042 : run test 89424 8 = true := by decide +kernel
/-- Rows 89432 to 89439. -/
theorem rows043 : run test 89432 8 = true := by decide +kernel
/-- Rows 89440 to 89447. -/
theorem rows044 : run test 89440 8 = true := by decide +kernel
/-- Rows 89448 to 89455. -/
theorem rows045 : run test 89448 8 = true := by decide +kernel
/-- Rows 89456 to 89463. -/
theorem rows046 : run test 89456 8 = true := by decide +kernel
/-- Rows 89464 to 89471. -/
theorem rows047 : run test 89464 8 = true := by decide +kernel
/-- Rows 89472 to 89479. -/
theorem rows048 : run test 89472 8 = true := by decide +kernel
/-- Rows 89480 to 89487. -/
theorem rows049 : run test 89480 8 = true := by decide +kernel
/-- Rows 89488 to 89495. -/
theorem rows050 : run test 89488 8 = true := by decide +kernel
/-- Rows 89496 to 89503. -/
theorem rows051 : run test 89496 8 = true := by decide +kernel
/-- Rows 89504 to 89511. -/
theorem rows052 : run test 89504 8 = true := by decide +kernel
/-- Rows 89512 to 89519. -/
theorem rows053 : run test 89512 8 = true := by decide +kernel
/-- Rows 89520 to 89527. -/
theorem rows054 : run test 89520 8 = true := by decide +kernel
/-- Rows 89528 to 89535. -/
theorem rows055 : run test 89528 8 = true := by decide +kernel
/-- Rows 89536 to 89543. -/
theorem rows056 : run test 89536 8 = true := by decide +kernel
/-- Rows 89544 to 89551. -/
theorem rows057 : run test 89544 8 = true := by decide +kernel
/-- Rows 89552 to 89559. -/
theorem rows058 : run test 89552 8 = true := by decide +kernel
/-- Rows 89560 to 89567. -/
theorem rows059 : run test 89560 8 = true := by decide +kernel
/-- Rows 89568 to 89575. -/
theorem rows060 : run test 89568 8 = true := by decide +kernel
/-- Rows 89576 to 89583. -/
theorem rows061 : run test 89576 8 = true := by decide +kernel
/-- Rows 89584 to 89591. -/
theorem rows062 : run test 89584 8 = true := by decide +kernel
/-- Rows 89592 to 89599. -/
theorem rows063 : run test 89592 8 = true := by decide +kernel
/-- Rows 89600 to 89607. -/
theorem rows064 : run test 89600 8 = true := by decide +kernel
/-- Rows 89608 to 89615. -/
theorem rows065 : run test 89608 8 = true := by decide +kernel
/-- Rows 89616 to 89623. -/
theorem rows066 : run test 89616 8 = true := by decide +kernel
/-- Rows 89624 to 89631. -/
theorem rows067 : run test 89624 8 = true := by decide +kernel
/-- Rows 89632 to 89639. -/
theorem rows068 : run test 89632 8 = true := by decide +kernel
/-- Rows 89640 to 89647. -/
theorem rows069 : run test 89640 8 = true := by decide +kernel
/-- Rows 89648 to 89655. -/
theorem rows070 : run test 89648 8 = true := by decide +kernel
/-- Rows 89656 to 89663. -/
theorem rows071 : run test 89656 8 = true := by decide +kernel
/-- Rows 89664 to 89671. -/
theorem rows072 : run test 89664 8 = true := by decide +kernel
/-- Rows 89672 to 89679. -/
theorem rows073 : run test 89672 8 = true := by decide +kernel
/-- Rows 89680 to 89687. -/
theorem rows074 : run test 89680 8 = true := by decide +kernel
/-- Rows 89688 to 89695. -/
theorem rows075 : run test 89688 8 = true := by decide +kernel
/-- Rows 89696 to 89703. -/
theorem rows076 : run test 89696 8 = true := by decide +kernel
/-- Rows 89704 to 89711. -/
theorem rows077 : run test 89704 8 = true := by decide +kernel
/-- Rows 89712 to 89719. -/
theorem rows078 : run test 89712 8 = true := by decide +kernel
/-- Rows 89720 to 89727. -/
theorem rows079 : run test 89720 8 = true := by decide +kernel
/-- Rows 89728 to 89735. -/
theorem rows080 : run test 89728 8 = true := by decide +kernel
/-- Rows 89736 to 89743. -/
theorem rows081 : run test 89736 8 = true := by decide +kernel
/-- Rows 89744 to 89751. -/
theorem rows082 : run test 89744 8 = true := by decide +kernel
/-- Rows 89752 to 89759. -/
theorem rows083 : run test 89752 8 = true := by decide +kernel
/-- Rows 89760 to 89767. -/
theorem rows084 : run test 89760 8 = true := by decide +kernel
/-- Rows 89768 to 89775. -/
theorem rows085 : run test 89768 8 = true := by decide +kernel
/-- Rows 89776 to 89783. -/
theorem rows086 : run test 89776 8 = true := by decide +kernel
/-- Rows 89784 to 89791. -/
theorem rows087 : run test 89784 8 = true := by decide +kernel
/-- Rows 89792 to 89799. -/
theorem rows088 : run test 89792 8 = true := by decide +kernel
/-- Rows 89800 to 89807. -/
theorem rows089 : run test 89800 8 = true := by decide +kernel
/-- Rows 89808 to 89815. -/
theorem rows090 : run test 89808 8 = true := by decide +kernel
/-- Rows 89816 to 89823. -/
theorem rows091 : run test 89816 8 = true := by decide +kernel
/-- Rows 89824 to 89831. -/
theorem rows092 : run test 89824 8 = true := by decide +kernel
/-- Rows 89832 to 89839. -/
theorem rows093 : run test 89832 8 = true := by decide +kernel
/-- Rows 89840 to 89847. -/
theorem rows094 : run test 89840 8 = true := by decide +kernel
/-- Rows 89848 to 89855. -/
theorem rows095 : run test 89848 8 = true := by decide +kernel
/-- Rows 89856 to 89863. -/
theorem rows096 : run test 89856 8 = true := by decide +kernel
/-- Rows 89864 to 89871. -/
theorem rows097 : run test 89864 8 = true := by decide +kernel
/-- Rows 89872 to 89879. -/
theorem rows098 : run test 89872 8 = true := by decide +kernel
/-- Rows 89880 to 89887. -/
theorem rows099 : run test 89880 8 = true := by decide +kernel
/-- Rows 89888 to 89895. -/
theorem rows100 : run test 89888 8 = true := by decide +kernel
/-- Rows 89896 to 89903. -/
theorem rows101 : run test 89896 8 = true := by decide +kernel
/-- Rows 89904 to 89911. -/
theorem rows102 : run test 89904 8 = true := by decide +kernel
/-- Rows 89912 to 89919. -/
theorem rows103 : run test 89912 8 = true := by decide +kernel
/-- Rows 89920 to 89927. -/
theorem rows104 : run test 89920 8 = true := by decide +kernel
/-- Rows 89928 to 89935. -/
theorem rows105 : run test 89928 8 = true := by decide +kernel
/-- Rows 89936 to 89943. -/
theorem rows106 : run test 89936 8 = true := by decide +kernel
/-- Rows 89944 to 89951. -/
theorem rows107 : run test 89944 8 = true := by decide +kernel
/-- Rows 89952 to 89959. -/
theorem rows108 : run test 89952 8 = true := by decide +kernel
/-- Rows 89960 to 89967. -/
theorem rows109 : run test 89960 8 = true := by decide +kernel
/-- Rows 89968 to 89975. -/
theorem rows110 : run test 89968 8 = true := by decide +kernel
/-- Rows 89976 to 89983. -/
theorem rows111 : run test 89976 8 = true := by decide +kernel
/-- Rows 89984 to 89991. -/
theorem rows112 : run test 89984 8 = true := by decide +kernel
/-- Rows 89992 to 89999. -/
theorem rows113 : run test 89992 8 = true := by decide +kernel
/-- Rows 90000 to 90007. -/
theorem rows114 : run test 90000 8 = true := by decide +kernel
/-- Rows 90008 to 90015. -/
theorem rows115 : run test 90008 8 = true := by decide +kernel
/-- Rows 90016 to 90023. -/
theorem rows116 : run test 90016 8 = true := by decide +kernel
/-- Rows 90024 to 90031. -/
theorem rows117 : run test 90024 8 = true := by decide +kernel
/-- Rows 90032 to 90039. -/
theorem rows118 : run test 90032 8 = true := by decide +kernel
/-- Rows 90040 to 90047. -/
theorem rows119 : run test 90040 8 = true := by decide +kernel
/-- Rows 90048 to 90055. -/
theorem rows120 : run test 90048 8 = true := by decide +kernel
/-- Rows 90056 to 90063. -/
theorem rows121 : run test 90056 8 = true := by decide +kernel
/-- Rows 90064 to 90071. -/
theorem rows122 : run test 90064 8 = true := by decide +kernel
/-- Rows 90072 to 90079. -/
theorem rows123 : run test 90072 8 = true := by decide +kernel
/-- Rows 90080 to 90087. -/
theorem rows124 : run test 90080 8 = true := by decide +kernel
/-- Rows 90088 to 90095. -/
theorem rows125 : run test 90088 8 = true := by decide +kernel
/-- Rows 90096 to 90103. -/
theorem rows126 : run test 90096 8 = true := by decide +kernel
/-- Rows 90104 to 90111. -/
theorem rows127 : run test 90104 8 = true := by decide +kernel

/-- Rows 89088 to 89215 pass. -/
theorem upto0016 : Upto test 89088 128 :=
  Upto.nil (p := test) (a := 89088) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 89088 to 89343 pass. -/
theorem upto0032 : Upto test 89088 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 89088 to 89471 pass. -/
theorem upto0048 : Upto test 89088 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 89088 to 89599 pass. -/
theorem upto0064 : Upto test 89088 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 89088 to 89727 pass. -/
theorem upto0080 : Upto test 89088 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 89088 to 89855 pass. -/
theorem upto0096 : Upto test 89088 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 89088 to 89983 pass. -/
theorem upto0112 : Upto test 89088 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 89088 to 90111 pass. -/
theorem rows : Upto test 89088 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part087
