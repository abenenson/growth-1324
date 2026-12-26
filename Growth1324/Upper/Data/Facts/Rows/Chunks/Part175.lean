import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123

/-! Rows 179200 to 180223 of the row test, window 175 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part175` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part175
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[315,316,317,318,319,320,321,322,323,699,700,701,702,703],[175],[39,
    40,87,88],[3656,3660,3661,3664,3665,3669,3670,3671,3674,3675,3678,3679,3680,3681,3682,3683,3684,3685,3686,3699,
    3703,3704,3705,3708,3709,3713,3714,3715,3716,3718,3719,3724,3725,3726,3729,3731,3732,3733,3734,3735,3736,3737,
    3738,3739,3740,3741,3742,3743,3744,3745,3746,3747,3748,3749,3750,3751,3752,3753,3754,3755,3756,3757,3758,3759,
    3760,3761,3762,3763,3764,3765,3766,3767,3768,3769,3770,3771,3772,3773,3774,3775,3776,3777,3778,3779,3792,3793,
    3794,3795,3797,3798,3802,3803,3804,3805,3806,3807,3808,3809,3811,3812,3813,3814,3815,3816,3817,3818,3819,3820,
    3821,3822,3823,3824,3825,3826,3827,3828,3829,3830,3831,3832,3833,3834,3835,3836,3837,3838,3839,3840,3841,3842,
    3843,3844,3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3857,3858,3859,3860,9537,9538,9539,9540,
    9541,9542,9543,9544,9545,9546,9547,9548,9549,9550,9551,9552,9553,9554,9555,9556,9557,9558,9559,9560,9561,9562,
    9563,9564,9565,9566,9567,9568,9569,9570,9571,9572,9573,9574,9575,9576,9577,9578,9579,9580,9581,9582,9583,9584,
    9585,9586,9587,9588,9589,9590,9591,9592,9593,9594,9595,9596,9597,9598,9599,9600,9601,9602,9603,9604,9605,9606,
    9607,9608],[39,40,87,88],[349,351,353,355,356,357,359,361,364,365,366,369,370,372,663,664,665,666,667,668],[24,
    25],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 321 (.fork 318 (.fork 316 (.fork 315 (.one 315 Edges.chunk00315) (.one 316
    Edges.chunk00316)) (.fork 317 (.one 317 Edges.chunk00317) (.one 318 Edges.chunk00318))) (.fork 320 (.fork 319
    (.one 319 Edges.chunk00319) (.one 320 Edges.chunk00320)) (.one 321 Edges.chunk00321))) (.fork 700 (.fork 323
    (.fork 322 (.one 322 Edges.chunk00322) (.one 323 Edges.chunk00323)) (.fork 699 (.one 699 Edges.chunk00699)
    (.one 700 Edges.chunk00700))) (.fork 702 (.fork 701 (.one 701 Edges.chunk00701) (.one 702 Edges.chunk00702))
    (.one 703 Edges.chunk00703))))
  gauge := ChunkTree.get (.one 175 Gauges.chunk00175)
  start := ChunkTree.get (.fork 40 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 40 OutputStarts.chunk00040))
    (.fork 87 (.one 87 OutputStarts.chunk00087) (.one 88 OutputStarts.chunk00088)))
  out := ChunkTree.get (.fork 3822 (.fork 3750 (.fork 3715 (.fork 3681 (.fork 3670 (.fork 3664 (.fork 3660
    (.fork 3656 (.one 3656 Outputs.chunk03656) (.one 3660 Outputs.chunk03660)) (.fork 3661 (.one 3661
    Outputs.chunk03661) (.one 3664 Outputs.chunk03664))) (.fork 3669 (.fork 3665 (.one 3665 Outputs.chunk03665)
    (.one 3669 Outputs.chunk03669)) (.one 3670 Outputs.chunk03670))) (.fork 3678 (.fork 3674 (.fork 3671 (.one 3671
    Outputs.chunk03671) (.one 3674 Outputs.chunk03674)) (.fork 3675 (.one 3675 Outputs.chunk03675) (.one 3678
    Outputs.chunk03678))) (.fork 3680 (.fork 3679 (.one 3679 Outputs.chunk03679) (.one 3680 Outputs.chunk03680))
    (.one 3681 Outputs.chunk03681)))) (.fork 3703 (.fork 3685 (.fork 3683 (.fork 3682 (.one 3682 Outputs.chunk03682)
    (.one 3683 Outputs.chunk03683)) (.fork 3684 (.one 3684 Outputs.chunk03684) (.one 3685 Outputs.chunk03685)))
    (.fork 3699 (.fork 3686 (.one 3686 Outputs.chunk03686) (.one 3699 Outputs.chunk03699)) (.one 3703
    Outputs.chunk03703))) (.fork 3709 (.fork 3705 (.fork 3704 (.one 3704 Outputs.chunk03704) (.one 3705
    Outputs.chunk03705)) (.fork 3708 (.one 3708 Outputs.chunk03708) (.one 3709 Outputs.chunk03709))) (.fork 3714
    (.fork 3713 (.one 3713 Outputs.chunk03713) (.one 3714 Outputs.chunk03714)) (.one 3715 Outputs.chunk03715)))))
    (.fork 3737 (.fork 3729 (.fork 3724 (.fork 3718 (.fork 3716 (.one 3716 Outputs.chunk03716) (.one 3718
    Outputs.chunk03718)) (.fork 3719 (.one 3719 Outputs.chunk03719) (.one 3724 Outputs.chunk03724))) (.fork 3726
    (.fork 3725 (.one 3725 Outputs.chunk03725) (.one 3726 Outputs.chunk03726)) (.one 3729 Outputs.chunk03729)))
    (.fork 3734 (.fork 3732 (.fork 3731 (.one 3731 Outputs.chunk03731) (.one 3732 Outputs.chunk03732)) (.fork 3733
    (.one 3733 Outputs.chunk03733) (.one 3734 Outputs.chunk03734))) (.fork 3736 (.fork 3735 (.one 3735
    Outputs.chunk03735) (.one 3736 Outputs.chunk03736)) (.one 3737 Outputs.chunk03737)))) (.fork 3744 (.fork 3741
    (.fork 3739 (.fork 3738 (.one 3738 Outputs.chunk03738) (.one 3739 Outputs.chunk03739)) (.fork 3740 (.one 3740
    Outputs.chunk03740) (.one 3741 Outputs.chunk03741))) (.fork 3743 (.fork 3742 (.one 3742 Outputs.chunk03742)
    (.one 3743 Outputs.chunk03743)) (.one 3744 Outputs.chunk03744))) (.fork 3747 (.fork 3746 (.fork 3745 (.one 3745
    Outputs.chunk03745) (.one 3746 Outputs.chunk03746)) (.one 3747 Outputs.chunk03747)) (.fork 3749 (.fork 3748
    (.one 3748 Outputs.chunk03748) (.one 3749 Outputs.chunk03749)) (.one 3750 Outputs.chunk03750)))))) (.fork 3778
    (.fork 3764 (.fork 3757 (.fork 3754 (.fork 3752 (.fork 3751 (.one 3751 Outputs.chunk03751) (.one 3752
    Outputs.chunk03752)) (.fork 3753 (.one 3753 Outputs.chunk03753) (.one 3754 Outputs.chunk03754))) (.fork 3756
    (.fork 3755 (.one 3755 Outputs.chunk03755) (.one 3756 Outputs.chunk03756)) (.one 3757 Outputs.chunk03757)))
    (.fork 3761 (.fork 3759 (.fork 3758 (.one 3758 Outputs.chunk03758) (.one 3759 Outputs.chunk03759)) (.fork 3760
    (.one 3760 Outputs.chunk03760) (.one 3761 Outputs.chunk03761))) (.fork 3763 (.fork 3762 (.one 3762
    Outputs.chunk03762) (.one 3763 Outputs.chunk03763)) (.one 3764 Outputs.chunk03764)))) (.fork 3771 (.fork 3768
    (.fork 3766 (.fork 3765 (.one 3765 Outputs.chunk03765) (.one 3766 Outputs.chunk03766)) (.fork 3767 (.one 3767
    Outputs.chunk03767) (.one 3768 Outputs.chunk03768))) (.fork 3770 (.fork 3769 (.one 3769 Outputs.chunk03769)
    (.one 3770 Outputs.chunk03770)) (.one 3771 Outputs.chunk03771))) (.fork 3775 (.fork 3773 (.fork 3772 (.one 3772
    Outputs.chunk03772) (.one 3773 Outputs.chunk03773)) (.fork 3774 (.one 3774 Outputs.chunk03774) (.one 3775
    Outputs.chunk03775))) (.fork 3777 (.fork 3776 (.one 3776 Outputs.chunk03776) (.one 3777 Outputs.chunk03777))
    (.one 3778 Outputs.chunk03778))))) (.fork 3808 (.fork 3798 (.fork 3794 (.fork 3792 (.fork 3779 (.one 3779
    Outputs.chunk03779) (.one 3792 Outputs.chunk03792)) (.fork 3793 (.one 3793 Outputs.chunk03793) (.one 3794
    Outputs.chunk03794))) (.fork 3797 (.fork 3795 (.one 3795 Outputs.chunk03795) (.one 3797 Outputs.chunk03797))
    (.one 3798 Outputs.chunk03798))) (.fork 3805 (.fork 3803 (.fork 3802 (.one 3802 Outputs.chunk03802) (.one 3803
    Outputs.chunk03803)) (.fork 3804 (.one 3804 Outputs.chunk03804) (.one 3805 Outputs.chunk03805))) (.fork 3807
    (.fork 3806 (.one 3806 Outputs.chunk03806) (.one 3807 Outputs.chunk03807)) (.one 3808 Outputs.chunk03808))))
    (.fork 3816 (.fork 3813 (.fork 3811 (.fork 3809 (.one 3809 Outputs.chunk03809) (.one 3811 Outputs.chunk03811))
    (.fork 3812 (.one 3812 Outputs.chunk03812) (.one 3813 Outputs.chunk03813))) (.fork 3815 (.fork 3814 (.one 3814
    Outputs.chunk03814) (.one 3815 Outputs.chunk03815)) (.one 3816 Outputs.chunk03816))) (.fork 3819 (.fork 3818
    (.fork 3817 (.one 3817 Outputs.chunk03817) (.one 3818 Outputs.chunk03818)) (.one 3819 Outputs.chunk03819))
    (.fork 3821 (.fork 3820 (.one 3820 Outputs.chunk03820) (.one 3821 Outputs.chunk03821)) (.one 3822
    Outputs.chunk03822))))))) (.fork 9553 (.fork 3850 (.fork 3836 (.fork 3829 (.fork 3826 (.fork 3824 (.fork 3823
    (.one 3823 Outputs.chunk03823) (.one 3824 Outputs.chunk03824)) (.fork 3825 (.one 3825 Outputs.chunk03825)
    (.one 3826 Outputs.chunk03826))) (.fork 3828 (.fork 3827 (.one 3827 Outputs.chunk03827) (.one 3828
    Outputs.chunk03828)) (.one 3829 Outputs.chunk03829))) (.fork 3833 (.fork 3831 (.fork 3830 (.one 3830
    Outputs.chunk03830) (.one 3831 Outputs.chunk03831)) (.fork 3832 (.one 3832 Outputs.chunk03832) (.one 3833
    Outputs.chunk03833))) (.fork 3835 (.fork 3834 (.one 3834 Outputs.chunk03834) (.one 3835 Outputs.chunk03835))
    (.one 3836 Outputs.chunk03836)))) (.fork 3843 (.fork 3840 (.fork 3838 (.fork 3837 (.one 3837 Outputs.chunk03837)
    (.one 3838 Outputs.chunk03838)) (.fork 3839 (.one 3839 Outputs.chunk03839) (.one 3840 Outputs.chunk03840)))
    (.fork 3842 (.fork 3841 (.one 3841 Outputs.chunk03841) (.one 3842 Outputs.chunk03842)) (.one 3843
    Outputs.chunk03843))) (.fork 3847 (.fork 3845 (.fork 3844 (.one 3844 Outputs.chunk03844) (.one 3845
    Outputs.chunk03845)) (.fork 3846 (.one 3846 Outputs.chunk03846) (.one 3847 Outputs.chunk03847))) (.fork 3849
    (.fork 3848 (.one 3848 Outputs.chunk03848) (.one 3849 Outputs.chunk03849)) (.one 3850 Outputs.chunk03850)))))
    (.fork 9540 (.fork 3857 (.fork 3854 (.fork 3852 (.fork 3851 (.one 3851 Outputs.chunk03851) (.one 3852
    Outputs.chunk03852)) (.fork 3853 (.one 3853 Outputs.chunk03853) (.one 3854 Outputs.chunk03854))) (.fork 3856
    (.fork 3855 (.one 3855 Outputs.chunk03855) (.one 3856 Outputs.chunk03856)) (.one 3857 Outputs.chunk03857)))
    (.fork 9537 (.fork 3859 (.fork 3858 (.one 3858 Outputs.chunk03858) (.one 3859 Outputs.chunk03859)) (.fork 3860
    (.one 3860 Outputs.chunk03860) (.one 9537 Outputs.chunk09537))) (.fork 9539 (.fork 9538 (.one 9538
    Outputs.chunk09538) (.one 9539 Outputs.chunk09539)) (.one 9540 Outputs.chunk09540)))) (.fork 9547 (.fork 9544
    (.fork 9542 (.fork 9541 (.one 9541 Outputs.chunk09541) (.one 9542 Outputs.chunk09542)) (.fork 9543 (.one 9543
    Outputs.chunk09543) (.one 9544 Outputs.chunk09544))) (.fork 9546 (.fork 9545 (.one 9545 Outputs.chunk09545)
    (.one 9546 Outputs.chunk09546)) (.one 9547 Outputs.chunk09547))) (.fork 9550 (.fork 9549 (.fork 9548 (.one 9548
    Outputs.chunk09548) (.one 9549 Outputs.chunk09549)) (.one 9550 Outputs.chunk09550)) (.fork 9552 (.fork 9551
    (.one 9551 Outputs.chunk09551) (.one 9552 Outputs.chunk09552)) (.one 9553 Outputs.chunk09553)))))) (.fork 9581
    (.fork 9567 (.fork 9560 (.fork 9557 (.fork 9555 (.fork 9554 (.one 9554 Outputs.chunk09554) (.one 9555
    Outputs.chunk09555)) (.fork 9556 (.one 9556 Outputs.chunk09556) (.one 9557 Outputs.chunk09557))) (.fork 9559
    (.fork 9558 (.one 9558 Outputs.chunk09558) (.one 9559 Outputs.chunk09559)) (.one 9560 Outputs.chunk09560)))
    (.fork 9564 (.fork 9562 (.fork 9561 (.one 9561 Outputs.chunk09561) (.one 9562 Outputs.chunk09562)) (.fork 9563
    (.one 9563 Outputs.chunk09563) (.one 9564 Outputs.chunk09564))) (.fork 9566 (.fork 9565 (.one 9565
    Outputs.chunk09565) (.one 9566 Outputs.chunk09566)) (.one 9567 Outputs.chunk09567)))) (.fork 9574 (.fork 9571
    (.fork 9569 (.fork 9568 (.one 9568 Outputs.chunk09568) (.one 9569 Outputs.chunk09569)) (.fork 9570 (.one 9570
    Outputs.chunk09570) (.one 9571 Outputs.chunk09571))) (.fork 9573 (.fork 9572 (.one 9572 Outputs.chunk09572)
    (.one 9573 Outputs.chunk09573)) (.one 9574 Outputs.chunk09574))) (.fork 9578 (.fork 9576 (.fork 9575 (.one 9575
    Outputs.chunk09575) (.one 9576 Outputs.chunk09576)) (.fork 9577 (.one 9577 Outputs.chunk09577) (.one 9578
    Outputs.chunk09578))) (.fork 9580 (.fork 9579 (.one 9579 Outputs.chunk09579) (.one 9580 Outputs.chunk09580))
    (.one 9581 Outputs.chunk09581))))) (.fork 9595 (.fork 9588 (.fork 9585 (.fork 9583 (.fork 9582 (.one 9582
    Outputs.chunk09582) (.one 9583 Outputs.chunk09583)) (.fork 9584 (.one 9584 Outputs.chunk09584) (.one 9585
    Outputs.chunk09585))) (.fork 9587 (.fork 9586 (.one 9586 Outputs.chunk09586) (.one 9587 Outputs.chunk09587))
    (.one 9588 Outputs.chunk09588))) (.fork 9592 (.fork 9590 (.fork 9589 (.one 9589 Outputs.chunk09589) (.one 9590
    Outputs.chunk09590)) (.fork 9591 (.one 9591 Outputs.chunk09591) (.one 9592 Outputs.chunk09592))) (.fork 9594
    (.fork 9593 (.one 9593 Outputs.chunk09593) (.one 9594 Outputs.chunk09594)) (.one 9595 Outputs.chunk09595))))
    (.fork 9602 (.fork 9599 (.fork 9597 (.fork 9596 (.one 9596 Outputs.chunk09596) (.one 9597 Outputs.chunk09597))
    (.fork 9598 (.one 9598 Outputs.chunk09598) (.one 9599 Outputs.chunk09599))) (.fork 9601 (.fork 9600 (.one 9600
    Outputs.chunk09600) (.one 9601 Outputs.chunk09601)) (.one 9602 Outputs.chunk09602))) (.fork 9605 (.fork 9604
    (.fork 9603 (.one 9603 Outputs.chunk09603) (.one 9604 Outputs.chunk09604)) (.one 9605 Outputs.chunk09605))
    (.fork 9607 (.fork 9606 (.one 9606 Outputs.chunk09606) (.one 9607 Outputs.chunk09607)) (.one 9608
    Outputs.chunk09608))))))))
  cstart := ChunkTree.get (.fork 40 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 40 CopyStarts.chunk00040))
    (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 88 CopyStarts.chunk00088)))
  copy := ChunkTree.get (.fork 365 (.fork 356 (.fork 353 (.fork 351 (.fork 349 (.one 349 Copies.chunk00349) (.one 351
    Copies.chunk00351)) (.one 353 Copies.chunk00353)) (.fork 355 (.one 355 Copies.chunk00355) (.one 356
    Copies.chunk00356))) (.fork 361 (.fork 359 (.fork 357 (.one 357 Copies.chunk00357) (.one 359 Copies.chunk00359))
    (.one 361 Copies.chunk00361)) (.fork 364 (.one 364 Copies.chunk00364) (.one 365 Copies.chunk00365)))) (.fork 663
    (.fork 370 (.fork 369 (.fork 366 (.one 366 Copies.chunk00366) (.one 369 Copies.chunk00369)) (.one 370
    Copies.chunk00370)) (.fork 372 (.one 372 Copies.chunk00372) (.one 663 Copies.chunk00663))) (.fork 666 (.fork 665
    (.fork 664 (.one 664 Copies.chunk00664) (.one 665 Copies.chunk00665)) (.one 666 Copies.chunk00666)) (.fork 667
    (.one 667 Copies.chunk00667) (.one 668 Copies.chunk00668)))))
  label := ChunkTree.get (.fork 24 (.one 24 Labels.chunk00024) (.one 25 Labels.chunk00025))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 179200 to 179207. -/
theorem rows000 : run test 179200 8 = true := by decide +kernel
/-- Rows 179208 to 179215. -/
theorem rows001 : run test 179208 8 = true := by decide +kernel
/-- Rows 179216 to 179223. -/
theorem rows002 : run test 179216 8 = true := by decide +kernel
/-- Rows 179224 to 179231. -/
theorem rows003 : run test 179224 8 = true := by decide +kernel
/-- Rows 179232 to 179239. -/
theorem rows004 : run test 179232 8 = true := by decide +kernel
/-- Rows 179240 to 179247. -/
theorem rows005 : run test 179240 8 = true := by decide +kernel
/-- Rows 179248 to 179255. -/
theorem rows006 : run test 179248 8 = true := by decide +kernel
/-- Rows 179256 to 179263. -/
theorem rows007 : run test 179256 8 = true := by decide +kernel
/-- Rows 179264 to 179271. -/
theorem rows008 : run test 179264 8 = true := by decide +kernel
/-- Rows 179272 to 179279. -/
theorem rows009 : run test 179272 8 = true := by decide +kernel
/-- Rows 179280 to 179287. -/
theorem rows010 : run test 179280 8 = true := by decide +kernel
/-- Rows 179288 to 179295. -/
theorem rows011 : run test 179288 8 = true := by decide +kernel
/-- Rows 179296 to 179303. -/
theorem rows012 : run test 179296 8 = true := by decide +kernel
/-- Rows 179304 to 179311. -/
theorem rows013 : run test 179304 8 = true := by decide +kernel
/-- Rows 179312 to 179319. -/
theorem rows014 : run test 179312 8 = true := by decide +kernel
/-- Rows 179320 to 179327. -/
theorem rows015 : run test 179320 8 = true := by decide +kernel
/-- Rows 179328 to 179335. -/
theorem rows016 : run test 179328 8 = true := by decide +kernel
/-- Rows 179336 to 179343. -/
theorem rows017 : run test 179336 8 = true := by decide +kernel
/-- Rows 179344 to 179351. -/
theorem rows018 : run test 179344 8 = true := by decide +kernel
/-- Rows 179352 to 179359. -/
theorem rows019 : run test 179352 8 = true := by decide +kernel
/-- Rows 179360 to 179367. -/
theorem rows020 : run test 179360 8 = true := by decide +kernel
/-- Rows 179368 to 179375. -/
theorem rows021 : run test 179368 8 = true := by decide +kernel
/-- Rows 179376 to 179383. -/
theorem rows022 : run test 179376 8 = true := by decide +kernel
/-- Rows 179384 to 179391. -/
theorem rows023 : run test 179384 8 = true := by decide +kernel
/-- Rows 179392 to 179399. -/
theorem rows024 : run test 179392 8 = true := by decide +kernel
/-- Rows 179400 to 179407. -/
theorem rows025 : run test 179400 8 = true := by decide +kernel
/-- Rows 179408 to 179415. -/
theorem rows026 : run test 179408 8 = true := by decide +kernel
/-- Rows 179416 to 179423. -/
theorem rows027 : run test 179416 8 = true := by decide +kernel
/-- Rows 179424 to 179431. -/
theorem rows028 : run test 179424 8 = true := by decide +kernel
/-- Rows 179432 to 179439. -/
theorem rows029 : run test 179432 8 = true := by decide +kernel
/-- Rows 179440 to 179447. -/
theorem rows030 : run test 179440 8 = true := by decide +kernel
/-- Rows 179448 to 179455. -/
theorem rows031 : run test 179448 8 = true := by decide +kernel
/-- Rows 179456 to 179463. -/
theorem rows032 : run test 179456 8 = true := by decide +kernel
/-- Rows 179464 to 179471. -/
theorem rows033 : run test 179464 8 = true := by decide +kernel
/-- Rows 179472 to 179479. -/
theorem rows034 : run test 179472 8 = true := by decide +kernel
/-- Rows 179480 to 179487. -/
theorem rows035 : run test 179480 8 = true := by decide +kernel
/-- Rows 179488 to 179495. -/
theorem rows036 : run test 179488 8 = true := by decide +kernel
/-- Rows 179496 to 179503. -/
theorem rows037 : run test 179496 8 = true := by decide +kernel
/-- Rows 179504 to 179511. -/
theorem rows038 : run test 179504 8 = true := by decide +kernel
/-- Rows 179512 to 179519. -/
theorem rows039 : run test 179512 8 = true := by decide +kernel
/-- Rows 179520 to 179527. -/
theorem rows040 : run test 179520 8 = true := by decide +kernel
/-- Rows 179528 to 179535. -/
theorem rows041 : run test 179528 8 = true := by decide +kernel
/-- Rows 179536 to 179543. -/
theorem rows042 : run test 179536 8 = true := by decide +kernel
/-- Rows 179544 to 179551. -/
theorem rows043 : run test 179544 8 = true := by decide +kernel
/-- Rows 179552 to 179559. -/
theorem rows044 : run test 179552 8 = true := by decide +kernel
/-- Rows 179560 to 179567. -/
theorem rows045 : run test 179560 8 = true := by decide +kernel
/-- Rows 179568 to 179575. -/
theorem rows046 : run test 179568 8 = true := by decide +kernel
/-- Rows 179576 to 179583. -/
theorem rows047 : run test 179576 8 = true := by decide +kernel
/-- Rows 179584 to 179591. -/
theorem rows048 : run test 179584 8 = true := by decide +kernel
/-- Rows 179592 to 179599. -/
theorem rows049 : run test 179592 8 = true := by decide +kernel
/-- Rows 179600 to 179607. -/
theorem rows050 : run test 179600 8 = true := by decide +kernel
/-- Rows 179608 to 179615. -/
theorem rows051 : run test 179608 8 = true := by decide +kernel
/-- Rows 179616 to 179623. -/
theorem rows052 : run test 179616 8 = true := by decide +kernel
/-- Rows 179624 to 179631. -/
theorem rows053 : run test 179624 8 = true := by decide +kernel
/-- Rows 179632 to 179639. -/
theorem rows054 : run test 179632 8 = true := by decide +kernel
/-- Rows 179640 to 179647. -/
theorem rows055 : run test 179640 8 = true := by decide +kernel
/-- Rows 179648 to 179655. -/
theorem rows056 : run test 179648 8 = true := by decide +kernel
/-- Rows 179656 to 179663. -/
theorem rows057 : run test 179656 8 = true := by decide +kernel
/-- Rows 179664 to 179671. -/
theorem rows058 : run test 179664 8 = true := by decide +kernel
/-- Rows 179672 to 179679. -/
theorem rows059 : run test 179672 8 = true := by decide +kernel
/-- Rows 179680 to 179687. -/
theorem rows060 : run test 179680 8 = true := by decide +kernel
/-- Rows 179688 to 179695. -/
theorem rows061 : run test 179688 8 = true := by decide +kernel
/-- Rows 179696 to 179703. -/
theorem rows062 : run test 179696 8 = true := by decide +kernel
/-- Rows 179704 to 179711. -/
theorem rows063 : run test 179704 8 = true := by decide +kernel
/-- Rows 179712 to 179719. -/
theorem rows064 : run test 179712 8 = true := by decide +kernel
/-- Rows 179720 to 179727. -/
theorem rows065 : run test 179720 8 = true := by decide +kernel
/-- Rows 179728 to 179735. -/
theorem rows066 : run test 179728 8 = true := by decide +kernel
/-- Rows 179736 to 179743. -/
theorem rows067 : run test 179736 8 = true := by decide +kernel
/-- Rows 179744 to 179751. -/
theorem rows068 : run test 179744 8 = true := by decide +kernel
/-- Rows 179752 to 179759. -/
theorem rows069 : run test 179752 8 = true := by decide +kernel
/-- Rows 179760 to 179767. -/
theorem rows070 : run test 179760 8 = true := by decide +kernel
/-- Rows 179768 to 179775. -/
theorem rows071 : run test 179768 8 = true := by decide +kernel
/-- Rows 179776 to 179783. -/
theorem rows072 : run test 179776 8 = true := by decide +kernel
/-- Rows 179784 to 179791. -/
theorem rows073 : run test 179784 8 = true := by decide +kernel
/-- Rows 179792 to 179799. -/
theorem rows074 : run test 179792 8 = true := by decide +kernel
/-- Rows 179800 to 179807. -/
theorem rows075 : run test 179800 8 = true := by decide +kernel
/-- Rows 179808 to 179815. -/
theorem rows076 : run test 179808 8 = true := by decide +kernel
/-- Rows 179816 to 179823. -/
theorem rows077 : run test 179816 8 = true := by decide +kernel
/-- Rows 179824 to 179831. -/
theorem rows078 : run test 179824 8 = true := by decide +kernel
/-- Rows 179832 to 179839. -/
theorem rows079 : run test 179832 8 = true := by decide +kernel
/-- Rows 179840 to 179847. -/
theorem rows080 : run test 179840 8 = true := by decide +kernel
/-- Rows 179848 to 179855. -/
theorem rows081 : run test 179848 8 = true := by decide +kernel
/-- Rows 179856 to 179863. -/
theorem rows082 : run test 179856 8 = true := by decide +kernel
/-- Rows 179864 to 179871. -/
theorem rows083 : run test 179864 8 = true := by decide +kernel
/-- Rows 179872 to 179879. -/
theorem rows084 : run test 179872 8 = true := by decide +kernel
/-- Rows 179880 to 179887. -/
theorem rows085 : run test 179880 8 = true := by decide +kernel
/-- Rows 179888 to 179895. -/
theorem rows086 : run test 179888 8 = true := by decide +kernel
/-- Rows 179896 to 179903. -/
theorem rows087 : run test 179896 8 = true := by decide +kernel
/-- Rows 179904 to 179911. -/
theorem rows088 : run test 179904 8 = true := by decide +kernel
/-- Rows 179912 to 179919. -/
theorem rows089 : run test 179912 8 = true := by decide +kernel
/-- Rows 179920 to 179927. -/
theorem rows090 : run test 179920 8 = true := by decide +kernel
/-- Rows 179928 to 179935. -/
theorem rows091 : run test 179928 8 = true := by decide +kernel
/-- Rows 179936 to 179943. -/
theorem rows092 : run test 179936 8 = true := by decide +kernel
/-- Rows 179944 to 179951. -/
theorem rows093 : run test 179944 8 = true := by decide +kernel
/-- Rows 179952 to 179959. -/
theorem rows094 : run test 179952 8 = true := by decide +kernel
/-- Rows 179960 to 179967. -/
theorem rows095 : run test 179960 8 = true := by decide +kernel
/-- Rows 179968 to 179975. -/
theorem rows096 : run test 179968 8 = true := by decide +kernel
/-- Rows 179976 to 179983. -/
theorem rows097 : run test 179976 8 = true := by decide +kernel
/-- Rows 179984 to 179991. -/
theorem rows098 : run test 179984 8 = true := by decide +kernel
/-- Rows 179992 to 179999. -/
theorem rows099 : run test 179992 8 = true := by decide +kernel
/-- Rows 180000 to 180007. -/
theorem rows100 : run test 180000 8 = true := by decide +kernel
/-- Rows 180008 to 180015. -/
theorem rows101 : run test 180008 8 = true := by decide +kernel
/-- Rows 180016 to 180023. -/
theorem rows102 : run test 180016 8 = true := by decide +kernel
/-- Rows 180024 to 180031. -/
theorem rows103 : run test 180024 8 = true := by decide +kernel
/-- Rows 180032 to 180039. -/
theorem rows104 : run test 180032 8 = true := by decide +kernel
/-- Rows 180040 to 180047. -/
theorem rows105 : run test 180040 8 = true := by decide +kernel
/-- Rows 180048 to 180055. -/
theorem rows106 : run test 180048 8 = true := by decide +kernel
/-- Rows 180056 to 180063. -/
theorem rows107 : run test 180056 8 = true := by decide +kernel
/-- Rows 180064 to 180071. -/
theorem rows108 : run test 180064 8 = true := by decide +kernel
/-- Rows 180072 to 180079. -/
theorem rows109 : run test 180072 8 = true := by decide +kernel
/-- Rows 180080 to 180087. -/
theorem rows110 : run test 180080 8 = true := by decide +kernel
/-- Rows 180088 to 180095. -/
theorem rows111 : run test 180088 8 = true := by decide +kernel
/-- Rows 180096 to 180103. -/
theorem rows112 : run test 180096 8 = true := by decide +kernel
/-- Rows 180104 to 180111. -/
theorem rows113 : run test 180104 8 = true := by decide +kernel
/-- Rows 180112 to 180119. -/
theorem rows114 : run test 180112 8 = true := by decide +kernel
/-- Rows 180120 to 180127. -/
theorem rows115 : run test 180120 8 = true := by decide +kernel
/-- Rows 180128 to 180135. -/
theorem rows116 : run test 180128 8 = true := by decide +kernel
/-- Rows 180136 to 180143. -/
theorem rows117 : run test 180136 8 = true := by decide +kernel
/-- Rows 180144 to 180151. -/
theorem rows118 : run test 180144 8 = true := by decide +kernel
/-- Rows 180152 to 180159. -/
theorem rows119 : run test 180152 8 = true := by decide +kernel
/-- Rows 180160 to 180167. -/
theorem rows120 : run test 180160 8 = true := by decide +kernel
/-- Rows 180168 to 180175. -/
theorem rows121 : run test 180168 8 = true := by decide +kernel
/-- Rows 180176 to 180183. -/
theorem rows122 : run test 180176 8 = true := by decide +kernel
/-- Rows 180184 to 180191. -/
theorem rows123 : run test 180184 8 = true := by decide +kernel
/-- Rows 180192 to 180199. -/
theorem rows124 : run test 180192 8 = true := by decide +kernel
/-- Rows 180200 to 180207. -/
theorem rows125 : run test 180200 8 = true := by decide +kernel
/-- Rows 180208 to 180215. -/
theorem rows126 : run test 180208 8 = true := by decide +kernel
/-- Rows 180216 to 180223. -/
theorem rows127 : run test 180216 8 = true := by decide +kernel

/-- Rows 179200 to 179327 pass. -/
theorem upto0016 : Upto test 179200 128 :=
  Upto.nil (p := test) (a := 179200) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 179200 to 179455 pass. -/
theorem upto0032 : Upto test 179200 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 179200 to 179583 pass. -/
theorem upto0048 : Upto test 179200 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 179200 to 179711 pass. -/
theorem upto0064 : Upto test 179200 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 179200 to 179839 pass. -/
theorem upto0080 : Upto test 179200 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 179200 to 179967 pass. -/
theorem upto0096 : Upto test 179200 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 179200 to 180095 pass. -/
theorem upto0112 : Upto test 179200 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 179200 to 180223 pass. -/
theorem rows : Upto test 179200 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part175
