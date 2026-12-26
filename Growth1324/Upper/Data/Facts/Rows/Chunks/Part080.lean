import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049

/-! Rows 81920 to 82943 of the row test, window 80 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part080` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part080
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[301,302,316,317,318,319,320,321,322,323],[80],[37,39,40],[3327,3328,
    3329,3330,3331,3332,3333,3334,3335,3357,3358,3359,3360,3361,3362,3363,3364,3365,3674,3675,3698,3702,3703,3704,
    3705,3706,3707,3708,3709,3710,3712,3713,3714,3715,3716,3717,3718,3719,3720,3723,3724,3725,3726,3727,3728,3729,
    3730,3731,3732,3733,3734,3735,3736,3737,3738,3739,3740,3741,3742,3743,3744,3745,3746,3747,3748,3749,3750,3751,
    3752,3753,3754,3755,3756,3757,3758,3759,3760,3761,3762,3763,3764,3765,3766,3767,3768,3769,3770,3771,3772,3773,
    3774,3775,3776,3777,3778,3779,3780,3781,3782,3783,3784,3785,3786,3787,3788,3789,3790,3791,3792,3793,3794,3795,
    3796,3797,3798,3799,3800,3801,3802,3803,3804,3805,3806,3807,3808,3809,3810,3811,3812,3813,3814,3815,3816,3817,
    3818,3819,3820,3821,3822,3823,3824,3825,3826,3827,3828,3829,3830,3831,3832,3833,3834,3835,3836,3837,3838,3839,
    3840,3841,3842,3843,3844,3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3857,3858,3859,3860,3861,
    3862,3863,3864,3865,3866,3867,3868,3869,3870,3871,3872,3873,3874,3875,3876,3877,3878,3879],[37,39,40],[311,312,
    313,358,360,361,362,363,364,365,366,367,369,370,371,372],[4,5],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 318 (.fork 316 (.fork 302 (.fork 301 (.one 301 Edges.chunk00301) (.one 302
    Edges.chunk00302)) (.one 316 Edges.chunk00316)) (.fork 317 (.one 317 Edges.chunk00317) (.one 318
    Edges.chunk00318))) (.fork 321 (.fork 320 (.fork 319 (.one 319 Edges.chunk00319) (.one 320 Edges.chunk00320))
    (.one 321 Edges.chunk00321)) (.fork 322 (.one 322 Edges.chunk00322) (.one 323 Edges.chunk00323))))
  gauge := ChunkTree.get (.one 80 Gauges.chunk00080)
  start := ChunkTree.get (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39 OutputStarts.chunk00039))
    (.one 40 OutputStarts.chunk00040))
  out := ChunkTree.get (.fork 3781 (.fork 3732 (.fork 3705 (.fork 3360 (.fork 3333 (.fork 3330 (.fork 3328
    (.fork 3327 (.one 3327 Outputs.chunk03327) (.one 3328 Outputs.chunk03328)) (.fork 3329 (.one 3329
    Outputs.chunk03329) (.one 3330 Outputs.chunk03330))) (.fork 3332 (.fork 3331 (.one 3331 Outputs.chunk03331)
    (.one 3332 Outputs.chunk03332)) (.one 3333 Outputs.chunk03333))) (.fork 3357 (.fork 3335 (.fork 3334 (.one 3334
    Outputs.chunk03334) (.one 3335 Outputs.chunk03335)) (.one 3357 Outputs.chunk03357)) (.fork 3359 (.fork 3358
    (.one 3358 Outputs.chunk03358) (.one 3359 Outputs.chunk03359)) (.one 3360 Outputs.chunk03360)))) (.fork 3674
    (.fork 3363 (.fork 3362 (.fork 3361 (.one 3361 Outputs.chunk03361) (.one 3362 Outputs.chunk03362)) (.one 3363
    Outputs.chunk03363)) (.fork 3365 (.fork 3364 (.one 3364 Outputs.chunk03364) (.one 3365 Outputs.chunk03365))
    (.one 3674 Outputs.chunk03674))) (.fork 3702 (.fork 3698 (.fork 3675 (.one 3675 Outputs.chunk03675) (.one 3698
    Outputs.chunk03698)) (.one 3702 Outputs.chunk03702)) (.fork 3704 (.fork 3703 (.one 3703 Outputs.chunk03703)
    (.one 3704 Outputs.chunk03704)) (.one 3705 Outputs.chunk03705))))) (.fork 3718 (.fork 3712 (.fork 3708
    (.fork 3707 (.fork 3706 (.one 3706 Outputs.chunk03706) (.one 3707 Outputs.chunk03707)) (.one 3708
    Outputs.chunk03708)) (.fork 3710 (.fork 3709 (.one 3709 Outputs.chunk03709) (.one 3710 Outputs.chunk03710))
    (.one 3712 Outputs.chunk03712))) (.fork 3715 (.fork 3714 (.fork 3713 (.one 3713 Outputs.chunk03713) (.one 3714
    Outputs.chunk03714)) (.one 3715 Outputs.chunk03715)) (.fork 3717 (.fork 3716 (.one 3716 Outputs.chunk03716)
    (.one 3717 Outputs.chunk03717)) (.one 3718 Outputs.chunk03718)))) (.fork 3726 (.fork 3723 (.fork 3720 (.fork 3719
    (.one 3719 Outputs.chunk03719) (.one 3720 Outputs.chunk03720)) (.one 3723 Outputs.chunk03723)) (.fork 3725
    (.fork 3724 (.one 3724 Outputs.chunk03724) (.one 3725 Outputs.chunk03725)) (.one 3726 Outputs.chunk03726)))
    (.fork 3729 (.fork 3728 (.fork 3727 (.one 3727 Outputs.chunk03727) (.one 3728 Outputs.chunk03728)) (.one 3729
    Outputs.chunk03729)) (.fork 3731 (.fork 3730 (.one 3730 Outputs.chunk03730) (.one 3731 Outputs.chunk03731))
    (.one 3732 Outputs.chunk03732)))))) (.fork 3757 (.fork 3745 (.fork 3739 (.fork 3736 (.fork 3734 (.fork 3733
    (.one 3733 Outputs.chunk03733) (.one 3734 Outputs.chunk03734)) (.fork 3735 (.one 3735 Outputs.chunk03735)
    (.one 3736 Outputs.chunk03736))) (.fork 3738 (.fork 3737 (.one 3737 Outputs.chunk03737) (.one 3738
    Outputs.chunk03738)) (.one 3739 Outputs.chunk03739))) (.fork 3742 (.fork 3741 (.fork 3740 (.one 3740
    Outputs.chunk03740) (.one 3741 Outputs.chunk03741)) (.one 3742 Outputs.chunk03742)) (.fork 3744 (.fork 3743
    (.one 3743 Outputs.chunk03743) (.one 3744 Outputs.chunk03744)) (.one 3745 Outputs.chunk03745)))) (.fork 3751
    (.fork 3748 (.fork 3747 (.fork 3746 (.one 3746 Outputs.chunk03746) (.one 3747 Outputs.chunk03747)) (.one 3748
    Outputs.chunk03748)) (.fork 3750 (.fork 3749 (.one 3749 Outputs.chunk03749) (.one 3750 Outputs.chunk03750))
    (.one 3751 Outputs.chunk03751))) (.fork 3754 (.fork 3753 (.fork 3752 (.one 3752 Outputs.chunk03752) (.one 3753
    Outputs.chunk03753)) (.one 3754 Outputs.chunk03754)) (.fork 3756 (.fork 3755 (.one 3755 Outputs.chunk03755)
    (.one 3756 Outputs.chunk03756)) (.one 3757 Outputs.chunk03757))))) (.fork 3769 (.fork 3763 (.fork 3760
    (.fork 3759 (.fork 3758 (.one 3758 Outputs.chunk03758) (.one 3759 Outputs.chunk03759)) (.one 3760
    Outputs.chunk03760)) (.fork 3762 (.fork 3761 (.one 3761 Outputs.chunk03761) (.one 3762 Outputs.chunk03762))
    (.one 3763 Outputs.chunk03763))) (.fork 3766 (.fork 3765 (.fork 3764 (.one 3764 Outputs.chunk03764) (.one 3765
    Outputs.chunk03765)) (.one 3766 Outputs.chunk03766)) (.fork 3768 (.fork 3767 (.one 3767 Outputs.chunk03767)
    (.one 3768 Outputs.chunk03768)) (.one 3769 Outputs.chunk03769)))) (.fork 3775 (.fork 3772 (.fork 3771 (.fork 3770
    (.one 3770 Outputs.chunk03770) (.one 3771 Outputs.chunk03771)) (.one 3772 Outputs.chunk03772)) (.fork 3774
    (.fork 3773 (.one 3773 Outputs.chunk03773) (.one 3774 Outputs.chunk03774)) (.one 3775 Outputs.chunk03775)))
    (.fork 3778 (.fork 3777 (.fork 3776 (.one 3776 Outputs.chunk03776) (.one 3777 Outputs.chunk03777)) (.one 3778
    Outputs.chunk03778)) (.fork 3780 (.fork 3779 (.one 3779 Outputs.chunk03779) (.one 3780 Outputs.chunk03780))
    (.one 3781 Outputs.chunk03781))))))) (.fork 3830 (.fork 3806 (.fork 3794 (.fork 3788 (.fork 3785 (.fork 3783
    (.fork 3782 (.one 3782 Outputs.chunk03782) (.one 3783 Outputs.chunk03783)) (.fork 3784 (.one 3784
    Outputs.chunk03784) (.one 3785 Outputs.chunk03785))) (.fork 3787 (.fork 3786 (.one 3786 Outputs.chunk03786)
    (.one 3787 Outputs.chunk03787)) (.one 3788 Outputs.chunk03788))) (.fork 3791 (.fork 3790 (.fork 3789 (.one 3789
    Outputs.chunk03789) (.one 3790 Outputs.chunk03790)) (.one 3791 Outputs.chunk03791)) (.fork 3793 (.fork 3792
    (.one 3792 Outputs.chunk03792) (.one 3793 Outputs.chunk03793)) (.one 3794 Outputs.chunk03794)))) (.fork 3800
    (.fork 3797 (.fork 3796 (.fork 3795 (.one 3795 Outputs.chunk03795) (.one 3796 Outputs.chunk03796)) (.one 3797
    Outputs.chunk03797)) (.fork 3799 (.fork 3798 (.one 3798 Outputs.chunk03798) (.one 3799 Outputs.chunk03799))
    (.one 3800 Outputs.chunk03800))) (.fork 3803 (.fork 3802 (.fork 3801 (.one 3801 Outputs.chunk03801) (.one 3802
    Outputs.chunk03802)) (.one 3803 Outputs.chunk03803)) (.fork 3805 (.fork 3804 (.one 3804 Outputs.chunk03804)
    (.one 3805 Outputs.chunk03805)) (.one 3806 Outputs.chunk03806))))) (.fork 3818 (.fork 3812 (.fork 3809
    (.fork 3808 (.fork 3807 (.one 3807 Outputs.chunk03807) (.one 3808 Outputs.chunk03808)) (.one 3809
    Outputs.chunk03809)) (.fork 3811 (.fork 3810 (.one 3810 Outputs.chunk03810) (.one 3811 Outputs.chunk03811))
    (.one 3812 Outputs.chunk03812))) (.fork 3815 (.fork 3814 (.fork 3813 (.one 3813 Outputs.chunk03813) (.one 3814
    Outputs.chunk03814)) (.one 3815 Outputs.chunk03815)) (.fork 3817 (.fork 3816 (.one 3816 Outputs.chunk03816)
    (.one 3817 Outputs.chunk03817)) (.one 3818 Outputs.chunk03818)))) (.fork 3824 (.fork 3821 (.fork 3820 (.fork 3819
    (.one 3819 Outputs.chunk03819) (.one 3820 Outputs.chunk03820)) (.one 3821 Outputs.chunk03821)) (.fork 3823
    (.fork 3822 (.one 3822 Outputs.chunk03822) (.one 3823 Outputs.chunk03823)) (.one 3824 Outputs.chunk03824)))
    (.fork 3827 (.fork 3826 (.fork 3825 (.one 3825 Outputs.chunk03825) (.one 3826 Outputs.chunk03826)) (.one 3827
    Outputs.chunk03827)) (.fork 3829 (.fork 3828 (.one 3828 Outputs.chunk03828) (.one 3829 Outputs.chunk03829))
    (.one 3830 Outputs.chunk03830)))))) (.fork 3855 (.fork 3843 (.fork 3837 (.fork 3834 (.fork 3832 (.fork 3831
    (.one 3831 Outputs.chunk03831) (.one 3832 Outputs.chunk03832)) (.fork 3833 (.one 3833 Outputs.chunk03833)
    (.one 3834 Outputs.chunk03834))) (.fork 3836 (.fork 3835 (.one 3835 Outputs.chunk03835) (.one 3836
    Outputs.chunk03836)) (.one 3837 Outputs.chunk03837))) (.fork 3840 (.fork 3839 (.fork 3838 (.one 3838
    Outputs.chunk03838) (.one 3839 Outputs.chunk03839)) (.one 3840 Outputs.chunk03840)) (.fork 3842 (.fork 3841
    (.one 3841 Outputs.chunk03841) (.one 3842 Outputs.chunk03842)) (.one 3843 Outputs.chunk03843)))) (.fork 3849
    (.fork 3846 (.fork 3845 (.fork 3844 (.one 3844 Outputs.chunk03844) (.one 3845 Outputs.chunk03845)) (.one 3846
    Outputs.chunk03846)) (.fork 3848 (.fork 3847 (.one 3847 Outputs.chunk03847) (.one 3848 Outputs.chunk03848))
    (.one 3849 Outputs.chunk03849))) (.fork 3852 (.fork 3851 (.fork 3850 (.one 3850 Outputs.chunk03850) (.one 3851
    Outputs.chunk03851)) (.one 3852 Outputs.chunk03852)) (.fork 3854 (.fork 3853 (.one 3853 Outputs.chunk03853)
    (.one 3854 Outputs.chunk03854)) (.one 3855 Outputs.chunk03855))))) (.fork 3867 (.fork 3861 (.fork 3858
    (.fork 3857 (.fork 3856 (.one 3856 Outputs.chunk03856) (.one 3857 Outputs.chunk03857)) (.one 3858
    Outputs.chunk03858)) (.fork 3860 (.fork 3859 (.one 3859 Outputs.chunk03859) (.one 3860 Outputs.chunk03860))
    (.one 3861 Outputs.chunk03861))) (.fork 3864 (.fork 3863 (.fork 3862 (.one 3862 Outputs.chunk03862) (.one 3863
    Outputs.chunk03863)) (.one 3864 Outputs.chunk03864)) (.fork 3866 (.fork 3865 (.one 3865 Outputs.chunk03865)
    (.one 3866 Outputs.chunk03866)) (.one 3867 Outputs.chunk03867)))) (.fork 3873 (.fork 3870 (.fork 3869 (.fork 3868
    (.one 3868 Outputs.chunk03868) (.one 3869 Outputs.chunk03869)) (.one 3870 Outputs.chunk03870)) (.fork 3872
    (.fork 3871 (.one 3871 Outputs.chunk03871) (.one 3872 Outputs.chunk03872)) (.one 3873 Outputs.chunk03873)))
    (.fork 3876 (.fork 3875 (.fork 3874 (.one 3874 Outputs.chunk03874) (.one 3875 Outputs.chunk03875)) (.one 3876
    Outputs.chunk03876)) (.fork 3878 (.fork 3877 (.one 3877 Outputs.chunk03877) (.one 3878 Outputs.chunk03878))
    (.one 3879 Outputs.chunk03879))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 39 CopyStarts.chunk00039))
    (.one 40 CopyStarts.chunk00040))
  copy := ChunkTree.get (.fork 363 (.fork 358 (.fork 312 (.fork 311 (.one 311 Copies.chunk00311) (.one 312
    Copies.chunk00312)) (.fork 313 (.one 313 Copies.chunk00313) (.one 358 Copies.chunk00358))) (.fork 361 (.fork 360
    (.one 360 Copies.chunk00360) (.one 361 Copies.chunk00361)) (.fork 362 (.one 362 Copies.chunk00362) (.one 363
    Copies.chunk00363)))) (.fork 367 (.fork 365 (.fork 364 (.one 364 Copies.chunk00364) (.one 365 Copies.chunk00365))
    (.fork 366 (.one 366 Copies.chunk00366) (.one 367 Copies.chunk00367))) (.fork 370 (.fork 369 (.one 369
    Copies.chunk00369) (.one 370 Copies.chunk00370)) (.fork 371 (.one 371 Copies.chunk00371) (.one 372
    Copies.chunk00372)))))
  label := ChunkTree.get (.fork 4 (.one 4 Labels.chunk00004) (.one 5 Labels.chunk00005))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 81920 to 81927. -/
theorem rows000 : run test 81920 8 = true := by decide +kernel
/-- Rows 81928 to 81935. -/
theorem rows001 : run test 81928 8 = true := by decide +kernel
/-- Rows 81936 to 81943. -/
theorem rows002 : run test 81936 8 = true := by decide +kernel
/-- Rows 81944 to 81951. -/
theorem rows003 : run test 81944 8 = true := by decide +kernel
/-- Rows 81952 to 81959. -/
theorem rows004 : run test 81952 8 = true := by decide +kernel
/-- Rows 81960 to 81967. -/
theorem rows005 : run test 81960 8 = true := by decide +kernel
/-- Rows 81968 to 81975. -/
theorem rows006 : run test 81968 8 = true := by decide +kernel
/-- Rows 81976 to 81983. -/
theorem rows007 : run test 81976 8 = true := by decide +kernel
/-- Rows 81984 to 81991. -/
theorem rows008 : run test 81984 8 = true := by decide +kernel
/-- Rows 81992 to 81999. -/
theorem rows009 : run test 81992 8 = true := by decide +kernel
/-- Rows 82000 to 82007. -/
theorem rows010 : run test 82000 8 = true := by decide +kernel
/-- Rows 82008 to 82015. -/
theorem rows011 : run test 82008 8 = true := by decide +kernel
/-- Rows 82016 to 82023. -/
theorem rows012 : run test 82016 8 = true := by decide +kernel
/-- Rows 82024 to 82031. -/
theorem rows013 : run test 82024 8 = true := by decide +kernel
/-- Rows 82032 to 82039. -/
theorem rows014 : run test 82032 8 = true := by decide +kernel
/-- Rows 82040 to 82047. -/
theorem rows015 : run test 82040 8 = true := by decide +kernel
/-- Rows 82048 to 82055. -/
theorem rows016 : run test 82048 8 = true := by decide +kernel
/-- Rows 82056 to 82063. -/
theorem rows017 : run test 82056 8 = true := by decide +kernel
/-- Rows 82064 to 82071. -/
theorem rows018 : run test 82064 8 = true := by decide +kernel
/-- Rows 82072 to 82079. -/
theorem rows019 : run test 82072 8 = true := by decide +kernel
/-- Rows 82080 to 82087. -/
theorem rows020 : run test 82080 8 = true := by decide +kernel
/-- Rows 82088 to 82095. -/
theorem rows021 : run test 82088 8 = true := by decide +kernel
/-- Rows 82096 to 82103. -/
theorem rows022 : run test 82096 8 = true := by decide +kernel
/-- Rows 82104 to 82111. -/
theorem rows023 : run test 82104 8 = true := by decide +kernel
/-- Rows 82112 to 82119. -/
theorem rows024 : run test 82112 8 = true := by decide +kernel
/-- Rows 82120 to 82127. -/
theorem rows025 : run test 82120 8 = true := by decide +kernel
/-- Rows 82128 to 82135. -/
theorem rows026 : run test 82128 8 = true := by decide +kernel
/-- Rows 82136 to 82143. -/
theorem rows027 : run test 82136 8 = true := by decide +kernel
/-- Rows 82144 to 82151. -/
theorem rows028 : run test 82144 8 = true := by decide +kernel
/-- Rows 82152 to 82159. -/
theorem rows029 : run test 82152 8 = true := by decide +kernel
/-- Rows 82160 to 82167. -/
theorem rows030 : run test 82160 8 = true := by decide +kernel
/-- Rows 82168 to 82175. -/
theorem rows031 : run test 82168 8 = true := by decide +kernel
/-- Rows 82176 to 82183. -/
theorem rows032 : run test 82176 8 = true := by decide +kernel
/-- Rows 82184 to 82191. -/
theorem rows033 : run test 82184 8 = true := by decide +kernel
/-- Rows 82192 to 82199. -/
theorem rows034 : run test 82192 8 = true := by decide +kernel
/-- Rows 82200 to 82207. -/
theorem rows035 : run test 82200 8 = true := by decide +kernel
/-- Rows 82208 to 82215. -/
theorem rows036 : run test 82208 8 = true := by decide +kernel
/-- Rows 82216 to 82223. -/
theorem rows037 : run test 82216 8 = true := by decide +kernel
/-- Rows 82224 to 82231. -/
theorem rows038 : run test 82224 8 = true := by decide +kernel
/-- Rows 82232 to 82239. -/
theorem rows039 : run test 82232 8 = true := by decide +kernel
/-- Rows 82240 to 82247. -/
theorem rows040 : run test 82240 8 = true := by decide +kernel
/-- Rows 82248 to 82255. -/
theorem rows041 : run test 82248 8 = true := by decide +kernel
/-- Rows 82256 to 82263. -/
theorem rows042 : run test 82256 8 = true := by decide +kernel
/-- Rows 82264 to 82271. -/
theorem rows043 : run test 82264 8 = true := by decide +kernel
/-- Rows 82272 to 82279. -/
theorem rows044 : run test 82272 8 = true := by decide +kernel
/-- Rows 82280 to 82287. -/
theorem rows045 : run test 82280 8 = true := by decide +kernel
/-- Rows 82288 to 82295. -/
theorem rows046 : run test 82288 8 = true := by decide +kernel
/-- Rows 82296 to 82303. -/
theorem rows047 : run test 82296 8 = true := by decide +kernel
/-- Rows 82304 to 82311. -/
theorem rows048 : run test 82304 8 = true := by decide +kernel
/-- Rows 82312 to 82319. -/
theorem rows049 : run test 82312 8 = true := by decide +kernel
/-- Rows 82320 to 82327. -/
theorem rows050 : run test 82320 8 = true := by decide +kernel
/-- Rows 82328 to 82335. -/
theorem rows051 : run test 82328 8 = true := by decide +kernel
/-- Rows 82336 to 82343. -/
theorem rows052 : run test 82336 8 = true := by decide +kernel
/-- Rows 82344 to 82351. -/
theorem rows053 : run test 82344 8 = true := by decide +kernel
/-- Rows 82352 to 82359. -/
theorem rows054 : run test 82352 8 = true := by decide +kernel
/-- Rows 82360 to 82367. -/
theorem rows055 : run test 82360 8 = true := by decide +kernel
/-- Rows 82368 to 82375. -/
theorem rows056 : run test 82368 8 = true := by decide +kernel
/-- Rows 82376 to 82383. -/
theorem rows057 : run test 82376 8 = true := by decide +kernel
/-- Rows 82384 to 82391. -/
theorem rows058 : run test 82384 8 = true := by decide +kernel
/-- Rows 82392 to 82399. -/
theorem rows059 : run test 82392 8 = true := by decide +kernel
/-- Rows 82400 to 82407. -/
theorem rows060 : run test 82400 8 = true := by decide +kernel
/-- Rows 82408 to 82415. -/
theorem rows061 : run test 82408 8 = true := by decide +kernel
/-- Rows 82416 to 82423. -/
theorem rows062 : run test 82416 8 = true := by decide +kernel
/-- Rows 82424 to 82431. -/
theorem rows063 : run test 82424 8 = true := by decide +kernel
/-- Rows 82432 to 82439. -/
theorem rows064 : run test 82432 8 = true := by decide +kernel
/-- Rows 82440 to 82447. -/
theorem rows065 : run test 82440 8 = true := by decide +kernel
/-- Rows 82448 to 82455. -/
theorem rows066 : run test 82448 8 = true := by decide +kernel
/-- Rows 82456 to 82463. -/
theorem rows067 : run test 82456 8 = true := by decide +kernel
/-- Rows 82464 to 82471. -/
theorem rows068 : run test 82464 8 = true := by decide +kernel
/-- Rows 82472 to 82479. -/
theorem rows069 : run test 82472 8 = true := by decide +kernel
/-- Rows 82480 to 82487. -/
theorem rows070 : run test 82480 8 = true := by decide +kernel
/-- Rows 82488 to 82495. -/
theorem rows071 : run test 82488 8 = true := by decide +kernel
/-- Rows 82496 to 82503. -/
theorem rows072 : run test 82496 8 = true := by decide +kernel
/-- Rows 82504 to 82511. -/
theorem rows073 : run test 82504 8 = true := by decide +kernel
/-- Rows 82512 to 82519. -/
theorem rows074 : run test 82512 8 = true := by decide +kernel
/-- Rows 82520 to 82527. -/
theorem rows075 : run test 82520 8 = true := by decide +kernel
/-- Rows 82528 to 82535. -/
theorem rows076 : run test 82528 8 = true := by decide +kernel
/-- Rows 82536 to 82543. -/
theorem rows077 : run test 82536 8 = true := by decide +kernel
/-- Rows 82544 to 82551. -/
theorem rows078 : run test 82544 8 = true := by decide +kernel
/-- Rows 82552 to 82559. -/
theorem rows079 : run test 82552 8 = true := by decide +kernel
/-- Rows 82560 to 82567. -/
theorem rows080 : run test 82560 8 = true := by decide +kernel
/-- Rows 82568 to 82575. -/
theorem rows081 : run test 82568 8 = true := by decide +kernel
/-- Rows 82576 to 82583. -/
theorem rows082 : run test 82576 8 = true := by decide +kernel
/-- Rows 82584 to 82591. -/
theorem rows083 : run test 82584 8 = true := by decide +kernel
/-- Rows 82592 to 82599. -/
theorem rows084 : run test 82592 8 = true := by decide +kernel
/-- Rows 82600 to 82607. -/
theorem rows085 : run test 82600 8 = true := by decide +kernel
/-- Rows 82608 to 82615. -/
theorem rows086 : run test 82608 8 = true := by decide +kernel
/-- Rows 82616 to 82623. -/
theorem rows087 : run test 82616 8 = true := by decide +kernel
/-- Rows 82624 to 82631. -/
theorem rows088 : run test 82624 8 = true := by decide +kernel
/-- Rows 82632 to 82639. -/
theorem rows089 : run test 82632 8 = true := by decide +kernel
/-- Rows 82640 to 82647. -/
theorem rows090 : run test 82640 8 = true := by decide +kernel
/-- Rows 82648 to 82655. -/
theorem rows091 : run test 82648 8 = true := by decide +kernel
/-- Rows 82656 to 82663. -/
theorem rows092 : run test 82656 8 = true := by decide +kernel
/-- Rows 82664 to 82671. -/
theorem rows093 : run test 82664 8 = true := by decide +kernel
/-- Rows 82672 to 82679. -/
theorem rows094 : run test 82672 8 = true := by decide +kernel
/-- Rows 82680 to 82687. -/
theorem rows095 : run test 82680 8 = true := by decide +kernel
/-- Rows 82688 to 82695. -/
theorem rows096 : run test 82688 8 = true := by decide +kernel
/-- Rows 82696 to 82703. -/
theorem rows097 : run test 82696 8 = true := by decide +kernel
/-- Rows 82704 to 82711. -/
theorem rows098 : run test 82704 8 = true := by decide +kernel
/-- Rows 82712 to 82719. -/
theorem rows099 : run test 82712 8 = true := by decide +kernel
/-- Rows 82720 to 82727. -/
theorem rows100 : run test 82720 8 = true := by decide +kernel
/-- Rows 82728 to 82735. -/
theorem rows101 : run test 82728 8 = true := by decide +kernel
/-- Rows 82736 to 82743. -/
theorem rows102 : run test 82736 8 = true := by decide +kernel
/-- Rows 82744 to 82751. -/
theorem rows103 : run test 82744 8 = true := by decide +kernel
/-- Rows 82752 to 82759. -/
theorem rows104 : run test 82752 8 = true := by decide +kernel
/-- Rows 82760 to 82767. -/
theorem rows105 : run test 82760 8 = true := by decide +kernel
/-- Rows 82768 to 82775. -/
theorem rows106 : run test 82768 8 = true := by decide +kernel
/-- Rows 82776 to 82783. -/
theorem rows107 : run test 82776 8 = true := by decide +kernel
/-- Rows 82784 to 82791. -/
theorem rows108 : run test 82784 8 = true := by decide +kernel
/-- Rows 82792 to 82799. -/
theorem rows109 : run test 82792 8 = true := by decide +kernel
/-- Rows 82800 to 82807. -/
theorem rows110 : run test 82800 8 = true := by decide +kernel
/-- Rows 82808 to 82815. -/
theorem rows111 : run test 82808 8 = true := by decide +kernel
/-- Rows 82816 to 82823. -/
theorem rows112 : run test 82816 8 = true := by decide +kernel
/-- Rows 82824 to 82831. -/
theorem rows113 : run test 82824 8 = true := by decide +kernel
/-- Rows 82832 to 82839. -/
theorem rows114 : run test 82832 8 = true := by decide +kernel
/-- Rows 82840 to 82847. -/
theorem rows115 : run test 82840 8 = true := by decide +kernel
/-- Rows 82848 to 82855. -/
theorem rows116 : run test 82848 8 = true := by decide +kernel
/-- Rows 82856 to 82863. -/
theorem rows117 : run test 82856 8 = true := by decide +kernel
/-- Rows 82864 to 82871. -/
theorem rows118 : run test 82864 8 = true := by decide +kernel
/-- Rows 82872 to 82879. -/
theorem rows119 : run test 82872 8 = true := by decide +kernel
/-- Rows 82880 to 82887. -/
theorem rows120 : run test 82880 8 = true := by decide +kernel
/-- Rows 82888 to 82895. -/
theorem rows121 : run test 82888 8 = true := by decide +kernel
/-- Rows 82896 to 82903. -/
theorem rows122 : run test 82896 8 = true := by decide +kernel
/-- Rows 82904 to 82911. -/
theorem rows123 : run test 82904 8 = true := by decide +kernel
/-- Rows 82912 to 82919. -/
theorem rows124 : run test 82912 8 = true := by decide +kernel
/-- Rows 82920 to 82927. -/
theorem rows125 : run test 82920 8 = true := by decide +kernel
/-- Rows 82928 to 82935. -/
theorem rows126 : run test 82928 8 = true := by decide +kernel
/-- Rows 82936 to 82943. -/
theorem rows127 : run test 82936 8 = true := by decide +kernel

/-- Rows 81920 to 82047 pass. -/
theorem upto0016 : Upto test 81920 128 :=
  Upto.nil (p := test) (a := 81920) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 81920 to 82175 pass. -/
theorem upto0032 : Upto test 81920 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 81920 to 82303 pass. -/
theorem upto0048 : Upto test 81920 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 81920 to 82431 pass. -/
theorem upto0064 : Upto test 81920 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 81920 to 82559 pass. -/
theorem upto0080 : Upto test 81920 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 81920 to 82687 pass. -/
theorem upto0096 : Upto test 81920 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 81920 to 82815 pass. -/
theorem upto0112 : Upto test 81920 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 81920 to 82943 pass. -/
theorem rows : Upto test 81920 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part080
