import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part171

/-! Rows 281600 to 282623 of the row test, window 275 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part275` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part275
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[315,316,317,318,319,320,321,322,323,324,325,326,328,329,330,331,332,
    1099,1100,1101,1102,1103],[275],[39,40,41,137,138],[3648,3649,3650,3651,3652,3657,3658,3661,3662,3665,3666,3676,
    3677,3679,3682,3683,3684,3685,3686,3687,3688,3689,3690,3691,3692,3693,3694,3695,3700,3701,3710,3711,3720,3721,
    3730,3751,3758,3765,3772,3780,3781,3782,3783,3784,3785,3786,3787,3788,3789,3799,3800,3802,3803,3805,3806,3807,
    3808,3809,3810,3812,3815,3816,3817,3818,3819,3821,3824,3825,3826,3827,3828,3829,3830,3831,3832,3833,3834,3835,
    3836,3837,3838,3839,3840,3841,3842,3843,3844,3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3857,
    3858,3859,3860,3861,3862,3863,3864,3865,3866,3867,3868,3869,3870,3871,3872,3873,3874,3875,3876,3877,3880,3881,
    3883,3884,3885,3886,3887,3889,3890,3891,3892,3893,3894,3895,3896,3897,3898,3899,3900,3901,3902,3903,3904,3905,
    3906,3907,3908,3909,3910,3911,3912,3919,3920,3921,3922,3923,3924,3925,3926,3927,3936,3937,3940,3941,3951,3952,
    3961,3962,3971,3972,3981,4002,4009,4016,4023,4024,4031,4032,4033,4034,4035,4036,4037,4038,4039,4040,4050,4051,
    4061,13316,13317,13318,13319,13320,13321,13322,13323,13324,13325,13326,13327,13328,13329,13330,13331,13332,13333,
    13334,13335,13336,13337,13338,13339,13340,13341,13342,13343,13344,13345,13346,13347,13348,13349,13350,13351,13352,
    13353,13354,13355,13356,13357,13358,13359,13360],[39,40,41,137,138],[349,350,351,352,353,354,356,357,359,362,364,
    366,367,369,370,371,372,373,374,375,376,378,380,381,383,385,388,389,390,392,903,904,905,906,907],[46,47,48],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 325 (.fork 320 (.fork 317 (.fork 316 (.fork 315 (.one 315 Edges.chunk00315) (.one 316
    Edges.chunk00316)) (.one 317 Edges.chunk00317)) (.fork 319 (.fork 318 (.one 318 Edges.chunk00318) (.one 319
    Edges.chunk00319)) (.one 320 Edges.chunk00320))) (.fork 323 (.fork 322 (.fork 321 (.one 321 Edges.chunk00321)
    (.one 322 Edges.chunk00322)) (.one 323 Edges.chunk00323)) (.fork 324 (.one 324 Edges.chunk00324) (.one 325
    Edges.chunk00325)))) (.fork 332 (.fork 329 (.fork 328 (.fork 326 (.one 326 Edges.chunk00326) (.one 328
    Edges.chunk00328)) (.one 329 Edges.chunk00329)) (.fork 331 (.fork 330 (.one 330 Edges.chunk00330) (.one 331
    Edges.chunk00331)) (.one 332 Edges.chunk00332))) (.fork 1101 (.fork 1100 (.fork 1099 (.one 1099 Edges.chunk01099)
    (.one 1100 Edges.chunk01100)) (.one 1101 Edges.chunk01101)) (.fork 1102 (.one 1102 Edges.chunk01102) (.one 1103
    Edges.chunk01103)))))
  gauge := ChunkTree.get (.one 275 Gauges.chunk00275)
  start := ChunkTree.get (.fork 41 (.fork 40 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 40
    OutputStarts.chunk00040)) (.one 41 OutputStarts.chunk00041)) (.fork 137 (.one 137 OutputStarts.chunk00137)
    (.one 138 OutputStarts.chunk00138)))
  out := ChunkTree.get (.fork 3874 (.fork 3810 (.fork 3701 (.fork 3682 (.fork 3661 (.fork 3651 (.fork 3649
    (.fork 3648 (.one 3648 Outputs.chunk03648) (.one 3649 Outputs.chunk03649)) (.fork 3650 (.one 3650
    Outputs.chunk03650) (.one 3651 Outputs.chunk03651))) (.fork 3657 (.fork 3652 (.one 3652 Outputs.chunk03652)
    (.one 3657 Outputs.chunk03657)) (.fork 3658 (.one 3658 Outputs.chunk03658) (.one 3661 Outputs.chunk03661))))
    (.fork 3676 (.fork 3665 (.fork 3662 (.one 3662 Outputs.chunk03662) (.one 3665 Outputs.chunk03665)) (.fork 3666
    (.one 3666 Outputs.chunk03666) (.one 3676 Outputs.chunk03676))) (.fork 3679 (.fork 3677 (.one 3677
    Outputs.chunk03677) (.one 3679 Outputs.chunk03679)) (.one 3682 Outputs.chunk03682)))) (.fork 3690 (.fork 3686
    (.fork 3684 (.fork 3683 (.one 3683 Outputs.chunk03683) (.one 3684 Outputs.chunk03684)) (.fork 3685 (.one 3685
    Outputs.chunk03685) (.one 3686 Outputs.chunk03686))) (.fork 3688 (.fork 3687 (.one 3687 Outputs.chunk03687)
    (.one 3688 Outputs.chunk03688)) (.fork 3689 (.one 3689 Outputs.chunk03689) (.one 3690 Outputs.chunk03690))))
    (.fork 3694 (.fork 3692 (.fork 3691 (.one 3691 Outputs.chunk03691) (.one 3692 Outputs.chunk03692)) (.fork 3693
    (.one 3693 Outputs.chunk03693) (.one 3694 Outputs.chunk03694))) (.fork 3700 (.fork 3695 (.one 3695
    Outputs.chunk03695) (.one 3700 Outputs.chunk03700)) (.one 3701 Outputs.chunk03701))))) (.fork 3785 (.fork 3765
    (.fork 3721 (.fork 3711 (.fork 3710 (.one 3710 Outputs.chunk03710) (.one 3711 Outputs.chunk03711)) (.fork 3720
    (.one 3720 Outputs.chunk03720) (.one 3721 Outputs.chunk03721))) (.fork 3751 (.fork 3730 (.one 3730
    Outputs.chunk03730) (.one 3751 Outputs.chunk03751)) (.fork 3758 (.one 3758 Outputs.chunk03758) (.one 3765
    Outputs.chunk03765)))) (.fork 3782 (.fork 3780 (.fork 3772 (.one 3772 Outputs.chunk03772) (.one 3780
    Outputs.chunk03780)) (.fork 3781 (.one 3781 Outputs.chunk03781) (.one 3782 Outputs.chunk03782))) (.fork 3784
    (.fork 3783 (.one 3783 Outputs.chunk03783) (.one 3784 Outputs.chunk03784)) (.one 3785 Outputs.chunk03785))))
    (.fork 3802 (.fork 3789 (.fork 3787 (.fork 3786 (.one 3786 Outputs.chunk03786) (.one 3787 Outputs.chunk03787))
    (.fork 3788 (.one 3788 Outputs.chunk03788) (.one 3789 Outputs.chunk03789))) (.fork 3800 (.fork 3799 (.one 3799
    Outputs.chunk03799) (.one 3800 Outputs.chunk03800)) (.one 3802 Outputs.chunk03802))) (.fork 3807 (.fork 3805
    (.fork 3803 (.one 3803 Outputs.chunk03803) (.one 3805 Outputs.chunk03805)) (.fork 3806 (.one 3806
    Outputs.chunk03806) (.one 3807 Outputs.chunk03807))) (.fork 3809 (.fork 3808 (.one 3808 Outputs.chunk03808)
    (.one 3809 Outputs.chunk03809)) (.one 3810 Outputs.chunk03810)))))) (.fork 3845 (.fork 3831 (.fork 3824
    (.fork 3817 (.fork 3815 (.fork 3812 (.one 3812 Outputs.chunk03812) (.one 3815 Outputs.chunk03815)) (.fork 3816
    (.one 3816 Outputs.chunk03816) (.one 3817 Outputs.chunk03817))) (.fork 3819 (.fork 3818 (.one 3818
    Outputs.chunk03818) (.one 3819 Outputs.chunk03819)) (.fork 3821 (.one 3821 Outputs.chunk03821) (.one 3824
    Outputs.chunk03824)))) (.fork 3828 (.fork 3826 (.fork 3825 (.one 3825 Outputs.chunk03825) (.one 3826
    Outputs.chunk03826)) (.fork 3827 (.one 3827 Outputs.chunk03827) (.one 3828 Outputs.chunk03828))) (.fork 3830
    (.fork 3829 (.one 3829 Outputs.chunk03829) (.one 3830 Outputs.chunk03830)) (.one 3831 Outputs.chunk03831))))
    (.fork 3838 (.fork 3835 (.fork 3833 (.fork 3832 (.one 3832 Outputs.chunk03832) (.one 3833 Outputs.chunk03833))
    (.fork 3834 (.one 3834 Outputs.chunk03834) (.one 3835 Outputs.chunk03835))) (.fork 3837 (.fork 3836 (.one 3836
    Outputs.chunk03836) (.one 3837 Outputs.chunk03837)) (.one 3838 Outputs.chunk03838))) (.fork 3842 (.fork 3840
    (.fork 3839 (.one 3839 Outputs.chunk03839) (.one 3840 Outputs.chunk03840)) (.fork 3841 (.one 3841
    Outputs.chunk03841) (.one 3842 Outputs.chunk03842))) (.fork 3844 (.fork 3843 (.one 3843 Outputs.chunk03843)
    (.one 3844 Outputs.chunk03844)) (.one 3845 Outputs.chunk03845))))) (.fork 3860 (.fork 3853 (.fork 3849
    (.fork 3847 (.fork 3846 (.one 3846 Outputs.chunk03846) (.one 3847 Outputs.chunk03847)) (.fork 3848 (.one 3848
    Outputs.chunk03848) (.one 3849 Outputs.chunk03849))) (.fork 3851 (.fork 3850 (.one 3850 Outputs.chunk03850)
    (.one 3851 Outputs.chunk03851)) (.fork 3852 (.one 3852 Outputs.chunk03852) (.one 3853 Outputs.chunk03853))))
    (.fork 3857 (.fork 3855 (.fork 3854 (.one 3854 Outputs.chunk03854) (.one 3855 Outputs.chunk03855)) (.fork 3856
    (.one 3856 Outputs.chunk03856) (.one 3857 Outputs.chunk03857))) (.fork 3859 (.fork 3858 (.one 3858
    Outputs.chunk03858) (.one 3859 Outputs.chunk03859)) (.one 3860 Outputs.chunk03860)))) (.fork 3867 (.fork 3864
    (.fork 3862 (.fork 3861 (.one 3861 Outputs.chunk03861) (.one 3862 Outputs.chunk03862)) (.fork 3863 (.one 3863
    Outputs.chunk03863) (.one 3864 Outputs.chunk03864))) (.fork 3866 (.fork 3865 (.one 3865 Outputs.chunk03865)
    (.one 3866 Outputs.chunk03866)) (.one 3867 Outputs.chunk03867))) (.fork 3871 (.fork 3869 (.fork 3868 (.one 3868
    Outputs.chunk03868) (.one 3869 Outputs.chunk03869)) (.fork 3870 (.one 3870 Outputs.chunk03870) (.one 3871
    Outputs.chunk03871))) (.fork 3873 (.fork 3872 (.one 3872 Outputs.chunk03872) (.one 3873 Outputs.chunk03873))
    (.one 3874 Outputs.chunk03874))))))) (.fork 4024 (.fork 3908 (.fork 3893 (.fork 3885 (.fork 3880 (.fork 3876
    (.fork 3875 (.one 3875 Outputs.chunk03875) (.one 3876 Outputs.chunk03876)) (.fork 3877 (.one 3877
    Outputs.chunk03877) (.one 3880 Outputs.chunk03880))) (.fork 3883 (.fork 3881 (.one 3881 Outputs.chunk03881)
    (.one 3883 Outputs.chunk03883)) (.fork 3884 (.one 3884 Outputs.chunk03884) (.one 3885 Outputs.chunk03885))))
    (.fork 3890 (.fork 3887 (.fork 3886 (.one 3886 Outputs.chunk03886) (.one 3887 Outputs.chunk03887)) (.fork 3889
    (.one 3889 Outputs.chunk03889) (.one 3890 Outputs.chunk03890))) (.fork 3892 (.fork 3891 (.one 3891
    Outputs.chunk03891) (.one 3892 Outputs.chunk03892)) (.one 3893 Outputs.chunk03893)))) (.fork 3901 (.fork 3897
    (.fork 3895 (.fork 3894 (.one 3894 Outputs.chunk03894) (.one 3895 Outputs.chunk03895)) (.fork 3896 (.one 3896
    Outputs.chunk03896) (.one 3897 Outputs.chunk03897))) (.fork 3899 (.fork 3898 (.one 3898 Outputs.chunk03898)
    (.one 3899 Outputs.chunk03899)) (.fork 3900 (.one 3900 Outputs.chunk03900) (.one 3901 Outputs.chunk03901))))
    (.fork 3905 (.fork 3903 (.fork 3902 (.one 3902 Outputs.chunk03902) (.one 3903 Outputs.chunk03903)) (.fork 3904
    (.one 3904 Outputs.chunk03904) (.one 3905 Outputs.chunk03905))) (.fork 3907 (.fork 3906 (.one 3906
    Outputs.chunk03906) (.one 3907 Outputs.chunk03907)) (.one 3908 Outputs.chunk03908))))) (.fork 3937 (.fork 3922
    (.fork 3912 (.fork 3910 (.fork 3909 (.one 3909 Outputs.chunk03909) (.one 3910 Outputs.chunk03910)) (.fork 3911
    (.one 3911 Outputs.chunk03911) (.one 3912 Outputs.chunk03912))) (.fork 3920 (.fork 3919 (.one 3919
    Outputs.chunk03919) (.one 3920 Outputs.chunk03920)) (.fork 3921 (.one 3921 Outputs.chunk03921) (.one 3922
    Outputs.chunk03922)))) (.fork 3926 (.fork 3924 (.fork 3923 (.one 3923 Outputs.chunk03923) (.one 3924
    Outputs.chunk03924)) (.fork 3925 (.one 3925 Outputs.chunk03925) (.one 3926 Outputs.chunk03926))) (.fork 3936
    (.fork 3927 (.one 3927 Outputs.chunk03927) (.one 3936 Outputs.chunk03936)) (.one 3937 Outputs.chunk03937))))
    (.fork 3971 (.fork 3952 (.fork 3941 (.fork 3940 (.one 3940 Outputs.chunk03940) (.one 3941 Outputs.chunk03941))
    (.fork 3951 (.one 3951 Outputs.chunk03951) (.one 3952 Outputs.chunk03952))) (.fork 3962 (.fork 3961 (.one 3961
    Outputs.chunk03961) (.one 3962 Outputs.chunk03962)) (.one 3971 Outputs.chunk03971))) (.fork 4009 (.fork 3981
    (.fork 3972 (.one 3972 Outputs.chunk03972) (.one 3981 Outputs.chunk03981)) (.fork 4002 (.one 4002
    Outputs.chunk04002) (.one 4009 Outputs.chunk04009))) (.fork 4023 (.fork 4016 (.one 4016 Outputs.chunk04016)
    (.one 4023 Outputs.chunk04023)) (.one 4024 Outputs.chunk04024)))))) (.fork 13331 (.fork 13317 (.fork 4038
    (.fork 4034 (.fork 4032 (.fork 4031 (.one 4031 Outputs.chunk04031) (.one 4032 Outputs.chunk04032)) (.fork 4033
    (.one 4033 Outputs.chunk04033) (.one 4034 Outputs.chunk04034))) (.fork 4036 (.fork 4035 (.one 4035
    Outputs.chunk04035) (.one 4036 Outputs.chunk04036)) (.fork 4037 (.one 4037 Outputs.chunk04037) (.one 4038
    Outputs.chunk04038)))) (.fork 4051 (.fork 4040 (.fork 4039 (.one 4039 Outputs.chunk04039) (.one 4040
    Outputs.chunk04040)) (.fork 4050 (.one 4050 Outputs.chunk04050) (.one 4051 Outputs.chunk04051))) (.fork 13316
    (.fork 4061 (.one 4061 Outputs.chunk04061) (.one 13316 Outputs.chunk13316)) (.one 13317 Outputs.chunk13317))))
    (.fork 13324 (.fork 13321 (.fork 13319 (.fork 13318 (.one 13318 Outputs.chunk13318) (.one 13319
    Outputs.chunk13319)) (.fork 13320 (.one 13320 Outputs.chunk13320) (.one 13321 Outputs.chunk13321))) (.fork 13323
    (.fork 13322 (.one 13322 Outputs.chunk13322) (.one 13323 Outputs.chunk13323)) (.one 13324 Outputs.chunk13324)))
    (.fork 13328 (.fork 13326 (.fork 13325 (.one 13325 Outputs.chunk13325) (.one 13326 Outputs.chunk13326))
    (.fork 13327 (.one 13327 Outputs.chunk13327) (.one 13328 Outputs.chunk13328))) (.fork 13330 (.fork 13329
    (.one 13329 Outputs.chunk13329) (.one 13330 Outputs.chunk13330)) (.one 13331 Outputs.chunk13331))))) (.fork 13346
    (.fork 13339 (.fork 13335 (.fork 13333 (.fork 13332 (.one 13332 Outputs.chunk13332) (.one 13333
    Outputs.chunk13333)) (.fork 13334 (.one 13334 Outputs.chunk13334) (.one 13335 Outputs.chunk13335))) (.fork 13337
    (.fork 13336 (.one 13336 Outputs.chunk13336) (.one 13337 Outputs.chunk13337)) (.fork 13338 (.one 13338
    Outputs.chunk13338) (.one 13339 Outputs.chunk13339)))) (.fork 13343 (.fork 13341 (.fork 13340 (.one 13340
    Outputs.chunk13340) (.one 13341 Outputs.chunk13341)) (.fork 13342 (.one 13342 Outputs.chunk13342) (.one 13343
    Outputs.chunk13343))) (.fork 13345 (.fork 13344 (.one 13344 Outputs.chunk13344) (.one 13345 Outputs.chunk13345))
    (.one 13346 Outputs.chunk13346)))) (.fork 13353 (.fork 13350 (.fork 13348 (.fork 13347 (.one 13347
    Outputs.chunk13347) (.one 13348 Outputs.chunk13348)) (.fork 13349 (.one 13349 Outputs.chunk13349) (.one 13350
    Outputs.chunk13350))) (.fork 13352 (.fork 13351 (.one 13351 Outputs.chunk13351) (.one 13352 Outputs.chunk13352))
    (.one 13353 Outputs.chunk13353))) (.fork 13357 (.fork 13355 (.fork 13354 (.one 13354 Outputs.chunk13354)
    (.one 13355 Outputs.chunk13355)) (.fork 13356 (.one 13356 Outputs.chunk13356) (.one 13357 Outputs.chunk13357)))
    (.fork 13359 (.fork 13358 (.one 13358 Outputs.chunk13358) (.one 13359 Outputs.chunk13359)) (.one 13360
    Outputs.chunk13360))))))))
  cstart := ChunkTree.get (.fork 41 (.fork 40 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 40
    CopyStarts.chunk00040)) (.one 41 CopyStarts.chunk00041)) (.fork 137 (.one 137 CopyStarts.chunk00137) (.one 138
    CopyStarts.chunk00138)))
  copy := ChunkTree.get (.fork 373 (.fork 359 (.fork 353 (.fork 351 (.fork 350 (.fork 349 (.one 349
    Copies.chunk00349) (.one 350 Copies.chunk00350)) (.one 351 Copies.chunk00351)) (.fork 352 (.one 352
    Copies.chunk00352) (.one 353 Copies.chunk00353))) (.fork 356 (.fork 354 (.one 354 Copies.chunk00354) (.one 356
    Copies.chunk00356)) (.fork 357 (.one 357 Copies.chunk00357) (.one 359 Copies.chunk00359)))) (.fork 369 (.fork 366
    (.fork 364 (.fork 362 (.one 362 Copies.chunk00362) (.one 364 Copies.chunk00364)) (.one 366 Copies.chunk00366))
    (.fork 367 (.one 367 Copies.chunk00367) (.one 369 Copies.chunk00369))) (.fork 371 (.fork 370 (.one 370
    Copies.chunk00370) (.one 371 Copies.chunk00371)) (.fork 372 (.one 372 Copies.chunk00372) (.one 373
    Copies.chunk00373))))) (.fork 388 (.fork 380 (.fork 376 (.fork 375 (.fork 374 (.one 374 Copies.chunk00374)
    (.one 375 Copies.chunk00375)) (.one 376 Copies.chunk00376)) (.fork 378 (.one 378 Copies.chunk00378) (.one 380
    Copies.chunk00380))) (.fork 383 (.fork 381 (.one 381 Copies.chunk00381) (.one 383 Copies.chunk00383)) (.fork 385
    (.one 385 Copies.chunk00385) (.one 388 Copies.chunk00388)))) (.fork 903 (.fork 390 (.fork 389 (.one 389
    Copies.chunk00389) (.one 390 Copies.chunk00390)) (.fork 392 (.one 392 Copies.chunk00392) (.one 903
    Copies.chunk00903))) (.fork 905 (.fork 904 (.one 904 Copies.chunk00904) (.one 905 Copies.chunk00905)) (.fork 906
    (.one 906 Copies.chunk00906) (.one 907 Copies.chunk00907))))))
  label := ChunkTree.get (.fork 47 (.fork 46 (.one 46 Labels.chunk00046) (.one 47 Labels.chunk00047)) (.one 48
    Labels.chunk00048))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 281600 to 281607. -/
theorem rows000 : run test 281600 8 = true := by decide +kernel
/-- Rows 281608 to 281615. -/
theorem rows001 : run test 281608 8 = true := by decide +kernel
/-- Rows 281616 to 281623. -/
theorem rows002 : run test 281616 8 = true := by decide +kernel
/-- Rows 281624 to 281631. -/
theorem rows003 : run test 281624 8 = true := by decide +kernel
/-- Rows 281632 to 281639. -/
theorem rows004 : run test 281632 8 = true := by decide +kernel
/-- Rows 281640 to 281647. -/
theorem rows005 : run test 281640 8 = true := by decide +kernel
/-- Rows 281648 to 281655. -/
theorem rows006 : run test 281648 8 = true := by decide +kernel
/-- Rows 281656 to 281663. -/
theorem rows007 : run test 281656 8 = true := by decide +kernel
/-- Rows 281664 to 281671. -/
theorem rows008 : run test 281664 8 = true := by decide +kernel
/-- Rows 281672 to 281679. -/
theorem rows009 : run test 281672 8 = true := by decide +kernel
/-- Rows 281680 to 281687. -/
theorem rows010 : run test 281680 8 = true := by decide +kernel
/-- Rows 281688 to 281695. -/
theorem rows011 : run test 281688 8 = true := by decide +kernel
/-- Rows 281696 to 281703. -/
theorem rows012 : run test 281696 8 = true := by decide +kernel
/-- Rows 281704 to 281711. -/
theorem rows013 : run test 281704 8 = true := by decide +kernel
/-- Rows 281712 to 281719. -/
theorem rows014 : run test 281712 8 = true := by decide +kernel
/-- Rows 281720 to 281727. -/
theorem rows015 : run test 281720 8 = true := by decide +kernel
/-- Rows 281728 to 281735. -/
theorem rows016 : run test 281728 8 = true := by decide +kernel
/-- Rows 281736 to 281743. -/
theorem rows017 : run test 281736 8 = true := by decide +kernel
/-- Rows 281744 to 281751. -/
theorem rows018 : run test 281744 8 = true := by decide +kernel
/-- Rows 281752 to 281759. -/
theorem rows019 : run test 281752 8 = true := by decide +kernel
/-- Rows 281760 to 281767. -/
theorem rows020 : run test 281760 8 = true := by decide +kernel
/-- Rows 281768 to 281775. -/
theorem rows021 : run test 281768 8 = true := by decide +kernel
/-- Rows 281776 to 281783. -/
theorem rows022 : run test 281776 8 = true := by decide +kernel
/-- Rows 281784 to 281791. -/
theorem rows023 : run test 281784 8 = true := by decide +kernel
/-- Rows 281792 to 281799. -/
theorem rows024 : run test 281792 8 = true := by decide +kernel
/-- Rows 281800 to 281807. -/
theorem rows025 : run test 281800 8 = true := by decide +kernel
/-- Rows 281808 to 281815. -/
theorem rows026 : run test 281808 8 = true := by decide +kernel
/-- Rows 281816 to 281823. -/
theorem rows027 : run test 281816 8 = true := by decide +kernel
/-- Rows 281824 to 281831. -/
theorem rows028 : run test 281824 8 = true := by decide +kernel
/-- Rows 281832 to 281839. -/
theorem rows029 : run test 281832 8 = true := by decide +kernel
/-- Rows 281840 to 281847. -/
theorem rows030 : run test 281840 8 = true := by decide +kernel
/-- Rows 281848 to 281855. -/
theorem rows031 : run test 281848 8 = true := by decide +kernel
/-- Rows 281856 to 281863. -/
theorem rows032 : run test 281856 8 = true := by decide +kernel
/-- Rows 281864 to 281871. -/
theorem rows033 : run test 281864 8 = true := by decide +kernel
/-- Rows 281872 to 281879. -/
theorem rows034 : run test 281872 8 = true := by decide +kernel
/-- Rows 281880 to 281887. -/
theorem rows035 : run test 281880 8 = true := by decide +kernel
/-- Rows 281888 to 281895. -/
theorem rows036 : run test 281888 8 = true := by decide +kernel
/-- Rows 281896 to 281903. -/
theorem rows037 : run test 281896 8 = true := by decide +kernel
/-- Rows 281904 to 281911. -/
theorem rows038 : run test 281904 8 = true := by decide +kernel
/-- Rows 281912 to 281919. -/
theorem rows039 : run test 281912 8 = true := by decide +kernel
/-- Rows 281920 to 281927. -/
theorem rows040 : run test 281920 8 = true := by decide +kernel
/-- Rows 281928 to 281935. -/
theorem rows041 : run test 281928 8 = true := by decide +kernel
/-- Rows 281936 to 281943. -/
theorem rows042 : run test 281936 8 = true := by decide +kernel
/-- Rows 281944 to 281951. -/
theorem rows043 : run test 281944 8 = true := by decide +kernel
/-- Rows 281952 to 281959. -/
theorem rows044 : run test 281952 8 = true := by decide +kernel
/-- Rows 281960 to 281967. -/
theorem rows045 : run test 281960 8 = true := by decide +kernel
/-- Rows 281968 to 281975. -/
theorem rows046 : run test 281968 8 = true := by decide +kernel
/-- Rows 281976 to 281983. -/
theorem rows047 : run test 281976 8 = true := by decide +kernel
/-- Rows 281984 to 281991. -/
theorem rows048 : run test 281984 8 = true := by decide +kernel
/-- Rows 281992 to 281999. -/
theorem rows049 : run test 281992 8 = true := by decide +kernel
/-- Rows 282000 to 282007. -/
theorem rows050 : run test 282000 8 = true := by decide +kernel
/-- Rows 282008 to 282015. -/
theorem rows051 : run test 282008 8 = true := by decide +kernel
/-- Rows 282016 to 282023. -/
theorem rows052 : run test 282016 8 = true := by decide +kernel
/-- Rows 282024 to 282031. -/
theorem rows053 : run test 282024 8 = true := by decide +kernel
/-- Rows 282032 to 282039. -/
theorem rows054 : run test 282032 8 = true := by decide +kernel
/-- Rows 282040 to 282047. -/
theorem rows055 : run test 282040 8 = true := by decide +kernel
/-- Rows 282048 to 282055. -/
theorem rows056 : run test 282048 8 = true := by decide +kernel
/-- Rows 282056 to 282063. -/
theorem rows057 : run test 282056 8 = true := by decide +kernel
/-- Rows 282064 to 282071. -/
theorem rows058 : run test 282064 8 = true := by decide +kernel
/-- Rows 282072 to 282079. -/
theorem rows059 : run test 282072 8 = true := by decide +kernel
/-- Rows 282080 to 282087. -/
theorem rows060 : run test 282080 8 = true := by decide +kernel
/-- Rows 282088 to 282095. -/
theorem rows061 : run test 282088 8 = true := by decide +kernel
/-- Rows 282096 to 282103. -/
theorem rows062 : run test 282096 8 = true := by decide +kernel
/-- Rows 282104 to 282111. -/
theorem rows063 : run test 282104 8 = true := by decide +kernel
/-- Rows 282112 to 282119. -/
theorem rows064 : run test 282112 8 = true := by decide +kernel
/-- Rows 282120 to 282127. -/
theorem rows065 : run test 282120 8 = true := by decide +kernel
/-- Rows 282128 to 282135. -/
theorem rows066 : run test 282128 8 = true := by decide +kernel
/-- Rows 282136 to 282143. -/
theorem rows067 : run test 282136 8 = true := by decide +kernel
/-- Rows 282144 to 282151. -/
theorem rows068 : run test 282144 8 = true := by decide +kernel
/-- Rows 282152 to 282159. -/
theorem rows069 : run test 282152 8 = true := by decide +kernel
/-- Rows 282160 to 282167. -/
theorem rows070 : run test 282160 8 = true := by decide +kernel
/-- Rows 282168 to 282175. -/
theorem rows071 : run test 282168 8 = true := by decide +kernel
/-- Rows 282176 to 282183. -/
theorem rows072 : run test 282176 8 = true := by decide +kernel
/-- Rows 282184 to 282191. -/
theorem rows073 : run test 282184 8 = true := by decide +kernel
/-- Rows 282192 to 282199. -/
theorem rows074 : run test 282192 8 = true := by decide +kernel
/-- Rows 282200 to 282207. -/
theorem rows075 : run test 282200 8 = true := by decide +kernel
/-- Rows 282208 to 282215. -/
theorem rows076 : run test 282208 8 = true := by decide +kernel
/-- Rows 282216 to 282223. -/
theorem rows077 : run test 282216 8 = true := by decide +kernel
/-- Rows 282224 to 282231. -/
theorem rows078 : run test 282224 8 = true := by decide +kernel
/-- Rows 282232 to 282239. -/
theorem rows079 : run test 282232 8 = true := by decide +kernel
/-- Rows 282240 to 282247. -/
theorem rows080 : run test 282240 8 = true := by decide +kernel
/-- Rows 282248 to 282255. -/
theorem rows081 : run test 282248 8 = true := by decide +kernel
/-- Rows 282256 to 282263. -/
theorem rows082 : run test 282256 8 = true := by decide +kernel
/-- Rows 282264 to 282271. -/
theorem rows083 : run test 282264 8 = true := by decide +kernel
/-- Rows 282272 to 282279. -/
theorem rows084 : run test 282272 8 = true := by decide +kernel
/-- Rows 282280 to 282287. -/
theorem rows085 : run test 282280 8 = true := by decide +kernel
/-- Rows 282288 to 282295. -/
theorem rows086 : run test 282288 8 = true := by decide +kernel
/-- Rows 282296 to 282303. -/
theorem rows087 : run test 282296 8 = true := by decide +kernel
/-- Rows 282304 to 282311. -/
theorem rows088 : run test 282304 8 = true := by decide +kernel
/-- Rows 282312 to 282319. -/
theorem rows089 : run test 282312 8 = true := by decide +kernel
/-- Rows 282320 to 282327. -/
theorem rows090 : run test 282320 8 = true := by decide +kernel
/-- Rows 282328 to 282335. -/
theorem rows091 : run test 282328 8 = true := by decide +kernel
/-- Rows 282336 to 282343. -/
theorem rows092 : run test 282336 8 = true := by decide +kernel
/-- Rows 282344 to 282351. -/
theorem rows093 : run test 282344 8 = true := by decide +kernel
/-- Rows 282352 to 282359. -/
theorem rows094 : run test 282352 8 = true := by decide +kernel
/-- Rows 282360 to 282367. -/
theorem rows095 : run test 282360 8 = true := by decide +kernel
/-- Rows 282368 to 282375. -/
theorem rows096 : run test 282368 8 = true := by decide +kernel
/-- Rows 282376 to 282383. -/
theorem rows097 : run test 282376 8 = true := by decide +kernel
/-- Rows 282384 to 282391. -/
theorem rows098 : run test 282384 8 = true := by decide +kernel
/-- Rows 282392 to 282399. -/
theorem rows099 : run test 282392 8 = true := by decide +kernel
/-- Rows 282400 to 282407. -/
theorem rows100 : run test 282400 8 = true := by decide +kernel
/-- Rows 282408 to 282415. -/
theorem rows101 : run test 282408 8 = true := by decide +kernel
/-- Rows 282416 to 282423. -/
theorem rows102 : run test 282416 8 = true := by decide +kernel
/-- Rows 282424 to 282431. -/
theorem rows103 : run test 282424 8 = true := by decide +kernel
/-- Rows 282432 to 282439. -/
theorem rows104 : run test 282432 8 = true := by decide +kernel
/-- Rows 282440 to 282447. -/
theorem rows105 : run test 282440 8 = true := by decide +kernel
/-- Rows 282448 to 282455. -/
theorem rows106 : run test 282448 8 = true := by decide +kernel
/-- Rows 282456 to 282463. -/
theorem rows107 : run test 282456 8 = true := by decide +kernel
/-- Rows 282464 to 282471. -/
theorem rows108 : run test 282464 8 = true := by decide +kernel
/-- Rows 282472 to 282479. -/
theorem rows109 : run test 282472 8 = true := by decide +kernel
/-- Rows 282480 to 282487. -/
theorem rows110 : run test 282480 8 = true := by decide +kernel
/-- Rows 282488 to 282495. -/
theorem rows111 : run test 282488 8 = true := by decide +kernel
/-- Rows 282496 to 282503. -/
theorem rows112 : run test 282496 8 = true := by decide +kernel
/-- Rows 282504 to 282511. -/
theorem rows113 : run test 282504 8 = true := by decide +kernel
/-- Rows 282512 to 282519. -/
theorem rows114 : run test 282512 8 = true := by decide +kernel
/-- Rows 282520 to 282527. -/
theorem rows115 : run test 282520 8 = true := by decide +kernel
/-- Rows 282528 to 282535. -/
theorem rows116 : run test 282528 8 = true := by decide +kernel
/-- Rows 282536 to 282543. -/
theorem rows117 : run test 282536 8 = true := by decide +kernel
/-- Rows 282544 to 282551. -/
theorem rows118 : run test 282544 8 = true := by decide +kernel
/-- Rows 282552 to 282559. -/
theorem rows119 : run test 282552 8 = true := by decide +kernel
/-- Rows 282560 to 282567. -/
theorem rows120 : run test 282560 8 = true := by decide +kernel
/-- Rows 282568 to 282575. -/
theorem rows121 : run test 282568 8 = true := by decide +kernel
/-- Rows 282576 to 282583. -/
theorem rows122 : run test 282576 8 = true := by decide +kernel
/-- Rows 282584 to 282591. -/
theorem rows123 : run test 282584 8 = true := by decide +kernel
/-- Rows 282592 to 282599. -/
theorem rows124 : run test 282592 8 = true := by decide +kernel
/-- Rows 282600 to 282607. -/
theorem rows125 : run test 282600 8 = true := by decide +kernel
/-- Rows 282608 to 282615. -/
theorem rows126 : run test 282608 8 = true := by decide +kernel
/-- Rows 282616 to 282623. -/
theorem rows127 : run test 282616 8 = true := by decide +kernel

/-- Rows 281600 to 281727 pass. -/
theorem upto0016 : Upto test 281600 128 :=
  Upto.nil (p := test) (a := 281600) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 281600 to 281855 pass. -/
theorem upto0032 : Upto test 281600 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 281600 to 281983 pass. -/
theorem upto0048 : Upto test 281600 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 281600 to 282111 pass. -/
theorem upto0064 : Upto test 281600 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 281600 to 282239 pass. -/
theorem upto0080 : Upto test 281600 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 281600 to 282367 pass. -/
theorem upto0096 : Upto test 281600 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 281600 to 282495 pass. -/
theorem upto0112 : Upto test 281600 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 281600 to 282623 pass. -/
theorem rows : Upto test 281600 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part275
