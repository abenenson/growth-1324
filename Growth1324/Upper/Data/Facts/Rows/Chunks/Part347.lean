import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part197

/-! Rows 355328 to 356351 of the row test, window 347 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part347` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part347
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,295,296,297,298,299,301,302,303,305,306,307,308,309,310,312,313,
    314,315,316,317,318,320,321,322,323,324,325,326,327,328,329,331,332,333,334,335,337,1388,1389,1390,1391],[347],
    [36,37,38,39,40,41,42,173,174],[3137,3149,3150,3161,3162,3171,3172,3180,3181,3183,3185,3186,3187,3188,3189,3190,
    3191,3197,3198,3203,3204,3208,3209,3219,3220,3230,3231,3239,3240,3241,3243,3244,3245,3246,3247,3248,3249,3254,
    3255,3266,3267,3277,3278,3337,3338,3346,3347,3348,3349,3350,3351,3352,3353,3354,3355,3356,3367,3368,3378,3379,
    3388,3389,3446,3447,3449,3450,3451,3452,3453,3454,3455,3456,3457,3467,3468,3476,3477,3486,3487,3494,3501,3508,
    3515,3522,3523,3530,3537,3544,3545,3554,3555,3556,3557,3558,3559,3560,3561,3562,3563,3564,3565,3567,3568,3569,
    3570,3571,3572,3574,3575,3576,3577,3578,3579,3586,3587,3588,3589,3590,3591,3592,3593,3594,3595,3596,3597,3598,
    3599,3605,3606,3610,3611,3615,3616,3619,3620,3623,3624,3634,3635,3643,3644,3645,3646,3647,3648,3649,3650,3651,
    3652,3653,3654,3658,3659,3662,3663,3666,3667,3677,3678,3686,3687,3688,3689,3690,3691,3692,3693,3694,3695,3696,
    3701,3702,3711,3712,3721,3722,3780,3781,3782,3783,3784,3785,3786,3787,3788,3789,3790,3800,3801,3810,3811,3819,
    3820,3827,3834,3841,3842,3849,3856,3863,3870,3877,3878,3887,3888,3890,3891,3892,3893,3894,3895,3896,3897,3898,
    3899,3900,3901,3902,3903,3904,3905,3907,3908,3909,3910,3911,3912,3920,3921,3922,3923,3924,3925,3926,3927,3928,
    3929,3930,3931,3932,3937,3938,3941,3942,3952,3953,3962,3963,3972,3973,4031,4032,4033,4034,4035,4036,4037,4038,
    4039,4040,4041,4051,4052,4062,4063,4072,4073,4130,4131,4132,4133,4134,4135,4136,4137,4138,4139,4140,4141,4151,
    4152,4209,4210,15368,15369,15370,15371,15372,15373,15374,15375,15376,15377,15378,15379,15380,15381,15382,15383,
    15384,15385,15386,15387,15388,15389,15390,15391,15392],[36,37,38,39,40,41,173,174],[257,258,264,268,269,273,279,
    280,282,283,287,289,291,294,298,299,303,309,310,321,329,330,331,334,337,339,342,344,348,352,358,367,372,375,376,
    378,379,381,386,390,400,1120],[76,77,78,79,80],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 317 (.fork 306 (.fork 299 (.fork 296 (.fork 295 (.fork 294 (.one 294 Edges.chunk00294)
    (.one 295 Edges.chunk00295)) (.one 296 Edges.chunk00296)) (.fork 298 (.fork 297 (.one 297 Edges.chunk00297)
    (.one 298 Edges.chunk00298)) (.one 299 Edges.chunk00299))) (.fork 303 (.fork 302 (.fork 301 (.one 301
    Edges.chunk00301) (.one 302 Edges.chunk00302)) (.one 303 Edges.chunk00303)) (.fork 305 (.one 305
    Edges.chunk00305) (.one 306 Edges.chunk00306)))) (.fork 312 (.fork 309 (.fork 308 (.fork 307 (.one 307
    Edges.chunk00307) (.one 308 Edges.chunk00308)) (.one 309 Edges.chunk00309)) (.fork 310 (.one 310
    Edges.chunk00310) (.one 312 Edges.chunk00312))) (.fork 315 (.fork 314 (.fork 313 (.one 313 Edges.chunk00313)
    (.one 314 Edges.chunk00314)) (.one 315 Edges.chunk00315)) (.fork 316 (.one 316 Edges.chunk00316) (.one 317
    Edges.chunk00317))))) (.fork 329 (.fork 324 (.fork 321 (.fork 320 (.fork 318 (.one 318 Edges.chunk00318)
    (.one 320 Edges.chunk00320)) (.one 321 Edges.chunk00321)) (.fork 323 (.fork 322 (.one 322 Edges.chunk00322)
    (.one 323 Edges.chunk00323)) (.one 324 Edges.chunk00324))) (.fork 327 (.fork 326 (.fork 325 (.one 325
    Edges.chunk00325) (.one 326 Edges.chunk00326)) (.one 327 Edges.chunk00327)) (.fork 328 (.one 328
    Edges.chunk00328) (.one 329 Edges.chunk00329)))) (.fork 335 (.fork 333 (.fork 332 (.fork 331 (.one 331
    Edges.chunk00331) (.one 332 Edges.chunk00332)) (.one 333 Edges.chunk00333)) (.fork 334 (.one 334
    Edges.chunk00334) (.one 335 Edges.chunk00335))) (.fork 1389 (.fork 1388 (.fork 337 (.one 337 Edges.chunk00337)
    (.one 1388 Edges.chunk01388)) (.one 1389 Edges.chunk01389)) (.fork 1390 (.one 1390 Edges.chunk01390) (.one 1391
    Edges.chunk01391))))))
  gauge := ChunkTree.get (.one 347 Gauges.chunk00347)
  start := ChunkTree.get (.fork 40 (.fork 38 (.fork 37 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 37
    OutputStarts.chunk00037)) (.one 38 OutputStarts.chunk00038)) (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 40
    OutputStarts.chunk00040))) (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42
    OutputStarts.chunk00042)) (.fork 173 (.one 173 OutputStarts.chunk00173) (.one 174 OutputStarts.chunk00174))))
  out := ChunkTree.get (.fork 3662 (.fork 3477 (.fork 3255 (.fork 3203 (.fork 3183 (.fork 3162 (.fork 3150
    (.fork 3149 (.fork 3137 (.one 3137 Outputs.chunk03137) (.one 3149 Outputs.chunk03149)) (.one 3150
    Outputs.chunk03150)) (.fork 3161 (.one 3161 Outputs.chunk03161) (.one 3162 Outputs.chunk03162))) (.fork 3180
    (.fork 3172 (.fork 3171 (.one 3171 Outputs.chunk03171) (.one 3172 Outputs.chunk03172)) (.one 3180
    Outputs.chunk03180)) (.fork 3181 (.one 3181 Outputs.chunk03181) (.one 3183 Outputs.chunk03183)))) (.fork 3189
    (.fork 3187 (.fork 3186 (.fork 3185 (.one 3185 Outputs.chunk03185) (.one 3186 Outputs.chunk03186)) (.one 3187
    Outputs.chunk03187)) (.fork 3188 (.one 3188 Outputs.chunk03188) (.one 3189 Outputs.chunk03189))) (.fork 3197
    (.fork 3191 (.fork 3190 (.one 3190 Outputs.chunk03190) (.one 3191 Outputs.chunk03191)) (.one 3197
    Outputs.chunk03197)) (.fork 3198 (.one 3198 Outputs.chunk03198) (.one 3203 Outputs.chunk03203))))) (.fork 3241
    (.fork 3220 (.fork 3209 (.fork 3208 (.fork 3204 (.one 3204 Outputs.chunk03204) (.one 3208 Outputs.chunk03208))
    (.one 3209 Outputs.chunk03209)) (.fork 3219 (.one 3219 Outputs.chunk03219) (.one 3220 Outputs.chunk03220)))
    (.fork 3239 (.fork 3231 (.fork 3230 (.one 3230 Outputs.chunk03230) (.one 3231 Outputs.chunk03231)) (.one 3239
    Outputs.chunk03239)) (.fork 3240 (.one 3240 Outputs.chunk03240) (.one 3241 Outputs.chunk03241)))) (.fork 3247
    (.fork 3245 (.fork 3244 (.fork 3243 (.one 3243 Outputs.chunk03243) (.one 3244 Outputs.chunk03244)) (.one 3245
    Outputs.chunk03245)) (.fork 3246 (.one 3246 Outputs.chunk03246) (.one 3247 Outputs.chunk03247))) (.fork 3249
    (.fork 3248 (.one 3248 Outputs.chunk03248) (.one 3249 Outputs.chunk03249)) (.fork 3254 (.one 3254
    Outputs.chunk03254) (.one 3255 Outputs.chunk03255)))))) (.fork 3368 (.fork 3349 (.fork 3337 (.fork 3277
    (.fork 3267 (.fork 3266 (.one 3266 Outputs.chunk03266) (.one 3267 Outputs.chunk03267)) (.one 3277
    Outputs.chunk03277)) (.fork 3278 (.one 3278 Outputs.chunk03278) (.one 3337 Outputs.chunk03337))) (.fork 3347
    (.fork 3346 (.fork 3338 (.one 3338 Outputs.chunk03338) (.one 3346 Outputs.chunk03346)) (.one 3347
    Outputs.chunk03347)) (.fork 3348 (.one 3348 Outputs.chunk03348) (.one 3349 Outputs.chunk03349)))) (.fork 3354
    (.fork 3352 (.fork 3351 (.fork 3350 (.one 3350 Outputs.chunk03350) (.one 3351 Outputs.chunk03351)) (.one 3352
    Outputs.chunk03352)) (.fork 3353 (.one 3353 Outputs.chunk03353) (.one 3354 Outputs.chunk03354))) (.fork 3356
    (.fork 3355 (.one 3355 Outputs.chunk03355) (.one 3356 Outputs.chunk03356)) (.fork 3367 (.one 3367
    Outputs.chunk03367) (.one 3368 Outputs.chunk03368))))) (.fork 3452 (.fork 3446 (.fork 3388 (.fork 3379
    (.fork 3378 (.one 3378 Outputs.chunk03378) (.one 3379 Outputs.chunk03379)) (.one 3388 Outputs.chunk03388))
    (.fork 3389 (.one 3389 Outputs.chunk03389) (.one 3446 Outputs.chunk03446))) (.fork 3450 (.fork 3449 (.fork 3447
    (.one 3447 Outputs.chunk03447) (.one 3449 Outputs.chunk03449)) (.one 3450 Outputs.chunk03450)) (.fork 3451
    (.one 3451 Outputs.chunk03451) (.one 3452 Outputs.chunk03452)))) (.fork 3457 (.fork 3455 (.fork 3454 (.fork 3453
    (.one 3453 Outputs.chunk03453) (.one 3454 Outputs.chunk03454)) (.one 3455 Outputs.chunk03455)) (.fork 3456
    (.one 3456 Outputs.chunk03456) (.one 3457 Outputs.chunk03457))) (.fork 3468 (.fork 3467 (.one 3467
    Outputs.chunk03467) (.one 3468 Outputs.chunk03468)) (.fork 3476 (.one 3476 Outputs.chunk03476) (.one 3477
    Outputs.chunk03477))))))) (.fork 3588 (.fork 3561 (.fork 3537 (.fork 3508 (.fork 3494 (.fork 3487 (.fork 3486
    (.one 3486 Outputs.chunk03486) (.one 3487 Outputs.chunk03487)) (.one 3494 Outputs.chunk03494)) (.fork 3501
    (.one 3501 Outputs.chunk03501) (.one 3508 Outputs.chunk03508))) (.fork 3523 (.fork 3522 (.fork 3515 (.one 3515
    Outputs.chunk03515) (.one 3522 Outputs.chunk03522)) (.one 3523 Outputs.chunk03523)) (.fork 3530 (.one 3530
    Outputs.chunk03530) (.one 3537 Outputs.chunk03537)))) (.fork 3556 (.fork 3554 (.fork 3545 (.fork 3544 (.one 3544
    Outputs.chunk03544) (.one 3545 Outputs.chunk03545)) (.one 3554 Outputs.chunk03554)) (.fork 3555 (.one 3555
    Outputs.chunk03555) (.one 3556 Outputs.chunk03556))) (.fork 3559 (.fork 3558 (.fork 3557 (.one 3557
    Outputs.chunk03557) (.one 3558 Outputs.chunk03558)) (.one 3559 Outputs.chunk03559)) (.fork 3560 (.one 3560
    Outputs.chunk03560) (.one 3561 Outputs.chunk03561))))) (.fork 3572 (.fork 3567 (.fork 3564 (.fork 3563
    (.fork 3562 (.one 3562 Outputs.chunk03562) (.one 3563 Outputs.chunk03563)) (.one 3564 Outputs.chunk03564))
    (.fork 3565 (.one 3565 Outputs.chunk03565) (.one 3567 Outputs.chunk03567))) (.fork 3570 (.fork 3569 (.fork 3568
    (.one 3568 Outputs.chunk03568) (.one 3569 Outputs.chunk03569)) (.one 3570 Outputs.chunk03570)) (.fork 3571
    (.one 3571 Outputs.chunk03571) (.one 3572 Outputs.chunk03572)))) (.fork 3578 (.fork 3576 (.fork 3575 (.fork 3574
    (.one 3574 Outputs.chunk03574) (.one 3575 Outputs.chunk03575)) (.one 3576 Outputs.chunk03576)) (.fork 3577
    (.one 3577 Outputs.chunk03577) (.one 3578 Outputs.chunk03578))) (.fork 3586 (.fork 3579 (.one 3579
    Outputs.chunk03579) (.one 3586 Outputs.chunk03586)) (.fork 3587 (.one 3587 Outputs.chunk03587) (.one 3588
    Outputs.chunk03588)))))) (.fork 3620 (.fork 3598 (.fork 3593 (.fork 3591 (.fork 3590 (.fork 3589 (.one 3589
    Outputs.chunk03589) (.one 3590 Outputs.chunk03590)) (.one 3591 Outputs.chunk03591)) (.fork 3592 (.one 3592
    Outputs.chunk03592) (.one 3593 Outputs.chunk03593))) (.fork 3596 (.fork 3595 (.fork 3594 (.one 3594
    Outputs.chunk03594) (.one 3595 Outputs.chunk03595)) (.one 3596 Outputs.chunk03596)) (.fork 3597 (.one 3597
    Outputs.chunk03597) (.one 3598 Outputs.chunk03598)))) (.fork 3611 (.fork 3606 (.fork 3605 (.fork 3599 (.one 3599
    Outputs.chunk03599) (.one 3605 Outputs.chunk03605)) (.one 3606 Outputs.chunk03606)) (.fork 3610 (.one 3610
    Outputs.chunk03610) (.one 3611 Outputs.chunk03611))) (.fork 3616 (.fork 3615 (.one 3615 Outputs.chunk03615)
    (.one 3616 Outputs.chunk03616)) (.fork 3619 (.one 3619 Outputs.chunk03619) (.one 3620 Outputs.chunk03620)))))
    (.fork 3648 (.fork 3643 (.fork 3634 (.fork 3624 (.fork 3623 (.one 3623 Outputs.chunk03623) (.one 3624
    Outputs.chunk03624)) (.one 3634 Outputs.chunk03634)) (.fork 3635 (.one 3635 Outputs.chunk03635) (.one 3643
    Outputs.chunk03643))) (.fork 3646 (.fork 3645 (.fork 3644 (.one 3644 Outputs.chunk03644) (.one 3645
    Outputs.chunk03645)) (.one 3646 Outputs.chunk03646)) (.fork 3647 (.one 3647 Outputs.chunk03647) (.one 3648
    Outputs.chunk03648)))) (.fork 3653 (.fork 3651 (.fork 3650 (.fork 3649 (.one 3649 Outputs.chunk03649) (.one 3650
    Outputs.chunk03650)) (.one 3651 Outputs.chunk03651)) (.fork 3652 (.one 3652 Outputs.chunk03652) (.one 3653
    Outputs.chunk03653))) (.fork 3658 (.fork 3654 (.one 3654 Outputs.chunk03654) (.one 3658 Outputs.chunk03658))
    (.fork 3659 (.one 3659 Outputs.chunk03659) (.one 3662 Outputs.chunk03662)))))))) (.fork 3923 (.fork 3820
    (.fork 3712 (.fork 3690 (.fork 3678 (.fork 3667 (.fork 3666 (.fork 3663 (.one 3663 Outputs.chunk03663) (.one 3666
    Outputs.chunk03666)) (.one 3667 Outputs.chunk03667)) (.fork 3677 (.one 3677 Outputs.chunk03677) (.one 3678
    Outputs.chunk03678))) (.fork 3688 (.fork 3687 (.fork 3686 (.one 3686 Outputs.chunk03686) (.one 3687
    Outputs.chunk03687)) (.one 3688 Outputs.chunk03688)) (.fork 3689 (.one 3689 Outputs.chunk03689) (.one 3690
    Outputs.chunk03690)))) (.fork 3695 (.fork 3693 (.fork 3692 (.fork 3691 (.one 3691 Outputs.chunk03691) (.one 3692
    Outputs.chunk03692)) (.one 3693 Outputs.chunk03693)) (.fork 3694 (.one 3694 Outputs.chunk03694) (.one 3695
    Outputs.chunk03695))) (.fork 3702 (.fork 3701 (.fork 3696 (.one 3696 Outputs.chunk03696) (.one 3701
    Outputs.chunk03701)) (.one 3702 Outputs.chunk03702)) (.fork 3711 (.one 3711 Outputs.chunk03711) (.one 3712
    Outputs.chunk03712))))) (.fork 3787 (.fork 3782 (.fork 3780 (.fork 3722 (.fork 3721 (.one 3721
    Outputs.chunk03721) (.one 3722 Outputs.chunk03722)) (.one 3780 Outputs.chunk03780)) (.fork 3781 (.one 3781
    Outputs.chunk03781) (.one 3782 Outputs.chunk03782))) (.fork 3785 (.fork 3784 (.fork 3783 (.one 3783
    Outputs.chunk03783) (.one 3784 Outputs.chunk03784)) (.one 3785 Outputs.chunk03785)) (.fork 3786 (.one 3786
    Outputs.chunk03786) (.one 3787 Outputs.chunk03787)))) (.fork 3801 (.fork 3790 (.fork 3789 (.fork 3788 (.one 3788
    Outputs.chunk03788) (.one 3789 Outputs.chunk03789)) (.one 3790 Outputs.chunk03790)) (.fork 3800 (.one 3800
    Outputs.chunk03800) (.one 3801 Outputs.chunk03801))) (.fork 3811 (.fork 3810 (.one 3810 Outputs.chunk03810)
    (.one 3811 Outputs.chunk03811)) (.fork 3819 (.one 3819 Outputs.chunk03819) (.one 3820 Outputs.chunk03820))))))
    (.fork 3896 (.fork 3878 (.fork 3849 (.fork 3841 (.fork 3834 (.fork 3827 (.one 3827 Outputs.chunk03827) (.one 3834
    Outputs.chunk03834)) (.one 3841 Outputs.chunk03841)) (.fork 3842 (.one 3842 Outputs.chunk03842) (.one 3849
    Outputs.chunk03849))) (.fork 3870 (.fork 3863 (.fork 3856 (.one 3856 Outputs.chunk03856) (.one 3863
    Outputs.chunk03863)) (.one 3870 Outputs.chunk03870)) (.fork 3877 (.one 3877 Outputs.chunk03877) (.one 3878
    Outputs.chunk03878)))) (.fork 3892 (.fork 3890 (.fork 3888 (.fork 3887 (.one 3887 Outputs.chunk03887) (.one 3888
    Outputs.chunk03888)) (.one 3890 Outputs.chunk03890)) (.fork 3891 (.one 3891 Outputs.chunk03891) (.one 3892
    Outputs.chunk03892))) (.fork 3894 (.fork 3893 (.one 3893 Outputs.chunk03893) (.one 3894 Outputs.chunk03894))
    (.fork 3895 (.one 3895 Outputs.chunk03895) (.one 3896 Outputs.chunk03896))))) (.fork 3907 (.fork 3901 (.fork 3899
    (.fork 3898 (.fork 3897 (.one 3897 Outputs.chunk03897) (.one 3898 Outputs.chunk03898)) (.one 3899
    Outputs.chunk03899)) (.fork 3900 (.one 3900 Outputs.chunk03900) (.one 3901 Outputs.chunk03901))) (.fork 3904
    (.fork 3903 (.fork 3902 (.one 3902 Outputs.chunk03902) (.one 3903 Outputs.chunk03903)) (.one 3904
    Outputs.chunk03904)) (.fork 3905 (.one 3905 Outputs.chunk03905) (.one 3907 Outputs.chunk03907)))) (.fork 3912
    (.fork 3910 (.fork 3909 (.fork 3908 (.one 3908 Outputs.chunk03908) (.one 3909 Outputs.chunk03909)) (.one 3910
    Outputs.chunk03910)) (.fork 3911 (.one 3911 Outputs.chunk03911) (.one 3912 Outputs.chunk03912))) (.fork 3921
    (.fork 3920 (.one 3920 Outputs.chunk03920) (.one 3921 Outputs.chunk03921)) (.fork 3922 (.one 3922
    Outputs.chunk03922) (.one 3923 Outputs.chunk03923))))))) (.fork 4132 (.fork 4031 (.fork 3937 (.fork 3928
    (.fork 3926 (.fork 3925 (.fork 3924 (.one 3924 Outputs.chunk03924) (.one 3925 Outputs.chunk03925)) (.one 3926
    Outputs.chunk03926)) (.fork 3927 (.one 3927 Outputs.chunk03927) (.one 3928 Outputs.chunk03928))) (.fork 3931
    (.fork 3930 (.fork 3929 (.one 3929 Outputs.chunk03929) (.one 3930 Outputs.chunk03930)) (.one 3931
    Outputs.chunk03931)) (.fork 3932 (.one 3932 Outputs.chunk03932) (.one 3937 Outputs.chunk03937)))) (.fork 3953
    (.fork 3942 (.fork 3941 (.fork 3938 (.one 3938 Outputs.chunk03938) (.one 3941 Outputs.chunk03941)) (.one 3942
    Outputs.chunk03942)) (.fork 3952 (.one 3952 Outputs.chunk03952) (.one 3953 Outputs.chunk03953))) (.fork 3972
    (.fork 3963 (.fork 3962 (.one 3962 Outputs.chunk03962) (.one 3963 Outputs.chunk03963)) (.one 3972
    Outputs.chunk03972)) (.fork 3973 (.one 3973 Outputs.chunk03973) (.one 4031 Outputs.chunk04031))))) (.fork 4041
    (.fork 4036 (.fork 4034 (.fork 4033 (.fork 4032 (.one 4032 Outputs.chunk04032) (.one 4033 Outputs.chunk04033))
    (.one 4034 Outputs.chunk04034)) (.fork 4035 (.one 4035 Outputs.chunk04035) (.one 4036 Outputs.chunk04036)))
    (.fork 4039 (.fork 4038 (.fork 4037 (.one 4037 Outputs.chunk04037) (.one 4038 Outputs.chunk04038)) (.one 4039
    Outputs.chunk04039)) (.fork 4040 (.one 4040 Outputs.chunk04040) (.one 4041 Outputs.chunk04041)))) (.fork 4072
    (.fork 4062 (.fork 4052 (.fork 4051 (.one 4051 Outputs.chunk04051) (.one 4052 Outputs.chunk04052)) (.one 4062
    Outputs.chunk04062)) (.fork 4063 (.one 4063 Outputs.chunk04063) (.one 4072 Outputs.chunk04072))) (.fork 4130
    (.fork 4073 (.one 4073 Outputs.chunk04073) (.one 4130 Outputs.chunk04130)) (.fork 4131 (.one 4131
    Outputs.chunk04131) (.one 4132 Outputs.chunk04132)))))) (.fork 15373 (.fork 4151 (.fork 4137 (.fork 4135
    (.fork 4134 (.fork 4133 (.one 4133 Outputs.chunk04133) (.one 4134 Outputs.chunk04134)) (.one 4135
    Outputs.chunk04135)) (.fork 4136 (.one 4136 Outputs.chunk04136) (.one 4137 Outputs.chunk04137))) (.fork 4140
    (.fork 4139 (.fork 4138 (.one 4138 Outputs.chunk04138) (.one 4139 Outputs.chunk04139)) (.one 4140
    Outputs.chunk04140)) (.fork 4141 (.one 4141 Outputs.chunk04141) (.one 4151 Outputs.chunk04151)))) (.fork 15369
    (.fork 4210 (.fork 4209 (.fork 4152 (.one 4152 Outputs.chunk04152) (.one 4209 Outputs.chunk04209)) (.one 4210
    Outputs.chunk04210)) (.fork 15368 (.one 15368 Outputs.chunk15368) (.one 15369 Outputs.chunk15369))) (.fork 15371
    (.fork 15370 (.one 15370 Outputs.chunk15370) (.one 15371 Outputs.chunk15371)) (.fork 15372 (.one 15372
    Outputs.chunk15372) (.one 15373 Outputs.chunk15373))))) (.fork 15383 (.fork 15378 (.fork 15376 (.fork 15375
    (.fork 15374 (.one 15374 Outputs.chunk15374) (.one 15375 Outputs.chunk15375)) (.one 15376 Outputs.chunk15376))
    (.fork 15377 (.one 15377 Outputs.chunk15377) (.one 15378 Outputs.chunk15378))) (.fork 15381 (.fork 15380
    (.fork 15379 (.one 15379 Outputs.chunk15379) (.one 15380 Outputs.chunk15380)) (.one 15381 Outputs.chunk15381))
    (.fork 15382 (.one 15382 Outputs.chunk15382) (.one 15383 Outputs.chunk15383)))) (.fork 15388 (.fork 15386
    (.fork 15385 (.fork 15384 (.one 15384 Outputs.chunk15384) (.one 15385 Outputs.chunk15385)) (.one 15386
    Outputs.chunk15386)) (.fork 15387 (.one 15387 Outputs.chunk15387) (.one 15388 Outputs.chunk15388))) (.fork 15390
    (.fork 15389 (.one 15389 Outputs.chunk15389) (.one 15390 Outputs.chunk15390)) (.fork 15391 (.one 15391
    Outputs.chunk15391) (.one 15392 Outputs.chunk15392)))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37
    CopyStarts.chunk00037)) (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39 CopyStarts.chunk00039))) (.fork 41
    (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 41 CopyStarts.chunk00041)) (.fork 173 (.one 173
    CopyStarts.chunk00173) (.one 174 CopyStarts.chunk00174))))
  copy := ChunkTree.get (.fork 329 (.fork 287 (.fork 273 (.fork 264 (.fork 258 (.fork 257 (.one 257
    Copies.chunk00257) (.one 258 Copies.chunk00258)) (.one 264 Copies.chunk00264)) (.fork 269 (.fork 268 (.one 268
    Copies.chunk00268) (.one 269 Copies.chunk00269)) (.one 273 Copies.chunk00273))) (.fork 282 (.fork 280 (.fork 279
    (.one 279 Copies.chunk00279) (.one 280 Copies.chunk00280)) (.one 282 Copies.chunk00282)) (.fork 283 (.one 283
    Copies.chunk00283) (.one 287 Copies.chunk00287)))) (.fork 299 (.fork 294 (.fork 291 (.fork 289 (.one 289
    Copies.chunk00289) (.one 291 Copies.chunk00291)) (.one 294 Copies.chunk00294)) (.fork 298 (.one 298
    Copies.chunk00298) (.one 299 Copies.chunk00299))) (.fork 310 (.fork 309 (.fork 303 (.one 303 Copies.chunk00303)
    (.one 309 Copies.chunk00309)) (.one 310 Copies.chunk00310)) (.fork 321 (.one 321 Copies.chunk00321) (.one 329
    Copies.chunk00329))))) (.fork 367 (.fork 342 (.fork 334 (.fork 331 (.fork 330 (.one 330 Copies.chunk00330)
    (.one 331 Copies.chunk00331)) (.one 334 Copies.chunk00334)) (.fork 339 (.fork 337 (.one 337 Copies.chunk00337)
    (.one 339 Copies.chunk00339)) (.one 342 Copies.chunk00342))) (.fork 352 (.fork 348 (.fork 344 (.one 344
    Copies.chunk00344) (.one 348 Copies.chunk00348)) (.one 352 Copies.chunk00352)) (.fork 358 (.one 358
    Copies.chunk00358) (.one 367 Copies.chunk00367)))) (.fork 379 (.fork 376 (.fork 375 (.fork 372 (.one 372
    Copies.chunk00372) (.one 375 Copies.chunk00375)) (.one 376 Copies.chunk00376)) (.fork 378 (.one 378
    Copies.chunk00378) (.one 379 Copies.chunk00379))) (.fork 390 (.fork 386 (.fork 381 (.one 381 Copies.chunk00381)
    (.one 386 Copies.chunk00386)) (.one 390 Copies.chunk00390)) (.fork 400 (.one 400 Copies.chunk00400) (.one 1120
    Copies.chunk01120))))))
  label := ChunkTree.get (.fork 78 (.fork 77 (.fork 76 (.one 76 Labels.chunk00076) (.one 77 Labels.chunk00077))
    (.one 78 Labels.chunk00078)) (.fork 79 (.one 79 Labels.chunk00079) (.one 80 Labels.chunk00080)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 355328 to 355335. -/
theorem rows000 : run test 355328 8 = true := by decide +kernel
/-- Rows 355336 to 355343. -/
theorem rows001 : run test 355336 8 = true := by decide +kernel
/-- Rows 355344 to 355351. -/
theorem rows002 : run test 355344 8 = true := by decide +kernel
/-- Rows 355352 to 355359. -/
theorem rows003 : run test 355352 8 = true := by decide +kernel
/-- Rows 355360 to 355367. -/
theorem rows004 : run test 355360 8 = true := by decide +kernel
/-- Rows 355368 to 355375. -/
theorem rows005 : run test 355368 8 = true := by decide +kernel
/-- Rows 355376 to 355383. -/
theorem rows006 : run test 355376 8 = true := by decide +kernel
/-- Rows 355384 to 355391. -/
theorem rows007 : run test 355384 8 = true := by decide +kernel
/-- Rows 355392 to 355399. -/
theorem rows008 : run test 355392 8 = true := by decide +kernel
/-- Rows 355400 to 355407. -/
theorem rows009 : run test 355400 8 = true := by decide +kernel
/-- Rows 355408 to 355415. -/
theorem rows010 : run test 355408 8 = true := by decide +kernel
/-- Rows 355416 to 355423. -/
theorem rows011 : run test 355416 8 = true := by decide +kernel
/-- Rows 355424 to 355431. -/
theorem rows012 : run test 355424 8 = true := by decide +kernel
/-- Rows 355432 to 355439. -/
theorem rows013 : run test 355432 8 = true := by decide +kernel
/-- Rows 355440 to 355447. -/
theorem rows014 : run test 355440 8 = true := by decide +kernel
/-- Rows 355448 to 355455. -/
theorem rows015 : run test 355448 8 = true := by decide +kernel
/-- Rows 355456 to 355463. -/
theorem rows016 : run test 355456 8 = true := by decide +kernel
/-- Rows 355464 to 355471. -/
theorem rows017 : run test 355464 8 = true := by decide +kernel
/-- Rows 355472 to 355479. -/
theorem rows018 : run test 355472 8 = true := by decide +kernel
/-- Rows 355480 to 355487. -/
theorem rows019 : run test 355480 8 = true := by decide +kernel
/-- Rows 355488 to 355495. -/
theorem rows020 : run test 355488 8 = true := by decide +kernel
/-- Rows 355496 to 355503. -/
theorem rows021 : run test 355496 8 = true := by decide +kernel
/-- Rows 355504 to 355511. -/
theorem rows022 : run test 355504 8 = true := by decide +kernel
/-- Rows 355512 to 355519. -/
theorem rows023 : run test 355512 8 = true := by decide +kernel
/-- Rows 355520 to 355527. -/
theorem rows024 : run test 355520 8 = true := by decide +kernel
/-- Rows 355528 to 355535. -/
theorem rows025 : run test 355528 8 = true := by decide +kernel
/-- Rows 355536 to 355543. -/
theorem rows026 : run test 355536 8 = true := by decide +kernel
/-- Rows 355544 to 355551. -/
theorem rows027 : run test 355544 8 = true := by decide +kernel
/-- Rows 355552 to 355559. -/
theorem rows028 : run test 355552 8 = true := by decide +kernel
/-- Rows 355560 to 355567. -/
theorem rows029 : run test 355560 8 = true := by decide +kernel
/-- Rows 355568 to 355575. -/
theorem rows030 : run test 355568 8 = true := by decide +kernel
/-- Rows 355576 to 355583. -/
theorem rows031 : run test 355576 8 = true := by decide +kernel
/-- Rows 355584 to 355591. -/
theorem rows032 : run test 355584 8 = true := by decide +kernel
/-- Rows 355592 to 355599. -/
theorem rows033 : run test 355592 8 = true := by decide +kernel
/-- Rows 355600 to 355607. -/
theorem rows034 : run test 355600 8 = true := by decide +kernel
/-- Rows 355608 to 355615. -/
theorem rows035 : run test 355608 8 = true := by decide +kernel
/-- Rows 355616 to 355623. -/
theorem rows036 : run test 355616 8 = true := by decide +kernel
/-- Rows 355624 to 355631. -/
theorem rows037 : run test 355624 8 = true := by decide +kernel
/-- Rows 355632 to 355639. -/
theorem rows038 : run test 355632 8 = true := by decide +kernel
/-- Rows 355640 to 355647. -/
theorem rows039 : run test 355640 8 = true := by decide +kernel
/-- Rows 355648 to 355655. -/
theorem rows040 : run test 355648 8 = true := by decide +kernel
/-- Rows 355656 to 355663. -/
theorem rows041 : run test 355656 8 = true := by decide +kernel
/-- Rows 355664 to 355671. -/
theorem rows042 : run test 355664 8 = true := by decide +kernel
/-- Rows 355672 to 355679. -/
theorem rows043 : run test 355672 8 = true := by decide +kernel
/-- Rows 355680 to 355687. -/
theorem rows044 : run test 355680 8 = true := by decide +kernel
/-- Rows 355688 to 355695. -/
theorem rows045 : run test 355688 8 = true := by decide +kernel
/-- Rows 355696 to 355703. -/
theorem rows046 : run test 355696 8 = true := by decide +kernel
/-- Rows 355704 to 355711. -/
theorem rows047 : run test 355704 8 = true := by decide +kernel
/-- Rows 355712 to 355719. -/
theorem rows048 : run test 355712 8 = true := by decide +kernel
/-- Rows 355720 to 355727. -/
theorem rows049 : run test 355720 8 = true := by decide +kernel
/-- Rows 355728 to 355735. -/
theorem rows050 : run test 355728 8 = true := by decide +kernel
/-- Rows 355736 to 355743. -/
theorem rows051 : run test 355736 8 = true := by decide +kernel
/-- Rows 355744 to 355751. -/
theorem rows052 : run test 355744 8 = true := by decide +kernel
/-- Rows 355752 to 355759. -/
theorem rows053 : run test 355752 8 = true := by decide +kernel
/-- Rows 355760 to 355767. -/
theorem rows054 : run test 355760 8 = true := by decide +kernel
/-- Rows 355768 to 355775. -/
theorem rows055 : run test 355768 8 = true := by decide +kernel
/-- Rows 355776 to 355783. -/
theorem rows056 : run test 355776 8 = true := by decide +kernel
/-- Rows 355784 to 355791. -/
theorem rows057 : run test 355784 8 = true := by decide +kernel
/-- Rows 355792 to 355799. -/
theorem rows058 : run test 355792 8 = true := by decide +kernel
/-- Rows 355800 to 355807. -/
theorem rows059 : run test 355800 8 = true := by decide +kernel
/-- Rows 355808 to 355815. -/
theorem rows060 : run test 355808 8 = true := by decide +kernel
/-- Rows 355816 to 355823. -/
theorem rows061 : run test 355816 8 = true := by decide +kernel
/-- Rows 355824 to 355831. -/
theorem rows062 : run test 355824 8 = true := by decide +kernel
/-- Rows 355832 to 355839. -/
theorem rows063 : run test 355832 8 = true := by decide +kernel
/-- Rows 355840 to 355847. -/
theorem rows064 : run test 355840 8 = true := by decide +kernel
/-- Rows 355848 to 355855. -/
theorem rows065 : run test 355848 8 = true := by decide +kernel
/-- Rows 355856 to 355863. -/
theorem rows066 : run test 355856 8 = true := by decide +kernel
/-- Rows 355864 to 355871. -/
theorem rows067 : run test 355864 8 = true := by decide +kernel
/-- Rows 355872 to 355879. -/
theorem rows068 : run test 355872 8 = true := by decide +kernel
/-- Rows 355880 to 355887. -/
theorem rows069 : run test 355880 8 = true := by decide +kernel
/-- Rows 355888 to 355895. -/
theorem rows070 : run test 355888 8 = true := by decide +kernel
/-- Rows 355896 to 355903. -/
theorem rows071 : run test 355896 8 = true := by decide +kernel
/-- Rows 355904 to 355911. -/
theorem rows072 : run test 355904 8 = true := by decide +kernel
/-- Rows 355912 to 355919. -/
theorem rows073 : run test 355912 8 = true := by decide +kernel
/-- Rows 355920 to 355927. -/
theorem rows074 : run test 355920 8 = true := by decide +kernel
/-- Rows 355928 to 355935. -/
theorem rows075 : run test 355928 8 = true := by decide +kernel
/-- Rows 355936 to 355943. -/
theorem rows076 : run test 355936 8 = true := by decide +kernel
/-- Rows 355944 to 355951. -/
theorem rows077 : run test 355944 8 = true := by decide +kernel
/-- Rows 355952 to 355959. -/
theorem rows078 : run test 355952 8 = true := by decide +kernel
/-- Rows 355960 to 355967. -/
theorem rows079 : run test 355960 8 = true := by decide +kernel
/-- Rows 355968 to 355975. -/
theorem rows080 : run test 355968 8 = true := by decide +kernel
/-- Rows 355976 to 355983. -/
theorem rows081 : run test 355976 8 = true := by decide +kernel
/-- Rows 355984 to 355991. -/
theorem rows082 : run test 355984 8 = true := by decide +kernel
/-- Rows 355992 to 355999. -/
theorem rows083 : run test 355992 8 = true := by decide +kernel
/-- Rows 356000 to 356007. -/
theorem rows084 : run test 356000 8 = true := by decide +kernel
/-- Rows 356008 to 356015. -/
theorem rows085 : run test 356008 8 = true := by decide +kernel
/-- Rows 356016 to 356023. -/
theorem rows086 : run test 356016 8 = true := by decide +kernel
/-- Rows 356024 to 356031. -/
theorem rows087 : run test 356024 8 = true := by decide +kernel
/-- Rows 356032 to 356039. -/
theorem rows088 : run test 356032 8 = true := by decide +kernel
/-- Rows 356040 to 356047. -/
theorem rows089 : run test 356040 8 = true := by decide +kernel
/-- Rows 356048 to 356055. -/
theorem rows090 : run test 356048 8 = true := by decide +kernel
/-- Rows 356056 to 356063. -/
theorem rows091 : run test 356056 8 = true := by decide +kernel
/-- Rows 356064 to 356071. -/
theorem rows092 : run test 356064 8 = true := by decide +kernel
/-- Rows 356072 to 356079. -/
theorem rows093 : run test 356072 8 = true := by decide +kernel
/-- Rows 356080 to 356087. -/
theorem rows094 : run test 356080 8 = true := by decide +kernel
/-- Rows 356088 to 356095. -/
theorem rows095 : run test 356088 8 = true := by decide +kernel
/-- Rows 356096 to 356103. -/
theorem rows096 : run test 356096 8 = true := by decide +kernel
/-- Rows 356104 to 356111. -/
theorem rows097 : run test 356104 8 = true := by decide +kernel
/-- Rows 356112 to 356119. -/
theorem rows098 : run test 356112 8 = true := by decide +kernel
/-- Rows 356120 to 356127. -/
theorem rows099 : run test 356120 8 = true := by decide +kernel
/-- Rows 356128 to 356135. -/
theorem rows100 : run test 356128 8 = true := by decide +kernel
/-- Rows 356136 to 356143. -/
theorem rows101 : run test 356136 8 = true := by decide +kernel
/-- Rows 356144 to 356151. -/
theorem rows102 : run test 356144 8 = true := by decide +kernel
/-- Rows 356152 to 356159. -/
theorem rows103 : run test 356152 8 = true := by decide +kernel
/-- Rows 356160 to 356167. -/
theorem rows104 : run test 356160 8 = true := by decide +kernel
/-- Rows 356168 to 356175. -/
theorem rows105 : run test 356168 8 = true := by decide +kernel
/-- Rows 356176 to 356183. -/
theorem rows106 : run test 356176 8 = true := by decide +kernel
/-- Rows 356184 to 356191. -/
theorem rows107 : run test 356184 8 = true := by decide +kernel
/-- Rows 356192 to 356199. -/
theorem rows108 : run test 356192 8 = true := by decide +kernel
/-- Rows 356200 to 356207. -/
theorem rows109 : run test 356200 8 = true := by decide +kernel
/-- Rows 356208 to 356215. -/
theorem rows110 : run test 356208 8 = true := by decide +kernel
/-- Rows 356216 to 356223. -/
theorem rows111 : run test 356216 8 = true := by decide +kernel
/-- Rows 356224 to 356231. -/
theorem rows112 : run test 356224 8 = true := by decide +kernel
/-- Rows 356232 to 356239. -/
theorem rows113 : run test 356232 8 = true := by decide +kernel
/-- Rows 356240 to 356247. -/
theorem rows114 : run test 356240 8 = true := by decide +kernel
/-- Rows 356248 to 356255. -/
theorem rows115 : run test 356248 8 = true := by decide +kernel
/-- Rows 356256 to 356263. -/
theorem rows116 : run test 356256 8 = true := by decide +kernel
/-- Rows 356264 to 356271. -/
theorem rows117 : run test 356264 8 = true := by decide +kernel
/-- Rows 356272 to 356279. -/
theorem rows118 : run test 356272 8 = true := by decide +kernel
/-- Rows 356280 to 356287. -/
theorem rows119 : run test 356280 8 = true := by decide +kernel
/-- Rows 356288 to 356295. -/
theorem rows120 : run test 356288 8 = true := by decide +kernel
/-- Rows 356296 to 356303. -/
theorem rows121 : run test 356296 8 = true := by decide +kernel
/-- Rows 356304 to 356311. -/
theorem rows122 : run test 356304 8 = true := by decide +kernel
/-- Rows 356312 to 356319. -/
theorem rows123 : run test 356312 8 = true := by decide +kernel
/-- Rows 356320 to 356327. -/
theorem rows124 : run test 356320 8 = true := by decide +kernel
/-- Rows 356328 to 356335. -/
theorem rows125 : run test 356328 8 = true := by decide +kernel
/-- Rows 356336 to 356343. -/
theorem rows126 : run test 356336 8 = true := by decide +kernel
/-- Rows 356344 to 356351. -/
theorem rows127 : run test 356344 8 = true := by decide +kernel

/-- Rows 355328 to 355455 pass. -/
theorem upto0016 : Upto test 355328 128 :=
  Upto.nil (p := test) (a := 355328) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 355328 to 355583 pass. -/
theorem upto0032 : Upto test 355328 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 355328 to 355711 pass. -/
theorem upto0048 : Upto test 355328 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 355328 to 355839 pass. -/
theorem upto0064 : Upto test 355328 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 355328 to 355967 pass. -/
theorem upto0080 : Upto test 355328 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 355328 to 356095 pass. -/
theorem upto0096 : Upto test 355328 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 355328 to 356223 pass. -/
theorem upto0112 : Upto test 355328 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 355328 to 356351 pass. -/
theorem rows : Upto test 355328 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part347
