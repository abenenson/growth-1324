import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123

/-! Rows 180224 to 181247 of the row test, window 176 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part176` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part176
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[323,324,328,329,330,331,332,333,334,335,701,702,703,704,705,706,707],
    [176],[40,41,87,88],[3860,3861,3862,3863,3864,3865,3866,3867,3868,3869,3870,3871,3872,3873,3874,3875,3876,3877,
    3879,3880,3881,3882,3883,3884,3885,3886,3887,3935,3936,3939,3940,3944,3945,3946,3949,3950,3954,3955,3956,3959,
    3960,3964,3965,3966,3969,3970,3975,3976,3977,3980,3982,3983,3984,3985,3986,3987,3988,3989,3990,3991,3992,3993,
    3994,3995,3996,3997,3998,3999,4000,4001,4002,4003,4004,4005,4006,4007,4008,4009,4010,4011,4012,4013,4014,4015,
    4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,4028,4029,4030,4031,4043,4044,4045,4046,4048,4049,
    4054,4055,4056,4059,4060,4064,4065,4066,4067,4070,4074,4075,4076,4077,4079,4080,4081,4082,4083,4084,4085,4086,
    4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099,4100,4101,4102,4103,4104,4105,4106,4107,4108,
    4109,4110,4111,4112,4113,4114,4115,4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,4126,4127,4128,4129,4130,
    4143,4144,4145,4146,4149,9573,9574,9575,9578,9580,9581,9582,9583,9584,9585,9586,9587,9588,9589,9590,9591,9592,
    9593,9594,9595,9596,9597,9598,9599,9600,9601,9602,9603,9604,9605,9606,9607,9608,9609,9610,9611,9612,9613,9614,
    9615,9616,9617,9618,9619,9620,9621,9622,9623,9624,9625,9626,9627,9628,9629,9630,9631,9632,9633,9634,9635,9636,
    9637,9638,9639,9640,9641,9642,9643,9644,9645,9646,9647,9648,9649,9650,9651,9652,9653,9654,9655,9656,9657,9658,
    9659,9660,9661,9662,9663,9664,9665],[40,41,87,88],[373,378,380,382,383,385,387,388,389,392,394,396,397,399,402,
    403,668,669,670,671,672,673,674,675,676],[25,26],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 334 (.fork 330 (.fork 328 (.fork 324 (.fork 323 (.one 323 Edges.chunk00323) (.one 324
    Edges.chunk00324)) (.one 328 Edges.chunk00328)) (.fork 329 (.one 329 Edges.chunk00329) (.one 330
    Edges.chunk00330))) (.fork 332 (.fork 331 (.one 331 Edges.chunk00331) (.one 332 Edges.chunk00332)) (.fork 333
    (.one 333 Edges.chunk00333) (.one 334 Edges.chunk00334)))) (.fork 703 (.fork 701 (.fork 335 (.one 335
    Edges.chunk00335) (.one 701 Edges.chunk00701)) (.fork 702 (.one 702 Edges.chunk00702) (.one 703
    Edges.chunk00703))) (.fork 705 (.fork 704 (.one 704 Edges.chunk00704) (.one 705 Edges.chunk00705)) (.fork 706
    (.one 706 Edges.chunk00706) (.one 707 Edges.chunk00707)))))
  gauge := ChunkTree.get (.one 176 Gauges.chunk00176)
  start := ChunkTree.get (.fork 41 (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 41 OutputStarts.chunk00041))
    (.fork 87 (.one 87 OutputStarts.chunk00087) (.one 88 OutputStarts.chunk00088)))
  out := ChunkTree.get (.fork 4092 (.fork 3998 (.fork 3946 (.fork 3876 (.fork 3868 (.fork 3864 (.fork 3862
    (.fork 3861 (.fork 3860 (.one 3860 Outputs.chunk03860) (.one 3861 Outputs.chunk03861)) (.one 3862
    Outputs.chunk03862)) (.fork 3863 (.one 3863 Outputs.chunk03863) (.one 3864 Outputs.chunk03864))) (.fork 3866
    (.fork 3865 (.one 3865 Outputs.chunk03865) (.one 3866 Outputs.chunk03866)) (.fork 3867 (.one 3867
    Outputs.chunk03867) (.one 3868 Outputs.chunk03868)))) (.fork 3872 (.fork 3870 (.fork 3869 (.one 3869
    Outputs.chunk03869) (.one 3870 Outputs.chunk03870)) (.fork 3871 (.one 3871 Outputs.chunk03871) (.one 3872
    Outputs.chunk03872))) (.fork 3874 (.fork 3873 (.one 3873 Outputs.chunk03873) (.one 3874 Outputs.chunk03874))
    (.fork 3875 (.one 3875 Outputs.chunk03875) (.one 3876 Outputs.chunk03876))))) (.fork 3886 (.fork 3882 (.fork 3880
    (.fork 3879 (.fork 3877 (.one 3877 Outputs.chunk03877) (.one 3879 Outputs.chunk03879)) (.one 3880
    Outputs.chunk03880)) (.fork 3881 (.one 3881 Outputs.chunk03881) (.one 3882 Outputs.chunk03882))) (.fork 3884
    (.fork 3883 (.one 3883 Outputs.chunk03883) (.one 3884 Outputs.chunk03884)) (.fork 3885 (.one 3885
    Outputs.chunk03885) (.one 3886 Outputs.chunk03886)))) (.fork 3939 (.fork 3935 (.fork 3887 (.one 3887
    Outputs.chunk03887) (.one 3935 Outputs.chunk03935)) (.fork 3936 (.one 3936 Outputs.chunk03936) (.one 3939
    Outputs.chunk03939))) (.fork 3944 (.fork 3940 (.one 3940 Outputs.chunk03940) (.one 3944 Outputs.chunk03944))
    (.fork 3945 (.one 3945 Outputs.chunk03945) (.one 3946 Outputs.chunk03946)))))) (.fork 3982 (.fork 3965
    (.fork 3956 (.fork 3954 (.fork 3950 (.fork 3949 (.one 3949 Outputs.chunk03949) (.one 3950 Outputs.chunk03950))
    (.one 3954 Outputs.chunk03954)) (.fork 3955 (.one 3955 Outputs.chunk03955) (.one 3956 Outputs.chunk03956)))
    (.fork 3960 (.fork 3959 (.one 3959 Outputs.chunk03959) (.one 3960 Outputs.chunk03960)) (.fork 3964 (.one 3964
    Outputs.chunk03964) (.one 3965 Outputs.chunk03965)))) (.fork 3975 (.fork 3969 (.fork 3966 (.one 3966
    Outputs.chunk03966) (.one 3969 Outputs.chunk03969)) (.fork 3970 (.one 3970 Outputs.chunk03970) (.one 3975
    Outputs.chunk03975))) (.fork 3977 (.fork 3976 (.one 3976 Outputs.chunk03976) (.one 3977 Outputs.chunk03977))
    (.fork 3980 (.one 3980 Outputs.chunk03980) (.one 3982 Outputs.chunk03982))))) (.fork 3990 (.fork 3986 (.fork 3984
    (.fork 3983 (.one 3983 Outputs.chunk03983) (.one 3984 Outputs.chunk03984)) (.fork 3985 (.one 3985
    Outputs.chunk03985) (.one 3986 Outputs.chunk03986))) (.fork 3988 (.fork 3987 (.one 3987 Outputs.chunk03987)
    (.one 3988 Outputs.chunk03988)) (.fork 3989 (.one 3989 Outputs.chunk03989) (.one 3990 Outputs.chunk03990))))
    (.fork 3994 (.fork 3992 (.fork 3991 (.one 3991 Outputs.chunk03991) (.one 3992 Outputs.chunk03992)) (.fork 3993
    (.one 3993 Outputs.chunk03993) (.one 3994 Outputs.chunk03994))) (.fork 3996 (.fork 3995 (.one 3995
    Outputs.chunk03995) (.one 3996 Outputs.chunk03996)) (.fork 3997 (.one 3997 Outputs.chunk03997) (.one 3998
    Outputs.chunk03998))))))) (.fork 4043 (.fork 4015 (.fork 4007 (.fork 4003 (.fork 4001 (.fork 4000 (.fork 3999
    (.one 3999 Outputs.chunk03999) (.one 4000 Outputs.chunk04000)) (.one 4001 Outputs.chunk04001)) (.fork 4002
    (.one 4002 Outputs.chunk04002) (.one 4003 Outputs.chunk04003))) (.fork 4005 (.fork 4004 (.one 4004
    Outputs.chunk04004) (.one 4005 Outputs.chunk04005)) (.fork 4006 (.one 4006 Outputs.chunk04006) (.one 4007
    Outputs.chunk04007)))) (.fork 4011 (.fork 4009 (.fork 4008 (.one 4008 Outputs.chunk04008) (.one 4009
    Outputs.chunk04009)) (.fork 4010 (.one 4010 Outputs.chunk04010) (.one 4011 Outputs.chunk04011))) (.fork 4013
    (.fork 4012 (.one 4012 Outputs.chunk04012) (.one 4013 Outputs.chunk04013)) (.fork 4014 (.one 4014
    Outputs.chunk04014) (.one 4015 Outputs.chunk04015))))) (.fork 4024 (.fork 4020 (.fork 4018 (.fork 4017
    (.fork 4016 (.one 4016 Outputs.chunk04016) (.one 4017 Outputs.chunk04017)) (.one 4018 Outputs.chunk04018))
    (.fork 4019 (.one 4019 Outputs.chunk04019) (.one 4020 Outputs.chunk04020))) (.fork 4022 (.fork 4021 (.one 4021
    Outputs.chunk04021) (.one 4022 Outputs.chunk04022)) (.fork 4023 (.one 4023 Outputs.chunk04023) (.one 4024
    Outputs.chunk04024)))) (.fork 4028 (.fork 4026 (.fork 4025 (.one 4025 Outputs.chunk04025) (.one 4026
    Outputs.chunk04026)) (.fork 4027 (.one 4027 Outputs.chunk04027) (.one 4028 Outputs.chunk04028))) (.fork 4030
    (.fork 4029 (.one 4029 Outputs.chunk04029) (.one 4030 Outputs.chunk04030)) (.fork 4031 (.one 4031
    Outputs.chunk04031) (.one 4043 Outputs.chunk04043)))))) (.fork 4075 (.fork 4059 (.fork 4049 (.fork 4046
    (.fork 4045 (.fork 4044 (.one 4044 Outputs.chunk04044) (.one 4045 Outputs.chunk04045)) (.one 4046
    Outputs.chunk04046)) (.fork 4048 (.one 4048 Outputs.chunk04048) (.one 4049 Outputs.chunk04049))) (.fork 4055
    (.fork 4054 (.one 4054 Outputs.chunk04054) (.one 4055 Outputs.chunk04055)) (.fork 4056 (.one 4056
    Outputs.chunk04056) (.one 4059 Outputs.chunk04059)))) (.fork 4066 (.fork 4064 (.fork 4060 (.one 4060
    Outputs.chunk04060) (.one 4064 Outputs.chunk04064)) (.fork 4065 (.one 4065 Outputs.chunk04065) (.one 4066
    Outputs.chunk04066))) (.fork 4070 (.fork 4067 (.one 4067 Outputs.chunk04067) (.one 4070 Outputs.chunk04070))
    (.fork 4074 (.one 4074 Outputs.chunk04074) (.one 4075 Outputs.chunk04075))))) (.fork 4084 (.fork 4080 (.fork 4077
    (.fork 4076 (.one 4076 Outputs.chunk04076) (.one 4077 Outputs.chunk04077)) (.fork 4079 (.one 4079
    Outputs.chunk04079) (.one 4080 Outputs.chunk04080))) (.fork 4082 (.fork 4081 (.one 4081 Outputs.chunk04081)
    (.one 4082 Outputs.chunk04082)) (.fork 4083 (.one 4083 Outputs.chunk04083) (.one 4084 Outputs.chunk04084))))
    (.fork 4088 (.fork 4086 (.fork 4085 (.one 4085 Outputs.chunk04085) (.one 4086 Outputs.chunk04086)) (.fork 4087
    (.one 4087 Outputs.chunk04087) (.one 4088 Outputs.chunk04088))) (.fork 4090 (.fork 4089 (.one 4089
    Outputs.chunk04089) (.one 4090 Outputs.chunk04090)) (.fork 4091 (.one 4091 Outputs.chunk04091) (.one 4092
    Outputs.chunk04092)))))))) (.fork 9599 (.fork 4126 (.fork 4109 (.fork 4101 (.fork 4097 (.fork 4095 (.fork 4094
    (.fork 4093 (.one 4093 Outputs.chunk04093) (.one 4094 Outputs.chunk04094)) (.one 4095 Outputs.chunk04095))
    (.fork 4096 (.one 4096 Outputs.chunk04096) (.one 4097 Outputs.chunk04097))) (.fork 4099 (.fork 4098 (.one 4098
    Outputs.chunk04098) (.one 4099 Outputs.chunk04099)) (.fork 4100 (.one 4100 Outputs.chunk04100) (.one 4101
    Outputs.chunk04101)))) (.fork 4105 (.fork 4103 (.fork 4102 (.one 4102 Outputs.chunk04102) (.one 4103
    Outputs.chunk04103)) (.fork 4104 (.one 4104 Outputs.chunk04104) (.one 4105 Outputs.chunk04105))) (.fork 4107
    (.fork 4106 (.one 4106 Outputs.chunk04106) (.one 4107 Outputs.chunk04107)) (.fork 4108 (.one 4108
    Outputs.chunk04108) (.one 4109 Outputs.chunk04109))))) (.fork 4118 (.fork 4114 (.fork 4112 (.fork 4111
    (.fork 4110 (.one 4110 Outputs.chunk04110) (.one 4111 Outputs.chunk04111)) (.one 4112 Outputs.chunk04112))
    (.fork 4113 (.one 4113 Outputs.chunk04113) (.one 4114 Outputs.chunk04114))) (.fork 4116 (.fork 4115 (.one 4115
    Outputs.chunk04115) (.one 4116 Outputs.chunk04116)) (.fork 4117 (.one 4117 Outputs.chunk04117) (.one 4118
    Outputs.chunk04118)))) (.fork 4122 (.fork 4120 (.fork 4119 (.one 4119 Outputs.chunk04119) (.one 4120
    Outputs.chunk04120)) (.fork 4121 (.one 4121 Outputs.chunk04121) (.one 4122 Outputs.chunk04122))) (.fork 4124
    (.fork 4123 (.one 4123 Outputs.chunk04123) (.one 4124 Outputs.chunk04124)) (.fork 4125 (.one 4125
    Outputs.chunk04125) (.one 4126 Outputs.chunk04126)))))) (.fork 9583 (.fork 4149 (.fork 4143 (.fork 4129
    (.fork 4128 (.fork 4127 (.one 4127 Outputs.chunk04127) (.one 4128 Outputs.chunk04128)) (.one 4129
    Outputs.chunk04129)) (.fork 4130 (.one 4130 Outputs.chunk04130) (.one 4143 Outputs.chunk04143))) (.fork 4145
    (.fork 4144 (.one 4144 Outputs.chunk04144) (.one 4145 Outputs.chunk04145)) (.fork 4146 (.one 4146
    Outputs.chunk04146) (.one 4149 Outputs.chunk04149)))) (.fork 9578 (.fork 9574 (.fork 9573 (.one 9573
    Outputs.chunk09573) (.one 9574 Outputs.chunk09574)) (.fork 9575 (.one 9575 Outputs.chunk09575) (.one 9578
    Outputs.chunk09578))) (.fork 9581 (.fork 9580 (.one 9580 Outputs.chunk09580) (.one 9581 Outputs.chunk09581))
    (.fork 9582 (.one 9582 Outputs.chunk09582) (.one 9583 Outputs.chunk09583))))) (.fork 9591 (.fork 9587 (.fork 9585
    (.fork 9584 (.one 9584 Outputs.chunk09584) (.one 9585 Outputs.chunk09585)) (.fork 9586 (.one 9586
    Outputs.chunk09586) (.one 9587 Outputs.chunk09587))) (.fork 9589 (.fork 9588 (.one 9588 Outputs.chunk09588)
    (.one 9589 Outputs.chunk09589)) (.fork 9590 (.one 9590 Outputs.chunk09590) (.one 9591 Outputs.chunk09591))))
    (.fork 9595 (.fork 9593 (.fork 9592 (.one 9592 Outputs.chunk09592) (.one 9593 Outputs.chunk09593)) (.fork 9594
    (.one 9594 Outputs.chunk09594) (.one 9595 Outputs.chunk09595))) (.fork 9597 (.fork 9596 (.one 9596
    Outputs.chunk09596) (.one 9597 Outputs.chunk09597)) (.fork 9598 (.one 9598 Outputs.chunk09598) (.one 9599
    Outputs.chunk09599))))))) (.fork 9632 (.fork 9616 (.fork 9608 (.fork 9604 (.fork 9602 (.fork 9601 (.fork 9600
    (.one 9600 Outputs.chunk09600) (.one 9601 Outputs.chunk09601)) (.one 9602 Outputs.chunk09602)) (.fork 9603
    (.one 9603 Outputs.chunk09603) (.one 9604 Outputs.chunk09604))) (.fork 9606 (.fork 9605 (.one 9605
    Outputs.chunk09605) (.one 9606 Outputs.chunk09606)) (.fork 9607 (.one 9607 Outputs.chunk09607) (.one 9608
    Outputs.chunk09608)))) (.fork 9612 (.fork 9610 (.fork 9609 (.one 9609 Outputs.chunk09609) (.one 9610
    Outputs.chunk09610)) (.fork 9611 (.one 9611 Outputs.chunk09611) (.one 9612 Outputs.chunk09612))) (.fork 9614
    (.fork 9613 (.one 9613 Outputs.chunk09613) (.one 9614 Outputs.chunk09614)) (.fork 9615 (.one 9615
    Outputs.chunk09615) (.one 9616 Outputs.chunk09616))))) (.fork 9624 (.fork 9620 (.fork 9618 (.fork 9617 (.one 9617
    Outputs.chunk09617) (.one 9618 Outputs.chunk09618)) (.fork 9619 (.one 9619 Outputs.chunk09619) (.one 9620
    Outputs.chunk09620))) (.fork 9622 (.fork 9621 (.one 9621 Outputs.chunk09621) (.one 9622 Outputs.chunk09622))
    (.fork 9623 (.one 9623 Outputs.chunk09623) (.one 9624 Outputs.chunk09624)))) (.fork 9628 (.fork 9626 (.fork 9625
    (.one 9625 Outputs.chunk09625) (.one 9626 Outputs.chunk09626)) (.fork 9627 (.one 9627 Outputs.chunk09627)
    (.one 9628 Outputs.chunk09628))) (.fork 9630 (.fork 9629 (.one 9629 Outputs.chunk09629) (.one 9630
    Outputs.chunk09630)) (.fork 9631 (.one 9631 Outputs.chunk09631) (.one 9632 Outputs.chunk09632)))))) (.fork 9649
    (.fork 9641 (.fork 9637 (.fork 9635 (.fork 9634 (.fork 9633 (.one 9633 Outputs.chunk09633) (.one 9634
    Outputs.chunk09634)) (.one 9635 Outputs.chunk09635)) (.fork 9636 (.one 9636 Outputs.chunk09636) (.one 9637
    Outputs.chunk09637))) (.fork 9639 (.fork 9638 (.one 9638 Outputs.chunk09638) (.one 9639 Outputs.chunk09639))
    (.fork 9640 (.one 9640 Outputs.chunk09640) (.one 9641 Outputs.chunk09641)))) (.fork 9645 (.fork 9643 (.fork 9642
    (.one 9642 Outputs.chunk09642) (.one 9643 Outputs.chunk09643)) (.fork 9644 (.one 9644 Outputs.chunk09644)
    (.one 9645 Outputs.chunk09645))) (.fork 9647 (.fork 9646 (.one 9646 Outputs.chunk09646) (.one 9647
    Outputs.chunk09647)) (.fork 9648 (.one 9648 Outputs.chunk09648) (.one 9649 Outputs.chunk09649))))) (.fork 9657
    (.fork 9653 (.fork 9651 (.fork 9650 (.one 9650 Outputs.chunk09650) (.one 9651 Outputs.chunk09651)) (.fork 9652
    (.one 9652 Outputs.chunk09652) (.one 9653 Outputs.chunk09653))) (.fork 9655 (.fork 9654 (.one 9654
    Outputs.chunk09654) (.one 9655 Outputs.chunk09655)) (.fork 9656 (.one 9656 Outputs.chunk09656) (.one 9657
    Outputs.chunk09657)))) (.fork 9661 (.fork 9659 (.fork 9658 (.one 9658 Outputs.chunk09658) (.one 9659
    Outputs.chunk09659)) (.fork 9660 (.one 9660 Outputs.chunk09660) (.one 9661 Outputs.chunk09661))) (.fork 9663
    (.fork 9662 (.one 9662 Outputs.chunk09662) (.one 9663 Outputs.chunk09663)) (.fork 9664 (.one 9664
    Outputs.chunk09664) (.one 9665 Outputs.chunk09665)))))))))
  cstart := ChunkTree.get (.fork 41 (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 41 CopyStarts.chunk00041))
    (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 88 CopyStarts.chunk00088)))
  copy := ChunkTree.get (.fork 397 (.fork 387 (.fork 382 (.fork 378 (.fork 373 (.one 373 Copies.chunk00373) (.one 378
    Copies.chunk00378)) (.fork 380 (.one 380 Copies.chunk00380) (.one 382 Copies.chunk00382))) (.fork 385 (.fork 383
    (.one 383 Copies.chunk00383) (.one 385 Copies.chunk00385)) (.one 387 Copies.chunk00387))) (.fork 392 (.fork 389
    (.fork 388 (.one 388 Copies.chunk00388) (.one 389 Copies.chunk00389)) (.one 392 Copies.chunk00392)) (.fork 396
    (.fork 394 (.one 394 Copies.chunk00394) (.one 396 Copies.chunk00396)) (.one 397 Copies.chunk00397)))) (.fork 670
    (.fork 403 (.fork 402 (.fork 399 (.one 399 Copies.chunk00399) (.one 402 Copies.chunk00402)) (.one 403
    Copies.chunk00403)) (.fork 669 (.fork 668 (.one 668 Copies.chunk00668) (.one 669 Copies.chunk00669)) (.one 670
    Copies.chunk00670))) (.fork 673 (.fork 672 (.fork 671 (.one 671 Copies.chunk00671) (.one 672 Copies.chunk00672))
    (.one 673 Copies.chunk00673)) (.fork 675 (.fork 674 (.one 674 Copies.chunk00674) (.one 675 Copies.chunk00675))
    (.one 676 Copies.chunk00676)))))
  label := ChunkTree.get (.fork 25 (.one 25 Labels.chunk00025) (.one 26 Labels.chunk00026))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 180224 to 180231. -/
theorem rows000 : run test 180224 8 = true := by decide +kernel
/-- Rows 180232 to 180239. -/
theorem rows001 : run test 180232 8 = true := by decide +kernel
/-- Rows 180240 to 180247. -/
theorem rows002 : run test 180240 8 = true := by decide +kernel
/-- Rows 180248 to 180255. -/
theorem rows003 : run test 180248 8 = true := by decide +kernel
/-- Rows 180256 to 180263. -/
theorem rows004 : run test 180256 8 = true := by decide +kernel
/-- Rows 180264 to 180271. -/
theorem rows005 : run test 180264 8 = true := by decide +kernel
/-- Rows 180272 to 180279. -/
theorem rows006 : run test 180272 8 = true := by decide +kernel
/-- Rows 180280 to 180287. -/
theorem rows007 : run test 180280 8 = true := by decide +kernel
/-- Rows 180288 to 180295. -/
theorem rows008 : run test 180288 8 = true := by decide +kernel
/-- Rows 180296 to 180303. -/
theorem rows009 : run test 180296 8 = true := by decide +kernel
/-- Rows 180304 to 180311. -/
theorem rows010 : run test 180304 8 = true := by decide +kernel
/-- Rows 180312 to 180319. -/
theorem rows011 : run test 180312 8 = true := by decide +kernel
/-- Rows 180320 to 180327. -/
theorem rows012 : run test 180320 8 = true := by decide +kernel
/-- Rows 180328 to 180335. -/
theorem rows013 : run test 180328 8 = true := by decide +kernel
/-- Rows 180336 to 180343. -/
theorem rows014 : run test 180336 8 = true := by decide +kernel
/-- Rows 180344 to 180351. -/
theorem rows015 : run test 180344 8 = true := by decide +kernel
/-- Rows 180352 to 180359. -/
theorem rows016 : run test 180352 8 = true := by decide +kernel
/-- Rows 180360 to 180367. -/
theorem rows017 : run test 180360 8 = true := by decide +kernel
/-- Rows 180368 to 180375. -/
theorem rows018 : run test 180368 8 = true := by decide +kernel
/-- Rows 180376 to 180383. -/
theorem rows019 : run test 180376 8 = true := by decide +kernel
/-- Rows 180384 to 180391. -/
theorem rows020 : run test 180384 8 = true := by decide +kernel
/-- Rows 180392 to 180399. -/
theorem rows021 : run test 180392 8 = true := by decide +kernel
/-- Rows 180400 to 180407. -/
theorem rows022 : run test 180400 8 = true := by decide +kernel
/-- Rows 180408 to 180415. -/
theorem rows023 : run test 180408 8 = true := by decide +kernel
/-- Rows 180416 to 180423. -/
theorem rows024 : run test 180416 8 = true := by decide +kernel
/-- Rows 180424 to 180431. -/
theorem rows025 : run test 180424 8 = true := by decide +kernel
/-- Rows 180432 to 180439. -/
theorem rows026 : run test 180432 8 = true := by decide +kernel
/-- Rows 180440 to 180447. -/
theorem rows027 : run test 180440 8 = true := by decide +kernel
/-- Rows 180448 to 180455. -/
theorem rows028 : run test 180448 8 = true := by decide +kernel
/-- Rows 180456 to 180463. -/
theorem rows029 : run test 180456 8 = true := by decide +kernel
/-- Rows 180464 to 180471. -/
theorem rows030 : run test 180464 8 = true := by decide +kernel
/-- Rows 180472 to 180479. -/
theorem rows031 : run test 180472 8 = true := by decide +kernel
/-- Rows 180480 to 180487. -/
theorem rows032 : run test 180480 8 = true := by decide +kernel
/-- Rows 180488 to 180495. -/
theorem rows033 : run test 180488 8 = true := by decide +kernel
/-- Rows 180496 to 180503. -/
theorem rows034 : run test 180496 8 = true := by decide +kernel
/-- Rows 180504 to 180511. -/
theorem rows035 : run test 180504 8 = true := by decide +kernel
/-- Rows 180512 to 180519. -/
theorem rows036 : run test 180512 8 = true := by decide +kernel
/-- Rows 180520 to 180527. -/
theorem rows037 : run test 180520 8 = true := by decide +kernel
/-- Rows 180528 to 180535. -/
theorem rows038 : run test 180528 8 = true := by decide +kernel
/-- Rows 180536 to 180543. -/
theorem rows039 : run test 180536 8 = true := by decide +kernel
/-- Rows 180544 to 180551. -/
theorem rows040 : run test 180544 8 = true := by decide +kernel
/-- Rows 180552 to 180559. -/
theorem rows041 : run test 180552 8 = true := by decide +kernel
/-- Rows 180560 to 180567. -/
theorem rows042 : run test 180560 8 = true := by decide +kernel
/-- Rows 180568 to 180575. -/
theorem rows043 : run test 180568 8 = true := by decide +kernel
/-- Rows 180576 to 180583. -/
theorem rows044 : run test 180576 8 = true := by decide +kernel
/-- Rows 180584 to 180591. -/
theorem rows045 : run test 180584 8 = true := by decide +kernel
/-- Rows 180592 to 180599. -/
theorem rows046 : run test 180592 8 = true := by decide +kernel
/-- Rows 180600 to 180607. -/
theorem rows047 : run test 180600 8 = true := by decide +kernel
/-- Rows 180608 to 180615. -/
theorem rows048 : run test 180608 8 = true := by decide +kernel
/-- Rows 180616 to 180623. -/
theorem rows049 : run test 180616 8 = true := by decide +kernel
/-- Rows 180624 to 180631. -/
theorem rows050 : run test 180624 8 = true := by decide +kernel
/-- Rows 180632 to 180639. -/
theorem rows051 : run test 180632 8 = true := by decide +kernel
/-- Rows 180640 to 180647. -/
theorem rows052 : run test 180640 8 = true := by decide +kernel
/-- Rows 180648 to 180655. -/
theorem rows053 : run test 180648 8 = true := by decide +kernel
/-- Rows 180656 to 180663. -/
theorem rows054 : run test 180656 8 = true := by decide +kernel
/-- Rows 180664 to 180671. -/
theorem rows055 : run test 180664 8 = true := by decide +kernel
/-- Rows 180672 to 180679. -/
theorem rows056 : run test 180672 8 = true := by decide +kernel
/-- Rows 180680 to 180687. -/
theorem rows057 : run test 180680 8 = true := by decide +kernel
/-- Rows 180688 to 180695. -/
theorem rows058 : run test 180688 8 = true := by decide +kernel
/-- Rows 180696 to 180703. -/
theorem rows059 : run test 180696 8 = true := by decide +kernel
/-- Rows 180704 to 180711. -/
theorem rows060 : run test 180704 8 = true := by decide +kernel
/-- Rows 180712 to 180719. -/
theorem rows061 : run test 180712 8 = true := by decide +kernel
/-- Rows 180720 to 180727. -/
theorem rows062 : run test 180720 8 = true := by decide +kernel
/-- Rows 180728 to 180735. -/
theorem rows063 : run test 180728 8 = true := by decide +kernel
/-- Rows 180736 to 180743. -/
theorem rows064 : run test 180736 8 = true := by decide +kernel
/-- Rows 180744 to 180751. -/
theorem rows065 : run test 180744 8 = true := by decide +kernel
/-- Rows 180752 to 180759. -/
theorem rows066 : run test 180752 8 = true := by decide +kernel
/-- Rows 180760 to 180767. -/
theorem rows067 : run test 180760 8 = true := by decide +kernel
/-- Rows 180768 to 180775. -/
theorem rows068 : run test 180768 8 = true := by decide +kernel
/-- Rows 180776 to 180783. -/
theorem rows069 : run test 180776 8 = true := by decide +kernel
/-- Rows 180784 to 180791. -/
theorem rows070 : run test 180784 8 = true := by decide +kernel
/-- Rows 180792 to 180799. -/
theorem rows071 : run test 180792 8 = true := by decide +kernel
/-- Rows 180800 to 180807. -/
theorem rows072 : run test 180800 8 = true := by decide +kernel
/-- Rows 180808 to 180815. -/
theorem rows073 : run test 180808 8 = true := by decide +kernel
/-- Rows 180816 to 180823. -/
theorem rows074 : run test 180816 8 = true := by decide +kernel
/-- Rows 180824 to 180831. -/
theorem rows075 : run test 180824 8 = true := by decide +kernel
/-- Rows 180832 to 180839. -/
theorem rows076 : run test 180832 8 = true := by decide +kernel
/-- Rows 180840 to 180847. -/
theorem rows077 : run test 180840 8 = true := by decide +kernel
/-- Rows 180848 to 180855. -/
theorem rows078 : run test 180848 8 = true := by decide +kernel
/-- Rows 180856 to 180863. -/
theorem rows079 : run test 180856 8 = true := by decide +kernel
/-- Rows 180864 to 180871. -/
theorem rows080 : run test 180864 8 = true := by decide +kernel
/-- Rows 180872 to 180879. -/
theorem rows081 : run test 180872 8 = true := by decide +kernel
/-- Rows 180880 to 180887. -/
theorem rows082 : run test 180880 8 = true := by decide +kernel
/-- Rows 180888 to 180895. -/
theorem rows083 : run test 180888 8 = true := by decide +kernel
/-- Rows 180896 to 180903. -/
theorem rows084 : run test 180896 8 = true := by decide +kernel
/-- Rows 180904 to 180911. -/
theorem rows085 : run test 180904 8 = true := by decide +kernel
/-- Rows 180912 to 180919. -/
theorem rows086 : run test 180912 8 = true := by decide +kernel
/-- Rows 180920 to 180927. -/
theorem rows087 : run test 180920 8 = true := by decide +kernel
/-- Rows 180928 to 180935. -/
theorem rows088 : run test 180928 8 = true := by decide +kernel
/-- Rows 180936 to 180943. -/
theorem rows089 : run test 180936 8 = true := by decide +kernel
/-- Rows 180944 to 180951. -/
theorem rows090 : run test 180944 8 = true := by decide +kernel
/-- Rows 180952 to 180959. -/
theorem rows091 : run test 180952 8 = true := by decide +kernel
/-- Rows 180960 to 180967. -/
theorem rows092 : run test 180960 8 = true := by decide +kernel
/-- Rows 180968 to 180975. -/
theorem rows093 : run test 180968 8 = true := by decide +kernel
/-- Rows 180976 to 180983. -/
theorem rows094 : run test 180976 8 = true := by decide +kernel
/-- Rows 180984 to 180991. -/
theorem rows095 : run test 180984 8 = true := by decide +kernel
/-- Rows 180992 to 180999. -/
theorem rows096 : run test 180992 8 = true := by decide +kernel
/-- Rows 181000 to 181007. -/
theorem rows097 : run test 181000 8 = true := by decide +kernel
/-- Rows 181008 to 181015. -/
theorem rows098 : run test 181008 8 = true := by decide +kernel
/-- Rows 181016 to 181023. -/
theorem rows099 : run test 181016 8 = true := by decide +kernel
/-- Rows 181024 to 181031. -/
theorem rows100 : run test 181024 8 = true := by decide +kernel
/-- Rows 181032 to 181039. -/
theorem rows101 : run test 181032 8 = true := by decide +kernel
/-- Rows 181040 to 181047. -/
theorem rows102 : run test 181040 8 = true := by decide +kernel
/-- Rows 181048 to 181055. -/
theorem rows103 : run test 181048 8 = true := by decide +kernel
/-- Rows 181056 to 181063. -/
theorem rows104 : run test 181056 8 = true := by decide +kernel
/-- Rows 181064 to 181071. -/
theorem rows105 : run test 181064 8 = true := by decide +kernel
/-- Rows 181072 to 181079. -/
theorem rows106 : run test 181072 8 = true := by decide +kernel
/-- Rows 181080 to 181087. -/
theorem rows107 : run test 181080 8 = true := by decide +kernel
/-- Rows 181088 to 181095. -/
theorem rows108 : run test 181088 8 = true := by decide +kernel
/-- Rows 181096 to 181103. -/
theorem rows109 : run test 181096 8 = true := by decide +kernel
/-- Rows 181104 to 181111. -/
theorem rows110 : run test 181104 8 = true := by decide +kernel
/-- Rows 181112 to 181119. -/
theorem rows111 : run test 181112 8 = true := by decide +kernel
/-- Rows 181120 to 181127. -/
theorem rows112 : run test 181120 8 = true := by decide +kernel
/-- Rows 181128 to 181135. -/
theorem rows113 : run test 181128 8 = true := by decide +kernel
/-- Rows 181136 to 181143. -/
theorem rows114 : run test 181136 8 = true := by decide +kernel
/-- Rows 181144 to 181151. -/
theorem rows115 : run test 181144 8 = true := by decide +kernel
/-- Rows 181152 to 181159. -/
theorem rows116 : run test 181152 8 = true := by decide +kernel
/-- Rows 181160 to 181167. -/
theorem rows117 : run test 181160 8 = true := by decide +kernel
/-- Rows 181168 to 181175. -/
theorem rows118 : run test 181168 8 = true := by decide +kernel
/-- Rows 181176 to 181183. -/
theorem rows119 : run test 181176 8 = true := by decide +kernel
/-- Rows 181184 to 181191. -/
theorem rows120 : run test 181184 8 = true := by decide +kernel
/-- Rows 181192 to 181199. -/
theorem rows121 : run test 181192 8 = true := by decide +kernel
/-- Rows 181200 to 181207. -/
theorem rows122 : run test 181200 8 = true := by decide +kernel
/-- Rows 181208 to 181215. -/
theorem rows123 : run test 181208 8 = true := by decide +kernel
/-- Rows 181216 to 181223. -/
theorem rows124 : run test 181216 8 = true := by decide +kernel
/-- Rows 181224 to 181231. -/
theorem rows125 : run test 181224 8 = true := by decide +kernel
/-- Rows 181232 to 181239. -/
theorem rows126 : run test 181232 8 = true := by decide +kernel
/-- Rows 181240 to 181247. -/
theorem rows127 : run test 181240 8 = true := by decide +kernel

/-- Rows 180224 to 180351 pass. -/
theorem upto0016 : Upto test 180224 128 :=
  Upto.nil (p := test) (a := 180224) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 180224 to 180479 pass. -/
theorem upto0032 : Upto test 180224 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 180224 to 180607 pass. -/
theorem upto0048 : Upto test 180224 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 180224 to 180735 pass. -/
theorem upto0064 : Upto test 180224 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 180224 to 180863 pass. -/
theorem upto0080 : Upto test 180224 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 180224 to 180991 pass. -/
theorem upto0096 : Upto test 180224 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 180224 to 181119 pass. -/
theorem upto0112 : Upto test 180224 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 180224 to 181247 pass. -/
theorem rows : Upto test 180224 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part176
