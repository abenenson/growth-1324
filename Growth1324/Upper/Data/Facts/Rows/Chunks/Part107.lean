import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078

/-! Rows 109568 to 110591 of the row test, window 107 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part107` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part107
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[332,333,334,335,336,416,417,427,428,429,430,431],[107],[41,42,52,53,
    54],[4047,4048,4049,4050,4053,4054,4055,4056,4057,4058,4059,4060,4061,4063,4064,4065,4066,4067,4068,4069,4070,
    4071,4073,4074,4075,4076,4077,4078,4079,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,
    4094,4095,4096,4097,4098,4099,4100,4101,4102,4103,4104,4105,4106,4107,4108,4109,4110,4111,4112,4113,4114,4115,
    4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,4126,4127,4128,4129,4130,4142,4143,4144,4145,4146,4147,4148,
    4149,4150,4152,4153,4154,4155,4156,4157,4158,4159,4160,4161,4162,4163,4164,4165,4166,4167,4168,4169,4170,4171,
    4172,4173,4174,5732,5735,5738,5739,5741,5742,5743,5744,5745,5746,5747,5748,5749,5761,5764,5765,5766,5767,5989,
    5991,5992,5993,5994,5995,5996,5997,5998,5999,6000,6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,6011,6012,
    6013,6014,6015,6016,6017,6018,6019,6020,6021,6022,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,6034,
    6035,6036,6037,6038,6039,6040,6041,6042,6043,6044,6045,6046,6047,6048,6049,6050,6051,6052,6053,6054,6055,6056,
    6057,6058,6059,6060,6061,6062,6063,6064,6065,6066,6067,6068,6069,6070,6071,6072,6073,6074,6075,6076,6077,6078,
    6079,6080,6081,6082,6083,6084,6085,6086,6087,6088,6089,6090,6091,6092,6093,6094,6095,6096,6097,6098,6099,6100,
    6101,6102,6103,6104,6105,6106,6107,6108,6109],[41,42,52,53,54],[393,394,395,396,398,399,401,402,403,404,489,490,
    491,492,493,494,495,496,509,510,511,512,513,514,515],[13],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 416 (.fork 334 (.fork 333 (.fork 332 (.one 332 Edges.chunk00332) (.one 333
    Edges.chunk00333)) (.one 334 Edges.chunk00334)) (.fork 336 (.fork 335 (.one 335 Edges.chunk00335) (.one 336
    Edges.chunk00336)) (.one 416 Edges.chunk00416))) (.fork 428 (.fork 427 (.fork 417 (.one 417 Edges.chunk00417)
    (.one 427 Edges.chunk00427)) (.one 428 Edges.chunk00428)) (.fork 430 (.fork 429 (.one 429 Edges.chunk00429)
    (.one 430 Edges.chunk00430)) (.one 431 Edges.chunk00431))))
  gauge := ChunkTree.get (.one 107 Gauges.chunk00107)
  start := ChunkTree.get (.fork 52 (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42
    OutputStarts.chunk00042)) (.one 52 OutputStarts.chunk00052)) (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54
    OutputStarts.chunk00054)))
  out := ChunkTree.get (.fork 5749 (.fork 4113 (.fork 4082 (.fork 4065 (.fork 4056 (.fork 4050 (.fork 4048
    (.fork 4047 (.one 4047 Outputs.chunk04047) (.one 4048 Outputs.chunk04048)) (.fork 4049 (.one 4049
    Outputs.chunk04049) (.one 4050 Outputs.chunk04050))) (.fork 4054 (.fork 4053 (.one 4053 Outputs.chunk04053)
    (.one 4054 Outputs.chunk04054)) (.fork 4055 (.one 4055 Outputs.chunk04055) (.one 4056 Outputs.chunk04056))))
    (.fork 4060 (.fork 4058 (.fork 4057 (.one 4057 Outputs.chunk04057) (.one 4058 Outputs.chunk04058)) (.fork 4059
    (.one 4059 Outputs.chunk04059) (.one 4060 Outputs.chunk04060))) (.fork 4063 (.fork 4061 (.one 4061
    Outputs.chunk04061) (.one 4063 Outputs.chunk04063)) (.fork 4064 (.one 4064 Outputs.chunk04064) (.one 4065
    Outputs.chunk04065))))) (.fork 4074 (.fork 4069 (.fork 4067 (.fork 4066 (.one 4066 Outputs.chunk04066) (.one 4067
    Outputs.chunk04067)) (.fork 4068 (.one 4068 Outputs.chunk04068) (.one 4069 Outputs.chunk04069))) (.fork 4071
    (.fork 4070 (.one 4070 Outputs.chunk04070) (.one 4071 Outputs.chunk04071)) (.fork 4073 (.one 4073
    Outputs.chunk04073) (.one 4074 Outputs.chunk04074)))) (.fork 4078 (.fork 4076 (.fork 4075 (.one 4075
    Outputs.chunk04075) (.one 4076 Outputs.chunk04076)) (.fork 4077 (.one 4077 Outputs.chunk04077) (.one 4078
    Outputs.chunk04078))) (.fork 4080 (.fork 4079 (.one 4079 Outputs.chunk04079) (.one 4080 Outputs.chunk04080))
    (.fork 4081 (.one 4081 Outputs.chunk04081) (.one 4082 Outputs.chunk04082)))))) (.fork 4098 (.fork 4090
    (.fork 4086 (.fork 4084 (.fork 4083 (.one 4083 Outputs.chunk04083) (.one 4084 Outputs.chunk04084)) (.fork 4085
    (.one 4085 Outputs.chunk04085) (.one 4086 Outputs.chunk04086))) (.fork 4088 (.fork 4087 (.one 4087
    Outputs.chunk04087) (.one 4088 Outputs.chunk04088)) (.fork 4089 (.one 4089 Outputs.chunk04089) (.one 4090
    Outputs.chunk04090)))) (.fork 4094 (.fork 4092 (.fork 4091 (.one 4091 Outputs.chunk04091) (.one 4092
    Outputs.chunk04092)) (.fork 4093 (.one 4093 Outputs.chunk04093) (.one 4094 Outputs.chunk04094))) (.fork 4096
    (.fork 4095 (.one 4095 Outputs.chunk04095) (.one 4096 Outputs.chunk04096)) (.fork 4097 (.one 4097
    Outputs.chunk04097) (.one 4098 Outputs.chunk04098))))) (.fork 4106 (.fork 4102 (.fork 4100 (.fork 4099 (.one 4099
    Outputs.chunk04099) (.one 4100 Outputs.chunk04100)) (.fork 4101 (.one 4101 Outputs.chunk04101) (.one 4102
    Outputs.chunk04102))) (.fork 4104 (.fork 4103 (.one 4103 Outputs.chunk04103) (.one 4104 Outputs.chunk04104))
    (.fork 4105 (.one 4105 Outputs.chunk04105) (.one 4106 Outputs.chunk04106)))) (.fork 4110 (.fork 4108 (.fork 4107
    (.one 4107 Outputs.chunk04107) (.one 4108 Outputs.chunk04108)) (.fork 4109 (.one 4109 Outputs.chunk04109)
    (.one 4110 Outputs.chunk04110))) (.fork 4112 (.fork 4111 (.one 4111 Outputs.chunk04111) (.one 4112
    Outputs.chunk04112)) (.one 4113 Outputs.chunk04113)))))) (.fork 4156 (.fork 4129 (.fork 4121 (.fork 4117
    (.fork 4115 (.fork 4114 (.one 4114 Outputs.chunk04114) (.one 4115 Outputs.chunk04115)) (.fork 4116 (.one 4116
    Outputs.chunk04116) (.one 4117 Outputs.chunk04117))) (.fork 4119 (.fork 4118 (.one 4118 Outputs.chunk04118)
    (.one 4119 Outputs.chunk04119)) (.fork 4120 (.one 4120 Outputs.chunk04120) (.one 4121 Outputs.chunk04121))))
    (.fork 4125 (.fork 4123 (.fork 4122 (.one 4122 Outputs.chunk04122) (.one 4123 Outputs.chunk04123)) (.fork 4124
    (.one 4124 Outputs.chunk04124) (.one 4125 Outputs.chunk04125))) (.fork 4127 (.fork 4126 (.one 4126
    Outputs.chunk04126) (.one 4127 Outputs.chunk04127)) (.fork 4128 (.one 4128 Outputs.chunk04128) (.one 4129
    Outputs.chunk04129))))) (.fork 4148 (.fork 4144 (.fork 4142 (.fork 4130 (.one 4130 Outputs.chunk04130) (.one 4142
    Outputs.chunk04142)) (.fork 4143 (.one 4143 Outputs.chunk04143) (.one 4144 Outputs.chunk04144))) (.fork 4146
    (.fork 4145 (.one 4145 Outputs.chunk04145) (.one 4146 Outputs.chunk04146)) (.fork 4147 (.one 4147
    Outputs.chunk04147) (.one 4148 Outputs.chunk04148)))) (.fork 4153 (.fork 4150 (.fork 4149 (.one 4149
    Outputs.chunk04149) (.one 4150 Outputs.chunk04150)) (.fork 4152 (.one 4152 Outputs.chunk04152) (.one 4153
    Outputs.chunk04153))) (.fork 4155 (.fork 4154 (.one 4154 Outputs.chunk04154) (.one 4155 Outputs.chunk04155))
    (.one 4156 Outputs.chunk04156))))) (.fork 4172 (.fork 4164 (.fork 4160 (.fork 4158 (.fork 4157 (.one 4157
    Outputs.chunk04157) (.one 4158 Outputs.chunk04158)) (.fork 4159 (.one 4159 Outputs.chunk04159) (.one 4160
    Outputs.chunk04160))) (.fork 4162 (.fork 4161 (.one 4161 Outputs.chunk04161) (.one 4162 Outputs.chunk04162))
    (.fork 4163 (.one 4163 Outputs.chunk04163) (.one 4164 Outputs.chunk04164)))) (.fork 4168 (.fork 4166 (.fork 4165
    (.one 4165 Outputs.chunk04165) (.one 4166 Outputs.chunk04166)) (.fork 4167 (.one 4167 Outputs.chunk04167)
    (.one 4168 Outputs.chunk04168))) (.fork 4170 (.fork 4169 (.one 4169 Outputs.chunk04169) (.one 4170
    Outputs.chunk04170)) (.fork 4171 (.one 4171 Outputs.chunk04171) (.one 4172 Outputs.chunk04172))))) (.fork 5742
    (.fork 5735 (.fork 4174 (.fork 4173 (.one 4173 Outputs.chunk04173) (.one 4174 Outputs.chunk04174)) (.fork 5732
    (.one 5732 Outputs.chunk05732) (.one 5735 Outputs.chunk05735))) (.fork 5739 (.fork 5738 (.one 5738
    Outputs.chunk05738) (.one 5739 Outputs.chunk05739)) (.fork 5741 (.one 5741 Outputs.chunk05741) (.one 5742
    Outputs.chunk05742)))) (.fork 5746 (.fork 5744 (.fork 5743 (.one 5743 Outputs.chunk05743) (.one 5744
    Outputs.chunk05744)) (.fork 5745 (.one 5745 Outputs.chunk05745) (.one 5746 Outputs.chunk05746))) (.fork 5748
    (.fork 5747 (.one 5747 Outputs.chunk05747) (.one 5748 Outputs.chunk05748)) (.one 5749 Outputs.chunk05749)))))))
    (.fork 6047 (.fork 6016 (.fork 6000 (.fork 5992 (.fork 5766 (.fork 5764 (.fork 5761 (.one 5761
    Outputs.chunk05761) (.one 5764 Outputs.chunk05764)) (.fork 5765 (.one 5765 Outputs.chunk05765) (.one 5766
    Outputs.chunk05766))) (.fork 5989 (.fork 5767 (.one 5767 Outputs.chunk05767) (.one 5989 Outputs.chunk05989))
    (.fork 5991 (.one 5991 Outputs.chunk05991) (.one 5992 Outputs.chunk05992)))) (.fork 5996 (.fork 5994 (.fork 5993
    (.one 5993 Outputs.chunk05993) (.one 5994 Outputs.chunk05994)) (.fork 5995 (.one 5995 Outputs.chunk05995)
    (.one 5996 Outputs.chunk05996))) (.fork 5998 (.fork 5997 (.one 5997 Outputs.chunk05997) (.one 5998
    Outputs.chunk05998)) (.fork 5999 (.one 5999 Outputs.chunk05999) (.one 6000 Outputs.chunk06000))))) (.fork 6008
    (.fork 6004 (.fork 6002 (.fork 6001 (.one 6001 Outputs.chunk06001) (.one 6002 Outputs.chunk06002)) (.fork 6003
    (.one 6003 Outputs.chunk06003) (.one 6004 Outputs.chunk06004))) (.fork 6006 (.fork 6005 (.one 6005
    Outputs.chunk06005) (.one 6006 Outputs.chunk06006)) (.fork 6007 (.one 6007 Outputs.chunk06007) (.one 6008
    Outputs.chunk06008)))) (.fork 6012 (.fork 6010 (.fork 6009 (.one 6009 Outputs.chunk06009) (.one 6010
    Outputs.chunk06010)) (.fork 6011 (.one 6011 Outputs.chunk06011) (.one 6012 Outputs.chunk06012))) (.fork 6014
    (.fork 6013 (.one 6013 Outputs.chunk06013) (.one 6014 Outputs.chunk06014)) (.fork 6015 (.one 6015
    Outputs.chunk06015) (.one 6016 Outputs.chunk06016)))))) (.fork 6032 (.fork 6024 (.fork 6020 (.fork 6018
    (.fork 6017 (.one 6017 Outputs.chunk06017) (.one 6018 Outputs.chunk06018)) (.fork 6019 (.one 6019
    Outputs.chunk06019) (.one 6020 Outputs.chunk06020))) (.fork 6022 (.fork 6021 (.one 6021 Outputs.chunk06021)
    (.one 6022 Outputs.chunk06022)) (.fork 6023 (.one 6023 Outputs.chunk06023) (.one 6024 Outputs.chunk06024))))
    (.fork 6028 (.fork 6026 (.fork 6025 (.one 6025 Outputs.chunk06025) (.one 6026 Outputs.chunk06026)) (.fork 6027
    (.one 6027 Outputs.chunk06027) (.one 6028 Outputs.chunk06028))) (.fork 6030 (.fork 6029 (.one 6029
    Outputs.chunk06029) (.one 6030 Outputs.chunk06030)) (.fork 6031 (.one 6031 Outputs.chunk06031) (.one 6032
    Outputs.chunk06032))))) (.fork 6040 (.fork 6036 (.fork 6034 (.fork 6033 (.one 6033 Outputs.chunk06033) (.one 6034
    Outputs.chunk06034)) (.fork 6035 (.one 6035 Outputs.chunk06035) (.one 6036 Outputs.chunk06036))) (.fork 6038
    (.fork 6037 (.one 6037 Outputs.chunk06037) (.one 6038 Outputs.chunk06038)) (.fork 6039 (.one 6039
    Outputs.chunk06039) (.one 6040 Outputs.chunk06040)))) (.fork 6044 (.fork 6042 (.fork 6041 (.one 6041
    Outputs.chunk06041) (.one 6042 Outputs.chunk06042)) (.fork 6043 (.one 6043 Outputs.chunk06043) (.one 6044
    Outputs.chunk06044))) (.fork 6046 (.fork 6045 (.one 6045 Outputs.chunk06045) (.one 6046 Outputs.chunk06046))
    (.one 6047 Outputs.chunk06047)))))) (.fork 6078 (.fork 6063 (.fork 6055 (.fork 6051 (.fork 6049 (.fork 6048
    (.one 6048 Outputs.chunk06048) (.one 6049 Outputs.chunk06049)) (.fork 6050 (.one 6050 Outputs.chunk06050)
    (.one 6051 Outputs.chunk06051))) (.fork 6053 (.fork 6052 (.one 6052 Outputs.chunk06052) (.one 6053
    Outputs.chunk06053)) (.fork 6054 (.one 6054 Outputs.chunk06054) (.one 6055 Outputs.chunk06055)))) (.fork 6059
    (.fork 6057 (.fork 6056 (.one 6056 Outputs.chunk06056) (.one 6057 Outputs.chunk06057)) (.fork 6058 (.one 6058
    Outputs.chunk06058) (.one 6059 Outputs.chunk06059))) (.fork 6061 (.fork 6060 (.one 6060 Outputs.chunk06060)
    (.one 6061 Outputs.chunk06061)) (.fork 6062 (.one 6062 Outputs.chunk06062) (.one 6063 Outputs.chunk06063)))))
    (.fork 6071 (.fork 6067 (.fork 6065 (.fork 6064 (.one 6064 Outputs.chunk06064) (.one 6065 Outputs.chunk06065))
    (.fork 6066 (.one 6066 Outputs.chunk06066) (.one 6067 Outputs.chunk06067))) (.fork 6069 (.fork 6068 (.one 6068
    Outputs.chunk06068) (.one 6069 Outputs.chunk06069)) (.fork 6070 (.one 6070 Outputs.chunk06070) (.one 6071
    Outputs.chunk06071)))) (.fork 6075 (.fork 6073 (.fork 6072 (.one 6072 Outputs.chunk06072) (.one 6073
    Outputs.chunk06073)) (.fork 6074 (.one 6074 Outputs.chunk06074) (.one 6075 Outputs.chunk06075))) (.fork 6077
    (.fork 6076 (.one 6076 Outputs.chunk06076) (.one 6077 Outputs.chunk06077)) (.one 6078 Outputs.chunk06078)))))
    (.fork 6094 (.fork 6086 (.fork 6082 (.fork 6080 (.fork 6079 (.one 6079 Outputs.chunk06079) (.one 6080
    Outputs.chunk06080)) (.fork 6081 (.one 6081 Outputs.chunk06081) (.one 6082 Outputs.chunk06082))) (.fork 6084
    (.fork 6083 (.one 6083 Outputs.chunk06083) (.one 6084 Outputs.chunk06084)) (.fork 6085 (.one 6085
    Outputs.chunk06085) (.one 6086 Outputs.chunk06086)))) (.fork 6090 (.fork 6088 (.fork 6087 (.one 6087
    Outputs.chunk06087) (.one 6088 Outputs.chunk06088)) (.fork 6089 (.one 6089 Outputs.chunk06089) (.one 6090
    Outputs.chunk06090))) (.fork 6092 (.fork 6091 (.one 6091 Outputs.chunk06091) (.one 6092 Outputs.chunk06092))
    (.fork 6093 (.one 6093 Outputs.chunk06093) (.one 6094 Outputs.chunk06094))))) (.fork 6102 (.fork 6098 (.fork 6096
    (.fork 6095 (.one 6095 Outputs.chunk06095) (.one 6096 Outputs.chunk06096)) (.fork 6097 (.one 6097
    Outputs.chunk06097) (.one 6098 Outputs.chunk06098))) (.fork 6100 (.fork 6099 (.one 6099 Outputs.chunk06099)
    (.one 6100 Outputs.chunk06100)) (.fork 6101 (.one 6101 Outputs.chunk06101) (.one 6102 Outputs.chunk06102))))
    (.fork 6106 (.fork 6104 (.fork 6103 (.one 6103 Outputs.chunk06103) (.one 6104 Outputs.chunk06104)) (.fork 6105
    (.one 6105 Outputs.chunk06105) (.one 6106 Outputs.chunk06106))) (.fork 6108 (.fork 6107 (.one 6107
    Outputs.chunk06107) (.one 6108 Outputs.chunk06108)) (.one 6109 Outputs.chunk06109))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 42 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42
    CopyStarts.chunk00042)) (.one 52 CopyStarts.chunk00052)) (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54
    CopyStarts.chunk00054)))
  copy := ChunkTree.get (.fork 491 (.fork 401 (.fork 396 (.fork 394 (.fork 393 (.one 393 Copies.chunk00393) (.one 394
    Copies.chunk00394)) (.fork 395 (.one 395 Copies.chunk00395) (.one 396 Copies.chunk00396))) (.fork 399 (.fork 398
    (.one 398 Copies.chunk00398) (.one 399 Copies.chunk00399)) (.one 401 Copies.chunk00401))) (.fork 404 (.fork 403
    (.fork 402 (.one 402 Copies.chunk00402) (.one 403 Copies.chunk00403)) (.one 404 Copies.chunk00404)) (.fork 490
    (.fork 489 (.one 489 Copies.chunk00489) (.one 490 Copies.chunk00490)) (.one 491 Copies.chunk00491)))) (.fork 509
    (.fork 494 (.fork 493 (.fork 492 (.one 492 Copies.chunk00492) (.one 493 Copies.chunk00493)) (.one 494
    Copies.chunk00494)) (.fork 496 (.fork 495 (.one 495 Copies.chunk00495) (.one 496 Copies.chunk00496)) (.one 509
    Copies.chunk00509))) (.fork 512 (.fork 511 (.fork 510 (.one 510 Copies.chunk00510) (.one 511 Copies.chunk00511))
    (.one 512 Copies.chunk00512)) (.fork 514 (.fork 513 (.one 513 Copies.chunk00513) (.one 514 Copies.chunk00514))
    (.one 515 Copies.chunk00515)))))
  label := ChunkTree.get (.one 13 Labels.chunk00013)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 109568 to 109575. -/
theorem rows000 : run test 109568 8 = true := by decide +kernel
/-- Rows 109576 to 109583. -/
theorem rows001 : run test 109576 8 = true := by decide +kernel
/-- Rows 109584 to 109591. -/
theorem rows002 : run test 109584 8 = true := by decide +kernel
/-- Rows 109592 to 109599. -/
theorem rows003 : run test 109592 8 = true := by decide +kernel
/-- Rows 109600 to 109607. -/
theorem rows004 : run test 109600 8 = true := by decide +kernel
/-- Rows 109608 to 109615. -/
theorem rows005 : run test 109608 8 = true := by decide +kernel
/-- Rows 109616 to 109623. -/
theorem rows006 : run test 109616 8 = true := by decide +kernel
/-- Rows 109624 to 109631. -/
theorem rows007 : run test 109624 8 = true := by decide +kernel
/-- Rows 109632 to 109639. -/
theorem rows008 : run test 109632 8 = true := by decide +kernel
/-- Rows 109640 to 109647. -/
theorem rows009 : run test 109640 8 = true := by decide +kernel
/-- Rows 109648 to 109655. -/
theorem rows010 : run test 109648 8 = true := by decide +kernel
/-- Rows 109656 to 109663. -/
theorem rows011 : run test 109656 8 = true := by decide +kernel
/-- Rows 109664 to 109671. -/
theorem rows012 : run test 109664 8 = true := by decide +kernel
/-- Rows 109672 to 109679. -/
theorem rows013 : run test 109672 8 = true := by decide +kernel
/-- Rows 109680 to 109687. -/
theorem rows014 : run test 109680 8 = true := by decide +kernel
/-- Rows 109688 to 109695. -/
theorem rows015 : run test 109688 8 = true := by decide +kernel
/-- Rows 109696 to 109703. -/
theorem rows016 : run test 109696 8 = true := by decide +kernel
/-- Rows 109704 to 109711. -/
theorem rows017 : run test 109704 8 = true := by decide +kernel
/-- Rows 109712 to 109719. -/
theorem rows018 : run test 109712 8 = true := by decide +kernel
/-- Rows 109720 to 109727. -/
theorem rows019 : run test 109720 8 = true := by decide +kernel
/-- Rows 109728 to 109735. -/
theorem rows020 : run test 109728 8 = true := by decide +kernel
/-- Rows 109736 to 109743. -/
theorem rows021 : run test 109736 8 = true := by decide +kernel
/-- Rows 109744 to 109751. -/
theorem rows022 : run test 109744 8 = true := by decide +kernel
/-- Rows 109752 to 109759. -/
theorem rows023 : run test 109752 8 = true := by decide +kernel
/-- Rows 109760 to 109767. -/
theorem rows024 : run test 109760 8 = true := by decide +kernel
/-- Rows 109768 to 109775. -/
theorem rows025 : run test 109768 8 = true := by decide +kernel
/-- Rows 109776 to 109783. -/
theorem rows026 : run test 109776 8 = true := by decide +kernel
/-- Rows 109784 to 109791. -/
theorem rows027 : run test 109784 8 = true := by decide +kernel
/-- Rows 109792 to 109799. -/
theorem rows028 : run test 109792 8 = true := by decide +kernel
/-- Rows 109800 to 109807. -/
theorem rows029 : run test 109800 8 = true := by decide +kernel
/-- Rows 109808 to 109815. -/
theorem rows030 : run test 109808 8 = true := by decide +kernel
/-- Rows 109816 to 109823. -/
theorem rows031 : run test 109816 8 = true := by decide +kernel
/-- Rows 109824 to 109831. -/
theorem rows032 : run test 109824 8 = true := by decide +kernel
/-- Rows 109832 to 109839. -/
theorem rows033 : run test 109832 8 = true := by decide +kernel
/-- Rows 109840 to 109847. -/
theorem rows034 : run test 109840 8 = true := by decide +kernel
/-- Rows 109848 to 109855. -/
theorem rows035 : run test 109848 8 = true := by decide +kernel
/-- Rows 109856 to 109863. -/
theorem rows036 : run test 109856 8 = true := by decide +kernel
/-- Rows 109864 to 109871. -/
theorem rows037 : run test 109864 8 = true := by decide +kernel
/-- Rows 109872 to 109879. -/
theorem rows038 : run test 109872 8 = true := by decide +kernel
/-- Rows 109880 to 109887. -/
theorem rows039 : run test 109880 8 = true := by decide +kernel
/-- Rows 109888 to 109895. -/
theorem rows040 : run test 109888 8 = true := by decide +kernel
/-- Rows 109896 to 109903. -/
theorem rows041 : run test 109896 8 = true := by decide +kernel
/-- Rows 109904 to 109911. -/
theorem rows042 : run test 109904 8 = true := by decide +kernel
/-- Rows 109912 to 109919. -/
theorem rows043 : run test 109912 8 = true := by decide +kernel
/-- Rows 109920 to 109927. -/
theorem rows044 : run test 109920 8 = true := by decide +kernel
/-- Rows 109928 to 109935. -/
theorem rows045 : run test 109928 8 = true := by decide +kernel
/-- Rows 109936 to 109943. -/
theorem rows046 : run test 109936 8 = true := by decide +kernel
/-- Rows 109944 to 109951. -/
theorem rows047 : run test 109944 8 = true := by decide +kernel
/-- Rows 109952 to 109959. -/
theorem rows048 : run test 109952 8 = true := by decide +kernel
/-- Rows 109960 to 109967. -/
theorem rows049 : run test 109960 8 = true := by decide +kernel
/-- Rows 109968 to 109975. -/
theorem rows050 : run test 109968 8 = true := by decide +kernel
/-- Rows 109976 to 109983. -/
theorem rows051 : run test 109976 8 = true := by decide +kernel
/-- Rows 109984 to 109991. -/
theorem rows052 : run test 109984 8 = true := by decide +kernel
/-- Rows 109992 to 109999. -/
theorem rows053 : run test 109992 8 = true := by decide +kernel
/-- Rows 110000 to 110007. -/
theorem rows054 : run test 110000 8 = true := by decide +kernel
/-- Rows 110008 to 110015. -/
theorem rows055 : run test 110008 8 = true := by decide +kernel
/-- Rows 110016 to 110023. -/
theorem rows056 : run test 110016 8 = true := by decide +kernel
/-- Rows 110024 to 110031. -/
theorem rows057 : run test 110024 8 = true := by decide +kernel
/-- Rows 110032 to 110039. -/
theorem rows058 : run test 110032 8 = true := by decide +kernel
/-- Rows 110040 to 110047. -/
theorem rows059 : run test 110040 8 = true := by decide +kernel
/-- Rows 110048 to 110055. -/
theorem rows060 : run test 110048 8 = true := by decide +kernel
/-- Rows 110056 to 110063. -/
theorem rows061 : run test 110056 8 = true := by decide +kernel
/-- Rows 110064 to 110071. -/
theorem rows062 : run test 110064 8 = true := by decide +kernel
/-- Rows 110072 to 110079. -/
theorem rows063 : run test 110072 8 = true := by decide +kernel
/-- Rows 110080 to 110087. -/
theorem rows064 : run test 110080 8 = true := by decide +kernel
/-- Rows 110088 to 110095. -/
theorem rows065 : run test 110088 8 = true := by decide +kernel
/-- Rows 110096 to 110103. -/
theorem rows066 : run test 110096 8 = true := by decide +kernel
/-- Rows 110104 to 110111. -/
theorem rows067 : run test 110104 8 = true := by decide +kernel
/-- Rows 110112 to 110119. -/
theorem rows068 : run test 110112 8 = true := by decide +kernel
/-- Rows 110120 to 110127. -/
theorem rows069 : run test 110120 8 = true := by decide +kernel
/-- Rows 110128 to 110135. -/
theorem rows070 : run test 110128 8 = true := by decide +kernel
/-- Rows 110136 to 110143. -/
theorem rows071 : run test 110136 8 = true := by decide +kernel
/-- Rows 110144 to 110151. -/
theorem rows072 : run test 110144 8 = true := by decide +kernel
/-- Rows 110152 to 110159. -/
theorem rows073 : run test 110152 8 = true := by decide +kernel
/-- Rows 110160 to 110167. -/
theorem rows074 : run test 110160 8 = true := by decide +kernel
/-- Rows 110168 to 110175. -/
theorem rows075 : run test 110168 8 = true := by decide +kernel
/-- Rows 110176 to 110183. -/
theorem rows076 : run test 110176 8 = true := by decide +kernel
/-- Rows 110184 to 110191. -/
theorem rows077 : run test 110184 8 = true := by decide +kernel
/-- Rows 110192 to 110199. -/
theorem rows078 : run test 110192 8 = true := by decide +kernel
/-- Rows 110200 to 110207. -/
theorem rows079 : run test 110200 8 = true := by decide +kernel
/-- Rows 110208 to 110215. -/
theorem rows080 : run test 110208 8 = true := by decide +kernel
/-- Rows 110216 to 110223. -/
theorem rows081 : run test 110216 8 = true := by decide +kernel
/-- Rows 110224 to 110231. -/
theorem rows082 : run test 110224 8 = true := by decide +kernel
/-- Rows 110232 to 110239. -/
theorem rows083 : run test 110232 8 = true := by decide +kernel
/-- Rows 110240 to 110247. -/
theorem rows084 : run test 110240 8 = true := by decide +kernel
/-- Rows 110248 to 110255. -/
theorem rows085 : run test 110248 8 = true := by decide +kernel
/-- Rows 110256 to 110263. -/
theorem rows086 : run test 110256 8 = true := by decide +kernel
/-- Rows 110264 to 110271. -/
theorem rows087 : run test 110264 8 = true := by decide +kernel
/-- Rows 110272 to 110279. -/
theorem rows088 : run test 110272 8 = true := by decide +kernel
/-- Rows 110280 to 110287. -/
theorem rows089 : run test 110280 8 = true := by decide +kernel
/-- Rows 110288 to 110295. -/
theorem rows090 : run test 110288 8 = true := by decide +kernel
/-- Rows 110296 to 110303. -/
theorem rows091 : run test 110296 8 = true := by decide +kernel
/-- Rows 110304 to 110311. -/
theorem rows092 : run test 110304 8 = true := by decide +kernel
/-- Rows 110312 to 110319. -/
theorem rows093 : run test 110312 8 = true := by decide +kernel
/-- Rows 110320 to 110327. -/
theorem rows094 : run test 110320 8 = true := by decide +kernel
/-- Rows 110328 to 110335. -/
theorem rows095 : run test 110328 8 = true := by decide +kernel
/-- Rows 110336 to 110343. -/
theorem rows096 : run test 110336 8 = true := by decide +kernel
/-- Rows 110344 to 110351. -/
theorem rows097 : run test 110344 8 = true := by decide +kernel
/-- Rows 110352 to 110359. -/
theorem rows098 : run test 110352 8 = true := by decide +kernel
/-- Rows 110360 to 110367. -/
theorem rows099 : run test 110360 8 = true := by decide +kernel
/-- Rows 110368 to 110375. -/
theorem rows100 : run test 110368 8 = true := by decide +kernel
/-- Rows 110376 to 110383. -/
theorem rows101 : run test 110376 8 = true := by decide +kernel
/-- Rows 110384 to 110391. -/
theorem rows102 : run test 110384 8 = true := by decide +kernel
/-- Rows 110392 to 110399. -/
theorem rows103 : run test 110392 8 = true := by decide +kernel
/-- Rows 110400 to 110407. -/
theorem rows104 : run test 110400 8 = true := by decide +kernel
/-- Rows 110408 to 110415. -/
theorem rows105 : run test 110408 8 = true := by decide +kernel
/-- Rows 110416 to 110423. -/
theorem rows106 : run test 110416 8 = true := by decide +kernel
/-- Rows 110424 to 110431. -/
theorem rows107 : run test 110424 8 = true := by decide +kernel
/-- Rows 110432 to 110439. -/
theorem rows108 : run test 110432 8 = true := by decide +kernel
/-- Rows 110440 to 110447. -/
theorem rows109 : run test 110440 8 = true := by decide +kernel
/-- Rows 110448 to 110455. -/
theorem rows110 : run test 110448 8 = true := by decide +kernel
/-- Rows 110456 to 110463. -/
theorem rows111 : run test 110456 8 = true := by decide +kernel
/-- Rows 110464 to 110471. -/
theorem rows112 : run test 110464 8 = true := by decide +kernel
/-- Rows 110472 to 110479. -/
theorem rows113 : run test 110472 8 = true := by decide +kernel
/-- Rows 110480 to 110487. -/
theorem rows114 : run test 110480 8 = true := by decide +kernel
/-- Rows 110488 to 110495. -/
theorem rows115 : run test 110488 8 = true := by decide +kernel
/-- Rows 110496 to 110503. -/
theorem rows116 : run test 110496 8 = true := by decide +kernel
/-- Rows 110504 to 110511. -/
theorem rows117 : run test 110504 8 = true := by decide +kernel
/-- Rows 110512 to 110519. -/
theorem rows118 : run test 110512 8 = true := by decide +kernel
/-- Rows 110520 to 110527. -/
theorem rows119 : run test 110520 8 = true := by decide +kernel
/-- Rows 110528 to 110535. -/
theorem rows120 : run test 110528 8 = true := by decide +kernel
/-- Rows 110536 to 110543. -/
theorem rows121 : run test 110536 8 = true := by decide +kernel
/-- Rows 110544 to 110551. -/
theorem rows122 : run test 110544 8 = true := by decide +kernel
/-- Rows 110552 to 110559. -/
theorem rows123 : run test 110552 8 = true := by decide +kernel
/-- Rows 110560 to 110567. -/
theorem rows124 : run test 110560 8 = true := by decide +kernel
/-- Rows 110568 to 110575. -/
theorem rows125 : run test 110568 8 = true := by decide +kernel
/-- Rows 110576 to 110583. -/
theorem rows126 : run test 110576 8 = true := by decide +kernel
/-- Rows 110584 to 110591. -/
theorem rows127 : run test 110584 8 = true := by decide +kernel

/-- Rows 109568 to 109695 pass. -/
theorem upto0016 : Upto test 109568 128 :=
  Upto.nil (p := test) (a := 109568) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 109568 to 109823 pass. -/
theorem upto0032 : Upto test 109568 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 109568 to 109951 pass. -/
theorem upto0048 : Upto test 109568 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 109568 to 110079 pass. -/
theorem upto0064 : Upto test 109568 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 109568 to 110207 pass. -/
theorem upto0080 : Upto test 109568 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 109568 to 110335 pass. -/
theorem upto0096 : Upto test 109568 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 109568 to 110463 pass. -/
theorem upto0112 : Upto test 109568 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 109568 to 110591 pass. -/
theorem rows : Upto test 109568 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part107
