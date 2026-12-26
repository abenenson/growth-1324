import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053

/-! Rows 84992 to 86015 of the row test, window 83 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part083` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part083
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[296,297,298,299,315,316,317,331,332,333,334,335],[83],[37,39,41,42],
    [3193,3199,3204,3209,3210,3211,3212,3213,3214,3215,3216,3217,3250,3251,3256,3655,3659,3660,3663,3664,3668,3669,
    3670,3671,3672,3673,3674,3675,3698,3702,4039,4040,4041,4042,4043,4044,4045,4046,4047,4048,4049,4050,4051,4052,
    4053,4054,4055,4056,4057,4058,4059,4060,4061,4062,4063,4064,4065,4066,4067,4068,4069,4070,4071,4072,4073,4074,
    4075,4076,4077,4078,4079,4080,4081,4082,4083,4084,4085,4086,4087,4088,4089,4090,4091,4092,4093,4094,4095,4096,
    4097,4098,4099,4100,4101,4102,4103,4104,4105,4106,4107,4108,4109,4110,4111,4112,4113,4114,4115,4116,4117,4118,
    4119,4120,4121,4122,4123,4124,4125,4126,4127,4128,4129,4130,4131,4132,4133,4134,4135,4136,4137,4138,4139,4140,
    4141,4142,4143,4144,4145,4146,4147,4148,4149,4150,4151,4152,4153],[37,39,41,42],[274,276,277,280,283,284,285,291,
    292,294,348,350,354,355,358,390,392,394,395,396,397,399,400,402,403],[6],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 316 (.fork 298 (.fork 297 (.fork 296 (.one 296 Edges.chunk00296) (.one 297
    Edges.chunk00297)) (.one 298 Edges.chunk00298)) (.fork 315 (.fork 299 (.one 299 Edges.chunk00299) (.one 315
    Edges.chunk00315)) (.one 316 Edges.chunk00316))) (.fork 332 (.fork 331 (.fork 317 (.one 317 Edges.chunk00317)
    (.one 331 Edges.chunk00331)) (.one 332 Edges.chunk00332)) (.fork 334 (.fork 333 (.one 333 Edges.chunk00333)
    (.one 334 Edges.chunk00334)) (.one 335 Edges.chunk00335))))
  gauge := ChunkTree.get (.one 83 Gauges.chunk00083)
  start := ChunkTree.get (.fork 39 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 39 OutputStarts.chunk00039))
    (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42 OutputStarts.chunk00042)))
  out := ChunkTree.get (.fork 4081 (.fork 4045 (.fork 3663 (.fork 3215 (.fork 3210 (.fork 3204 (.fork 3199
    (.fork 3193 (.one 3193 Outputs.chunk03193) (.one 3199 Outputs.chunk03199)) (.one 3204 Outputs.chunk03204))
    (.fork 3209 (.one 3209 Outputs.chunk03209) (.one 3210 Outputs.chunk03210))) (.fork 3213 (.fork 3212 (.fork 3211
    (.one 3211 Outputs.chunk03211) (.one 3212 Outputs.chunk03212)) (.one 3213 Outputs.chunk03213)) (.fork 3214
    (.one 3214 Outputs.chunk03214) (.one 3215 Outputs.chunk03215)))) (.fork 3256 (.fork 3250 (.fork 3217 (.fork 3216
    (.one 3216 Outputs.chunk03216) (.one 3217 Outputs.chunk03217)) (.one 3250 Outputs.chunk03250)) (.fork 3251
    (.one 3251 Outputs.chunk03251) (.one 3256 Outputs.chunk03256))) (.fork 3659 (.fork 3655 (.one 3655
    Outputs.chunk03655) (.one 3659 Outputs.chunk03659)) (.fork 3660 (.one 3660 Outputs.chunk03660) (.one 3663
    Outputs.chunk03663))))) (.fork 3675 (.fork 3671 (.fork 3669 (.fork 3668 (.fork 3664 (.one 3664
    Outputs.chunk03664) (.one 3668 Outputs.chunk03668)) (.one 3669 Outputs.chunk03669)) (.fork 3670 (.one 3670
    Outputs.chunk03670) (.one 3671 Outputs.chunk03671))) (.fork 3673 (.fork 3672 (.one 3672 Outputs.chunk03672)
    (.one 3673 Outputs.chunk03673)) (.fork 3674 (.one 3674 Outputs.chunk03674) (.one 3675 Outputs.chunk03675))))
    (.fork 4041 (.fork 4039 (.fork 3702 (.fork 3698 (.one 3698 Outputs.chunk03698) (.one 3702 Outputs.chunk03702))
    (.one 4039 Outputs.chunk04039)) (.fork 4040 (.one 4040 Outputs.chunk04040) (.one 4041 Outputs.chunk04041)))
    (.fork 4043 (.fork 4042 (.one 4042 Outputs.chunk04042) (.one 4043 Outputs.chunk04043)) (.fork 4044 (.one 4044
    Outputs.chunk04044) (.one 4045 Outputs.chunk04045)))))) (.fork 4063 (.fork 4054 (.fork 4050 (.fork 4048
    (.fork 4047 (.fork 4046 (.one 4046 Outputs.chunk04046) (.one 4047 Outputs.chunk04047)) (.one 4048
    Outputs.chunk04048)) (.fork 4049 (.one 4049 Outputs.chunk04049) (.one 4050 Outputs.chunk04050))) (.fork 4052
    (.fork 4051 (.one 4051 Outputs.chunk04051) (.one 4052 Outputs.chunk04052)) (.fork 4053 (.one 4053
    Outputs.chunk04053) (.one 4054 Outputs.chunk04054)))) (.fork 4059 (.fork 4057 (.fork 4056 (.fork 4055 (.one 4055
    Outputs.chunk04055) (.one 4056 Outputs.chunk04056)) (.one 4057 Outputs.chunk04057)) (.fork 4058 (.one 4058
    Outputs.chunk04058) (.one 4059 Outputs.chunk04059))) (.fork 4061 (.fork 4060 (.one 4060 Outputs.chunk04060)
    (.one 4061 Outputs.chunk04061)) (.fork 4062 (.one 4062 Outputs.chunk04062) (.one 4063 Outputs.chunk04063)))))
    (.fork 4072 (.fork 4068 (.fork 4066 (.fork 4065 (.fork 4064 (.one 4064 Outputs.chunk04064) (.one 4065
    Outputs.chunk04065)) (.one 4066 Outputs.chunk04066)) (.fork 4067 (.one 4067 Outputs.chunk04067) (.one 4068
    Outputs.chunk04068))) (.fork 4070 (.fork 4069 (.one 4069 Outputs.chunk04069) (.one 4070 Outputs.chunk04070))
    (.fork 4071 (.one 4071 Outputs.chunk04071) (.one 4072 Outputs.chunk04072)))) (.fork 4077 (.fork 4075 (.fork 4074
    (.fork 4073 (.one 4073 Outputs.chunk04073) (.one 4074 Outputs.chunk04074)) (.one 4075 Outputs.chunk04075))
    (.fork 4076 (.one 4076 Outputs.chunk04076) (.one 4077 Outputs.chunk04077))) (.fork 4079 (.fork 4078 (.one 4078
    Outputs.chunk04078) (.one 4079 Outputs.chunk04079)) (.fork 4080 (.one 4080 Outputs.chunk04080) (.one 4081
    Outputs.chunk04081))))))) (.fork 4117 (.fork 4099 (.fork 4090 (.fork 4086 (.fork 4084 (.fork 4083 (.fork 4082
    (.one 4082 Outputs.chunk04082) (.one 4083 Outputs.chunk04083)) (.one 4084 Outputs.chunk04084)) (.fork 4085
    (.one 4085 Outputs.chunk04085) (.one 4086 Outputs.chunk04086))) (.fork 4088 (.fork 4087 (.one 4087
    Outputs.chunk04087) (.one 4088 Outputs.chunk04088)) (.fork 4089 (.one 4089 Outputs.chunk04089) (.one 4090
    Outputs.chunk04090)))) (.fork 4095 (.fork 4093 (.fork 4092 (.fork 4091 (.one 4091 Outputs.chunk04091) (.one 4092
    Outputs.chunk04092)) (.one 4093 Outputs.chunk04093)) (.fork 4094 (.one 4094 Outputs.chunk04094) (.one 4095
    Outputs.chunk04095))) (.fork 4097 (.fork 4096 (.one 4096 Outputs.chunk04096) (.one 4097 Outputs.chunk04097))
    (.fork 4098 (.one 4098 Outputs.chunk04098) (.one 4099 Outputs.chunk04099))))) (.fork 4108 (.fork 4104 (.fork 4102
    (.fork 4101 (.fork 4100 (.one 4100 Outputs.chunk04100) (.one 4101 Outputs.chunk04101)) (.one 4102
    Outputs.chunk04102)) (.fork 4103 (.one 4103 Outputs.chunk04103) (.one 4104 Outputs.chunk04104))) (.fork 4106
    (.fork 4105 (.one 4105 Outputs.chunk04105) (.one 4106 Outputs.chunk04106)) (.fork 4107 (.one 4107
    Outputs.chunk04107) (.one 4108 Outputs.chunk04108)))) (.fork 4113 (.fork 4111 (.fork 4110 (.fork 4109 (.one 4109
    Outputs.chunk04109) (.one 4110 Outputs.chunk04110)) (.one 4111 Outputs.chunk04111)) (.fork 4112 (.one 4112
    Outputs.chunk04112) (.one 4113 Outputs.chunk04113))) (.fork 4115 (.fork 4114 (.one 4114 Outputs.chunk04114)
    (.one 4115 Outputs.chunk04115)) (.fork 4116 (.one 4116 Outputs.chunk04116) (.one 4117 Outputs.chunk04117))))))
    (.fork 4135 (.fork 4126 (.fork 4122 (.fork 4120 (.fork 4119 (.fork 4118 (.one 4118 Outputs.chunk04118) (.one 4119
    Outputs.chunk04119)) (.one 4120 Outputs.chunk04120)) (.fork 4121 (.one 4121 Outputs.chunk04121) (.one 4122
    Outputs.chunk04122))) (.fork 4124 (.fork 4123 (.one 4123 Outputs.chunk04123) (.one 4124 Outputs.chunk04124))
    (.fork 4125 (.one 4125 Outputs.chunk04125) (.one 4126 Outputs.chunk04126)))) (.fork 4131 (.fork 4129 (.fork 4128
    (.fork 4127 (.one 4127 Outputs.chunk04127) (.one 4128 Outputs.chunk04128)) (.one 4129 Outputs.chunk04129))
    (.fork 4130 (.one 4130 Outputs.chunk04130) (.one 4131 Outputs.chunk04131))) (.fork 4133 (.fork 4132 (.one 4132
    Outputs.chunk04132) (.one 4133 Outputs.chunk04133)) (.fork 4134 (.one 4134 Outputs.chunk04134) (.one 4135
    Outputs.chunk04135))))) (.fork 4144 (.fork 4140 (.fork 4138 (.fork 4137 (.fork 4136 (.one 4136
    Outputs.chunk04136) (.one 4137 Outputs.chunk04137)) (.one 4138 Outputs.chunk04138)) (.fork 4139 (.one 4139
    Outputs.chunk04139) (.one 4140 Outputs.chunk04140))) (.fork 4142 (.fork 4141 (.one 4141 Outputs.chunk04141)
    (.one 4142 Outputs.chunk04142)) (.fork 4143 (.one 4143 Outputs.chunk04143) (.one 4144 Outputs.chunk04144))))
    (.fork 4149 (.fork 4147 (.fork 4146 (.fork 4145 (.one 4145 Outputs.chunk04145) (.one 4146 Outputs.chunk04146))
    (.one 4147 Outputs.chunk04147)) (.fork 4148 (.one 4148 Outputs.chunk04148) (.one 4149 Outputs.chunk04149)))
    (.fork 4151 (.fork 4150 (.one 4150 Outputs.chunk04150) (.one 4151 Outputs.chunk04151)) (.fork 4152 (.one 4152
    Outputs.chunk04152) (.one 4153 Outputs.chunk04153))))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 39 CopyStarts.chunk00039))
    (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42 CopyStarts.chunk00042)))
  copy := ChunkTree.get (.fork 354 (.fork 285 (.fork 280 (.fork 276 (.fork 274 (.one 274 Copies.chunk00274) (.one 276
    Copies.chunk00276)) (.fork 277 (.one 277 Copies.chunk00277) (.one 280 Copies.chunk00280))) (.fork 284 (.fork 283
    (.one 283 Copies.chunk00283) (.one 284 Copies.chunk00284)) (.one 285 Copies.chunk00285))) (.fork 294 (.fork 292
    (.fork 291 (.one 291 Copies.chunk00291) (.one 292 Copies.chunk00292)) (.one 294 Copies.chunk00294)) (.fork 350
    (.fork 348 (.one 348 Copies.chunk00348) (.one 350 Copies.chunk00350)) (.one 354 Copies.chunk00354)))) (.fork 395
    (.fork 390 (.fork 358 (.fork 355 (.one 355 Copies.chunk00355) (.one 358 Copies.chunk00358)) (.one 390
    Copies.chunk00390)) (.fork 394 (.fork 392 (.one 392 Copies.chunk00392) (.one 394 Copies.chunk00394)) (.one 395
    Copies.chunk00395))) (.fork 399 (.fork 397 (.fork 396 (.one 396 Copies.chunk00396) (.one 397 Copies.chunk00397))
    (.one 399 Copies.chunk00399)) (.fork 402 (.fork 400 (.one 400 Copies.chunk00400) (.one 402 Copies.chunk00402))
    (.one 403 Copies.chunk00403)))))
  label := ChunkTree.get (.one 6 Labels.chunk00006)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 84992 to 84999. -/
theorem rows000 : run test 84992 8 = true := by decide +kernel
/-- Rows 85000 to 85007. -/
theorem rows001 : run test 85000 8 = true := by decide +kernel
/-- Rows 85008 to 85015. -/
theorem rows002 : run test 85008 8 = true := by decide +kernel
/-- Rows 85016 to 85023. -/
theorem rows003 : run test 85016 8 = true := by decide +kernel
/-- Rows 85024 to 85031. -/
theorem rows004 : run test 85024 8 = true := by decide +kernel
/-- Rows 85032 to 85039. -/
theorem rows005 : run test 85032 8 = true := by decide +kernel
/-- Rows 85040 to 85047. -/
theorem rows006 : run test 85040 8 = true := by decide +kernel
/-- Rows 85048 to 85055. -/
theorem rows007 : run test 85048 8 = true := by decide +kernel
/-- Rows 85056 to 85063. -/
theorem rows008 : run test 85056 8 = true := by decide +kernel
/-- Rows 85064 to 85071. -/
theorem rows009 : run test 85064 8 = true := by decide +kernel
/-- Rows 85072 to 85079. -/
theorem rows010 : run test 85072 8 = true := by decide +kernel
/-- Rows 85080 to 85087. -/
theorem rows011 : run test 85080 8 = true := by decide +kernel
/-- Rows 85088 to 85095. -/
theorem rows012 : run test 85088 8 = true := by decide +kernel
/-- Rows 85096 to 85103. -/
theorem rows013 : run test 85096 8 = true := by decide +kernel
/-- Rows 85104 to 85111. -/
theorem rows014 : run test 85104 8 = true := by decide +kernel
/-- Rows 85112 to 85119. -/
theorem rows015 : run test 85112 8 = true := by decide +kernel
/-- Rows 85120 to 85127. -/
theorem rows016 : run test 85120 8 = true := by decide +kernel
/-- Rows 85128 to 85135. -/
theorem rows017 : run test 85128 8 = true := by decide +kernel
/-- Rows 85136 to 85143. -/
theorem rows018 : run test 85136 8 = true := by decide +kernel
/-- Rows 85144 to 85151. -/
theorem rows019 : run test 85144 8 = true := by decide +kernel
/-- Rows 85152 to 85159. -/
theorem rows020 : run test 85152 8 = true := by decide +kernel
/-- Rows 85160 to 85167. -/
theorem rows021 : run test 85160 8 = true := by decide +kernel
/-- Rows 85168 to 85175. -/
theorem rows022 : run test 85168 8 = true := by decide +kernel
/-- Rows 85176 to 85183. -/
theorem rows023 : run test 85176 8 = true := by decide +kernel
/-- Rows 85184 to 85191. -/
theorem rows024 : run test 85184 8 = true := by decide +kernel
/-- Rows 85192 to 85199. -/
theorem rows025 : run test 85192 8 = true := by decide +kernel
/-- Rows 85200 to 85207. -/
theorem rows026 : run test 85200 8 = true := by decide +kernel
/-- Rows 85208 to 85215. -/
theorem rows027 : run test 85208 8 = true := by decide +kernel
/-- Rows 85216 to 85223. -/
theorem rows028 : run test 85216 8 = true := by decide +kernel
/-- Rows 85224 to 85231. -/
theorem rows029 : run test 85224 8 = true := by decide +kernel
/-- Rows 85232 to 85239. -/
theorem rows030 : run test 85232 8 = true := by decide +kernel
/-- Rows 85240 to 85247. -/
theorem rows031 : run test 85240 8 = true := by decide +kernel
/-- Rows 85248 to 85255. -/
theorem rows032 : run test 85248 8 = true := by decide +kernel
/-- Rows 85256 to 85263. -/
theorem rows033 : run test 85256 8 = true := by decide +kernel
/-- Rows 85264 to 85271. -/
theorem rows034 : run test 85264 8 = true := by decide +kernel
/-- Rows 85272 to 85279. -/
theorem rows035 : run test 85272 8 = true := by decide +kernel
/-- Rows 85280 to 85287. -/
theorem rows036 : run test 85280 8 = true := by decide +kernel
/-- Rows 85288 to 85295. -/
theorem rows037 : run test 85288 8 = true := by decide +kernel
/-- Rows 85296 to 85303. -/
theorem rows038 : run test 85296 8 = true := by decide +kernel
/-- Rows 85304 to 85311. -/
theorem rows039 : run test 85304 8 = true := by decide +kernel
/-- Rows 85312 to 85319. -/
theorem rows040 : run test 85312 8 = true := by decide +kernel
/-- Rows 85320 to 85327. -/
theorem rows041 : run test 85320 8 = true := by decide +kernel
/-- Rows 85328 to 85335. -/
theorem rows042 : run test 85328 8 = true := by decide +kernel
/-- Rows 85336 to 85343. -/
theorem rows043 : run test 85336 8 = true := by decide +kernel
/-- Rows 85344 to 85351. -/
theorem rows044 : run test 85344 8 = true := by decide +kernel
/-- Rows 85352 to 85359. -/
theorem rows045 : run test 85352 8 = true := by decide +kernel
/-- Rows 85360 to 85367. -/
theorem rows046 : run test 85360 8 = true := by decide +kernel
/-- Rows 85368 to 85375. -/
theorem rows047 : run test 85368 8 = true := by decide +kernel
/-- Rows 85376 to 85383. -/
theorem rows048 : run test 85376 8 = true := by decide +kernel
/-- Rows 85384 to 85391. -/
theorem rows049 : run test 85384 8 = true := by decide +kernel
/-- Rows 85392 to 85399. -/
theorem rows050 : run test 85392 8 = true := by decide +kernel
/-- Rows 85400 to 85407. -/
theorem rows051 : run test 85400 8 = true := by decide +kernel
/-- Rows 85408 to 85415. -/
theorem rows052 : run test 85408 8 = true := by decide +kernel
/-- Rows 85416 to 85423. -/
theorem rows053 : run test 85416 8 = true := by decide +kernel
/-- Rows 85424 to 85431. -/
theorem rows054 : run test 85424 8 = true := by decide +kernel
/-- Rows 85432 to 85439. -/
theorem rows055 : run test 85432 8 = true := by decide +kernel
/-- Rows 85440 to 85447. -/
theorem rows056 : run test 85440 8 = true := by decide +kernel
/-- Rows 85448 to 85455. -/
theorem rows057 : run test 85448 8 = true := by decide +kernel
/-- Rows 85456 to 85463. -/
theorem rows058 : run test 85456 8 = true := by decide +kernel
/-- Rows 85464 to 85471. -/
theorem rows059 : run test 85464 8 = true := by decide +kernel
/-- Rows 85472 to 85479. -/
theorem rows060 : run test 85472 8 = true := by decide +kernel
/-- Rows 85480 to 85487. -/
theorem rows061 : run test 85480 8 = true := by decide +kernel
/-- Rows 85488 to 85495. -/
theorem rows062 : run test 85488 8 = true := by decide +kernel
/-- Rows 85496 to 85503. -/
theorem rows063 : run test 85496 8 = true := by decide +kernel
/-- Rows 85504 to 85511. -/
theorem rows064 : run test 85504 8 = true := by decide +kernel
/-- Rows 85512 to 85519. -/
theorem rows065 : run test 85512 8 = true := by decide +kernel
/-- Rows 85520 to 85527. -/
theorem rows066 : run test 85520 8 = true := by decide +kernel
/-- Rows 85528 to 85535. -/
theorem rows067 : run test 85528 8 = true := by decide +kernel
/-- Rows 85536 to 85543. -/
theorem rows068 : run test 85536 8 = true := by decide +kernel
/-- Rows 85544 to 85551. -/
theorem rows069 : run test 85544 8 = true := by decide +kernel
/-- Rows 85552 to 85559. -/
theorem rows070 : run test 85552 8 = true := by decide +kernel
/-- Rows 85560 to 85567. -/
theorem rows071 : run test 85560 8 = true := by decide +kernel
/-- Rows 85568 to 85575. -/
theorem rows072 : run test 85568 8 = true := by decide +kernel
/-- Rows 85576 to 85583. -/
theorem rows073 : run test 85576 8 = true := by decide +kernel
/-- Rows 85584 to 85591. -/
theorem rows074 : run test 85584 8 = true := by decide +kernel
/-- Rows 85592 to 85599. -/
theorem rows075 : run test 85592 8 = true := by decide +kernel
/-- Rows 85600 to 85607. -/
theorem rows076 : run test 85600 8 = true := by decide +kernel
/-- Rows 85608 to 85615. -/
theorem rows077 : run test 85608 8 = true := by decide +kernel
/-- Rows 85616 to 85623. -/
theorem rows078 : run test 85616 8 = true := by decide +kernel
/-- Rows 85624 to 85631. -/
theorem rows079 : run test 85624 8 = true := by decide +kernel
/-- Rows 85632 to 85639. -/
theorem rows080 : run test 85632 8 = true := by decide +kernel
/-- Rows 85640 to 85647. -/
theorem rows081 : run test 85640 8 = true := by decide +kernel
/-- Rows 85648 to 85655. -/
theorem rows082 : run test 85648 8 = true := by decide +kernel
/-- Rows 85656 to 85663. -/
theorem rows083 : run test 85656 8 = true := by decide +kernel
/-- Rows 85664 to 85671. -/
theorem rows084 : run test 85664 8 = true := by decide +kernel
/-- Rows 85672 to 85679. -/
theorem rows085 : run test 85672 8 = true := by decide +kernel
/-- Rows 85680 to 85687. -/
theorem rows086 : run test 85680 8 = true := by decide +kernel
/-- Rows 85688 to 85695. -/
theorem rows087 : run test 85688 8 = true := by decide +kernel
/-- Rows 85696 to 85703. -/
theorem rows088 : run test 85696 8 = true := by decide +kernel
/-- Rows 85704 to 85711. -/
theorem rows089 : run test 85704 8 = true := by decide +kernel
/-- Rows 85712 to 85719. -/
theorem rows090 : run test 85712 8 = true := by decide +kernel
/-- Rows 85720 to 85727. -/
theorem rows091 : run test 85720 8 = true := by decide +kernel
/-- Rows 85728 to 85735. -/
theorem rows092 : run test 85728 8 = true := by decide +kernel
/-- Rows 85736 to 85743. -/
theorem rows093 : run test 85736 8 = true := by decide +kernel
/-- Rows 85744 to 85751. -/
theorem rows094 : run test 85744 8 = true := by decide +kernel
/-- Rows 85752 to 85759. -/
theorem rows095 : run test 85752 8 = true := by decide +kernel
/-- Rows 85760 to 85767. -/
theorem rows096 : run test 85760 8 = true := by decide +kernel
/-- Rows 85768 to 85775. -/
theorem rows097 : run test 85768 8 = true := by decide +kernel
/-- Rows 85776 to 85783. -/
theorem rows098 : run test 85776 8 = true := by decide +kernel
/-- Rows 85784 to 85791. -/
theorem rows099 : run test 85784 8 = true := by decide +kernel
/-- Rows 85792 to 85799. -/
theorem rows100 : run test 85792 8 = true := by decide +kernel
/-- Rows 85800 to 85807. -/
theorem rows101 : run test 85800 8 = true := by decide +kernel
/-- Rows 85808 to 85815. -/
theorem rows102 : run test 85808 8 = true := by decide +kernel
/-- Rows 85816 to 85823. -/
theorem rows103 : run test 85816 8 = true := by decide +kernel
/-- Rows 85824 to 85831. -/
theorem rows104 : run test 85824 8 = true := by decide +kernel
/-- Rows 85832 to 85839. -/
theorem rows105 : run test 85832 8 = true := by decide +kernel
/-- Rows 85840 to 85847. -/
theorem rows106 : run test 85840 8 = true := by decide +kernel
/-- Rows 85848 to 85855. -/
theorem rows107 : run test 85848 8 = true := by decide +kernel
/-- Rows 85856 to 85863. -/
theorem rows108 : run test 85856 8 = true := by decide +kernel
/-- Rows 85864 to 85871. -/
theorem rows109 : run test 85864 8 = true := by decide +kernel
/-- Rows 85872 to 85879. -/
theorem rows110 : run test 85872 8 = true := by decide +kernel
/-- Rows 85880 to 85887. -/
theorem rows111 : run test 85880 8 = true := by decide +kernel
/-- Rows 85888 to 85895. -/
theorem rows112 : run test 85888 8 = true := by decide +kernel
/-- Rows 85896 to 85903. -/
theorem rows113 : run test 85896 8 = true := by decide +kernel
/-- Rows 85904 to 85911. -/
theorem rows114 : run test 85904 8 = true := by decide +kernel
/-- Rows 85912 to 85919. -/
theorem rows115 : run test 85912 8 = true := by decide +kernel
/-- Rows 85920 to 85927. -/
theorem rows116 : run test 85920 8 = true := by decide +kernel
/-- Rows 85928 to 85935. -/
theorem rows117 : run test 85928 8 = true := by decide +kernel
/-- Rows 85936 to 85943. -/
theorem rows118 : run test 85936 8 = true := by decide +kernel
/-- Rows 85944 to 85951. -/
theorem rows119 : run test 85944 8 = true := by decide +kernel
/-- Rows 85952 to 85959. -/
theorem rows120 : run test 85952 8 = true := by decide +kernel
/-- Rows 85960 to 85967. -/
theorem rows121 : run test 85960 8 = true := by decide +kernel
/-- Rows 85968 to 85975. -/
theorem rows122 : run test 85968 8 = true := by decide +kernel
/-- Rows 85976 to 85983. -/
theorem rows123 : run test 85976 8 = true := by decide +kernel
/-- Rows 85984 to 85991. -/
theorem rows124 : run test 85984 8 = true := by decide +kernel
/-- Rows 85992 to 85999. -/
theorem rows125 : run test 85992 8 = true := by decide +kernel
/-- Rows 86000 to 86007. -/
theorem rows126 : run test 86000 8 = true := by decide +kernel
/-- Rows 86008 to 86015. -/
theorem rows127 : run test 86008 8 = true := by decide +kernel

/-- Rows 84992 to 85119 pass. -/
theorem upto0016 : Upto test 84992 128 :=
  Upto.nil (p := test) (a := 84992) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 84992 to 85247 pass. -/
theorem upto0032 : Upto test 84992 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 84992 to 85375 pass. -/
theorem upto0048 : Upto test 84992 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 84992 to 85503 pass. -/
theorem upto0064 : Upto test 84992 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 84992 to 85631 pass. -/
theorem upto0080 : Upto test 84992 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 84992 to 85759 pass. -/
theorem upto0096 : Upto test 84992 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 84992 to 85887 pass. -/
theorem upto0112 : Upto test 84992 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 84992 to 86015 pass. -/
theorem rows : Upto test 84992 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part083
