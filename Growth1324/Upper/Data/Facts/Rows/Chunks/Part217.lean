import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part147

/-! Rows 222208 to 223231 of the row test, window 217 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part217` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part217
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[329,330,331,332,333,334,706,707,867,868,869,870,871],[217],[41,88,
    108,109],[3986,3987,3988,3989,3990,3991,3992,3993,3994,3995,3996,3997,3998,3999,4000,4001,4002,4003,4004,4005,
    4006,4007,4008,4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,
    4028,4029,4030,4031,4043,4048,4049,4054,4059,4060,4064,4070,4079,4081,4082,4083,4084,4085,4086,4087,4088,4089,
    4090,4091,4092,4093,4094,4095,4096,4097,4098,4099,4100,4101,4102,4103,4104,4105,4106,4107,4108,4109,4110,4111,
    4112,4113,4114,4115,4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,4126,9638,9639,9640,9641,9642,9643,9644,
    9645,9647,9648,9649,9650,9652,9653,9654,9655,9656,9657,9658,9659,9660,9661,11418,11419,11420,11421,11422,11423,
    11424,11427,11428,11429,11430,11431,11432,11433,11434,11435,11436,11437,11438,11439,11440,11441,11442,11443,11444,
    11445,11446,11447,11448,11449,11450,11451,11452,11453,11454,11455,11456,11457,11458,11459,11460,11461,11462,11463,
    11464,11465,11466,11467,11468,11469,11470,11471,11472,11473,11474,11475,11476],[41,88,108,109],[391,392,393,394,
    395,396,397,398,399,674,675,676,793,794,795],[37],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 706 (.fork 332 (.fork 330 (.fork 329 (.one 329 Edges.chunk00329) (.one 330
    Edges.chunk00330)) (.fork 331 (.one 331 Edges.chunk00331) (.one 332 Edges.chunk00332))) (.fork 334 (.fork 333
    (.one 333 Edges.chunk00333) (.one 334 Edges.chunk00334)) (.one 706 Edges.chunk00706))) (.fork 868 (.fork 867
    (.fork 707 (.one 707 Edges.chunk00707) (.one 867 Edges.chunk00867)) (.one 868 Edges.chunk00868)) (.fork 870
    (.fork 869 (.one 869 Edges.chunk00869) (.one 870 Edges.chunk00870)) (.one 871 Edges.chunk00871))))
  gauge := ChunkTree.get (.one 217 Gauges.chunk00217)
  start := ChunkTree.get (.fork 88 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 88 OutputStarts.chunk00088))
    (.fork 108 (.one 108 OutputStarts.chunk00108) (.one 109 OutputStarts.chunk00109)))
  out := ChunkTree.get (.fork 4115 (.fork 4030 (.fork 4008 (.fork 3997 (.fork 3991 (.fork 3988 (.fork 3987
    (.fork 3986 (.one 3986 Outputs.chunk03986) (.one 3987 Outputs.chunk03987)) (.one 3988 Outputs.chunk03988))
    (.fork 3990 (.fork 3989 (.one 3989 Outputs.chunk03989) (.one 3990 Outputs.chunk03990)) (.one 3991
    Outputs.chunk03991))) (.fork 3994 (.fork 3993 (.fork 3992 (.one 3992 Outputs.chunk03992) (.one 3993
    Outputs.chunk03993)) (.one 3994 Outputs.chunk03994)) (.fork 3996 (.fork 3995 (.one 3995 Outputs.chunk03995)
    (.one 3996 Outputs.chunk03996)) (.one 3997 Outputs.chunk03997)))) (.fork 4003 (.fork 4000 (.fork 3999 (.fork 3998
    (.one 3998 Outputs.chunk03998) (.one 3999 Outputs.chunk03999)) (.one 4000 Outputs.chunk04000)) (.fork 4002
    (.fork 4001 (.one 4001 Outputs.chunk04001) (.one 4002 Outputs.chunk04002)) (.one 4003 Outputs.chunk04003)))
    (.fork 4006 (.fork 4005 (.fork 4004 (.one 4004 Outputs.chunk04004) (.one 4005 Outputs.chunk04005)) (.one 4006
    Outputs.chunk04006)) (.fork 4007 (.one 4007 Outputs.chunk04007) (.one 4008 Outputs.chunk04008))))) (.fork 4019
    (.fork 4014 (.fork 4011 (.fork 4010 (.fork 4009 (.one 4009 Outputs.chunk04009) (.one 4010 Outputs.chunk04010))
    (.one 4011 Outputs.chunk04011)) (.fork 4013 (.fork 4012 (.one 4012 Outputs.chunk04012) (.one 4013
    Outputs.chunk04013)) (.one 4014 Outputs.chunk04014))) (.fork 4017 (.fork 4016 (.fork 4015 (.one 4015
    Outputs.chunk04015) (.one 4016 Outputs.chunk04016)) (.one 4017 Outputs.chunk04017)) (.fork 4018 (.one 4018
    Outputs.chunk04018) (.one 4019 Outputs.chunk04019)))) (.fork 4025 (.fork 4022 (.fork 4021 (.fork 4020 (.one 4020
    Outputs.chunk04020) (.one 4021 Outputs.chunk04021)) (.one 4022 Outputs.chunk04022)) (.fork 4024 (.fork 4023
    (.one 4023 Outputs.chunk04023) (.one 4024 Outputs.chunk04024)) (.one 4025 Outputs.chunk04025))) (.fork 4028
    (.fork 4027 (.fork 4026 (.one 4026 Outputs.chunk04026) (.one 4027 Outputs.chunk04027)) (.one 4028
    Outputs.chunk04028)) (.fork 4029 (.one 4029 Outputs.chunk04029) (.one 4030 Outputs.chunk04030)))))) (.fork 4093
    (.fork 4082 (.fork 4059 (.fork 4048 (.fork 4043 (.fork 4031 (.one 4031 Outputs.chunk04031) (.one 4043
    Outputs.chunk04043)) (.one 4048 Outputs.chunk04048)) (.fork 4054 (.fork 4049 (.one 4049 Outputs.chunk04049)
    (.one 4054 Outputs.chunk04054)) (.one 4059 Outputs.chunk04059))) (.fork 4070 (.fork 4064 (.fork 4060 (.one 4060
    Outputs.chunk04060) (.one 4064 Outputs.chunk04064)) (.one 4070 Outputs.chunk04070)) (.fork 4081 (.fork 4079
    (.one 4079 Outputs.chunk04079) (.one 4081 Outputs.chunk04081)) (.one 4082 Outputs.chunk04082)))) (.fork 4088
    (.fork 4085 (.fork 4084 (.fork 4083 (.one 4083 Outputs.chunk04083) (.one 4084 Outputs.chunk04084)) (.one 4085
    Outputs.chunk04085)) (.fork 4087 (.fork 4086 (.one 4086 Outputs.chunk04086) (.one 4087 Outputs.chunk04087))
    (.one 4088 Outputs.chunk04088))) (.fork 4091 (.fork 4090 (.fork 4089 (.one 4089 Outputs.chunk04089) (.one 4090
    Outputs.chunk04090)) (.one 4091 Outputs.chunk04091)) (.fork 4092 (.one 4092 Outputs.chunk04092) (.one 4093
    Outputs.chunk04093))))) (.fork 4104 (.fork 4099 (.fork 4096 (.fork 4095 (.fork 4094 (.one 4094
    Outputs.chunk04094) (.one 4095 Outputs.chunk04095)) (.one 4096 Outputs.chunk04096)) (.fork 4098 (.fork 4097
    (.one 4097 Outputs.chunk04097) (.one 4098 Outputs.chunk04098)) (.one 4099 Outputs.chunk04099))) (.fork 4102
    (.fork 4101 (.fork 4100 (.one 4100 Outputs.chunk04100) (.one 4101 Outputs.chunk04101)) (.one 4102
    Outputs.chunk04102)) (.fork 4103 (.one 4103 Outputs.chunk04103) (.one 4104 Outputs.chunk04104)))) (.fork 4110
    (.fork 4107 (.fork 4106 (.fork 4105 (.one 4105 Outputs.chunk04105) (.one 4106 Outputs.chunk04106)) (.one 4107
    Outputs.chunk04107)) (.fork 4109 (.fork 4108 (.one 4108 Outputs.chunk04108) (.one 4109 Outputs.chunk04109))
    (.one 4110 Outputs.chunk04110))) (.fork 4113 (.fork 4112 (.fork 4111 (.one 4111 Outputs.chunk04111) (.one 4112
    Outputs.chunk04112)) (.one 4113 Outputs.chunk04113)) (.fork 4114 (.one 4114 Outputs.chunk04114) (.one 4115
    Outputs.chunk04115))))))) (.fork 11431 (.fork 9650 (.fork 9638 (.fork 4121 (.fork 4118 (.fork 4117 (.fork 4116
    (.one 4116 Outputs.chunk04116) (.one 4117 Outputs.chunk04117)) (.one 4118 Outputs.chunk04118)) (.fork 4120
    (.fork 4119 (.one 4119 Outputs.chunk04119) (.one 4120 Outputs.chunk04120)) (.one 4121 Outputs.chunk04121)))
    (.fork 4124 (.fork 4123 (.fork 4122 (.one 4122 Outputs.chunk04122) (.one 4123 Outputs.chunk04123)) (.one 4124
    Outputs.chunk04124)) (.fork 4126 (.fork 4125 (.one 4125 Outputs.chunk04125) (.one 4126 Outputs.chunk04126))
    (.one 9638 Outputs.chunk09638)))) (.fork 9644 (.fork 9641 (.fork 9640 (.fork 9639 (.one 9639 Outputs.chunk09639)
    (.one 9640 Outputs.chunk09640)) (.one 9641 Outputs.chunk09641)) (.fork 9643 (.fork 9642 (.one 9642
    Outputs.chunk09642) (.one 9643 Outputs.chunk09643)) (.one 9644 Outputs.chunk09644))) (.fork 9648 (.fork 9647
    (.fork 9645 (.one 9645 Outputs.chunk09645) (.one 9647 Outputs.chunk09647)) (.one 9648 Outputs.chunk09648))
    (.fork 9649 (.one 9649 Outputs.chunk09649) (.one 9650 Outputs.chunk09650))))) (.fork 11418 (.fork 9657
    (.fork 9654 (.fork 9653 (.fork 9652 (.one 9652 Outputs.chunk09652) (.one 9653 Outputs.chunk09653)) (.one 9654
    Outputs.chunk09654)) (.fork 9656 (.fork 9655 (.one 9655 Outputs.chunk09655) (.one 9656 Outputs.chunk09656))
    (.one 9657 Outputs.chunk09657))) (.fork 9660 (.fork 9659 (.fork 9658 (.one 9658 Outputs.chunk09658) (.one 9659
    Outputs.chunk09659)) (.one 9660 Outputs.chunk09660)) (.fork 9661 (.one 9661 Outputs.chunk09661) (.one 11418
    Outputs.chunk11418)))) (.fork 11424 (.fork 11421 (.fork 11420 (.fork 11419 (.one 11419 Outputs.chunk11419)
    (.one 11420 Outputs.chunk11420)) (.one 11421 Outputs.chunk11421)) (.fork 11423 (.fork 11422 (.one 11422
    Outputs.chunk11422) (.one 11423 Outputs.chunk11423)) (.one 11424 Outputs.chunk11424))) (.fork 11429 (.fork 11428
    (.fork 11427 (.one 11427 Outputs.chunk11427) (.one 11428 Outputs.chunk11428)) (.one 11429 Outputs.chunk11429))
    (.fork 11430 (.one 11430 Outputs.chunk11430) (.one 11431 Outputs.chunk11431)))))) (.fork 11454 (.fork 11443
    (.fork 11437 (.fork 11434 (.fork 11433 (.fork 11432 (.one 11432 Outputs.chunk11432) (.one 11433
    Outputs.chunk11433)) (.one 11434 Outputs.chunk11434)) (.fork 11436 (.fork 11435 (.one 11435 Outputs.chunk11435)
    (.one 11436 Outputs.chunk11436)) (.one 11437 Outputs.chunk11437))) (.fork 11440 (.fork 11439 (.fork 11438
    (.one 11438 Outputs.chunk11438) (.one 11439 Outputs.chunk11439)) (.one 11440 Outputs.chunk11440)) (.fork 11442
    (.fork 11441 (.one 11441 Outputs.chunk11441) (.one 11442 Outputs.chunk11442)) (.one 11443 Outputs.chunk11443))))
    (.fork 11449 (.fork 11446 (.fork 11445 (.fork 11444 (.one 11444 Outputs.chunk11444) (.one 11445
    Outputs.chunk11445)) (.one 11446 Outputs.chunk11446)) (.fork 11448 (.fork 11447 (.one 11447 Outputs.chunk11447)
    (.one 11448 Outputs.chunk11448)) (.one 11449 Outputs.chunk11449))) (.fork 11452 (.fork 11451 (.fork 11450
    (.one 11450 Outputs.chunk11450) (.one 11451 Outputs.chunk11451)) (.one 11452 Outputs.chunk11452)) (.fork 11453
    (.one 11453 Outputs.chunk11453) (.one 11454 Outputs.chunk11454))))) (.fork 11465 (.fork 11460 (.fork 11457
    (.fork 11456 (.fork 11455 (.one 11455 Outputs.chunk11455) (.one 11456 Outputs.chunk11456)) (.one 11457
    Outputs.chunk11457)) (.fork 11459 (.fork 11458 (.one 11458 Outputs.chunk11458) (.one 11459 Outputs.chunk11459))
    (.one 11460 Outputs.chunk11460))) (.fork 11463 (.fork 11462 (.fork 11461 (.one 11461 Outputs.chunk11461)
    (.one 11462 Outputs.chunk11462)) (.one 11463 Outputs.chunk11463)) (.fork 11464 (.one 11464 Outputs.chunk11464)
    (.one 11465 Outputs.chunk11465)))) (.fork 11471 (.fork 11468 (.fork 11467 (.fork 11466 (.one 11466
    Outputs.chunk11466) (.one 11467 Outputs.chunk11467)) (.one 11468 Outputs.chunk11468)) (.fork 11470 (.fork 11469
    (.one 11469 Outputs.chunk11469) (.one 11470 Outputs.chunk11470)) (.one 11471 Outputs.chunk11471))) (.fork 11474
    (.fork 11473 (.fork 11472 (.one 11472 Outputs.chunk11472) (.one 11473 Outputs.chunk11473)) (.one 11474
    Outputs.chunk11474)) (.fork 11475 (.one 11475 Outputs.chunk11475) (.one 11476 Outputs.chunk11476))))))))
  cstart := ChunkTree.get (.fork 88 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 88 CopyStarts.chunk00088))
    (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 109 CopyStarts.chunk00109)))
  copy := ChunkTree.get (.fork 398 (.fork 394 (.fork 392 (.fork 391 (.one 391 Copies.chunk00391) (.one 392
    Copies.chunk00392)) (.fork 393 (.one 393 Copies.chunk00393) (.one 394 Copies.chunk00394))) (.fork 396 (.fork 395
    (.one 395 Copies.chunk00395) (.one 396 Copies.chunk00396)) (.fork 397 (.one 397 Copies.chunk00397) (.one 398
    Copies.chunk00398)))) (.fork 676 (.fork 674 (.fork 399 (.one 399 Copies.chunk00399) (.one 674 Copies.chunk00674))
    (.fork 675 (.one 675 Copies.chunk00675) (.one 676 Copies.chunk00676))) (.fork 794 (.fork 793 (.one 793
    Copies.chunk00793) (.one 794 Copies.chunk00794)) (.one 795 Copies.chunk00795))))
  label := ChunkTree.get (.one 37 Labels.chunk00037)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 222208 to 222215. -/
theorem rows000 : run test 222208 8 = true := by decide +kernel
/-- Rows 222216 to 222223. -/
theorem rows001 : run test 222216 8 = true := by decide +kernel
/-- Rows 222224 to 222231. -/
theorem rows002 : run test 222224 8 = true := by decide +kernel
/-- Rows 222232 to 222239. -/
theorem rows003 : run test 222232 8 = true := by decide +kernel
/-- Rows 222240 to 222247. -/
theorem rows004 : run test 222240 8 = true := by decide +kernel
/-- Rows 222248 to 222255. -/
theorem rows005 : run test 222248 8 = true := by decide +kernel
/-- Rows 222256 to 222263. -/
theorem rows006 : run test 222256 8 = true := by decide +kernel
/-- Rows 222264 to 222271. -/
theorem rows007 : run test 222264 8 = true := by decide +kernel
/-- Rows 222272 to 222279. -/
theorem rows008 : run test 222272 8 = true := by decide +kernel
/-- Rows 222280 to 222287. -/
theorem rows009 : run test 222280 8 = true := by decide +kernel
/-- Rows 222288 to 222295. -/
theorem rows010 : run test 222288 8 = true := by decide +kernel
/-- Rows 222296 to 222303. -/
theorem rows011 : run test 222296 8 = true := by decide +kernel
/-- Rows 222304 to 222311. -/
theorem rows012 : run test 222304 8 = true := by decide +kernel
/-- Rows 222312 to 222319. -/
theorem rows013 : run test 222312 8 = true := by decide +kernel
/-- Rows 222320 to 222327. -/
theorem rows014 : run test 222320 8 = true := by decide +kernel
/-- Rows 222328 to 222335. -/
theorem rows015 : run test 222328 8 = true := by decide +kernel
/-- Rows 222336 to 222343. -/
theorem rows016 : run test 222336 8 = true := by decide +kernel
/-- Rows 222344 to 222351. -/
theorem rows017 : run test 222344 8 = true := by decide +kernel
/-- Rows 222352 to 222359. -/
theorem rows018 : run test 222352 8 = true := by decide +kernel
/-- Rows 222360 to 222367. -/
theorem rows019 : run test 222360 8 = true := by decide +kernel
/-- Rows 222368 to 222375. -/
theorem rows020 : run test 222368 8 = true := by decide +kernel
/-- Rows 222376 to 222383. -/
theorem rows021 : run test 222376 8 = true := by decide +kernel
/-- Rows 222384 to 222391. -/
theorem rows022 : run test 222384 8 = true := by decide +kernel
/-- Rows 222392 to 222399. -/
theorem rows023 : run test 222392 8 = true := by decide +kernel
/-- Rows 222400 to 222407. -/
theorem rows024 : run test 222400 8 = true := by decide +kernel
/-- Rows 222408 to 222415. -/
theorem rows025 : run test 222408 8 = true := by decide +kernel
/-- Rows 222416 to 222423. -/
theorem rows026 : run test 222416 8 = true := by decide +kernel
/-- Rows 222424 to 222431. -/
theorem rows027 : run test 222424 8 = true := by decide +kernel
/-- Rows 222432 to 222439. -/
theorem rows028 : run test 222432 8 = true := by decide +kernel
/-- Rows 222440 to 222447. -/
theorem rows029 : run test 222440 8 = true := by decide +kernel
/-- Rows 222448 to 222455. -/
theorem rows030 : run test 222448 8 = true := by decide +kernel
/-- Rows 222456 to 222463. -/
theorem rows031 : run test 222456 8 = true := by decide +kernel
/-- Rows 222464 to 222471. -/
theorem rows032 : run test 222464 8 = true := by decide +kernel
/-- Rows 222472 to 222479. -/
theorem rows033 : run test 222472 8 = true := by decide +kernel
/-- Rows 222480 to 222487. -/
theorem rows034 : run test 222480 8 = true := by decide +kernel
/-- Rows 222488 to 222495. -/
theorem rows035 : run test 222488 8 = true := by decide +kernel
/-- Rows 222496 to 222503. -/
theorem rows036 : run test 222496 8 = true := by decide +kernel
/-- Rows 222504 to 222511. -/
theorem rows037 : run test 222504 8 = true := by decide +kernel
/-- Rows 222512 to 222519. -/
theorem rows038 : run test 222512 8 = true := by decide +kernel
/-- Rows 222520 to 222527. -/
theorem rows039 : run test 222520 8 = true := by decide +kernel
/-- Rows 222528 to 222535. -/
theorem rows040 : run test 222528 8 = true := by decide +kernel
/-- Rows 222536 to 222543. -/
theorem rows041 : run test 222536 8 = true := by decide +kernel
/-- Rows 222544 to 222551. -/
theorem rows042 : run test 222544 8 = true := by decide +kernel
/-- Rows 222552 to 222559. -/
theorem rows043 : run test 222552 8 = true := by decide +kernel
/-- Rows 222560 to 222567. -/
theorem rows044 : run test 222560 8 = true := by decide +kernel
/-- Rows 222568 to 222575. -/
theorem rows045 : run test 222568 8 = true := by decide +kernel
/-- Rows 222576 to 222583. -/
theorem rows046 : run test 222576 8 = true := by decide +kernel
/-- Rows 222584 to 222591. -/
theorem rows047 : run test 222584 8 = true := by decide +kernel
/-- Rows 222592 to 222599. -/
theorem rows048 : run test 222592 8 = true := by decide +kernel
/-- Rows 222600 to 222607. -/
theorem rows049 : run test 222600 8 = true := by decide +kernel
/-- Rows 222608 to 222615. -/
theorem rows050 : run test 222608 8 = true := by decide +kernel
/-- Rows 222616 to 222623. -/
theorem rows051 : run test 222616 8 = true := by decide +kernel
/-- Rows 222624 to 222631. -/
theorem rows052 : run test 222624 8 = true := by decide +kernel
/-- Rows 222632 to 222639. -/
theorem rows053 : run test 222632 8 = true := by decide +kernel
/-- Rows 222640 to 222647. -/
theorem rows054 : run test 222640 8 = true := by decide +kernel
/-- Rows 222648 to 222655. -/
theorem rows055 : run test 222648 8 = true := by decide +kernel
/-- Rows 222656 to 222663. -/
theorem rows056 : run test 222656 8 = true := by decide +kernel
/-- Rows 222664 to 222671. -/
theorem rows057 : run test 222664 8 = true := by decide +kernel
/-- Rows 222672 to 222679. -/
theorem rows058 : run test 222672 8 = true := by decide +kernel
/-- Rows 222680 to 222687. -/
theorem rows059 : run test 222680 8 = true := by decide +kernel
/-- Rows 222688 to 222695. -/
theorem rows060 : run test 222688 8 = true := by decide +kernel
/-- Rows 222696 to 222703. -/
theorem rows061 : run test 222696 8 = true := by decide +kernel
/-- Rows 222704 to 222711. -/
theorem rows062 : run test 222704 8 = true := by decide +kernel
/-- Rows 222712 to 222719. -/
theorem rows063 : run test 222712 8 = true := by decide +kernel
/-- Rows 222720 to 222727. -/
theorem rows064 : run test 222720 8 = true := by decide +kernel
/-- Rows 222728 to 222735. -/
theorem rows065 : run test 222728 8 = true := by decide +kernel
/-- Rows 222736 to 222743. -/
theorem rows066 : run test 222736 8 = true := by decide +kernel
/-- Rows 222744 to 222751. -/
theorem rows067 : run test 222744 8 = true := by decide +kernel
/-- Rows 222752 to 222759. -/
theorem rows068 : run test 222752 8 = true := by decide +kernel
/-- Rows 222760 to 222767. -/
theorem rows069 : run test 222760 8 = true := by decide +kernel
/-- Rows 222768 to 222775. -/
theorem rows070 : run test 222768 8 = true := by decide +kernel
/-- Rows 222776 to 222783. -/
theorem rows071 : run test 222776 8 = true := by decide +kernel
/-- Rows 222784 to 222791. -/
theorem rows072 : run test 222784 8 = true := by decide +kernel
/-- Rows 222792 to 222799. -/
theorem rows073 : run test 222792 8 = true := by decide +kernel
/-- Rows 222800 to 222807. -/
theorem rows074 : run test 222800 8 = true := by decide +kernel
/-- Rows 222808 to 222815. -/
theorem rows075 : run test 222808 8 = true := by decide +kernel
/-- Rows 222816 to 222823. -/
theorem rows076 : run test 222816 8 = true := by decide +kernel
/-- Rows 222824 to 222831. -/
theorem rows077 : run test 222824 8 = true := by decide +kernel
/-- Rows 222832 to 222839. -/
theorem rows078 : run test 222832 8 = true := by decide +kernel
/-- Rows 222840 to 222847. -/
theorem rows079 : run test 222840 8 = true := by decide +kernel
/-- Rows 222848 to 222855. -/
theorem rows080 : run test 222848 8 = true := by decide +kernel
/-- Rows 222856 to 222863. -/
theorem rows081 : run test 222856 8 = true := by decide +kernel
/-- Rows 222864 to 222871. -/
theorem rows082 : run test 222864 8 = true := by decide +kernel
/-- Rows 222872 to 222879. -/
theorem rows083 : run test 222872 8 = true := by decide +kernel
/-- Rows 222880 to 222887. -/
theorem rows084 : run test 222880 8 = true := by decide +kernel
/-- Rows 222888 to 222895. -/
theorem rows085 : run test 222888 8 = true := by decide +kernel
/-- Rows 222896 to 222903. -/
theorem rows086 : run test 222896 8 = true := by decide +kernel
/-- Rows 222904 to 222911. -/
theorem rows087 : run test 222904 8 = true := by decide +kernel
/-- Rows 222912 to 222919. -/
theorem rows088 : run test 222912 8 = true := by decide +kernel
/-- Rows 222920 to 222927. -/
theorem rows089 : run test 222920 8 = true := by decide +kernel
/-- Rows 222928 to 222935. -/
theorem rows090 : run test 222928 8 = true := by decide +kernel
/-- Rows 222936 to 222943. -/
theorem rows091 : run test 222936 8 = true := by decide +kernel
/-- Rows 222944 to 222951. -/
theorem rows092 : run test 222944 8 = true := by decide +kernel
/-- Rows 222952 to 222959. -/
theorem rows093 : run test 222952 8 = true := by decide +kernel
/-- Rows 222960 to 222967. -/
theorem rows094 : run test 222960 8 = true := by decide +kernel
/-- Rows 222968 to 222975. -/
theorem rows095 : run test 222968 8 = true := by decide +kernel
/-- Rows 222976 to 222983. -/
theorem rows096 : run test 222976 8 = true := by decide +kernel
/-- Rows 222984 to 222991. -/
theorem rows097 : run test 222984 8 = true := by decide +kernel
/-- Rows 222992 to 222999. -/
theorem rows098 : run test 222992 8 = true := by decide +kernel
/-- Rows 223000 to 223007. -/
theorem rows099 : run test 223000 8 = true := by decide +kernel
/-- Rows 223008 to 223015. -/
theorem rows100 : run test 223008 8 = true := by decide +kernel
/-- Rows 223016 to 223023. -/
theorem rows101 : run test 223016 8 = true := by decide +kernel
/-- Rows 223024 to 223031. -/
theorem rows102 : run test 223024 8 = true := by decide +kernel
/-- Rows 223032 to 223039. -/
theorem rows103 : run test 223032 8 = true := by decide +kernel
/-- Rows 223040 to 223047. -/
theorem rows104 : run test 223040 8 = true := by decide +kernel
/-- Rows 223048 to 223055. -/
theorem rows105 : run test 223048 8 = true := by decide +kernel
/-- Rows 223056 to 223063. -/
theorem rows106 : run test 223056 8 = true := by decide +kernel
/-- Rows 223064 to 223071. -/
theorem rows107 : run test 223064 8 = true := by decide +kernel
/-- Rows 223072 to 223079. -/
theorem rows108 : run test 223072 8 = true := by decide +kernel
/-- Rows 223080 to 223087. -/
theorem rows109 : run test 223080 8 = true := by decide +kernel
/-- Rows 223088 to 223095. -/
theorem rows110 : run test 223088 8 = true := by decide +kernel
/-- Rows 223096 to 223103. -/
theorem rows111 : run test 223096 8 = true := by decide +kernel
/-- Rows 223104 to 223111. -/
theorem rows112 : run test 223104 8 = true := by decide +kernel
/-- Rows 223112 to 223119. -/
theorem rows113 : run test 223112 8 = true := by decide +kernel
/-- Rows 223120 to 223127. -/
theorem rows114 : run test 223120 8 = true := by decide +kernel
/-- Rows 223128 to 223135. -/
theorem rows115 : run test 223128 8 = true := by decide +kernel
/-- Rows 223136 to 223143. -/
theorem rows116 : run test 223136 8 = true := by decide +kernel
/-- Rows 223144 to 223151. -/
theorem rows117 : run test 223144 8 = true := by decide +kernel
/-- Rows 223152 to 223159. -/
theorem rows118 : run test 223152 8 = true := by decide +kernel
/-- Rows 223160 to 223167. -/
theorem rows119 : run test 223160 8 = true := by decide +kernel
/-- Rows 223168 to 223175. -/
theorem rows120 : run test 223168 8 = true := by decide +kernel
/-- Rows 223176 to 223183. -/
theorem rows121 : run test 223176 8 = true := by decide +kernel
/-- Rows 223184 to 223191. -/
theorem rows122 : run test 223184 8 = true := by decide +kernel
/-- Rows 223192 to 223199. -/
theorem rows123 : run test 223192 8 = true := by decide +kernel
/-- Rows 223200 to 223207. -/
theorem rows124 : run test 223200 8 = true := by decide +kernel
/-- Rows 223208 to 223215. -/
theorem rows125 : run test 223208 8 = true := by decide +kernel
/-- Rows 223216 to 223223. -/
theorem rows126 : run test 223216 8 = true := by decide +kernel
/-- Rows 223224 to 223231. -/
theorem rows127 : run test 223224 8 = true := by decide +kernel

/-- Rows 222208 to 222335 pass. -/
theorem upto0016 : Upto test 222208 128 :=
  Upto.nil (p := test) (a := 222208) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 222208 to 222463 pass. -/
theorem upto0032 : Upto test 222208 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 222208 to 222591 pass. -/
theorem upto0048 : Upto test 222208 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 222208 to 222719 pass. -/
theorem upto0064 : Upto test 222208 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 222208 to 222847 pass. -/
theorem upto0080 : Upto test 222208 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 222208 to 222975 pass. -/
theorem upto0096 : Upto test 222208 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 222208 to 223103 pass. -/
theorem upto0112 : Upto test 222208 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 222208 to 223231 pass. -/
theorem rows : Upto test 222208 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part217
