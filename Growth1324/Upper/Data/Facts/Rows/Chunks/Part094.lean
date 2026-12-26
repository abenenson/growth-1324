import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part057
import Growth1324.Upper.Data.Rows.Outputs.Part058
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066

/-! Rows 96256 to 97279 of the row test, window 94 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part094` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part094
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[346,347,348,349,350,363,364,368,375,376,377,378,379],[94],[43,45,46,
    47],[4490,4491,4492,4493,4494,4495,4496,4497,4498,4499,4500,4501,4502,4503,4504,4505,4506,4507,4508,4509,4510,
    4511,4512,4513,4514,4515,4516,4517,4518,4519,4520,4521,4522,4523,4524,4525,4526,4527,4528,4529,4530,4531,4532,
    4533,4534,4535,4536,4537,4538,4539,4540,4541,4542,4543,4544,4545,4546,4547,4548,4549,4550,4551,4552,4553,4554,
    4555,4556,4557,4558,4559,4560,4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,4572,4573,4574,4575,4576,
    4577,4578,4579,4580,4581,4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592,4593,4594,4595,4596,4597,4598,
    4599,4600,4601,4602,4603,4604,4605,4606,4607,4608,4609,4610,4611,4612,4613,4614,4615,4616,4617,4618,4943,4944,
    4945,4946,4947,4948,4949,4950,4951,4952,4953,4954,4955,4956,4957,4958,4959,5072,5079,5163,5164,5165,5166,5167,
    5168,5169,5170,5171,5172,5173,5174,5175,5176,5177,5178,5179,5180,5181],[47],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 364 (.fork 349 (.fork 347 (.fork 346 (.one 346 Edges.chunk00346) (.one 347
    Edges.chunk00347)) (.fork 348 (.one 348 Edges.chunk00348) (.one 349 Edges.chunk00349))) (.fork 363 (.fork 350
    (.one 350 Edges.chunk00350) (.one 363 Edges.chunk00363)) (.one 364 Edges.chunk00364))) (.fork 376 (.fork 375
    (.fork 368 (.one 368 Edges.chunk00368) (.one 375 Edges.chunk00375)) (.one 376 Edges.chunk00376)) (.fork 378
    (.fork 377 (.one 377 Edges.chunk00377) (.one 378 Edges.chunk00378)) (.one 379 Edges.chunk00379))))
  gauge := ChunkTree.get (.one 94 Gauges.chunk00094)
  start := ChunkTree.get (.fork 45 (.fork 43 (.one 43 OutputStarts.chunk00043) (.one 45 OutputStarts.chunk00045))
    (.fork 46 (.one 46 OutputStarts.chunk00046) (.one 47 OutputStarts.chunk00047)))
  out := ChunkTree.get (.fork 4573 (.fork 4531 (.fork 4510 (.fork 4500 (.fork 4495 (.fork 4492 (.fork 4491
    (.fork 4490 (.one 4490 Outputs.chunk04490) (.one 4491 Outputs.chunk04491)) (.one 4492 Outputs.chunk04492))
    (.fork 4494 (.fork 4493 (.one 4493 Outputs.chunk04493) (.one 4494 Outputs.chunk04494)) (.one 4495
    Outputs.chunk04495))) (.fork 4498 (.fork 4497 (.fork 4496 (.one 4496 Outputs.chunk04496) (.one 4497
    Outputs.chunk04497)) (.one 4498 Outputs.chunk04498)) (.fork 4499 (.one 4499 Outputs.chunk04499) (.one 4500
    Outputs.chunk04500)))) (.fork 4505 (.fork 4503 (.fork 4502 (.fork 4501 (.one 4501 Outputs.chunk04501) (.one 4502
    Outputs.chunk04502)) (.one 4503 Outputs.chunk04503)) (.fork 4504 (.one 4504 Outputs.chunk04504) (.one 4505
    Outputs.chunk04505))) (.fork 4508 (.fork 4507 (.fork 4506 (.one 4506 Outputs.chunk04506) (.one 4507
    Outputs.chunk04507)) (.one 4508 Outputs.chunk04508)) (.fork 4509 (.one 4509 Outputs.chunk04509) (.one 4510
    Outputs.chunk04510))))) (.fork 4521 (.fork 4516 (.fork 4513 (.fork 4512 (.fork 4511 (.one 4511
    Outputs.chunk04511) (.one 4512 Outputs.chunk04512)) (.one 4513 Outputs.chunk04513)) (.fork 4515 (.fork 4514
    (.one 4514 Outputs.chunk04514) (.one 4515 Outputs.chunk04515)) (.one 4516 Outputs.chunk04516))) (.fork 4519
    (.fork 4518 (.fork 4517 (.one 4517 Outputs.chunk04517) (.one 4518 Outputs.chunk04518)) (.one 4519
    Outputs.chunk04519)) (.fork 4520 (.one 4520 Outputs.chunk04520) (.one 4521 Outputs.chunk04521)))) (.fork 4526
    (.fork 4524 (.fork 4523 (.fork 4522 (.one 4522 Outputs.chunk04522) (.one 4523 Outputs.chunk04523)) (.one 4524
    Outputs.chunk04524)) (.fork 4525 (.one 4525 Outputs.chunk04525) (.one 4526 Outputs.chunk04526))) (.fork 4529
    (.fork 4528 (.fork 4527 (.one 4527 Outputs.chunk04527) (.one 4528 Outputs.chunk04528)) (.one 4529
    Outputs.chunk04529)) (.fork 4530 (.one 4530 Outputs.chunk04530) (.one 4531 Outputs.chunk04531)))))) (.fork 4552
    (.fork 4542 (.fork 4537 (.fork 4534 (.fork 4533 (.fork 4532 (.one 4532 Outputs.chunk04532) (.one 4533
    Outputs.chunk04533)) (.one 4534 Outputs.chunk04534)) (.fork 4536 (.fork 4535 (.one 4535 Outputs.chunk04535)
    (.one 4536 Outputs.chunk04536)) (.one 4537 Outputs.chunk04537))) (.fork 4540 (.fork 4539 (.fork 4538 (.one 4538
    Outputs.chunk04538) (.one 4539 Outputs.chunk04539)) (.one 4540 Outputs.chunk04540)) (.fork 4541 (.one 4541
    Outputs.chunk04541) (.one 4542 Outputs.chunk04542)))) (.fork 4547 (.fork 4545 (.fork 4544 (.fork 4543 (.one 4543
    Outputs.chunk04543) (.one 4544 Outputs.chunk04544)) (.one 4545 Outputs.chunk04545)) (.fork 4546 (.one 4546
    Outputs.chunk04546) (.one 4547 Outputs.chunk04547))) (.fork 4550 (.fork 4549 (.fork 4548 (.one 4548
    Outputs.chunk04548) (.one 4549 Outputs.chunk04549)) (.one 4550 Outputs.chunk04550)) (.fork 4551 (.one 4551
    Outputs.chunk04551) (.one 4552 Outputs.chunk04552))))) (.fork 4563 (.fork 4558 (.fork 4555 (.fork 4554
    (.fork 4553 (.one 4553 Outputs.chunk04553) (.one 4554 Outputs.chunk04554)) (.one 4555 Outputs.chunk04555))
    (.fork 4557 (.fork 4556 (.one 4556 Outputs.chunk04556) (.one 4557 Outputs.chunk04557)) (.one 4558
    Outputs.chunk04558))) (.fork 4561 (.fork 4560 (.fork 4559 (.one 4559 Outputs.chunk04559) (.one 4560
    Outputs.chunk04560)) (.one 4561 Outputs.chunk04561)) (.fork 4562 (.one 4562 Outputs.chunk04562) (.one 4563
    Outputs.chunk04563)))) (.fork 4568 (.fork 4566 (.fork 4565 (.fork 4564 (.one 4564 Outputs.chunk04564) (.one 4565
    Outputs.chunk04565)) (.one 4566 Outputs.chunk04566)) (.fork 4567 (.one 4567 Outputs.chunk04567) (.one 4568
    Outputs.chunk04568))) (.fork 4571 (.fork 4570 (.fork 4569 (.one 4569 Outputs.chunk04569) (.one 4570
    Outputs.chunk04570)) (.one 4571 Outputs.chunk04571)) (.fork 4572 (.one 4572 Outputs.chunk04572) (.one 4573
    Outputs.chunk04573))))))) (.fork 4615 (.fork 4594 (.fork 4584 (.fork 4579 (.fork 4576 (.fork 4575 (.fork 4574
    (.one 4574 Outputs.chunk04574) (.one 4575 Outputs.chunk04575)) (.one 4576 Outputs.chunk04576)) (.fork 4578
    (.fork 4577 (.one 4577 Outputs.chunk04577) (.one 4578 Outputs.chunk04578)) (.one 4579 Outputs.chunk04579)))
    (.fork 4582 (.fork 4581 (.fork 4580 (.one 4580 Outputs.chunk04580) (.one 4581 Outputs.chunk04581)) (.one 4582
    Outputs.chunk04582)) (.fork 4583 (.one 4583 Outputs.chunk04583) (.one 4584 Outputs.chunk04584)))) (.fork 4589
    (.fork 4587 (.fork 4586 (.fork 4585 (.one 4585 Outputs.chunk04585) (.one 4586 Outputs.chunk04586)) (.one 4587
    Outputs.chunk04587)) (.fork 4588 (.one 4588 Outputs.chunk04588) (.one 4589 Outputs.chunk04589))) (.fork 4592
    (.fork 4591 (.fork 4590 (.one 4590 Outputs.chunk04590) (.one 4591 Outputs.chunk04591)) (.one 4592
    Outputs.chunk04592)) (.fork 4593 (.one 4593 Outputs.chunk04593) (.one 4594 Outputs.chunk04594))))) (.fork 4605
    (.fork 4600 (.fork 4597 (.fork 4596 (.fork 4595 (.one 4595 Outputs.chunk04595) (.one 4596 Outputs.chunk04596))
    (.one 4597 Outputs.chunk04597)) (.fork 4599 (.fork 4598 (.one 4598 Outputs.chunk04598) (.one 4599
    Outputs.chunk04599)) (.one 4600 Outputs.chunk04600))) (.fork 4603 (.fork 4602 (.fork 4601 (.one 4601
    Outputs.chunk04601) (.one 4602 Outputs.chunk04602)) (.one 4603 Outputs.chunk04603)) (.fork 4604 (.one 4604
    Outputs.chunk04604) (.one 4605 Outputs.chunk04605)))) (.fork 4610 (.fork 4608 (.fork 4607 (.fork 4606 (.one 4606
    Outputs.chunk04606) (.one 4607 Outputs.chunk04607)) (.one 4608 Outputs.chunk04608)) (.fork 4609 (.one 4609
    Outputs.chunk04609) (.one 4610 Outputs.chunk04610))) (.fork 4613 (.fork 4612 (.fork 4611 (.one 4611
    Outputs.chunk04611) (.one 4612 Outputs.chunk04612)) (.one 4613 Outputs.chunk04613)) (.fork 4614 (.one 4614
    Outputs.chunk04614) (.one 4615 Outputs.chunk04615)))))) (.fork 5072 (.fork 4950 (.fork 4945 (.fork 4618
    (.fork 4617 (.fork 4616 (.one 4616 Outputs.chunk04616) (.one 4617 Outputs.chunk04617)) (.one 4618
    Outputs.chunk04618)) (.fork 4944 (.fork 4943 (.one 4943 Outputs.chunk04943) (.one 4944 Outputs.chunk04944))
    (.one 4945 Outputs.chunk04945))) (.fork 4948 (.fork 4947 (.fork 4946 (.one 4946 Outputs.chunk04946) (.one 4947
    Outputs.chunk04947)) (.one 4948 Outputs.chunk04948)) (.fork 4949 (.one 4949 Outputs.chunk04949) (.one 4950
    Outputs.chunk04950)))) (.fork 4955 (.fork 4953 (.fork 4952 (.fork 4951 (.one 4951 Outputs.chunk04951) (.one 4952
    Outputs.chunk04952)) (.one 4953 Outputs.chunk04953)) (.fork 4954 (.one 4954 Outputs.chunk04954) (.one 4955
    Outputs.chunk04955))) (.fork 4958 (.fork 4957 (.fork 4956 (.one 4956 Outputs.chunk04956) (.one 4957
    Outputs.chunk04957)) (.one 4958 Outputs.chunk04958)) (.fork 4959 (.one 4959 Outputs.chunk04959) (.one 5072
    Outputs.chunk05072))))) (.fork 5171 (.fork 5166 (.fork 5164 (.fork 5163 (.fork 5079 (.one 5079
    Outputs.chunk05079) (.one 5163 Outputs.chunk05163)) (.one 5164 Outputs.chunk05164)) (.fork 5165 (.one 5165
    Outputs.chunk05165) (.one 5166 Outputs.chunk05166))) (.fork 5169 (.fork 5168 (.fork 5167 (.one 5167
    Outputs.chunk05167) (.one 5168 Outputs.chunk05168)) (.one 5169 Outputs.chunk05169)) (.fork 5170 (.one 5170
    Outputs.chunk05170) (.one 5171 Outputs.chunk05171)))) (.fork 5176 (.fork 5174 (.fork 5173 (.fork 5172 (.one 5172
    Outputs.chunk05172) (.one 5173 Outputs.chunk05173)) (.one 5174 Outputs.chunk05174)) (.fork 5175 (.one 5175
    Outputs.chunk05175) (.one 5176 Outputs.chunk05176))) (.fork 5179 (.fork 5178 (.fork 5177 (.one 5177
    Outputs.chunk05177) (.one 5178 Outputs.chunk05178)) (.one 5179 Outputs.chunk05179)) (.fork 5180 (.one 5180
    Outputs.chunk05180) (.one 5181 Outputs.chunk05181))))))))
  cstart := ChunkTree.get (.one 47 CopyStarts.chunk00047)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 96256 to 96263. -/
theorem rows000 : run test 96256 8 = true := by decide +kernel
/-- Rows 96264 to 96271. -/
theorem rows001 : run test 96264 8 = true := by decide +kernel
/-- Rows 96272 to 96279. -/
theorem rows002 : run test 96272 8 = true := by decide +kernel
/-- Rows 96280 to 96287. -/
theorem rows003 : run test 96280 8 = true := by decide +kernel
/-- Rows 96288 to 96295. -/
theorem rows004 : run test 96288 8 = true := by decide +kernel
/-- Rows 96296 to 96303. -/
theorem rows005 : run test 96296 8 = true := by decide +kernel
/-- Rows 96304 to 96311. -/
theorem rows006 : run test 96304 8 = true := by decide +kernel
/-- Rows 96312 to 96319. -/
theorem rows007 : run test 96312 8 = true := by decide +kernel
/-- Rows 96320 to 96327. -/
theorem rows008 : run test 96320 8 = true := by decide +kernel
/-- Rows 96328 to 96335. -/
theorem rows009 : run test 96328 8 = true := by decide +kernel
/-- Rows 96336 to 96343. -/
theorem rows010 : run test 96336 8 = true := by decide +kernel
/-- Rows 96344 to 96351. -/
theorem rows011 : run test 96344 8 = true := by decide +kernel
/-- Rows 96352 to 96359. -/
theorem rows012 : run test 96352 8 = true := by decide +kernel
/-- Rows 96360 to 96367. -/
theorem rows013 : run test 96360 8 = true := by decide +kernel
/-- Rows 96368 to 96375. -/
theorem rows014 : run test 96368 8 = true := by decide +kernel
/-- Rows 96376 to 96383. -/
theorem rows015 : run test 96376 8 = true := by decide +kernel
/-- Rows 96384 to 96391. -/
theorem rows016 : run test 96384 8 = true := by decide +kernel
/-- Rows 96392 to 96399. -/
theorem rows017 : run test 96392 8 = true := by decide +kernel
/-- Rows 96400 to 96407. -/
theorem rows018 : run test 96400 8 = true := by decide +kernel
/-- Rows 96408 to 96415. -/
theorem rows019 : run test 96408 8 = true := by decide +kernel
/-- Rows 96416 to 96423. -/
theorem rows020 : run test 96416 8 = true := by decide +kernel
/-- Rows 96424 to 96431. -/
theorem rows021 : run test 96424 8 = true := by decide +kernel
/-- Rows 96432 to 96439. -/
theorem rows022 : run test 96432 8 = true := by decide +kernel
/-- Rows 96440 to 96447. -/
theorem rows023 : run test 96440 8 = true := by decide +kernel
/-- Rows 96448 to 96455. -/
theorem rows024 : run test 96448 8 = true := by decide +kernel
/-- Rows 96456 to 96463. -/
theorem rows025 : run test 96456 8 = true := by decide +kernel
/-- Rows 96464 to 96471. -/
theorem rows026 : run test 96464 8 = true := by decide +kernel
/-- Rows 96472 to 96479. -/
theorem rows027 : run test 96472 8 = true := by decide +kernel
/-- Rows 96480 to 96487. -/
theorem rows028 : run test 96480 8 = true := by decide +kernel
/-- Rows 96488 to 96495. -/
theorem rows029 : run test 96488 8 = true := by decide +kernel
/-- Rows 96496 to 96503. -/
theorem rows030 : run test 96496 8 = true := by decide +kernel
/-- Rows 96504 to 96511. -/
theorem rows031 : run test 96504 8 = true := by decide +kernel
/-- Rows 96512 to 96519. -/
theorem rows032 : run test 96512 8 = true := by decide +kernel
/-- Rows 96520 to 96527. -/
theorem rows033 : run test 96520 8 = true := by decide +kernel
/-- Rows 96528 to 96535. -/
theorem rows034 : run test 96528 8 = true := by decide +kernel
/-- Rows 96536 to 96543. -/
theorem rows035 : run test 96536 8 = true := by decide +kernel
/-- Rows 96544 to 96551. -/
theorem rows036 : run test 96544 8 = true := by decide +kernel
/-- Rows 96552 to 96559. -/
theorem rows037 : run test 96552 8 = true := by decide +kernel
/-- Rows 96560 to 96567. -/
theorem rows038 : run test 96560 8 = true := by decide +kernel
/-- Rows 96568 to 96575. -/
theorem rows039 : run test 96568 8 = true := by decide +kernel
/-- Rows 96576 to 96583. -/
theorem rows040 : run test 96576 8 = true := by decide +kernel
/-- Rows 96584 to 96591. -/
theorem rows041 : run test 96584 8 = true := by decide +kernel
/-- Rows 96592 to 96599. -/
theorem rows042 : run test 96592 8 = true := by decide +kernel
/-- Rows 96600 to 96607. -/
theorem rows043 : run test 96600 8 = true := by decide +kernel
/-- Rows 96608 to 96615. -/
theorem rows044 : run test 96608 8 = true := by decide +kernel
/-- Rows 96616 to 96623. -/
theorem rows045 : run test 96616 8 = true := by decide +kernel
/-- Rows 96624 to 96631. -/
theorem rows046 : run test 96624 8 = true := by decide +kernel
/-- Rows 96632 to 96639. -/
theorem rows047 : run test 96632 8 = true := by decide +kernel
/-- Rows 96640 to 96647. -/
theorem rows048 : run test 96640 8 = true := by decide +kernel
/-- Rows 96648 to 96655. -/
theorem rows049 : run test 96648 8 = true := by decide +kernel
/-- Rows 96656 to 96663. -/
theorem rows050 : run test 96656 8 = true := by decide +kernel
/-- Rows 96664 to 96671. -/
theorem rows051 : run test 96664 8 = true := by decide +kernel
/-- Rows 96672 to 96679. -/
theorem rows052 : run test 96672 8 = true := by decide +kernel
/-- Rows 96680 to 96687. -/
theorem rows053 : run test 96680 8 = true := by decide +kernel
/-- Rows 96688 to 96695. -/
theorem rows054 : run test 96688 8 = true := by decide +kernel
/-- Rows 96696 to 96703. -/
theorem rows055 : run test 96696 8 = true := by decide +kernel
/-- Rows 96704 to 96711. -/
theorem rows056 : run test 96704 8 = true := by decide +kernel
/-- Rows 96712 to 96719. -/
theorem rows057 : run test 96712 8 = true := by decide +kernel
/-- Rows 96720 to 96727. -/
theorem rows058 : run test 96720 8 = true := by decide +kernel
/-- Rows 96728 to 96735. -/
theorem rows059 : run test 96728 8 = true := by decide +kernel
/-- Rows 96736 to 96743. -/
theorem rows060 : run test 96736 8 = true := by decide +kernel
/-- Rows 96744 to 96751. -/
theorem rows061 : run test 96744 8 = true := by decide +kernel
/-- Rows 96752 to 96759. -/
theorem rows062 : run test 96752 8 = true := by decide +kernel
/-- Rows 96760 to 96767. -/
theorem rows063 : run test 96760 8 = true := by decide +kernel
/-- Rows 96768 to 96775. -/
theorem rows064 : run test 96768 8 = true := by decide +kernel
/-- Rows 96776 to 96783. -/
theorem rows065 : run test 96776 8 = true := by decide +kernel
/-- Rows 96784 to 96791. -/
theorem rows066 : run test 96784 8 = true := by decide +kernel
/-- Rows 96792 to 96799. -/
theorem rows067 : run test 96792 8 = true := by decide +kernel
/-- Rows 96800 to 96807. -/
theorem rows068 : run test 96800 8 = true := by decide +kernel
/-- Rows 96808 to 96815. -/
theorem rows069 : run test 96808 8 = true := by decide +kernel
/-- Rows 96816 to 96823. -/
theorem rows070 : run test 96816 8 = true := by decide +kernel
/-- Rows 96824 to 96831. -/
theorem rows071 : run test 96824 8 = true := by decide +kernel
/-- Rows 96832 to 96839. -/
theorem rows072 : run test 96832 8 = true := by decide +kernel
/-- Rows 96840 to 96847. -/
theorem rows073 : run test 96840 8 = true := by decide +kernel
/-- Rows 96848 to 96855. -/
theorem rows074 : run test 96848 8 = true := by decide +kernel
/-- Rows 96856 to 96863. -/
theorem rows075 : run test 96856 8 = true := by decide +kernel
/-- Rows 96864 to 96871. -/
theorem rows076 : run test 96864 8 = true := by decide +kernel
/-- Rows 96872 to 96879. -/
theorem rows077 : run test 96872 8 = true := by decide +kernel
/-- Rows 96880 to 96887. -/
theorem rows078 : run test 96880 8 = true := by decide +kernel
/-- Rows 96888 to 96895. -/
theorem rows079 : run test 96888 8 = true := by decide +kernel
/-- Rows 96896 to 96903. -/
theorem rows080 : run test 96896 8 = true := by decide +kernel
/-- Rows 96904 to 96911. -/
theorem rows081 : run test 96904 8 = true := by decide +kernel
/-- Rows 96912 to 96919. -/
theorem rows082 : run test 96912 8 = true := by decide +kernel
/-- Rows 96920 to 96927. -/
theorem rows083 : run test 96920 8 = true := by decide +kernel
/-- Rows 96928 to 96935. -/
theorem rows084 : run test 96928 8 = true := by decide +kernel
/-- Rows 96936 to 96943. -/
theorem rows085 : run test 96936 8 = true := by decide +kernel
/-- Rows 96944 to 96951. -/
theorem rows086 : run test 96944 8 = true := by decide +kernel
/-- Rows 96952 to 96959. -/
theorem rows087 : run test 96952 8 = true := by decide +kernel
/-- Rows 96960 to 96967. -/
theorem rows088 : run test 96960 8 = true := by decide +kernel
/-- Rows 96968 to 96975. -/
theorem rows089 : run test 96968 8 = true := by decide +kernel
/-- Rows 96976 to 96983. -/
theorem rows090 : run test 96976 8 = true := by decide +kernel
/-- Rows 96984 to 96991. -/
theorem rows091 : run test 96984 8 = true := by decide +kernel
/-- Rows 96992 to 96999. -/
theorem rows092 : run test 96992 8 = true := by decide +kernel
/-- Rows 97000 to 97007. -/
theorem rows093 : run test 97000 8 = true := by decide +kernel
/-- Rows 97008 to 97015. -/
theorem rows094 : run test 97008 8 = true := by decide +kernel
/-- Rows 97016 to 97023. -/
theorem rows095 : run test 97016 8 = true := by decide +kernel
/-- Rows 97024 to 97031. -/
theorem rows096 : run test 97024 8 = true := by decide +kernel
/-- Rows 97032 to 97039. -/
theorem rows097 : run test 97032 8 = true := by decide +kernel
/-- Rows 97040 to 97047. -/
theorem rows098 : run test 97040 8 = true := by decide +kernel
/-- Rows 97048 to 97055. -/
theorem rows099 : run test 97048 8 = true := by decide +kernel
/-- Rows 97056 to 97063. -/
theorem rows100 : run test 97056 8 = true := by decide +kernel
/-- Rows 97064 to 97071. -/
theorem rows101 : run test 97064 8 = true := by decide +kernel
/-- Rows 97072 to 97079. -/
theorem rows102 : run test 97072 8 = true := by decide +kernel
/-- Rows 97080 to 97087. -/
theorem rows103 : run test 97080 8 = true := by decide +kernel
/-- Rows 97088 to 97095. -/
theorem rows104 : run test 97088 8 = true := by decide +kernel
/-- Rows 97096 to 97103. -/
theorem rows105 : run test 97096 8 = true := by decide +kernel
/-- Rows 97104 to 97111. -/
theorem rows106 : run test 97104 8 = true := by decide +kernel
/-- Rows 97112 to 97119. -/
theorem rows107 : run test 97112 8 = true := by decide +kernel
/-- Rows 97120 to 97127. -/
theorem rows108 : run test 97120 8 = true := by decide +kernel
/-- Rows 97128 to 97135. -/
theorem rows109 : run test 97128 8 = true := by decide +kernel
/-- Rows 97136 to 97143. -/
theorem rows110 : run test 97136 8 = true := by decide +kernel
/-- Rows 97144 to 97151. -/
theorem rows111 : run test 97144 8 = true := by decide +kernel
/-- Rows 97152 to 97159. -/
theorem rows112 : run test 97152 8 = true := by decide +kernel
/-- Rows 97160 to 97167. -/
theorem rows113 : run test 97160 8 = true := by decide +kernel
/-- Rows 97168 to 97175. -/
theorem rows114 : run test 97168 8 = true := by decide +kernel
/-- Rows 97176 to 97183. -/
theorem rows115 : run test 97176 8 = true := by decide +kernel
/-- Rows 97184 to 97191. -/
theorem rows116 : run test 97184 8 = true := by decide +kernel
/-- Rows 97192 to 97199. -/
theorem rows117 : run test 97192 8 = true := by decide +kernel
/-- Rows 97200 to 97207. -/
theorem rows118 : run test 97200 8 = true := by decide +kernel
/-- Rows 97208 to 97215. -/
theorem rows119 : run test 97208 8 = true := by decide +kernel
/-- Rows 97216 to 97223. -/
theorem rows120 : run test 97216 8 = true := by decide +kernel
/-- Rows 97224 to 97231. -/
theorem rows121 : run test 97224 8 = true := by decide +kernel
/-- Rows 97232 to 97239. -/
theorem rows122 : run test 97232 8 = true := by decide +kernel
/-- Rows 97240 to 97247. -/
theorem rows123 : run test 97240 8 = true := by decide +kernel
/-- Rows 97248 to 97255. -/
theorem rows124 : run test 97248 8 = true := by decide +kernel
/-- Rows 97256 to 97263. -/
theorem rows125 : run test 97256 8 = true := by decide +kernel
/-- Rows 97264 to 97271. -/
theorem rows126 : run test 97264 8 = true := by decide +kernel
/-- Rows 97272 to 97279. -/
theorem rows127 : run test 97272 8 = true := by decide +kernel

/-- Rows 96256 to 96383 pass. -/
theorem upto0016 : Upto test 96256 128 :=
  Upto.nil (p := test) (a := 96256) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 96256 to 96511 pass. -/
theorem upto0032 : Upto test 96256 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 96256 to 96639 pass. -/
theorem upto0048 : Upto test 96256 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 96256 to 96767 pass. -/
theorem upto0064 : Upto test 96256 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 96256 to 96895 pass. -/
theorem upto0080 : Upto test 96256 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 96256 to 97023 pass. -/
theorem upto0096 : Upto test 96256 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 96256 to 97151 pass. -/
theorem upto0112 : Upto test 96256 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 96256 to 97279 pass. -/
theorem rows : Upto test 96256 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part094
