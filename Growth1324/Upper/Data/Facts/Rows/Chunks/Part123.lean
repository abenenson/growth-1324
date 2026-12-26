import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part090

/-! Rows 125952 to 126975 of the row test, window 123 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part123` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part123
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[305,306,409,410,478,482,484,485,487,489,490,491,492,493,494,495],
    [123],[38,51,59,60,61,62],[3431,3432,3433,3434,3435,3436,3437,3438,3439,3440,3441,3442,3443,3444,3445,3446,3458,
    3459,3460,3461,5623,5624,5625,5626,5627,5628,5629,5630,5631,5632,5633,5634,5635,5636,5637,5638,5640,5641,5642,
    5643,6829,6831,6832,6833,6834,6835,6836,6837,6838,6839,6840,6841,6842,6843,6844,6847,6955,6963,6970,7020,7026,
    7033,7039,7045,7046,7047,7048,7049,7050,7051,7052,7053,7054,7055,7056,7057,7058,7059,7060,7061,7062,7063,7064,
    7065,7066,7067,7068,7069,7070,7071,7072,7073,7074,7075,7076,7077,7078,7079,7080,7081,7082,7083,7084,7085,7086,
    7087],[38,51,59,61,62],[321,322,477,553],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 485 (.fork 410 (.fork 306 (.fork 305 (.one 305 Edges.chunk00305) (.one 306
    Edges.chunk00306)) (.fork 409 (.one 409 Edges.chunk00409) (.one 410 Edges.chunk00410))) (.fork 482 (.fork 478
    (.one 478 Edges.chunk00478) (.one 482 Edges.chunk00482)) (.fork 484 (.one 484 Edges.chunk00484) (.one 485
    Edges.chunk00485)))) (.fork 491 (.fork 489 (.fork 487 (.one 487 Edges.chunk00487) (.one 489 Edges.chunk00489))
    (.fork 490 (.one 490 Edges.chunk00490) (.one 491 Edges.chunk00491))) (.fork 493 (.fork 492 (.one 492
    Edges.chunk00492) (.one 493 Edges.chunk00493)) (.fork 494 (.one 494 Edges.chunk00494) (.one 495
    Edges.chunk00495)))))
  gauge := ChunkTree.get (.one 123 Gauges.chunk00123)
  start := ChunkTree.get (.fork 59 (.fork 51 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 51
    OutputStarts.chunk00051)) (.one 59 OutputStarts.chunk00059)) (.fork 61 (.fork 60 (.one 60
    OutputStarts.chunk00060) (.one 61 OutputStarts.chunk00061)) (.one 62 OutputStarts.chunk00062)))
  out := ChunkTree.get (.fork 6842 (.fork 5629 (.fork 3444 (.fork 3437 (.fork 3434 (.fork 3432 (.fork 3431 (.one 3431
    Outputs.chunk03431) (.one 3432 Outputs.chunk03432)) (.fork 3433 (.one 3433 Outputs.chunk03433) (.one 3434
    Outputs.chunk03434))) (.fork 3436 (.fork 3435 (.one 3435 Outputs.chunk03435) (.one 3436 Outputs.chunk03436))
    (.one 3437 Outputs.chunk03437))) (.fork 3441 (.fork 3439 (.fork 3438 (.one 3438 Outputs.chunk03438) (.one 3439
    Outputs.chunk03439)) (.fork 3440 (.one 3440 Outputs.chunk03440) (.one 3441 Outputs.chunk03441))) (.fork 3443
    (.fork 3442 (.one 3442 Outputs.chunk03442) (.one 3443 Outputs.chunk03443)) (.one 3444 Outputs.chunk03444))))
    (.fork 5623 (.fork 3459 (.fork 3446 (.fork 3445 (.one 3445 Outputs.chunk03445) (.one 3446 Outputs.chunk03446))
    (.fork 3458 (.one 3458 Outputs.chunk03458) (.one 3459 Outputs.chunk03459))) (.fork 3461 (.fork 3460 (.one 3460
    Outputs.chunk03460) (.one 3461 Outputs.chunk03461)) (.one 5623 Outputs.chunk05623))) (.fork 5626 (.fork 5625
    (.fork 5624 (.one 5624 Outputs.chunk05624) (.one 5625 Outputs.chunk05625)) (.one 5626 Outputs.chunk05626))
    (.fork 5628 (.fork 5627 (.one 5627 Outputs.chunk05627) (.one 5628 Outputs.chunk05628)) (.one 5629
    Outputs.chunk05629))))) (.fork 5643 (.fork 5636 (.fork 5633 (.fork 5631 (.fork 5630 (.one 5630
    Outputs.chunk05630) (.one 5631 Outputs.chunk05631)) (.fork 5632 (.one 5632 Outputs.chunk05632) (.one 5633
    Outputs.chunk05633))) (.fork 5635 (.fork 5634 (.one 5634 Outputs.chunk05634) (.one 5635 Outputs.chunk05635))
    (.one 5636 Outputs.chunk05636))) (.fork 5640 (.fork 5638 (.fork 5637 (.one 5637 Outputs.chunk05637) (.one 5638
    Outputs.chunk05638)) (.one 5640 Outputs.chunk05640)) (.fork 5642 (.fork 5641 (.one 5641 Outputs.chunk05641)
    (.one 5642 Outputs.chunk05642)) (.one 5643 Outputs.chunk05643)))) (.fork 6836 (.fork 6833 (.fork 6831 (.fork 6829
    (.one 6829 Outputs.chunk06829) (.one 6831 Outputs.chunk06831)) (.fork 6832 (.one 6832 Outputs.chunk06832)
    (.one 6833 Outputs.chunk06833))) (.fork 6835 (.fork 6834 (.one 6834 Outputs.chunk06834) (.one 6835
    Outputs.chunk06835)) (.one 6836 Outputs.chunk06836))) (.fork 6839 (.fork 6838 (.fork 6837 (.one 6837
    Outputs.chunk06837) (.one 6838 Outputs.chunk06838)) (.one 6839 Outputs.chunk06839)) (.fork 6841 (.fork 6840
    (.one 6840 Outputs.chunk06840) (.one 6841 Outputs.chunk06841)) (.one 6842 Outputs.chunk06842)))))) (.fork 7061
    (.fork 7048 (.fork 7020 (.fork 6955 (.fork 6844 (.fork 6843 (.one 6843 Outputs.chunk06843) (.one 6844
    Outputs.chunk06844)) (.fork 6847 (.one 6847 Outputs.chunk06847) (.one 6955 Outputs.chunk06955))) (.fork 6970
    (.fork 6963 (.one 6963 Outputs.chunk06963) (.one 6970 Outputs.chunk06970)) (.one 7020 Outputs.chunk07020)))
    (.fork 7045 (.fork 7033 (.fork 7026 (.one 7026 Outputs.chunk07026) (.one 7033 Outputs.chunk07033)) (.fork 7039
    (.one 7039 Outputs.chunk07039) (.one 7045 Outputs.chunk07045))) (.fork 7047 (.fork 7046 (.one 7046
    Outputs.chunk07046) (.one 7047 Outputs.chunk07047)) (.one 7048 Outputs.chunk07048)))) (.fork 7055 (.fork 7052
    (.fork 7050 (.fork 7049 (.one 7049 Outputs.chunk07049) (.one 7050 Outputs.chunk07050)) (.fork 7051 (.one 7051
    Outputs.chunk07051) (.one 7052 Outputs.chunk07052))) (.fork 7054 (.fork 7053 (.one 7053 Outputs.chunk07053)
    (.one 7054 Outputs.chunk07054)) (.one 7055 Outputs.chunk07055))) (.fork 7058 (.fork 7057 (.fork 7056 (.one 7056
    Outputs.chunk07056) (.one 7057 Outputs.chunk07057)) (.one 7058 Outputs.chunk07058)) (.fork 7060 (.fork 7059
    (.one 7059 Outputs.chunk07059) (.one 7060 Outputs.chunk07060)) (.one 7061 Outputs.chunk07061))))) (.fork 7074
    (.fork 7068 (.fork 7065 (.fork 7063 (.fork 7062 (.one 7062 Outputs.chunk07062) (.one 7063 Outputs.chunk07063))
    (.fork 7064 (.one 7064 Outputs.chunk07064) (.one 7065 Outputs.chunk07065))) (.fork 7067 (.fork 7066 (.one 7066
    Outputs.chunk07066) (.one 7067 Outputs.chunk07067)) (.one 7068 Outputs.chunk07068))) (.fork 7071 (.fork 7070
    (.fork 7069 (.one 7069 Outputs.chunk07069) (.one 7070 Outputs.chunk07070)) (.one 7071 Outputs.chunk07071))
    (.fork 7073 (.fork 7072 (.one 7072 Outputs.chunk07072) (.one 7073 Outputs.chunk07073)) (.one 7074
    Outputs.chunk07074)))) (.fork 7081 (.fork 7078 (.fork 7076 (.fork 7075 (.one 7075 Outputs.chunk07075) (.one 7076
    Outputs.chunk07076)) (.fork 7077 (.one 7077 Outputs.chunk07077) (.one 7078 Outputs.chunk07078))) (.fork 7080
    (.fork 7079 (.one 7079 Outputs.chunk07079) (.one 7080 Outputs.chunk07080)) (.one 7081 Outputs.chunk07081)))
    (.fork 7084 (.fork 7083 (.fork 7082 (.one 7082 Outputs.chunk07082) (.one 7083 Outputs.chunk07083)) (.one 7084
    Outputs.chunk07084)) (.fork 7086 (.fork 7085 (.one 7085 Outputs.chunk07085) (.one 7086 Outputs.chunk07086))
    (.one 7087 Outputs.chunk07087)))))))
  cstart := ChunkTree.get (.fork 59 (.fork 51 (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 51
    CopyStarts.chunk00051)) (.one 59 CopyStarts.chunk00059)) (.fork 61 (.one 61 CopyStarts.chunk00061) (.one 62
    CopyStarts.chunk00062)))
  copy := ChunkTree.get (.fork 322 (.fork 321 (.one 321 Copies.chunk00321) (.one 322 Copies.chunk00322)) (.fork 477
    (.one 477 Copies.chunk00477) (.one 553 Copies.chunk00553)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 125952 to 125959. -/
theorem rows000 : run test 125952 8 = true := by decide +kernel
/-- Rows 125960 to 125967. -/
theorem rows001 : run test 125960 8 = true := by decide +kernel
/-- Rows 125968 to 125975. -/
theorem rows002 : run test 125968 8 = true := by decide +kernel
/-- Rows 125976 to 125983. -/
theorem rows003 : run test 125976 8 = true := by decide +kernel
/-- Rows 125984 to 125991. -/
theorem rows004 : run test 125984 8 = true := by decide +kernel
/-- Rows 125992 to 125999. -/
theorem rows005 : run test 125992 8 = true := by decide +kernel
/-- Rows 126000 to 126007. -/
theorem rows006 : run test 126000 8 = true := by decide +kernel
/-- Rows 126008 to 126015. -/
theorem rows007 : run test 126008 8 = true := by decide +kernel
/-- Rows 126016 to 126023. -/
theorem rows008 : run test 126016 8 = true := by decide +kernel
/-- Rows 126024 to 126031. -/
theorem rows009 : run test 126024 8 = true := by decide +kernel
/-- Rows 126032 to 126039. -/
theorem rows010 : run test 126032 8 = true := by decide +kernel
/-- Rows 126040 to 126047. -/
theorem rows011 : run test 126040 8 = true := by decide +kernel
/-- Rows 126048 to 126055. -/
theorem rows012 : run test 126048 8 = true := by decide +kernel
/-- Rows 126056 to 126063. -/
theorem rows013 : run test 126056 8 = true := by decide +kernel
/-- Rows 126064 to 126071. -/
theorem rows014 : run test 126064 8 = true := by decide +kernel
/-- Rows 126072 to 126079. -/
theorem rows015 : run test 126072 8 = true := by decide +kernel
/-- Rows 126080 to 126087. -/
theorem rows016 : run test 126080 8 = true := by decide +kernel
/-- Rows 126088 to 126095. -/
theorem rows017 : run test 126088 8 = true := by decide +kernel
/-- Rows 126096 to 126103. -/
theorem rows018 : run test 126096 8 = true := by decide +kernel
/-- Rows 126104 to 126111. -/
theorem rows019 : run test 126104 8 = true := by decide +kernel
/-- Rows 126112 to 126119. -/
theorem rows020 : run test 126112 8 = true := by decide +kernel
/-- Rows 126120 to 126127. -/
theorem rows021 : run test 126120 8 = true := by decide +kernel
/-- Rows 126128 to 126135. -/
theorem rows022 : run test 126128 8 = true := by decide +kernel
/-- Rows 126136 to 126143. -/
theorem rows023 : run test 126136 8 = true := by decide +kernel
/-- Rows 126144 to 126151. -/
theorem rows024 : run test 126144 8 = true := by decide +kernel
/-- Rows 126152 to 126159. -/
theorem rows025 : run test 126152 8 = true := by decide +kernel
/-- Rows 126160 to 126167. -/
theorem rows026 : run test 126160 8 = true := by decide +kernel
/-- Rows 126168 to 126175. -/
theorem rows027 : run test 126168 8 = true := by decide +kernel
/-- Rows 126176 to 126183. -/
theorem rows028 : run test 126176 8 = true := by decide +kernel
/-- Rows 126184 to 126191. -/
theorem rows029 : run test 126184 8 = true := by decide +kernel
/-- Rows 126192 to 126199. -/
theorem rows030 : run test 126192 8 = true := by decide +kernel
/-- Rows 126200 to 126207. -/
theorem rows031 : run test 126200 8 = true := by decide +kernel
/-- Rows 126208 to 126215. -/
theorem rows032 : run test 126208 8 = true := by decide +kernel
/-- Rows 126216 to 126223. -/
theorem rows033 : run test 126216 8 = true := by decide +kernel
/-- Rows 126224 to 126231. -/
theorem rows034 : run test 126224 8 = true := by decide +kernel
/-- Rows 126232 to 126239. -/
theorem rows035 : run test 126232 8 = true := by decide +kernel
/-- Rows 126240 to 126247. -/
theorem rows036 : run test 126240 8 = true := by decide +kernel
/-- Rows 126248 to 126255. -/
theorem rows037 : run test 126248 8 = true := by decide +kernel
/-- Rows 126256 to 126263. -/
theorem rows038 : run test 126256 8 = true := by decide +kernel
/-- Rows 126264 to 126271. -/
theorem rows039 : run test 126264 8 = true := by decide +kernel
/-- Rows 126272 to 126279. -/
theorem rows040 : run test 126272 8 = true := by decide +kernel
/-- Rows 126280 to 126287. -/
theorem rows041 : run test 126280 8 = true := by decide +kernel
/-- Rows 126288 to 126295. -/
theorem rows042 : run test 126288 8 = true := by decide +kernel
/-- Rows 126296 to 126303. -/
theorem rows043 : run test 126296 8 = true := by decide +kernel
/-- Rows 126304 to 126311. -/
theorem rows044 : run test 126304 8 = true := by decide +kernel
/-- Rows 126312 to 126319. -/
theorem rows045 : run test 126312 8 = true := by decide +kernel
/-- Rows 126320 to 126327. -/
theorem rows046 : run test 126320 8 = true := by decide +kernel
/-- Rows 126328 to 126335. -/
theorem rows047 : run test 126328 8 = true := by decide +kernel
/-- Rows 126336 to 126343. -/
theorem rows048 : run test 126336 8 = true := by decide +kernel
/-- Rows 126344 to 126351. -/
theorem rows049 : run test 126344 8 = true := by decide +kernel
/-- Rows 126352 to 126359. -/
theorem rows050 : run test 126352 8 = true := by decide +kernel
/-- Rows 126360 to 126367. -/
theorem rows051 : run test 126360 8 = true := by decide +kernel
/-- Rows 126368 to 126375. -/
theorem rows052 : run test 126368 8 = true := by decide +kernel
/-- Rows 126376 to 126383. -/
theorem rows053 : run test 126376 8 = true := by decide +kernel
/-- Rows 126384 to 126391. -/
theorem rows054 : run test 126384 8 = true := by decide +kernel
/-- Rows 126392 to 126399. -/
theorem rows055 : run test 126392 8 = true := by decide +kernel
/-- Rows 126400 to 126407. -/
theorem rows056 : run test 126400 8 = true := by decide +kernel
/-- Rows 126408 to 126415. -/
theorem rows057 : run test 126408 8 = true := by decide +kernel
/-- Rows 126416 to 126423. -/
theorem rows058 : run test 126416 8 = true := by decide +kernel
/-- Rows 126424 to 126431. -/
theorem rows059 : run test 126424 8 = true := by decide +kernel
/-- Rows 126432 to 126439. -/
theorem rows060 : run test 126432 8 = true := by decide +kernel
/-- Rows 126440 to 126447. -/
theorem rows061 : run test 126440 8 = true := by decide +kernel
/-- Rows 126448 to 126455. -/
theorem rows062 : run test 126448 8 = true := by decide +kernel
/-- Rows 126456 to 126463. -/
theorem rows063 : run test 126456 8 = true := by decide +kernel
/-- Rows 126464 to 126471. -/
theorem rows064 : run test 126464 8 = true := by decide +kernel
/-- Rows 126472 to 126479. -/
theorem rows065 : run test 126472 8 = true := by decide +kernel
/-- Rows 126480 to 126487. -/
theorem rows066 : run test 126480 8 = true := by decide +kernel
/-- Rows 126488 to 126495. -/
theorem rows067 : run test 126488 8 = true := by decide +kernel
/-- Rows 126496 to 126503. -/
theorem rows068 : run test 126496 8 = true := by decide +kernel
/-- Rows 126504 to 126511. -/
theorem rows069 : run test 126504 8 = true := by decide +kernel
/-- Rows 126512 to 126519. -/
theorem rows070 : run test 126512 8 = true := by decide +kernel
/-- Rows 126520 to 126527. -/
theorem rows071 : run test 126520 8 = true := by decide +kernel
/-- Rows 126528 to 126535. -/
theorem rows072 : run test 126528 8 = true := by decide +kernel
/-- Rows 126536 to 126543. -/
theorem rows073 : run test 126536 8 = true := by decide +kernel
/-- Rows 126544 to 126551. -/
theorem rows074 : run test 126544 8 = true := by decide +kernel
/-- Rows 126552 to 126559. -/
theorem rows075 : run test 126552 8 = true := by decide +kernel
/-- Rows 126560 to 126567. -/
theorem rows076 : run test 126560 8 = true := by decide +kernel
/-- Rows 126568 to 126575. -/
theorem rows077 : run test 126568 8 = true := by decide +kernel
/-- Rows 126576 to 126583. -/
theorem rows078 : run test 126576 8 = true := by decide +kernel
/-- Rows 126584 to 126591. -/
theorem rows079 : run test 126584 8 = true := by decide +kernel
/-- Rows 126592 to 126599. -/
theorem rows080 : run test 126592 8 = true := by decide +kernel
/-- Rows 126600 to 126607. -/
theorem rows081 : run test 126600 8 = true := by decide +kernel
/-- Rows 126608 to 126615. -/
theorem rows082 : run test 126608 8 = true := by decide +kernel
/-- Rows 126616 to 126623. -/
theorem rows083 : run test 126616 8 = true := by decide +kernel
/-- Rows 126624 to 126631. -/
theorem rows084 : run test 126624 8 = true := by decide +kernel
/-- Rows 126632 to 126639. -/
theorem rows085 : run test 126632 8 = true := by decide +kernel
/-- Rows 126640 to 126647. -/
theorem rows086 : run test 126640 8 = true := by decide +kernel
/-- Rows 126648 to 126655. -/
theorem rows087 : run test 126648 8 = true := by decide +kernel
/-- Rows 126656 to 126663. -/
theorem rows088 : run test 126656 8 = true := by decide +kernel
/-- Rows 126664 to 126671. -/
theorem rows089 : run test 126664 8 = true := by decide +kernel
/-- Rows 126672 to 126679. -/
theorem rows090 : run test 126672 8 = true := by decide +kernel
/-- Rows 126680 to 126687. -/
theorem rows091 : run test 126680 8 = true := by decide +kernel
/-- Rows 126688 to 126695. -/
theorem rows092 : run test 126688 8 = true := by decide +kernel
/-- Rows 126696 to 126703. -/
theorem rows093 : run test 126696 8 = true := by decide +kernel
/-- Rows 126704 to 126711. -/
theorem rows094 : run test 126704 8 = true := by decide +kernel
/-- Rows 126712 to 126719. -/
theorem rows095 : run test 126712 8 = true := by decide +kernel
/-- Rows 126720 to 126727. -/
theorem rows096 : run test 126720 8 = true := by decide +kernel
/-- Rows 126728 to 126735. -/
theorem rows097 : run test 126728 8 = true := by decide +kernel
/-- Rows 126736 to 126743. -/
theorem rows098 : run test 126736 8 = true := by decide +kernel
/-- Rows 126744 to 126751. -/
theorem rows099 : run test 126744 8 = true := by decide +kernel
/-- Rows 126752 to 126759. -/
theorem rows100 : run test 126752 8 = true := by decide +kernel
/-- Rows 126760 to 126767. -/
theorem rows101 : run test 126760 8 = true := by decide +kernel
/-- Rows 126768 to 126775. -/
theorem rows102 : run test 126768 8 = true := by decide +kernel
/-- Rows 126776 to 126783. -/
theorem rows103 : run test 126776 8 = true := by decide +kernel
/-- Rows 126784 to 126791. -/
theorem rows104 : run test 126784 8 = true := by decide +kernel
/-- Rows 126792 to 126799. -/
theorem rows105 : run test 126792 8 = true := by decide +kernel
/-- Rows 126800 to 126807. -/
theorem rows106 : run test 126800 8 = true := by decide +kernel
/-- Rows 126808 to 126815. -/
theorem rows107 : run test 126808 8 = true := by decide +kernel
/-- Rows 126816 to 126823. -/
theorem rows108 : run test 126816 8 = true := by decide +kernel
/-- Rows 126824 to 126831. -/
theorem rows109 : run test 126824 8 = true := by decide +kernel
/-- Rows 126832 to 126839. -/
theorem rows110 : run test 126832 8 = true := by decide +kernel
/-- Rows 126840 to 126847. -/
theorem rows111 : run test 126840 8 = true := by decide +kernel
/-- Rows 126848 to 126855. -/
theorem rows112 : run test 126848 8 = true := by decide +kernel
/-- Rows 126856 to 126863. -/
theorem rows113 : run test 126856 8 = true := by decide +kernel
/-- Rows 126864 to 126871. -/
theorem rows114 : run test 126864 8 = true := by decide +kernel
/-- Rows 126872 to 126879. -/
theorem rows115 : run test 126872 8 = true := by decide +kernel
/-- Rows 126880 to 126887. -/
theorem rows116 : run test 126880 8 = true := by decide +kernel
/-- Rows 126888 to 126895. -/
theorem rows117 : run test 126888 8 = true := by decide +kernel
/-- Rows 126896 to 126903. -/
theorem rows118 : run test 126896 8 = true := by decide +kernel
/-- Rows 126904 to 126911. -/
theorem rows119 : run test 126904 8 = true := by decide +kernel
/-- Rows 126912 to 126919. -/
theorem rows120 : run test 126912 8 = true := by decide +kernel
/-- Rows 126920 to 126927. -/
theorem rows121 : run test 126920 8 = true := by decide +kernel
/-- Rows 126928 to 126935. -/
theorem rows122 : run test 126928 8 = true := by decide +kernel
/-- Rows 126936 to 126943. -/
theorem rows123 : run test 126936 8 = true := by decide +kernel
/-- Rows 126944 to 126951. -/
theorem rows124 : run test 126944 8 = true := by decide +kernel
/-- Rows 126952 to 126959. -/
theorem rows125 : run test 126952 8 = true := by decide +kernel
/-- Rows 126960 to 126967. -/
theorem rows126 : run test 126960 8 = true := by decide +kernel
/-- Rows 126968 to 126975. -/
theorem rows127 : run test 126968 8 = true := by decide +kernel

/-- Rows 125952 to 126079 pass. -/
theorem upto0016 : Upto test 125952 128 :=
  Upto.nil (p := test) (a := 125952) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 125952 to 126207 pass. -/
theorem upto0032 : Upto test 125952 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 125952 to 126335 pass. -/
theorem upto0048 : Upto test 125952 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 125952 to 126463 pass. -/
theorem upto0064 : Upto test 125952 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 125952 to 126591 pass. -/
theorem upto0080 : Upto test 125952 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 125952 to 126719 pass. -/
theorem upto0096 : Upto test 125952 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 125952 to 126847 pass. -/
theorem upto0112 : Upto test 125952 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 125952 to 126975 pass. -/
theorem rows : Upto test 125952 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part123
