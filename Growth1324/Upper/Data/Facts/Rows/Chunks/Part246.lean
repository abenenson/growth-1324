import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part159

/-! Rows 251904 to 252927 of the row test, window 246 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part246` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part246
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[476,478,498,767,768,769,776,912,914,921,982,983,984,985,986,987],
    [246],[59,62,95,96,97,114,115,122,123],[6785,6786,6787,6788,6789,6790,6791,6792,6793,6794,6847,6848,6849,6850,
    6851,6852,6853,6854,7129,7130,10394,10395,10396,10397,10398,10399,10400,10401,10402,10409,10410,10411,10412,10413,
    10414,10415,10416,10464,10465,10466,11861,11864,11865,11866,11867,11868,11875,11877,11878,11879,11880,11881,11882,
    11930,12442,12443,12444,12445,12446,12447,12448,12449,12450,12451,12452,12453,12454,12455,12456,12457,12458,12459,
    12460,12461,12462,12463,12464,12465,12466,12467,12468,12469,12470,12471,12472,12473,12474,12475,12476,12477],[59,
    62,96,97,114,115,123],[552,553,557,558,737,738,739,813,814,816],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 912 (.fork 767 (.fork 478 (.fork 476 (.one 476 Edges.chunk00476) (.one 478
    Edges.chunk00478)) (.fork 498 (.one 498 Edges.chunk00498) (.one 767 Edges.chunk00767))) (.fork 769 (.fork 768
    (.one 768 Edges.chunk00768) (.one 769 Edges.chunk00769)) (.fork 776 (.one 776 Edges.chunk00776) (.one 912
    Edges.chunk00912)))) (.fork 983 (.fork 921 (.fork 914 (.one 914 Edges.chunk00914) (.one 921 Edges.chunk00921))
    (.fork 982 (.one 982 Edges.chunk00982) (.one 983 Edges.chunk00983))) (.fork 985 (.fork 984 (.one 984
    Edges.chunk00984) (.one 985 Edges.chunk00985)) (.fork 986 (.one 986 Edges.chunk00986) (.one 987
    Edges.chunk00987)))))
  gauge := ChunkTree.get (.one 246 Gauges.chunk00246)
  start := ChunkTree.get (.fork 97 (.fork 95 (.fork 62 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 62
    OutputStarts.chunk00062)) (.one 95 OutputStarts.chunk00095)) (.fork 96 (.one 96 OutputStarts.chunk00096) (.one 97
    OutputStarts.chunk00097))) (.fork 115 (.fork 114 (.one 114 OutputStarts.chunk00114) (.one 115
    OutputStarts.chunk00115)) (.fork 122 (.one 122 OutputStarts.chunk00122) (.one 123 OutputStarts.chunk00123))))
  out := ChunkTree.get (.fork 11867 (.fork 10396 (.fork 6848 (.fork 6790 (.fork 6787 (.fork 6786 (.fork 6785
    (.one 6785 Outputs.chunk06785) (.one 6786 Outputs.chunk06786)) (.one 6787 Outputs.chunk06787)) (.fork 6789
    (.fork 6788 (.one 6788 Outputs.chunk06788) (.one 6789 Outputs.chunk06789)) (.one 6790 Outputs.chunk06790)))
    (.fork 6793 (.fork 6792 (.fork 6791 (.one 6791 Outputs.chunk06791) (.one 6792 Outputs.chunk06792)) (.one 6793
    Outputs.chunk06793)) (.fork 6847 (.fork 6794 (.one 6794 Outputs.chunk06794) (.one 6847 Outputs.chunk06847))
    (.one 6848 Outputs.chunk06848)))) (.fork 6854 (.fork 6851 (.fork 6850 (.fork 6849 (.one 6849 Outputs.chunk06849)
    (.one 6850 Outputs.chunk06850)) (.one 6851 Outputs.chunk06851)) (.fork 6853 (.fork 6852 (.one 6852
    Outputs.chunk06852) (.one 6853 Outputs.chunk06853)) (.one 6854 Outputs.chunk06854))) (.fork 10394 (.fork 7130
    (.fork 7129 (.one 7129 Outputs.chunk07129) (.one 7130 Outputs.chunk07130)) (.one 10394 Outputs.chunk10394))
    (.fork 10395 (.one 10395 Outputs.chunk10395) (.one 10396 Outputs.chunk10396))))) (.fork 10413 (.fork 10402
    (.fork 10399 (.fork 10398 (.fork 10397 (.one 10397 Outputs.chunk10397) (.one 10398 Outputs.chunk10398))
    (.one 10399 Outputs.chunk10399)) (.fork 10401 (.fork 10400 (.one 10400 Outputs.chunk10400) (.one 10401
    Outputs.chunk10401)) (.one 10402 Outputs.chunk10402))) (.fork 10411 (.fork 10410 (.fork 10409 (.one 10409
    Outputs.chunk10409) (.one 10410 Outputs.chunk10410)) (.one 10411 Outputs.chunk10411)) (.fork 10412 (.one 10412
    Outputs.chunk10412) (.one 10413 Outputs.chunk10413)))) (.fork 10466 (.fork 10416 (.fork 10415 (.fork 10414
    (.one 10414 Outputs.chunk10414) (.one 10415 Outputs.chunk10415)) (.one 10416 Outputs.chunk10416)) (.fork 10465
    (.fork 10464 (.one 10464 Outputs.chunk10464) (.one 10465 Outputs.chunk10465)) (.one 10466 Outputs.chunk10466)))
    (.fork 11865 (.fork 11864 (.fork 11861 (.one 11861 Outputs.chunk11861) (.one 11864 Outputs.chunk11864))
    (.one 11865 Outputs.chunk11865)) (.fork 11866 (.one 11866 Outputs.chunk11866) (.one 11867
    Outputs.chunk11867)))))) (.fork 12455 (.fork 12444 (.fork 11880 (.fork 11877 (.fork 11875 (.fork 11868
    (.one 11868 Outputs.chunk11868) (.one 11875 Outputs.chunk11875)) (.one 11877 Outputs.chunk11877)) (.fork 11879
    (.fork 11878 (.one 11878 Outputs.chunk11878) (.one 11879 Outputs.chunk11879)) (.one 11880 Outputs.chunk11880)))
    (.fork 11930 (.fork 11882 (.fork 11881 (.one 11881 Outputs.chunk11881) (.one 11882 Outputs.chunk11882))
    (.one 11930 Outputs.chunk11930)) (.fork 12443 (.fork 12442 (.one 12442 Outputs.chunk12442) (.one 12443
    Outputs.chunk12443)) (.one 12444 Outputs.chunk12444)))) (.fork 12450 (.fork 12447 (.fork 12446 (.fork 12445
    (.one 12445 Outputs.chunk12445) (.one 12446 Outputs.chunk12446)) (.one 12447 Outputs.chunk12447)) (.fork 12449
    (.fork 12448 (.one 12448 Outputs.chunk12448) (.one 12449 Outputs.chunk12449)) (.one 12450 Outputs.chunk12450)))
    (.fork 12453 (.fork 12452 (.fork 12451 (.one 12451 Outputs.chunk12451) (.one 12452 Outputs.chunk12452))
    (.one 12453 Outputs.chunk12453)) (.fork 12454 (.one 12454 Outputs.chunk12454) (.one 12455 Outputs.chunk12455)))))
    (.fork 12466 (.fork 12461 (.fork 12458 (.fork 12457 (.fork 12456 (.one 12456 Outputs.chunk12456) (.one 12457
    Outputs.chunk12457)) (.one 12458 Outputs.chunk12458)) (.fork 12460 (.fork 12459 (.one 12459 Outputs.chunk12459)
    (.one 12460 Outputs.chunk12460)) (.one 12461 Outputs.chunk12461))) (.fork 12464 (.fork 12463 (.fork 12462
    (.one 12462 Outputs.chunk12462) (.one 12463 Outputs.chunk12463)) (.one 12464 Outputs.chunk12464)) (.fork 12465
    (.one 12465 Outputs.chunk12465) (.one 12466 Outputs.chunk12466)))) (.fork 12472 (.fork 12469 (.fork 12468
    (.fork 12467 (.one 12467 Outputs.chunk12467) (.one 12468 Outputs.chunk12468)) (.one 12469 Outputs.chunk12469))
    (.fork 12471 (.fork 12470 (.one 12470 Outputs.chunk12470) (.one 12471 Outputs.chunk12471)) (.one 12472
    Outputs.chunk12472))) (.fork 12475 (.fork 12474 (.fork 12473 (.one 12473 Outputs.chunk12473) (.one 12474
    Outputs.chunk12474)) (.one 12475 Outputs.chunk12475)) (.fork 12476 (.one 12476 Outputs.chunk12476) (.one 12477
    Outputs.chunk12477)))))))
  cstart := ChunkTree.get (.fork 97 (.fork 62 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 62
    CopyStarts.chunk00062)) (.fork 96 (.one 96 CopyStarts.chunk00096) (.one 97 CopyStarts.chunk00097))) (.fork 115
    (.fork 114 (.one 114 CopyStarts.chunk00114) (.one 115 CopyStarts.chunk00115)) (.one 123 CopyStarts.chunk00123)))
  copy := ChunkTree.get (.fork 737 (.fork 557 (.fork 553 (.fork 552 (.one 552 Copies.chunk00552) (.one 553
    Copies.chunk00553)) (.one 557 Copies.chunk00557)) (.fork 558 (.one 558 Copies.chunk00558) (.one 737
    Copies.chunk00737))) (.fork 813 (.fork 739 (.fork 738 (.one 738 Copies.chunk00738) (.one 739 Copies.chunk00739))
    (.one 813 Copies.chunk00813)) (.fork 814 (.one 814 Copies.chunk00814) (.one 816 Copies.chunk00816))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 251904 to 251911. -/
theorem rows000 : run test 251904 8 = true := by decide +kernel
/-- Rows 251912 to 251919. -/
theorem rows001 : run test 251912 8 = true := by decide +kernel
/-- Rows 251920 to 251927. -/
theorem rows002 : run test 251920 8 = true := by decide +kernel
/-- Rows 251928 to 251935. -/
theorem rows003 : run test 251928 8 = true := by decide +kernel
/-- Rows 251936 to 251943. -/
theorem rows004 : run test 251936 8 = true := by decide +kernel
/-- Rows 251944 to 251951. -/
theorem rows005 : run test 251944 8 = true := by decide +kernel
/-- Rows 251952 to 251959. -/
theorem rows006 : run test 251952 8 = true := by decide +kernel
/-- Rows 251960 to 251967. -/
theorem rows007 : run test 251960 8 = true := by decide +kernel
/-- Rows 251968 to 251975. -/
theorem rows008 : run test 251968 8 = true := by decide +kernel
/-- Rows 251976 to 251983. -/
theorem rows009 : run test 251976 8 = true := by decide +kernel
/-- Rows 251984 to 251991. -/
theorem rows010 : run test 251984 8 = true := by decide +kernel
/-- Rows 251992 to 251999. -/
theorem rows011 : run test 251992 8 = true := by decide +kernel
/-- Rows 252000 to 252007. -/
theorem rows012 : run test 252000 8 = true := by decide +kernel
/-- Rows 252008 to 252015. -/
theorem rows013 : run test 252008 8 = true := by decide +kernel
/-- Rows 252016 to 252023. -/
theorem rows014 : run test 252016 8 = true := by decide +kernel
/-- Rows 252024 to 252031. -/
theorem rows015 : run test 252024 8 = true := by decide +kernel
/-- Rows 252032 to 252039. -/
theorem rows016 : run test 252032 8 = true := by decide +kernel
/-- Rows 252040 to 252047. -/
theorem rows017 : run test 252040 8 = true := by decide +kernel
/-- Rows 252048 to 252055. -/
theorem rows018 : run test 252048 8 = true := by decide +kernel
/-- Rows 252056 to 252063. -/
theorem rows019 : run test 252056 8 = true := by decide +kernel
/-- Rows 252064 to 252071. -/
theorem rows020 : run test 252064 8 = true := by decide +kernel
/-- Rows 252072 to 252079. -/
theorem rows021 : run test 252072 8 = true := by decide +kernel
/-- Rows 252080 to 252087. -/
theorem rows022 : run test 252080 8 = true := by decide +kernel
/-- Rows 252088 to 252095. -/
theorem rows023 : run test 252088 8 = true := by decide +kernel
/-- Rows 252096 to 252103. -/
theorem rows024 : run test 252096 8 = true := by decide +kernel
/-- Rows 252104 to 252111. -/
theorem rows025 : run test 252104 8 = true := by decide +kernel
/-- Rows 252112 to 252119. -/
theorem rows026 : run test 252112 8 = true := by decide +kernel
/-- Rows 252120 to 252127. -/
theorem rows027 : run test 252120 8 = true := by decide +kernel
/-- Rows 252128 to 252135. -/
theorem rows028 : run test 252128 8 = true := by decide +kernel
/-- Rows 252136 to 252143. -/
theorem rows029 : run test 252136 8 = true := by decide +kernel
/-- Rows 252144 to 252151. -/
theorem rows030 : run test 252144 8 = true := by decide +kernel
/-- Rows 252152 to 252159. -/
theorem rows031 : run test 252152 8 = true := by decide +kernel
/-- Rows 252160 to 252167. -/
theorem rows032 : run test 252160 8 = true := by decide +kernel
/-- Rows 252168 to 252175. -/
theorem rows033 : run test 252168 8 = true := by decide +kernel
/-- Rows 252176 to 252183. -/
theorem rows034 : run test 252176 8 = true := by decide +kernel
/-- Rows 252184 to 252191. -/
theorem rows035 : run test 252184 8 = true := by decide +kernel
/-- Rows 252192 to 252199. -/
theorem rows036 : run test 252192 8 = true := by decide +kernel
/-- Rows 252200 to 252207. -/
theorem rows037 : run test 252200 8 = true := by decide +kernel
/-- Rows 252208 to 252215. -/
theorem rows038 : run test 252208 8 = true := by decide +kernel
/-- Rows 252216 to 252223. -/
theorem rows039 : run test 252216 8 = true := by decide +kernel
/-- Rows 252224 to 252231. -/
theorem rows040 : run test 252224 8 = true := by decide +kernel
/-- Rows 252232 to 252239. -/
theorem rows041 : run test 252232 8 = true := by decide +kernel
/-- Rows 252240 to 252247. -/
theorem rows042 : run test 252240 8 = true := by decide +kernel
/-- Rows 252248 to 252255. -/
theorem rows043 : run test 252248 8 = true := by decide +kernel
/-- Rows 252256 to 252263. -/
theorem rows044 : run test 252256 8 = true := by decide +kernel
/-- Rows 252264 to 252271. -/
theorem rows045 : run test 252264 8 = true := by decide +kernel
/-- Rows 252272 to 252279. -/
theorem rows046 : run test 252272 8 = true := by decide +kernel
/-- Rows 252280 to 252287. -/
theorem rows047 : run test 252280 8 = true := by decide +kernel
/-- Rows 252288 to 252295. -/
theorem rows048 : run test 252288 8 = true := by decide +kernel
/-- Rows 252296 to 252303. -/
theorem rows049 : run test 252296 8 = true := by decide +kernel
/-- Rows 252304 to 252311. -/
theorem rows050 : run test 252304 8 = true := by decide +kernel
/-- Rows 252312 to 252319. -/
theorem rows051 : run test 252312 8 = true := by decide +kernel
/-- Rows 252320 to 252327. -/
theorem rows052 : run test 252320 8 = true := by decide +kernel
/-- Rows 252328 to 252335. -/
theorem rows053 : run test 252328 8 = true := by decide +kernel
/-- Rows 252336 to 252343. -/
theorem rows054 : run test 252336 8 = true := by decide +kernel
/-- Rows 252344 to 252351. -/
theorem rows055 : run test 252344 8 = true := by decide +kernel
/-- Rows 252352 to 252359. -/
theorem rows056 : run test 252352 8 = true := by decide +kernel
/-- Rows 252360 to 252367. -/
theorem rows057 : run test 252360 8 = true := by decide +kernel
/-- Rows 252368 to 252375. -/
theorem rows058 : run test 252368 8 = true := by decide +kernel
/-- Rows 252376 to 252383. -/
theorem rows059 : run test 252376 8 = true := by decide +kernel
/-- Rows 252384 to 252391. -/
theorem rows060 : run test 252384 8 = true := by decide +kernel
/-- Rows 252392 to 252399. -/
theorem rows061 : run test 252392 8 = true := by decide +kernel
/-- Rows 252400 to 252407. -/
theorem rows062 : run test 252400 8 = true := by decide +kernel
/-- Rows 252408 to 252415. -/
theorem rows063 : run test 252408 8 = true := by decide +kernel
/-- Rows 252416 to 252423. -/
theorem rows064 : run test 252416 8 = true := by decide +kernel
/-- Rows 252424 to 252431. -/
theorem rows065 : run test 252424 8 = true := by decide +kernel
/-- Rows 252432 to 252439. -/
theorem rows066 : run test 252432 8 = true := by decide +kernel
/-- Rows 252440 to 252447. -/
theorem rows067 : run test 252440 8 = true := by decide +kernel
/-- Rows 252448 to 252455. -/
theorem rows068 : run test 252448 8 = true := by decide +kernel
/-- Rows 252456 to 252463. -/
theorem rows069 : run test 252456 8 = true := by decide +kernel
/-- Rows 252464 to 252471. -/
theorem rows070 : run test 252464 8 = true := by decide +kernel
/-- Rows 252472 to 252479. -/
theorem rows071 : run test 252472 8 = true := by decide +kernel
/-- Rows 252480 to 252487. -/
theorem rows072 : run test 252480 8 = true := by decide +kernel
/-- Rows 252488 to 252495. -/
theorem rows073 : run test 252488 8 = true := by decide +kernel
/-- Rows 252496 to 252503. -/
theorem rows074 : run test 252496 8 = true := by decide +kernel
/-- Rows 252504 to 252511. -/
theorem rows075 : run test 252504 8 = true := by decide +kernel
/-- Rows 252512 to 252519. -/
theorem rows076 : run test 252512 8 = true := by decide +kernel
/-- Rows 252520 to 252527. -/
theorem rows077 : run test 252520 8 = true := by decide +kernel
/-- Rows 252528 to 252535. -/
theorem rows078 : run test 252528 8 = true := by decide +kernel
/-- Rows 252536 to 252543. -/
theorem rows079 : run test 252536 8 = true := by decide +kernel
/-- Rows 252544 to 252551. -/
theorem rows080 : run test 252544 8 = true := by decide +kernel
/-- Rows 252552 to 252559. -/
theorem rows081 : run test 252552 8 = true := by decide +kernel
/-- Rows 252560 to 252567. -/
theorem rows082 : run test 252560 8 = true := by decide +kernel
/-- Rows 252568 to 252575. -/
theorem rows083 : run test 252568 8 = true := by decide +kernel
/-- Rows 252576 to 252583. -/
theorem rows084 : run test 252576 8 = true := by decide +kernel
/-- Rows 252584 to 252591. -/
theorem rows085 : run test 252584 8 = true := by decide +kernel
/-- Rows 252592 to 252599. -/
theorem rows086 : run test 252592 8 = true := by decide +kernel
/-- Rows 252600 to 252607. -/
theorem rows087 : run test 252600 8 = true := by decide +kernel
/-- Rows 252608 to 252615. -/
theorem rows088 : run test 252608 8 = true := by decide +kernel
/-- Rows 252616 to 252623. -/
theorem rows089 : run test 252616 8 = true := by decide +kernel
/-- Rows 252624 to 252631. -/
theorem rows090 : run test 252624 8 = true := by decide +kernel
/-- Rows 252632 to 252639. -/
theorem rows091 : run test 252632 8 = true := by decide +kernel
/-- Rows 252640 to 252647. -/
theorem rows092 : run test 252640 8 = true := by decide +kernel
/-- Rows 252648 to 252655. -/
theorem rows093 : run test 252648 8 = true := by decide +kernel
/-- Rows 252656 to 252663. -/
theorem rows094 : run test 252656 8 = true := by decide +kernel
/-- Rows 252664 to 252671. -/
theorem rows095 : run test 252664 8 = true := by decide +kernel
/-- Rows 252672 to 252679. -/
theorem rows096 : run test 252672 8 = true := by decide +kernel
/-- Rows 252680 to 252687. -/
theorem rows097 : run test 252680 8 = true := by decide +kernel
/-- Rows 252688 to 252695. -/
theorem rows098 : run test 252688 8 = true := by decide +kernel
/-- Rows 252696 to 252703. -/
theorem rows099 : run test 252696 8 = true := by decide +kernel
/-- Rows 252704 to 252711. -/
theorem rows100 : run test 252704 8 = true := by decide +kernel
/-- Rows 252712 to 252719. -/
theorem rows101 : run test 252712 8 = true := by decide +kernel
/-- Rows 252720 to 252727. -/
theorem rows102 : run test 252720 8 = true := by decide +kernel
/-- Rows 252728 to 252735. -/
theorem rows103 : run test 252728 8 = true := by decide +kernel
/-- Rows 252736 to 252743. -/
theorem rows104 : run test 252736 8 = true := by decide +kernel
/-- Rows 252744 to 252751. -/
theorem rows105 : run test 252744 8 = true := by decide +kernel
/-- Rows 252752 to 252759. -/
theorem rows106 : run test 252752 8 = true := by decide +kernel
/-- Rows 252760 to 252767. -/
theorem rows107 : run test 252760 8 = true := by decide +kernel
/-- Rows 252768 to 252775. -/
theorem rows108 : run test 252768 8 = true := by decide +kernel
/-- Rows 252776 to 252783. -/
theorem rows109 : run test 252776 8 = true := by decide +kernel
/-- Rows 252784 to 252791. -/
theorem rows110 : run test 252784 8 = true := by decide +kernel
/-- Rows 252792 to 252799. -/
theorem rows111 : run test 252792 8 = true := by decide +kernel
/-- Rows 252800 to 252807. -/
theorem rows112 : run test 252800 8 = true := by decide +kernel
/-- Rows 252808 to 252815. -/
theorem rows113 : run test 252808 8 = true := by decide +kernel
/-- Rows 252816 to 252823. -/
theorem rows114 : run test 252816 8 = true := by decide +kernel
/-- Rows 252824 to 252831. -/
theorem rows115 : run test 252824 8 = true := by decide +kernel
/-- Rows 252832 to 252839. -/
theorem rows116 : run test 252832 8 = true := by decide +kernel
/-- Rows 252840 to 252847. -/
theorem rows117 : run test 252840 8 = true := by decide +kernel
/-- Rows 252848 to 252855. -/
theorem rows118 : run test 252848 8 = true := by decide +kernel
/-- Rows 252856 to 252863. -/
theorem rows119 : run test 252856 8 = true := by decide +kernel
/-- Rows 252864 to 252871. -/
theorem rows120 : run test 252864 8 = true := by decide +kernel
/-- Rows 252872 to 252879. -/
theorem rows121 : run test 252872 8 = true := by decide +kernel
/-- Rows 252880 to 252887. -/
theorem rows122 : run test 252880 8 = true := by decide +kernel
/-- Rows 252888 to 252895. -/
theorem rows123 : run test 252888 8 = true := by decide +kernel
/-- Rows 252896 to 252903. -/
theorem rows124 : run test 252896 8 = true := by decide +kernel
/-- Rows 252904 to 252911. -/
theorem rows125 : run test 252904 8 = true := by decide +kernel
/-- Rows 252912 to 252919. -/
theorem rows126 : run test 252912 8 = true := by decide +kernel
/-- Rows 252920 to 252927. -/
theorem rows127 : run test 252920 8 = true := by decide +kernel

/-- Rows 251904 to 252031 pass. -/
theorem upto0016 : Upto test 251904 128 :=
  Upto.nil (p := test) (a := 251904) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 251904 to 252159 pass. -/
theorem upto0032 : Upto test 251904 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 251904 to 252287 pass. -/
theorem upto0048 : Upto test 251904 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 251904 to 252415 pass. -/
theorem upto0064 : Upto test 251904 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 251904 to 252543 pass. -/
theorem upto0080 : Upto test 251904 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 251904 to 252671 pass. -/
theorem upto0096 : Upto test 251904 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 251904 to 252799 pass. -/
theorem upto0112 : Upto test 251904 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 251904 to 252927 pass. -/
theorem rows : Upto test 251904 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part246
