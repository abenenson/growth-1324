import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part152

/-! Rows 233472 to 234495 of the row test, window 228 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part228` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part228
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[406,407,731,732,909,910,911,912,913,914,915],[228],[50,91,113,114],
    [5533,5534,5536,5537,5540,5541,5542,5543,5544,5545,5546,5547,5559,5560,5563,5564,5565,5566,5567,5568,9941,9943,
    9944,9945,9946,9947,9948,9949,9950,9951,9952,9953,9955,9956,9958,9959,9960,9961,9962,9963,11824,11825,11826,11827,
    11828,11829,11830,11844,11845,11846,11847,11848,11849,11850,11851,11852,11853,11854,11855,11856,11857,11858,11859,
    11860,11861,11862,11863,11864,11865,11866,11867,11868,11869,11870,11871,11872,11873,11874,11875,11876,11877,11878,
    11879,11880,11881,11882,11883,11884,11885,11886,11887,11888,11889,11890,11891,11892,11893,11894],[50,91,113,114],
    [468,469,470,471,472,473,474,699,700,701,810,813,814],[38],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 910 (.fork 731 (.fork 407 (.fork 406 (.one 406 Edges.chunk00406) (.one 407
    Edges.chunk00407)) (.one 731 Edges.chunk00731)) (.fork 909 (.fork 732 (.one 732 Edges.chunk00732) (.one 909
    Edges.chunk00909)) (.one 910 Edges.chunk00910))) (.fork 913 (.fork 912 (.fork 911 (.one 911 Edges.chunk00911)
    (.one 912 Edges.chunk00912)) (.one 913 Edges.chunk00913)) (.fork 914 (.one 914 Edges.chunk00914) (.one 915
    Edges.chunk00915))))
  gauge := ChunkTree.get (.one 228 Gauges.chunk00228)
  start := ChunkTree.get (.fork 91 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 91 OutputStarts.chunk00091))
    (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114 OutputStarts.chunk00114)))
  out := ChunkTree.get (.fork 11845 (.fork 9946 (.fork 5559 (.fork 5542 (.fork 5537 (.fork 5534 (.fork 5533
    (.one 5533 Outputs.chunk05533) (.one 5534 Outputs.chunk05534)) (.fork 5536 (.one 5536 Outputs.chunk05536)
    (.one 5537 Outputs.chunk05537))) (.fork 5541 (.fork 5540 (.one 5540 Outputs.chunk05540) (.one 5541
    Outputs.chunk05541)) (.one 5542 Outputs.chunk05542))) (.fork 5545 (.fork 5544 (.fork 5543 (.one 5543
    Outputs.chunk05543) (.one 5544 Outputs.chunk05544)) (.one 5545 Outputs.chunk05545)) (.fork 5547 (.fork 5546
    (.one 5546 Outputs.chunk05546) (.one 5547 Outputs.chunk05547)) (.one 5559 Outputs.chunk05559)))) (.fork 5567
    (.fork 5564 (.fork 5563 (.fork 5560 (.one 5560 Outputs.chunk05560) (.one 5563 Outputs.chunk05563)) (.one 5564
    Outputs.chunk05564)) (.fork 5566 (.fork 5565 (.one 5565 Outputs.chunk05565) (.one 5566 Outputs.chunk05566))
    (.one 5567 Outputs.chunk05567))) (.fork 9943 (.fork 9941 (.fork 5568 (.one 5568 Outputs.chunk05568) (.one 9941
    Outputs.chunk09941)) (.one 9943 Outputs.chunk09943)) (.fork 9945 (.fork 9944 (.one 9944 Outputs.chunk09944)
    (.one 9945 Outputs.chunk09945)) (.one 9946 Outputs.chunk09946))))) (.fork 9960 (.fork 9952 (.fork 9949
    (.fork 9948 (.fork 9947 (.one 9947 Outputs.chunk09947) (.one 9948 Outputs.chunk09948)) (.one 9949
    Outputs.chunk09949)) (.fork 9951 (.fork 9950 (.one 9950 Outputs.chunk09950) (.one 9951 Outputs.chunk09951))
    (.one 9952 Outputs.chunk09952))) (.fork 9956 (.fork 9955 (.fork 9953 (.one 9953 Outputs.chunk09953) (.one 9955
    Outputs.chunk09955)) (.one 9956 Outputs.chunk09956)) (.fork 9959 (.fork 9958 (.one 9958 Outputs.chunk09958)
    (.one 9959 Outputs.chunk09959)) (.one 9960 Outputs.chunk09960)))) (.fork 11826 (.fork 9963 (.fork 9962
    (.fork 9961 (.one 9961 Outputs.chunk09961) (.one 9962 Outputs.chunk09962)) (.one 9963 Outputs.chunk09963))
    (.fork 11825 (.fork 11824 (.one 11824 Outputs.chunk11824) (.one 11825 Outputs.chunk11825)) (.one 11826
    Outputs.chunk11826))) (.fork 11829 (.fork 11828 (.fork 11827 (.one 11827 Outputs.chunk11827) (.one 11828
    Outputs.chunk11828)) (.one 11829 Outputs.chunk11829)) (.fork 11844 (.fork 11830 (.one 11830 Outputs.chunk11830)
    (.one 11844 Outputs.chunk11844)) (.one 11845 Outputs.chunk11845)))))) (.fork 11870 (.fork 11858 (.fork 11852
    (.fork 11849 (.fork 11847 (.fork 11846 (.one 11846 Outputs.chunk11846) (.one 11847 Outputs.chunk11847))
    (.fork 11848 (.one 11848 Outputs.chunk11848) (.one 11849 Outputs.chunk11849))) (.fork 11851 (.fork 11850
    (.one 11850 Outputs.chunk11850) (.one 11851 Outputs.chunk11851)) (.one 11852 Outputs.chunk11852))) (.fork 11855
    (.fork 11854 (.fork 11853 (.one 11853 Outputs.chunk11853) (.one 11854 Outputs.chunk11854)) (.one 11855
    Outputs.chunk11855)) (.fork 11857 (.fork 11856 (.one 11856 Outputs.chunk11856) (.one 11857 Outputs.chunk11857))
    (.one 11858 Outputs.chunk11858)))) (.fork 11864 (.fork 11861 (.fork 11860 (.fork 11859 (.one 11859
    Outputs.chunk11859) (.one 11860 Outputs.chunk11860)) (.one 11861 Outputs.chunk11861)) (.fork 11863 (.fork 11862
    (.one 11862 Outputs.chunk11862) (.one 11863 Outputs.chunk11863)) (.one 11864 Outputs.chunk11864))) (.fork 11867
    (.fork 11866 (.fork 11865 (.one 11865 Outputs.chunk11865) (.one 11866 Outputs.chunk11866)) (.one 11867
    Outputs.chunk11867)) (.fork 11869 (.fork 11868 (.one 11868 Outputs.chunk11868) (.one 11869 Outputs.chunk11869))
    (.one 11870 Outputs.chunk11870))))) (.fork 11882 (.fork 11876 (.fork 11873 (.fork 11872 (.fork 11871 (.one 11871
    Outputs.chunk11871) (.one 11872 Outputs.chunk11872)) (.one 11873 Outputs.chunk11873)) (.fork 11875 (.fork 11874
    (.one 11874 Outputs.chunk11874) (.one 11875 Outputs.chunk11875)) (.one 11876 Outputs.chunk11876))) (.fork 11879
    (.fork 11878 (.fork 11877 (.one 11877 Outputs.chunk11877) (.one 11878 Outputs.chunk11878)) (.one 11879
    Outputs.chunk11879)) (.fork 11881 (.fork 11880 (.one 11880 Outputs.chunk11880) (.one 11881 Outputs.chunk11881))
    (.one 11882 Outputs.chunk11882)))) (.fork 11888 (.fork 11885 (.fork 11884 (.fork 11883 (.one 11883
    Outputs.chunk11883) (.one 11884 Outputs.chunk11884)) (.one 11885 Outputs.chunk11885)) (.fork 11887 (.fork 11886
    (.one 11886 Outputs.chunk11886) (.one 11887 Outputs.chunk11887)) (.one 11888 Outputs.chunk11888))) (.fork 11891
    (.fork 11890 (.fork 11889 (.one 11889 Outputs.chunk11889) (.one 11890 Outputs.chunk11890)) (.one 11891
    Outputs.chunk11891)) (.fork 11893 (.fork 11892 (.one 11892 Outputs.chunk11892) (.one 11893 Outputs.chunk11893))
    (.one 11894 Outputs.chunk11894)))))))
  cstart := ChunkTree.get (.fork 91 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 91 CopyStarts.chunk00091))
    (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114 CopyStarts.chunk00114)))
  copy := ChunkTree.get (.fork 474 (.fork 471 (.fork 469 (.fork 468 (.one 468 Copies.chunk00468) (.one 469
    Copies.chunk00469)) (.fork 470 (.one 470 Copies.chunk00470) (.one 471 Copies.chunk00471))) (.fork 473 (.fork 472
    (.one 472 Copies.chunk00472) (.one 473 Copies.chunk00473)) (.one 474 Copies.chunk00474))) (.fork 701 (.fork 700
    (.fork 699 (.one 699 Copies.chunk00699) (.one 700 Copies.chunk00700)) (.one 701 Copies.chunk00701)) (.fork 813
    (.fork 810 (.one 810 Copies.chunk00810) (.one 813 Copies.chunk00813)) (.one 814 Copies.chunk00814))))
  label := ChunkTree.get (.one 38 Labels.chunk00038)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 233472 to 233479. -/
theorem rows000 : run test 233472 8 = true := by decide +kernel
/-- Rows 233480 to 233487. -/
theorem rows001 : run test 233480 8 = true := by decide +kernel
/-- Rows 233488 to 233495. -/
theorem rows002 : run test 233488 8 = true := by decide +kernel
/-- Rows 233496 to 233503. -/
theorem rows003 : run test 233496 8 = true := by decide +kernel
/-- Rows 233504 to 233511. -/
theorem rows004 : run test 233504 8 = true := by decide +kernel
/-- Rows 233512 to 233519. -/
theorem rows005 : run test 233512 8 = true := by decide +kernel
/-- Rows 233520 to 233527. -/
theorem rows006 : run test 233520 8 = true := by decide +kernel
/-- Rows 233528 to 233535. -/
theorem rows007 : run test 233528 8 = true := by decide +kernel
/-- Rows 233536 to 233543. -/
theorem rows008 : run test 233536 8 = true := by decide +kernel
/-- Rows 233544 to 233551. -/
theorem rows009 : run test 233544 8 = true := by decide +kernel
/-- Rows 233552 to 233559. -/
theorem rows010 : run test 233552 8 = true := by decide +kernel
/-- Rows 233560 to 233567. -/
theorem rows011 : run test 233560 8 = true := by decide +kernel
/-- Rows 233568 to 233575. -/
theorem rows012 : run test 233568 8 = true := by decide +kernel
/-- Rows 233576 to 233583. -/
theorem rows013 : run test 233576 8 = true := by decide +kernel
/-- Rows 233584 to 233591. -/
theorem rows014 : run test 233584 8 = true := by decide +kernel
/-- Rows 233592 to 233599. -/
theorem rows015 : run test 233592 8 = true := by decide +kernel
/-- Rows 233600 to 233607. -/
theorem rows016 : run test 233600 8 = true := by decide +kernel
/-- Rows 233608 to 233615. -/
theorem rows017 : run test 233608 8 = true := by decide +kernel
/-- Rows 233616 to 233623. -/
theorem rows018 : run test 233616 8 = true := by decide +kernel
/-- Rows 233624 to 233631. -/
theorem rows019 : run test 233624 8 = true := by decide +kernel
/-- Rows 233632 to 233639. -/
theorem rows020 : run test 233632 8 = true := by decide +kernel
/-- Rows 233640 to 233647. -/
theorem rows021 : run test 233640 8 = true := by decide +kernel
/-- Rows 233648 to 233655. -/
theorem rows022 : run test 233648 8 = true := by decide +kernel
/-- Rows 233656 to 233663. -/
theorem rows023 : run test 233656 8 = true := by decide +kernel
/-- Rows 233664 to 233671. -/
theorem rows024 : run test 233664 8 = true := by decide +kernel
/-- Rows 233672 to 233679. -/
theorem rows025 : run test 233672 8 = true := by decide +kernel
/-- Rows 233680 to 233687. -/
theorem rows026 : run test 233680 8 = true := by decide +kernel
/-- Rows 233688 to 233695. -/
theorem rows027 : run test 233688 8 = true := by decide +kernel
/-- Rows 233696 to 233703. -/
theorem rows028 : run test 233696 8 = true := by decide +kernel
/-- Rows 233704 to 233711. -/
theorem rows029 : run test 233704 8 = true := by decide +kernel
/-- Rows 233712 to 233719. -/
theorem rows030 : run test 233712 8 = true := by decide +kernel
/-- Rows 233720 to 233727. -/
theorem rows031 : run test 233720 8 = true := by decide +kernel
/-- Rows 233728 to 233735. -/
theorem rows032 : run test 233728 8 = true := by decide +kernel
/-- Rows 233736 to 233743. -/
theorem rows033 : run test 233736 8 = true := by decide +kernel
/-- Rows 233744 to 233751. -/
theorem rows034 : run test 233744 8 = true := by decide +kernel
/-- Rows 233752 to 233759. -/
theorem rows035 : run test 233752 8 = true := by decide +kernel
/-- Rows 233760 to 233767. -/
theorem rows036 : run test 233760 8 = true := by decide +kernel
/-- Rows 233768 to 233775. -/
theorem rows037 : run test 233768 8 = true := by decide +kernel
/-- Rows 233776 to 233783. -/
theorem rows038 : run test 233776 8 = true := by decide +kernel
/-- Rows 233784 to 233791. -/
theorem rows039 : run test 233784 8 = true := by decide +kernel
/-- Rows 233792 to 233799. -/
theorem rows040 : run test 233792 8 = true := by decide +kernel
/-- Rows 233800 to 233807. -/
theorem rows041 : run test 233800 8 = true := by decide +kernel
/-- Rows 233808 to 233815. -/
theorem rows042 : run test 233808 8 = true := by decide +kernel
/-- Rows 233816 to 233823. -/
theorem rows043 : run test 233816 8 = true := by decide +kernel
/-- Rows 233824 to 233831. -/
theorem rows044 : run test 233824 8 = true := by decide +kernel
/-- Rows 233832 to 233839. -/
theorem rows045 : run test 233832 8 = true := by decide +kernel
/-- Rows 233840 to 233847. -/
theorem rows046 : run test 233840 8 = true := by decide +kernel
/-- Rows 233848 to 233855. -/
theorem rows047 : run test 233848 8 = true := by decide +kernel
/-- Rows 233856 to 233863. -/
theorem rows048 : run test 233856 8 = true := by decide +kernel
/-- Rows 233864 to 233871. -/
theorem rows049 : run test 233864 8 = true := by decide +kernel
/-- Rows 233872 to 233879. -/
theorem rows050 : run test 233872 8 = true := by decide +kernel
/-- Rows 233880 to 233887. -/
theorem rows051 : run test 233880 8 = true := by decide +kernel
/-- Rows 233888 to 233895. -/
theorem rows052 : run test 233888 8 = true := by decide +kernel
/-- Rows 233896 to 233903. -/
theorem rows053 : run test 233896 8 = true := by decide +kernel
/-- Rows 233904 to 233911. -/
theorem rows054 : run test 233904 8 = true := by decide +kernel
/-- Rows 233912 to 233919. -/
theorem rows055 : run test 233912 8 = true := by decide +kernel
/-- Rows 233920 to 233927. -/
theorem rows056 : run test 233920 8 = true := by decide +kernel
/-- Rows 233928 to 233935. -/
theorem rows057 : run test 233928 8 = true := by decide +kernel
/-- Rows 233936 to 233943. -/
theorem rows058 : run test 233936 8 = true := by decide +kernel
/-- Rows 233944 to 233951. -/
theorem rows059 : run test 233944 8 = true := by decide +kernel
/-- Rows 233952 to 233959. -/
theorem rows060 : run test 233952 8 = true := by decide +kernel
/-- Rows 233960 to 233967. -/
theorem rows061 : run test 233960 8 = true := by decide +kernel
/-- Rows 233968 to 233975. -/
theorem rows062 : run test 233968 8 = true := by decide +kernel
/-- Rows 233976 to 233983. -/
theorem rows063 : run test 233976 8 = true := by decide +kernel
/-- Rows 233984 to 233991. -/
theorem rows064 : run test 233984 8 = true := by decide +kernel
/-- Rows 233992 to 233999. -/
theorem rows065 : run test 233992 8 = true := by decide +kernel
/-- Rows 234000 to 234007. -/
theorem rows066 : run test 234000 8 = true := by decide +kernel
/-- Rows 234008 to 234015. -/
theorem rows067 : run test 234008 8 = true := by decide +kernel
/-- Rows 234016 to 234023. -/
theorem rows068 : run test 234016 8 = true := by decide +kernel
/-- Rows 234024 to 234031. -/
theorem rows069 : run test 234024 8 = true := by decide +kernel
/-- Rows 234032 to 234039. -/
theorem rows070 : run test 234032 8 = true := by decide +kernel
/-- Rows 234040 to 234047. -/
theorem rows071 : run test 234040 8 = true := by decide +kernel
/-- Rows 234048 to 234055. -/
theorem rows072 : run test 234048 8 = true := by decide +kernel
/-- Rows 234056 to 234063. -/
theorem rows073 : run test 234056 8 = true := by decide +kernel
/-- Rows 234064 to 234071. -/
theorem rows074 : run test 234064 8 = true := by decide +kernel
/-- Rows 234072 to 234079. -/
theorem rows075 : run test 234072 8 = true := by decide +kernel
/-- Rows 234080 to 234087. -/
theorem rows076 : run test 234080 8 = true := by decide +kernel
/-- Rows 234088 to 234095. -/
theorem rows077 : run test 234088 8 = true := by decide +kernel
/-- Rows 234096 to 234103. -/
theorem rows078 : run test 234096 8 = true := by decide +kernel
/-- Rows 234104 to 234111. -/
theorem rows079 : run test 234104 8 = true := by decide +kernel
/-- Rows 234112 to 234119. -/
theorem rows080 : run test 234112 8 = true := by decide +kernel
/-- Rows 234120 to 234127. -/
theorem rows081 : run test 234120 8 = true := by decide +kernel
/-- Rows 234128 to 234135. -/
theorem rows082 : run test 234128 8 = true := by decide +kernel
/-- Rows 234136 to 234143. -/
theorem rows083 : run test 234136 8 = true := by decide +kernel
/-- Rows 234144 to 234151. -/
theorem rows084 : run test 234144 8 = true := by decide +kernel
/-- Rows 234152 to 234159. -/
theorem rows085 : run test 234152 8 = true := by decide +kernel
/-- Rows 234160 to 234167. -/
theorem rows086 : run test 234160 8 = true := by decide +kernel
/-- Rows 234168 to 234175. -/
theorem rows087 : run test 234168 8 = true := by decide +kernel
/-- Rows 234176 to 234183. -/
theorem rows088 : run test 234176 8 = true := by decide +kernel
/-- Rows 234184 to 234191. -/
theorem rows089 : run test 234184 8 = true := by decide +kernel
/-- Rows 234192 to 234199. -/
theorem rows090 : run test 234192 8 = true := by decide +kernel
/-- Rows 234200 to 234207. -/
theorem rows091 : run test 234200 8 = true := by decide +kernel
/-- Rows 234208 to 234215. -/
theorem rows092 : run test 234208 8 = true := by decide +kernel
/-- Rows 234216 to 234223. -/
theorem rows093 : run test 234216 8 = true := by decide +kernel
/-- Rows 234224 to 234231. -/
theorem rows094 : run test 234224 8 = true := by decide +kernel
/-- Rows 234232 to 234239. -/
theorem rows095 : run test 234232 8 = true := by decide +kernel
/-- Rows 234240 to 234247. -/
theorem rows096 : run test 234240 8 = true := by decide +kernel
/-- Rows 234248 to 234255. -/
theorem rows097 : run test 234248 8 = true := by decide +kernel
/-- Rows 234256 to 234263. -/
theorem rows098 : run test 234256 8 = true := by decide +kernel
/-- Rows 234264 to 234271. -/
theorem rows099 : run test 234264 8 = true := by decide +kernel
/-- Rows 234272 to 234279. -/
theorem rows100 : run test 234272 8 = true := by decide +kernel
/-- Rows 234280 to 234287. -/
theorem rows101 : run test 234280 8 = true := by decide +kernel
/-- Rows 234288 to 234295. -/
theorem rows102 : run test 234288 8 = true := by decide +kernel
/-- Rows 234296 to 234303. -/
theorem rows103 : run test 234296 8 = true := by decide +kernel
/-- Rows 234304 to 234311. -/
theorem rows104 : run test 234304 8 = true := by decide +kernel
/-- Rows 234312 to 234319. -/
theorem rows105 : run test 234312 8 = true := by decide +kernel
/-- Rows 234320 to 234327. -/
theorem rows106 : run test 234320 8 = true := by decide +kernel
/-- Rows 234328 to 234335. -/
theorem rows107 : run test 234328 8 = true := by decide +kernel
/-- Rows 234336 to 234343. -/
theorem rows108 : run test 234336 8 = true := by decide +kernel
/-- Rows 234344 to 234351. -/
theorem rows109 : run test 234344 8 = true := by decide +kernel
/-- Rows 234352 to 234359. -/
theorem rows110 : run test 234352 8 = true := by decide +kernel
/-- Rows 234360 to 234367. -/
theorem rows111 : run test 234360 8 = true := by decide +kernel
/-- Rows 234368 to 234375. -/
theorem rows112 : run test 234368 8 = true := by decide +kernel
/-- Rows 234376 to 234383. -/
theorem rows113 : run test 234376 8 = true := by decide +kernel
/-- Rows 234384 to 234391. -/
theorem rows114 : run test 234384 8 = true := by decide +kernel
/-- Rows 234392 to 234399. -/
theorem rows115 : run test 234392 8 = true := by decide +kernel
/-- Rows 234400 to 234407. -/
theorem rows116 : run test 234400 8 = true := by decide +kernel
/-- Rows 234408 to 234415. -/
theorem rows117 : run test 234408 8 = true := by decide +kernel
/-- Rows 234416 to 234423. -/
theorem rows118 : run test 234416 8 = true := by decide +kernel
/-- Rows 234424 to 234431. -/
theorem rows119 : run test 234424 8 = true := by decide +kernel
/-- Rows 234432 to 234439. -/
theorem rows120 : run test 234432 8 = true := by decide +kernel
/-- Rows 234440 to 234447. -/
theorem rows121 : run test 234440 8 = true := by decide +kernel
/-- Rows 234448 to 234455. -/
theorem rows122 : run test 234448 8 = true := by decide +kernel
/-- Rows 234456 to 234463. -/
theorem rows123 : run test 234456 8 = true := by decide +kernel
/-- Rows 234464 to 234471. -/
theorem rows124 : run test 234464 8 = true := by decide +kernel
/-- Rows 234472 to 234479. -/
theorem rows125 : run test 234472 8 = true := by decide +kernel
/-- Rows 234480 to 234487. -/
theorem rows126 : run test 234480 8 = true := by decide +kernel
/-- Rows 234488 to 234495. -/
theorem rows127 : run test 234488 8 = true := by decide +kernel

/-- Rows 233472 to 233599 pass. -/
theorem upto0016 : Upto test 233472 128 :=
  Upto.nil (p := test) (a := 233472) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 233472 to 233727 pass. -/
theorem upto0032 : Upto test 233472 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 233472 to 233855 pass. -/
theorem upto0048 : Upto test 233472 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 233472 to 233983 pass. -/
theorem upto0064 : Upto test 233472 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 233472 to 234111 pass. -/
theorem upto0080 : Upto test 233472 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 233472 to 234239 pass. -/
theorem upto0096 : Upto test 233472 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 233472 to 234367 pass. -/
theorem upto0112 : Upto test 233472 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 233472 to 234495 pass. -/
theorem rows : Upto test 233472 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part228
