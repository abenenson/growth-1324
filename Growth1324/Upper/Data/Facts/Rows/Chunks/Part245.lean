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
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part159

/-! Rows 250880 to 251903 of the row test, window 245 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part245` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part245
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[473,476,764,766,767,910,912,975,979,980,981,982,983],[245],[59,95,
    113,114,121,122,123],[6704,6705,6706,6707,6769,6770,6771,6772,6773,6774,6775,6776,6779,6780,6781,6782,6783,6784,
    6785,10361,10362,10363,10364,10379,10380,10381,10382,10383,10384,10385,10386,10387,10388,10389,10390,10391,10392,
    10393,10394,11827,11828,11829,11845,11846,11847,11848,11849,11850,11851,11852,11854,11856,11857,11858,11859,11860,
    12396,12417,12418,12419,12420,12421,12422,12423,12424,12425,12426,12427,12428,12429,12430,12431,12432,12433,12434,
    12435,12436,12437,12438,12439,12440,12441,12442,12443,12444,12445,12446,12447,12448],[59,95,114,122,123],[549,550,
    551,735,736,813],[40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 912 (.fork 766 (.fork 476 (.fork 473 (.one 473 Edges.chunk00473) (.one 476
    Edges.chunk00476)) (.fork 764 (.one 764 Edges.chunk00764) (.one 766 Edges.chunk00766))) (.fork 910 (.fork 767
    (.one 767 Edges.chunk00767) (.one 910 Edges.chunk00910)) (.one 912 Edges.chunk00912))) (.fork 980 (.fork 979
    (.fork 975 (.one 975 Edges.chunk00975) (.one 979 Edges.chunk00979)) (.one 980 Edges.chunk00980)) (.fork 982
    (.fork 981 (.one 981 Edges.chunk00981) (.one 982 Edges.chunk00982)) (.one 983 Edges.chunk00983))))
  gauge := ChunkTree.get (.one 245 Gauges.chunk00245)
  start := ChunkTree.get (.fork 114 (.fork 95 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 95
    OutputStarts.chunk00095)) (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114 OutputStarts.chunk00114)))
    (.fork 122 (.fork 121 (.one 121 OutputStarts.chunk00121) (.one 122 OutputStarts.chunk00122)) (.one 123
    OutputStarts.chunk00123)))
  out := ChunkTree.get (.fork 11847 (.fork 10364 (.fork 6776 (.fork 6770 (.fork 6706 (.fork 6705 (.fork 6704
    (.one 6704 Outputs.chunk06704) (.one 6705 Outputs.chunk06705)) (.one 6706 Outputs.chunk06706)) (.fork 6769
    (.fork 6707 (.one 6707 Outputs.chunk06707) (.one 6769 Outputs.chunk06769)) (.one 6770 Outputs.chunk06770)))
    (.fork 6773 (.fork 6772 (.fork 6771 (.one 6771 Outputs.chunk06771) (.one 6772 Outputs.chunk06772)) (.one 6773
    Outputs.chunk06773)) (.fork 6775 (.fork 6774 (.one 6774 Outputs.chunk06774) (.one 6775 Outputs.chunk06775))
    (.one 6776 Outputs.chunk06776)))) (.fork 6784 (.fork 6781 (.fork 6780 (.fork 6779 (.one 6779 Outputs.chunk06779)
    (.one 6780 Outputs.chunk06780)) (.one 6781 Outputs.chunk06781)) (.fork 6783 (.fork 6782 (.one 6782
    Outputs.chunk06782) (.one 6783 Outputs.chunk06783)) (.one 6784 Outputs.chunk06784))) (.fork 10362 (.fork 10361
    (.fork 6785 (.one 6785 Outputs.chunk06785) (.one 10361 Outputs.chunk10361)) (.one 10362 Outputs.chunk10362))
    (.fork 10363 (.one 10363 Outputs.chunk10363) (.one 10364 Outputs.chunk10364))))) (.fork 10389 (.fork 10384
    (.fork 10381 (.fork 10380 (.fork 10379 (.one 10379 Outputs.chunk10379) (.one 10380 Outputs.chunk10380))
    (.one 10381 Outputs.chunk10381)) (.fork 10383 (.fork 10382 (.one 10382 Outputs.chunk10382) (.one 10383
    Outputs.chunk10383)) (.one 10384 Outputs.chunk10384))) (.fork 10387 (.fork 10386 (.fork 10385 (.one 10385
    Outputs.chunk10385) (.one 10386 Outputs.chunk10386)) (.one 10387 Outputs.chunk10387)) (.fork 10388 (.one 10388
    Outputs.chunk10388) (.one 10389 Outputs.chunk10389)))) (.fork 11827 (.fork 10392 (.fork 10391 (.fork 10390
    (.one 10390 Outputs.chunk10390) (.one 10391 Outputs.chunk10391)) (.one 10392 Outputs.chunk10392)) (.fork 10394
    (.fork 10393 (.one 10393 Outputs.chunk10393) (.one 10394 Outputs.chunk10394)) (.one 11827 Outputs.chunk11827)))
    (.fork 11845 (.fork 11829 (.fork 11828 (.one 11828 Outputs.chunk11828) (.one 11829 Outputs.chunk11829))
    (.one 11845 Outputs.chunk11845)) (.fork 11846 (.one 11846 Outputs.chunk11846) (.one 11847
    Outputs.chunk11847)))))) (.fork 12426 (.fork 11860 (.fork 11854 (.fork 11850 (.fork 11849 (.fork 11848
    (.one 11848 Outputs.chunk11848) (.one 11849 Outputs.chunk11849)) (.one 11850 Outputs.chunk11850)) (.fork 11852
    (.fork 11851 (.one 11851 Outputs.chunk11851) (.one 11852 Outputs.chunk11852)) (.one 11854 Outputs.chunk11854)))
    (.fork 11858 (.fork 11857 (.fork 11856 (.one 11856 Outputs.chunk11856) (.one 11857 Outputs.chunk11857))
    (.one 11858 Outputs.chunk11858)) (.fork 11859 (.one 11859 Outputs.chunk11859) (.one 11860 Outputs.chunk11860))))
    (.fork 12421 (.fork 12418 (.fork 12417 (.fork 12396 (.one 12396 Outputs.chunk12396) (.one 12417
    Outputs.chunk12417)) (.one 12418 Outputs.chunk12418)) (.fork 12420 (.fork 12419 (.one 12419 Outputs.chunk12419)
    (.one 12420 Outputs.chunk12420)) (.one 12421 Outputs.chunk12421))) (.fork 12424 (.fork 12423 (.fork 12422
    (.one 12422 Outputs.chunk12422) (.one 12423 Outputs.chunk12423)) (.one 12424 Outputs.chunk12424)) (.fork 12425
    (.one 12425 Outputs.chunk12425) (.one 12426 Outputs.chunk12426))))) (.fork 12437 (.fork 12432 (.fork 12429
    (.fork 12428 (.fork 12427 (.one 12427 Outputs.chunk12427) (.one 12428 Outputs.chunk12428)) (.one 12429
    Outputs.chunk12429)) (.fork 12431 (.fork 12430 (.one 12430 Outputs.chunk12430) (.one 12431 Outputs.chunk12431))
    (.one 12432 Outputs.chunk12432))) (.fork 12435 (.fork 12434 (.fork 12433 (.one 12433 Outputs.chunk12433)
    (.one 12434 Outputs.chunk12434)) (.one 12435 Outputs.chunk12435)) (.fork 12436 (.one 12436 Outputs.chunk12436)
    (.one 12437 Outputs.chunk12437)))) (.fork 12443 (.fork 12440 (.fork 12439 (.fork 12438 (.one 12438
    Outputs.chunk12438) (.one 12439 Outputs.chunk12439)) (.one 12440 Outputs.chunk12440)) (.fork 12442 (.fork 12441
    (.one 12441 Outputs.chunk12441) (.one 12442 Outputs.chunk12442)) (.one 12443 Outputs.chunk12443))) (.fork 12446
    (.fork 12445 (.fork 12444 (.one 12444 Outputs.chunk12444) (.one 12445 Outputs.chunk12445)) (.one 12446
    Outputs.chunk12446)) (.fork 12447 (.one 12447 Outputs.chunk12447) (.one 12448 Outputs.chunk12448)))))))
  cstart := ChunkTree.get (.fork 114 (.fork 95 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 95
    CopyStarts.chunk00095)) (.one 114 CopyStarts.chunk00114)) (.fork 122 (.one 122 CopyStarts.chunk00122) (.one 123
    CopyStarts.chunk00123)))
  copy := ChunkTree.get (.fork 551 (.fork 550 (.fork 549 (.one 549 Copies.chunk00549) (.one 550 Copies.chunk00550))
    (.one 551 Copies.chunk00551)) (.fork 736 (.fork 735 (.one 735 Copies.chunk00735) (.one 736 Copies.chunk00736))
    (.one 813 Copies.chunk00813)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 250880 to 250887. -/
theorem rows000 : run test 250880 8 = true := by decide +kernel
/-- Rows 250888 to 250895. -/
theorem rows001 : run test 250888 8 = true := by decide +kernel
/-- Rows 250896 to 250903. -/
theorem rows002 : run test 250896 8 = true := by decide +kernel
/-- Rows 250904 to 250911. -/
theorem rows003 : run test 250904 8 = true := by decide +kernel
/-- Rows 250912 to 250919. -/
theorem rows004 : run test 250912 8 = true := by decide +kernel
/-- Rows 250920 to 250927. -/
theorem rows005 : run test 250920 8 = true := by decide +kernel
/-- Rows 250928 to 250935. -/
theorem rows006 : run test 250928 8 = true := by decide +kernel
/-- Rows 250936 to 250943. -/
theorem rows007 : run test 250936 8 = true := by decide +kernel
/-- Rows 250944 to 250951. -/
theorem rows008 : run test 250944 8 = true := by decide +kernel
/-- Rows 250952 to 250959. -/
theorem rows009 : run test 250952 8 = true := by decide +kernel
/-- Rows 250960 to 250967. -/
theorem rows010 : run test 250960 8 = true := by decide +kernel
/-- Rows 250968 to 250975. -/
theorem rows011 : run test 250968 8 = true := by decide +kernel
/-- Rows 250976 to 250983. -/
theorem rows012 : run test 250976 8 = true := by decide +kernel
/-- Rows 250984 to 250991. -/
theorem rows013 : run test 250984 8 = true := by decide +kernel
/-- Rows 250992 to 250999. -/
theorem rows014 : run test 250992 8 = true := by decide +kernel
/-- Rows 251000 to 251007. -/
theorem rows015 : run test 251000 8 = true := by decide +kernel
/-- Rows 251008 to 251015. -/
theorem rows016 : run test 251008 8 = true := by decide +kernel
/-- Rows 251016 to 251023. -/
theorem rows017 : run test 251016 8 = true := by decide +kernel
/-- Rows 251024 to 251031. -/
theorem rows018 : run test 251024 8 = true := by decide +kernel
/-- Rows 251032 to 251039. -/
theorem rows019 : run test 251032 8 = true := by decide +kernel
/-- Rows 251040 to 251047. -/
theorem rows020 : run test 251040 8 = true := by decide +kernel
/-- Rows 251048 to 251055. -/
theorem rows021 : run test 251048 8 = true := by decide +kernel
/-- Rows 251056 to 251063. -/
theorem rows022 : run test 251056 8 = true := by decide +kernel
/-- Rows 251064 to 251071. -/
theorem rows023 : run test 251064 8 = true := by decide +kernel
/-- Rows 251072 to 251079. -/
theorem rows024 : run test 251072 8 = true := by decide +kernel
/-- Rows 251080 to 251087. -/
theorem rows025 : run test 251080 8 = true := by decide +kernel
/-- Rows 251088 to 251095. -/
theorem rows026 : run test 251088 8 = true := by decide +kernel
/-- Rows 251096 to 251103. -/
theorem rows027 : run test 251096 8 = true := by decide +kernel
/-- Rows 251104 to 251111. -/
theorem rows028 : run test 251104 8 = true := by decide +kernel
/-- Rows 251112 to 251119. -/
theorem rows029 : run test 251112 8 = true := by decide +kernel
/-- Rows 251120 to 251127. -/
theorem rows030 : run test 251120 8 = true := by decide +kernel
/-- Rows 251128 to 251135. -/
theorem rows031 : run test 251128 8 = true := by decide +kernel
/-- Rows 251136 to 251143. -/
theorem rows032 : run test 251136 8 = true := by decide +kernel
/-- Rows 251144 to 251151. -/
theorem rows033 : run test 251144 8 = true := by decide +kernel
/-- Rows 251152 to 251159. -/
theorem rows034 : run test 251152 8 = true := by decide +kernel
/-- Rows 251160 to 251167. -/
theorem rows035 : run test 251160 8 = true := by decide +kernel
/-- Rows 251168 to 251175. -/
theorem rows036 : run test 251168 8 = true := by decide +kernel
/-- Rows 251176 to 251183. -/
theorem rows037 : run test 251176 8 = true := by decide +kernel
/-- Rows 251184 to 251191. -/
theorem rows038 : run test 251184 8 = true := by decide +kernel
/-- Rows 251192 to 251199. -/
theorem rows039 : run test 251192 8 = true := by decide +kernel
/-- Rows 251200 to 251207. -/
theorem rows040 : run test 251200 8 = true := by decide +kernel
/-- Rows 251208 to 251215. -/
theorem rows041 : run test 251208 8 = true := by decide +kernel
/-- Rows 251216 to 251223. -/
theorem rows042 : run test 251216 8 = true := by decide +kernel
/-- Rows 251224 to 251231. -/
theorem rows043 : run test 251224 8 = true := by decide +kernel
/-- Rows 251232 to 251239. -/
theorem rows044 : run test 251232 8 = true := by decide +kernel
/-- Rows 251240 to 251247. -/
theorem rows045 : run test 251240 8 = true := by decide +kernel
/-- Rows 251248 to 251255. -/
theorem rows046 : run test 251248 8 = true := by decide +kernel
/-- Rows 251256 to 251263. -/
theorem rows047 : run test 251256 8 = true := by decide +kernel
/-- Rows 251264 to 251271. -/
theorem rows048 : run test 251264 8 = true := by decide +kernel
/-- Rows 251272 to 251279. -/
theorem rows049 : run test 251272 8 = true := by decide +kernel
/-- Rows 251280 to 251287. -/
theorem rows050 : run test 251280 8 = true := by decide +kernel
/-- Rows 251288 to 251295. -/
theorem rows051 : run test 251288 8 = true := by decide +kernel
/-- Rows 251296 to 251303. -/
theorem rows052 : run test 251296 8 = true := by decide +kernel
/-- Rows 251304 to 251311. -/
theorem rows053 : run test 251304 8 = true := by decide +kernel
/-- Rows 251312 to 251319. -/
theorem rows054 : run test 251312 8 = true := by decide +kernel
/-- Rows 251320 to 251327. -/
theorem rows055 : run test 251320 8 = true := by decide +kernel
/-- Rows 251328 to 251335. -/
theorem rows056 : run test 251328 8 = true := by decide +kernel
/-- Rows 251336 to 251343. -/
theorem rows057 : run test 251336 8 = true := by decide +kernel
/-- Rows 251344 to 251351. -/
theorem rows058 : run test 251344 8 = true := by decide +kernel
/-- Rows 251352 to 251359. -/
theorem rows059 : run test 251352 8 = true := by decide +kernel
/-- Rows 251360 to 251367. -/
theorem rows060 : run test 251360 8 = true := by decide +kernel
/-- Rows 251368 to 251375. -/
theorem rows061 : run test 251368 8 = true := by decide +kernel
/-- Rows 251376 to 251383. -/
theorem rows062 : run test 251376 8 = true := by decide +kernel
/-- Rows 251384 to 251391. -/
theorem rows063 : run test 251384 8 = true := by decide +kernel
/-- Rows 251392 to 251399. -/
theorem rows064 : run test 251392 8 = true := by decide +kernel
/-- Rows 251400 to 251407. -/
theorem rows065 : run test 251400 8 = true := by decide +kernel
/-- Rows 251408 to 251415. -/
theorem rows066 : run test 251408 8 = true := by decide +kernel
/-- Rows 251416 to 251423. -/
theorem rows067 : run test 251416 8 = true := by decide +kernel
/-- Rows 251424 to 251431. -/
theorem rows068 : run test 251424 8 = true := by decide +kernel
/-- Rows 251432 to 251439. -/
theorem rows069 : run test 251432 8 = true := by decide +kernel
/-- Rows 251440 to 251447. -/
theorem rows070 : run test 251440 8 = true := by decide +kernel
/-- Rows 251448 to 251455. -/
theorem rows071 : run test 251448 8 = true := by decide +kernel
/-- Rows 251456 to 251463. -/
theorem rows072 : run test 251456 8 = true := by decide +kernel
/-- Rows 251464 to 251471. -/
theorem rows073 : run test 251464 8 = true := by decide +kernel
/-- Rows 251472 to 251479. -/
theorem rows074 : run test 251472 8 = true := by decide +kernel
/-- Rows 251480 to 251487. -/
theorem rows075 : run test 251480 8 = true := by decide +kernel
/-- Rows 251488 to 251495. -/
theorem rows076 : run test 251488 8 = true := by decide +kernel
/-- Rows 251496 to 251503. -/
theorem rows077 : run test 251496 8 = true := by decide +kernel
/-- Rows 251504 to 251511. -/
theorem rows078 : run test 251504 8 = true := by decide +kernel
/-- Rows 251512 to 251519. -/
theorem rows079 : run test 251512 8 = true := by decide +kernel
/-- Rows 251520 to 251527. -/
theorem rows080 : run test 251520 8 = true := by decide +kernel
/-- Rows 251528 to 251535. -/
theorem rows081 : run test 251528 8 = true := by decide +kernel
/-- Rows 251536 to 251543. -/
theorem rows082 : run test 251536 8 = true := by decide +kernel
/-- Rows 251544 to 251551. -/
theorem rows083 : run test 251544 8 = true := by decide +kernel
/-- Rows 251552 to 251559. -/
theorem rows084 : run test 251552 8 = true := by decide +kernel
/-- Rows 251560 to 251567. -/
theorem rows085 : run test 251560 8 = true := by decide +kernel
/-- Rows 251568 to 251575. -/
theorem rows086 : run test 251568 8 = true := by decide +kernel
/-- Rows 251576 to 251583. -/
theorem rows087 : run test 251576 8 = true := by decide +kernel
/-- Rows 251584 to 251591. -/
theorem rows088 : run test 251584 8 = true := by decide +kernel
/-- Rows 251592 to 251599. -/
theorem rows089 : run test 251592 8 = true := by decide +kernel
/-- Rows 251600 to 251607. -/
theorem rows090 : run test 251600 8 = true := by decide +kernel
/-- Rows 251608 to 251615. -/
theorem rows091 : run test 251608 8 = true := by decide +kernel
/-- Rows 251616 to 251623. -/
theorem rows092 : run test 251616 8 = true := by decide +kernel
/-- Rows 251624 to 251631. -/
theorem rows093 : run test 251624 8 = true := by decide +kernel
/-- Rows 251632 to 251639. -/
theorem rows094 : run test 251632 8 = true := by decide +kernel
/-- Rows 251640 to 251647. -/
theorem rows095 : run test 251640 8 = true := by decide +kernel
/-- Rows 251648 to 251655. -/
theorem rows096 : run test 251648 8 = true := by decide +kernel
/-- Rows 251656 to 251663. -/
theorem rows097 : run test 251656 8 = true := by decide +kernel
/-- Rows 251664 to 251671. -/
theorem rows098 : run test 251664 8 = true := by decide +kernel
/-- Rows 251672 to 251679. -/
theorem rows099 : run test 251672 8 = true := by decide +kernel
/-- Rows 251680 to 251687. -/
theorem rows100 : run test 251680 8 = true := by decide +kernel
/-- Rows 251688 to 251695. -/
theorem rows101 : run test 251688 8 = true := by decide +kernel
/-- Rows 251696 to 251703. -/
theorem rows102 : run test 251696 8 = true := by decide +kernel
/-- Rows 251704 to 251711. -/
theorem rows103 : run test 251704 8 = true := by decide +kernel
/-- Rows 251712 to 251719. -/
theorem rows104 : run test 251712 8 = true := by decide +kernel
/-- Rows 251720 to 251727. -/
theorem rows105 : run test 251720 8 = true := by decide +kernel
/-- Rows 251728 to 251735. -/
theorem rows106 : run test 251728 8 = true := by decide +kernel
/-- Rows 251736 to 251743. -/
theorem rows107 : run test 251736 8 = true := by decide +kernel
/-- Rows 251744 to 251751. -/
theorem rows108 : run test 251744 8 = true := by decide +kernel
/-- Rows 251752 to 251759. -/
theorem rows109 : run test 251752 8 = true := by decide +kernel
/-- Rows 251760 to 251767. -/
theorem rows110 : run test 251760 8 = true := by decide +kernel
/-- Rows 251768 to 251775. -/
theorem rows111 : run test 251768 8 = true := by decide +kernel
/-- Rows 251776 to 251783. -/
theorem rows112 : run test 251776 8 = true := by decide +kernel
/-- Rows 251784 to 251791. -/
theorem rows113 : run test 251784 8 = true := by decide +kernel
/-- Rows 251792 to 251799. -/
theorem rows114 : run test 251792 8 = true := by decide +kernel
/-- Rows 251800 to 251807. -/
theorem rows115 : run test 251800 8 = true := by decide +kernel
/-- Rows 251808 to 251815. -/
theorem rows116 : run test 251808 8 = true := by decide +kernel
/-- Rows 251816 to 251823. -/
theorem rows117 : run test 251816 8 = true := by decide +kernel
/-- Rows 251824 to 251831. -/
theorem rows118 : run test 251824 8 = true := by decide +kernel
/-- Rows 251832 to 251839. -/
theorem rows119 : run test 251832 8 = true := by decide +kernel
/-- Rows 251840 to 251847. -/
theorem rows120 : run test 251840 8 = true := by decide +kernel
/-- Rows 251848 to 251855. -/
theorem rows121 : run test 251848 8 = true := by decide +kernel
/-- Rows 251856 to 251863. -/
theorem rows122 : run test 251856 8 = true := by decide +kernel
/-- Rows 251864 to 251871. -/
theorem rows123 : run test 251864 8 = true := by decide +kernel
/-- Rows 251872 to 251879. -/
theorem rows124 : run test 251872 8 = true := by decide +kernel
/-- Rows 251880 to 251887. -/
theorem rows125 : run test 251880 8 = true := by decide +kernel
/-- Rows 251888 to 251895. -/
theorem rows126 : run test 251888 8 = true := by decide +kernel
/-- Rows 251896 to 251903. -/
theorem rows127 : run test 251896 8 = true := by decide +kernel

/-- Rows 250880 to 251007 pass. -/
theorem upto0016 : Upto test 250880 128 :=
  Upto.nil (p := test) (a := 250880) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 250880 to 251135 pass. -/
theorem upto0032 : Upto test 250880 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 250880 to 251263 pass. -/
theorem upto0048 : Upto test 250880 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 250880 to 251391 pass. -/
theorem upto0064 : Upto test 250880 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 250880 to 251519 pass. -/
theorem upto0080 : Upto test 250880 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 250880 to 251647 pass. -/
theorem upto0096 : Upto test 250880 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 250880 to 251775 pass. -/
theorem upto0112 : Upto test 250880 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 250880 to 251903 pass. -/
theorem rows : Upto test 250880 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part245
