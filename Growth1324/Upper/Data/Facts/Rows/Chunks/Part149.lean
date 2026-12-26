import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part108

/-! Rows 152576 to 153599 of the row test, window 149 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part149` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part149
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[353,354,448,449,522,523,562,595,596,597,598,599],[149],[44,56,65,70,
    74,75],[4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719,4720,4721,4722,4723,4724,4725,6331,6332,
    6333,6334,6335,6336,6337,6338,6339,6340,6341,6342,6343,6344,6345,6346,6347,6348,6349,7576,7577,7578,7579,7580,
    7581,7582,7583,7584,7585,7586,7587,7588,7589,7590,7591,7592,7593,8196,8203,8474,8475,8476,8477,8478,8479,8480,
    8481,8482,8483,8484,8485,8486,8487,8488,8489,8490],[74,75],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 523 (.fork 448 (.fork 354 (.fork 353 (.one 353 Edges.chunk00353) (.one 354
    Edges.chunk00354)) (.one 448 Edges.chunk00448)) (.fork 522 (.fork 449 (.one 449 Edges.chunk00449) (.one 522
    Edges.chunk00522)) (.one 523 Edges.chunk00523))) (.fork 596 (.fork 595 (.fork 562 (.one 562 Edges.chunk00562)
    (.one 595 Edges.chunk00595)) (.one 596 Edges.chunk00596)) (.fork 598 (.fork 597 (.one 597 Edges.chunk00597)
    (.one 598 Edges.chunk00598)) (.one 599 Edges.chunk00599))))
  gauge := ChunkTree.get (.one 149 Gauges.chunk00149)
  start := ChunkTree.get (.fork 65 (.fork 56 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 56
    OutputStarts.chunk00056)) (.one 65 OutputStarts.chunk00065)) (.fork 74 (.fork 70 (.one 70
    OutputStarts.chunk00070) (.one 74 OutputStarts.chunk00074)) (.one 75 OutputStarts.chunk00075)))
  out := ChunkTree.get (.fork 6349 (.fork 4725 (.fork 4716 (.fork 4711 (.fork 4709 (.fork 4708 (.fork 4707 (.one 4707
    Outputs.chunk04707) (.one 4708 Outputs.chunk04708)) (.one 4709 Outputs.chunk04709)) (.fork 4710 (.one 4710
    Outputs.chunk04710) (.one 4711 Outputs.chunk04711))) (.fork 4714 (.fork 4713 (.fork 4712 (.one 4712
    Outputs.chunk04712) (.one 4713 Outputs.chunk04713)) (.one 4714 Outputs.chunk04714)) (.fork 4715 (.one 4715
    Outputs.chunk04715) (.one 4716 Outputs.chunk04716)))) (.fork 4721 (.fork 4719 (.fork 4718 (.fork 4717 (.one 4717
    Outputs.chunk04717) (.one 4718 Outputs.chunk04718)) (.one 4719 Outputs.chunk04719)) (.fork 4720 (.one 4720
    Outputs.chunk04720) (.one 4721 Outputs.chunk04721))) (.fork 4723 (.fork 4722 (.one 4722 Outputs.chunk04722)
    (.one 4723 Outputs.chunk04723)) (.fork 4724 (.one 4724 Outputs.chunk04724) (.one 4725 Outputs.chunk04725)))))
    (.fork 6340 (.fork 6335 (.fork 6333 (.fork 6332 (.fork 6331 (.one 6331 Outputs.chunk06331) (.one 6332
    Outputs.chunk06332)) (.one 6333 Outputs.chunk06333)) (.fork 6334 (.one 6334 Outputs.chunk06334) (.one 6335
    Outputs.chunk06335))) (.fork 6338 (.fork 6337 (.fork 6336 (.one 6336 Outputs.chunk06336) (.one 6337
    Outputs.chunk06337)) (.one 6338 Outputs.chunk06338)) (.fork 6339 (.one 6339 Outputs.chunk06339) (.one 6340
    Outputs.chunk06340)))) (.fork 6345 (.fork 6343 (.fork 6342 (.fork 6341 (.one 6341 Outputs.chunk06341) (.one 6342
    Outputs.chunk06342)) (.one 6343 Outputs.chunk06343)) (.fork 6344 (.one 6344 Outputs.chunk06344) (.one 6345
    Outputs.chunk06345))) (.fork 6347 (.fork 6346 (.one 6346 Outputs.chunk06346) (.one 6347 Outputs.chunk06347))
    (.fork 6348 (.one 6348 Outputs.chunk06348) (.one 6349 Outputs.chunk06349)))))) (.fork 8196 (.fork 7585
    (.fork 7580 (.fork 7578 (.fork 7577 (.fork 7576 (.one 7576 Outputs.chunk07576) (.one 7577 Outputs.chunk07577))
    (.one 7578 Outputs.chunk07578)) (.fork 7579 (.one 7579 Outputs.chunk07579) (.one 7580 Outputs.chunk07580)))
    (.fork 7583 (.fork 7582 (.fork 7581 (.one 7581 Outputs.chunk07581) (.one 7582 Outputs.chunk07582)) (.one 7583
    Outputs.chunk07583)) (.fork 7584 (.one 7584 Outputs.chunk07584) (.one 7585 Outputs.chunk07585)))) (.fork 7590
    (.fork 7588 (.fork 7587 (.fork 7586 (.one 7586 Outputs.chunk07586) (.one 7587 Outputs.chunk07587)) (.one 7588
    Outputs.chunk07588)) (.fork 7589 (.one 7589 Outputs.chunk07589) (.one 7590 Outputs.chunk07590))) (.fork 7592
    (.fork 7591 (.one 7591 Outputs.chunk07591) (.one 7592 Outputs.chunk07592)) (.fork 7593 (.one 7593
    Outputs.chunk07593) (.one 8196 Outputs.chunk08196))))) (.fork 8481 (.fork 8477 (.fork 8475 (.fork 8474
    (.fork 8203 (.one 8203 Outputs.chunk08203) (.one 8474 Outputs.chunk08474)) (.one 8475 Outputs.chunk08475))
    (.fork 8476 (.one 8476 Outputs.chunk08476) (.one 8477 Outputs.chunk08477))) (.fork 8479 (.fork 8478 (.one 8478
    Outputs.chunk08478) (.one 8479 Outputs.chunk08479)) (.fork 8480 (.one 8480 Outputs.chunk08480) (.one 8481
    Outputs.chunk08481)))) (.fork 8486 (.fork 8484 (.fork 8483 (.fork 8482 (.one 8482 Outputs.chunk08482) (.one 8483
    Outputs.chunk08483)) (.one 8484 Outputs.chunk08484)) (.fork 8485 (.one 8485 Outputs.chunk08485) (.one 8486
    Outputs.chunk08486))) (.fork 8488 (.fork 8487 (.one 8487 Outputs.chunk08487) (.one 8488 Outputs.chunk08488))
    (.fork 8489 (.one 8489 Outputs.chunk08489) (.one 8490 Outputs.chunk08490)))))))
  cstart := ChunkTree.get (.fork 74 (.one 74 CopyStarts.chunk00074) (.one 75 CopyStarts.chunk00075))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 152576 to 152583. -/
theorem rows000 : run test 152576 8 = true := by decide +kernel
/-- Rows 152584 to 152591. -/
theorem rows001 : run test 152584 8 = true := by decide +kernel
/-- Rows 152592 to 152599. -/
theorem rows002 : run test 152592 8 = true := by decide +kernel
/-- Rows 152600 to 152607. -/
theorem rows003 : run test 152600 8 = true := by decide +kernel
/-- Rows 152608 to 152615. -/
theorem rows004 : run test 152608 8 = true := by decide +kernel
/-- Rows 152616 to 152623. -/
theorem rows005 : run test 152616 8 = true := by decide +kernel
/-- Rows 152624 to 152631. -/
theorem rows006 : run test 152624 8 = true := by decide +kernel
/-- Rows 152632 to 152639. -/
theorem rows007 : run test 152632 8 = true := by decide +kernel
/-- Rows 152640 to 152647. -/
theorem rows008 : run test 152640 8 = true := by decide +kernel
/-- Rows 152648 to 152655. -/
theorem rows009 : run test 152648 8 = true := by decide +kernel
/-- Rows 152656 to 152663. -/
theorem rows010 : run test 152656 8 = true := by decide +kernel
/-- Rows 152664 to 152671. -/
theorem rows011 : run test 152664 8 = true := by decide +kernel
/-- Rows 152672 to 152679. -/
theorem rows012 : run test 152672 8 = true := by decide +kernel
/-- Rows 152680 to 152687. -/
theorem rows013 : run test 152680 8 = true := by decide +kernel
/-- Rows 152688 to 152695. -/
theorem rows014 : run test 152688 8 = true := by decide +kernel
/-- Rows 152696 to 152703. -/
theorem rows015 : run test 152696 8 = true := by decide +kernel
/-- Rows 152704 to 152711. -/
theorem rows016 : run test 152704 8 = true := by decide +kernel
/-- Rows 152712 to 152719. -/
theorem rows017 : run test 152712 8 = true := by decide +kernel
/-- Rows 152720 to 152727. -/
theorem rows018 : run test 152720 8 = true := by decide +kernel
/-- Rows 152728 to 152735. -/
theorem rows019 : run test 152728 8 = true := by decide +kernel
/-- Rows 152736 to 152743. -/
theorem rows020 : run test 152736 8 = true := by decide +kernel
/-- Rows 152744 to 152751. -/
theorem rows021 : run test 152744 8 = true := by decide +kernel
/-- Rows 152752 to 152759. -/
theorem rows022 : run test 152752 8 = true := by decide +kernel
/-- Rows 152760 to 152767. -/
theorem rows023 : run test 152760 8 = true := by decide +kernel
/-- Rows 152768 to 152775. -/
theorem rows024 : run test 152768 8 = true := by decide +kernel
/-- Rows 152776 to 152783. -/
theorem rows025 : run test 152776 8 = true := by decide +kernel
/-- Rows 152784 to 152791. -/
theorem rows026 : run test 152784 8 = true := by decide +kernel
/-- Rows 152792 to 152799. -/
theorem rows027 : run test 152792 8 = true := by decide +kernel
/-- Rows 152800 to 152807. -/
theorem rows028 : run test 152800 8 = true := by decide +kernel
/-- Rows 152808 to 152815. -/
theorem rows029 : run test 152808 8 = true := by decide +kernel
/-- Rows 152816 to 152823. -/
theorem rows030 : run test 152816 8 = true := by decide +kernel
/-- Rows 152824 to 152831. -/
theorem rows031 : run test 152824 8 = true := by decide +kernel
/-- Rows 152832 to 152839. -/
theorem rows032 : run test 152832 8 = true := by decide +kernel
/-- Rows 152840 to 152847. -/
theorem rows033 : run test 152840 8 = true := by decide +kernel
/-- Rows 152848 to 152855. -/
theorem rows034 : run test 152848 8 = true := by decide +kernel
/-- Rows 152856 to 152863. -/
theorem rows035 : run test 152856 8 = true := by decide +kernel
/-- Rows 152864 to 152871. -/
theorem rows036 : run test 152864 8 = true := by decide +kernel
/-- Rows 152872 to 152879. -/
theorem rows037 : run test 152872 8 = true := by decide +kernel
/-- Rows 152880 to 152887. -/
theorem rows038 : run test 152880 8 = true := by decide +kernel
/-- Rows 152888 to 152895. -/
theorem rows039 : run test 152888 8 = true := by decide +kernel
/-- Rows 152896 to 152903. -/
theorem rows040 : run test 152896 8 = true := by decide +kernel
/-- Rows 152904 to 152911. -/
theorem rows041 : run test 152904 8 = true := by decide +kernel
/-- Rows 152912 to 152919. -/
theorem rows042 : run test 152912 8 = true := by decide +kernel
/-- Rows 152920 to 152927. -/
theorem rows043 : run test 152920 8 = true := by decide +kernel
/-- Rows 152928 to 152935. -/
theorem rows044 : run test 152928 8 = true := by decide +kernel
/-- Rows 152936 to 152943. -/
theorem rows045 : run test 152936 8 = true := by decide +kernel
/-- Rows 152944 to 152951. -/
theorem rows046 : run test 152944 8 = true := by decide +kernel
/-- Rows 152952 to 152959. -/
theorem rows047 : run test 152952 8 = true := by decide +kernel
/-- Rows 152960 to 152967. -/
theorem rows048 : run test 152960 8 = true := by decide +kernel
/-- Rows 152968 to 152975. -/
theorem rows049 : run test 152968 8 = true := by decide +kernel
/-- Rows 152976 to 152983. -/
theorem rows050 : run test 152976 8 = true := by decide +kernel
/-- Rows 152984 to 152991. -/
theorem rows051 : run test 152984 8 = true := by decide +kernel
/-- Rows 152992 to 152999. -/
theorem rows052 : run test 152992 8 = true := by decide +kernel
/-- Rows 153000 to 153007. -/
theorem rows053 : run test 153000 8 = true := by decide +kernel
/-- Rows 153008 to 153015. -/
theorem rows054 : run test 153008 8 = true := by decide +kernel
/-- Rows 153016 to 153023. -/
theorem rows055 : run test 153016 8 = true := by decide +kernel
/-- Rows 153024 to 153031. -/
theorem rows056 : run test 153024 8 = true := by decide +kernel
/-- Rows 153032 to 153039. -/
theorem rows057 : run test 153032 8 = true := by decide +kernel
/-- Rows 153040 to 153047. -/
theorem rows058 : run test 153040 8 = true := by decide +kernel
/-- Rows 153048 to 153055. -/
theorem rows059 : run test 153048 8 = true := by decide +kernel
/-- Rows 153056 to 153063. -/
theorem rows060 : run test 153056 8 = true := by decide +kernel
/-- Rows 153064 to 153071. -/
theorem rows061 : run test 153064 8 = true := by decide +kernel
/-- Rows 153072 to 153079. -/
theorem rows062 : run test 153072 8 = true := by decide +kernel
/-- Rows 153080 to 153087. -/
theorem rows063 : run test 153080 8 = true := by decide +kernel
/-- Rows 153088 to 153095. -/
theorem rows064 : run test 153088 8 = true := by decide +kernel
/-- Rows 153096 to 153103. -/
theorem rows065 : run test 153096 8 = true := by decide +kernel
/-- Rows 153104 to 153111. -/
theorem rows066 : run test 153104 8 = true := by decide +kernel
/-- Rows 153112 to 153119. -/
theorem rows067 : run test 153112 8 = true := by decide +kernel
/-- Rows 153120 to 153127. -/
theorem rows068 : run test 153120 8 = true := by decide +kernel
/-- Rows 153128 to 153135. -/
theorem rows069 : run test 153128 8 = true := by decide +kernel
/-- Rows 153136 to 153143. -/
theorem rows070 : run test 153136 8 = true := by decide +kernel
/-- Rows 153144 to 153151. -/
theorem rows071 : run test 153144 8 = true := by decide +kernel
/-- Rows 153152 to 153159. -/
theorem rows072 : run test 153152 8 = true := by decide +kernel
/-- Rows 153160 to 153167. -/
theorem rows073 : run test 153160 8 = true := by decide +kernel
/-- Rows 153168 to 153175. -/
theorem rows074 : run test 153168 8 = true := by decide +kernel
/-- Rows 153176 to 153183. -/
theorem rows075 : run test 153176 8 = true := by decide +kernel
/-- Rows 153184 to 153191. -/
theorem rows076 : run test 153184 8 = true := by decide +kernel
/-- Rows 153192 to 153199. -/
theorem rows077 : run test 153192 8 = true := by decide +kernel
/-- Rows 153200 to 153207. -/
theorem rows078 : run test 153200 8 = true := by decide +kernel
/-- Rows 153208 to 153215. -/
theorem rows079 : run test 153208 8 = true := by decide +kernel
/-- Rows 153216 to 153223. -/
theorem rows080 : run test 153216 8 = true := by decide +kernel
/-- Rows 153224 to 153231. -/
theorem rows081 : run test 153224 8 = true := by decide +kernel
/-- Rows 153232 to 153239. -/
theorem rows082 : run test 153232 8 = true := by decide +kernel
/-- Rows 153240 to 153247. -/
theorem rows083 : run test 153240 8 = true := by decide +kernel
/-- Rows 153248 to 153255. -/
theorem rows084 : run test 153248 8 = true := by decide +kernel
/-- Rows 153256 to 153263. -/
theorem rows085 : run test 153256 8 = true := by decide +kernel
/-- Rows 153264 to 153271. -/
theorem rows086 : run test 153264 8 = true := by decide +kernel
/-- Rows 153272 to 153279. -/
theorem rows087 : run test 153272 8 = true := by decide +kernel
/-- Rows 153280 to 153287. -/
theorem rows088 : run test 153280 8 = true := by decide +kernel
/-- Rows 153288 to 153295. -/
theorem rows089 : run test 153288 8 = true := by decide +kernel
/-- Rows 153296 to 153303. -/
theorem rows090 : run test 153296 8 = true := by decide +kernel
/-- Rows 153304 to 153311. -/
theorem rows091 : run test 153304 8 = true := by decide +kernel
/-- Rows 153312 to 153319. -/
theorem rows092 : run test 153312 8 = true := by decide +kernel
/-- Rows 153320 to 153327. -/
theorem rows093 : run test 153320 8 = true := by decide +kernel
/-- Rows 153328 to 153335. -/
theorem rows094 : run test 153328 8 = true := by decide +kernel
/-- Rows 153336 to 153343. -/
theorem rows095 : run test 153336 8 = true := by decide +kernel
/-- Rows 153344 to 153351. -/
theorem rows096 : run test 153344 8 = true := by decide +kernel
/-- Rows 153352 to 153359. -/
theorem rows097 : run test 153352 8 = true := by decide +kernel
/-- Rows 153360 to 153367. -/
theorem rows098 : run test 153360 8 = true := by decide +kernel
/-- Rows 153368 to 153375. -/
theorem rows099 : run test 153368 8 = true := by decide +kernel
/-- Rows 153376 to 153383. -/
theorem rows100 : run test 153376 8 = true := by decide +kernel
/-- Rows 153384 to 153391. -/
theorem rows101 : run test 153384 8 = true := by decide +kernel
/-- Rows 153392 to 153399. -/
theorem rows102 : run test 153392 8 = true := by decide +kernel
/-- Rows 153400 to 153407. -/
theorem rows103 : run test 153400 8 = true := by decide +kernel
/-- Rows 153408 to 153415. -/
theorem rows104 : run test 153408 8 = true := by decide +kernel
/-- Rows 153416 to 153423. -/
theorem rows105 : run test 153416 8 = true := by decide +kernel
/-- Rows 153424 to 153431. -/
theorem rows106 : run test 153424 8 = true := by decide +kernel
/-- Rows 153432 to 153439. -/
theorem rows107 : run test 153432 8 = true := by decide +kernel
/-- Rows 153440 to 153447. -/
theorem rows108 : run test 153440 8 = true := by decide +kernel
/-- Rows 153448 to 153455. -/
theorem rows109 : run test 153448 8 = true := by decide +kernel
/-- Rows 153456 to 153463. -/
theorem rows110 : run test 153456 8 = true := by decide +kernel
/-- Rows 153464 to 153471. -/
theorem rows111 : run test 153464 8 = true := by decide +kernel
/-- Rows 153472 to 153479. -/
theorem rows112 : run test 153472 8 = true := by decide +kernel
/-- Rows 153480 to 153487. -/
theorem rows113 : run test 153480 8 = true := by decide +kernel
/-- Rows 153488 to 153495. -/
theorem rows114 : run test 153488 8 = true := by decide +kernel
/-- Rows 153496 to 153503. -/
theorem rows115 : run test 153496 8 = true := by decide +kernel
/-- Rows 153504 to 153511. -/
theorem rows116 : run test 153504 8 = true := by decide +kernel
/-- Rows 153512 to 153519. -/
theorem rows117 : run test 153512 8 = true := by decide +kernel
/-- Rows 153520 to 153527. -/
theorem rows118 : run test 153520 8 = true := by decide +kernel
/-- Rows 153528 to 153535. -/
theorem rows119 : run test 153528 8 = true := by decide +kernel
/-- Rows 153536 to 153543. -/
theorem rows120 : run test 153536 8 = true := by decide +kernel
/-- Rows 153544 to 153551. -/
theorem rows121 : run test 153544 8 = true := by decide +kernel
/-- Rows 153552 to 153559. -/
theorem rows122 : run test 153552 8 = true := by decide +kernel
/-- Rows 153560 to 153567. -/
theorem rows123 : run test 153560 8 = true := by decide +kernel
/-- Rows 153568 to 153575. -/
theorem rows124 : run test 153568 8 = true := by decide +kernel
/-- Rows 153576 to 153583. -/
theorem rows125 : run test 153576 8 = true := by decide +kernel
/-- Rows 153584 to 153591. -/
theorem rows126 : run test 153584 8 = true := by decide +kernel
/-- Rows 153592 to 153599. -/
theorem rows127 : run test 153592 8 = true := by decide +kernel

/-- Rows 152576 to 152703 pass. -/
theorem upto0016 : Upto test 152576 128 :=
  Upto.nil (p := test) (a := 152576) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 152576 to 152831 pass. -/
theorem upto0032 : Upto test 152576 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 152576 to 152959 pass. -/
theorem upto0048 : Upto test 152576 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 152576 to 153087 pass. -/
theorem upto0064 : Upto test 152576 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 152576 to 153215 pass. -/
theorem upto0080 : Upto test 152576 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 152576 to 153343 pass. -/
theorem upto0096 : Upto test 152576 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 152576 to 153471 pass. -/
theorem upto0112 : Upto test 152576 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 152576 to 153599 pass. -/
theorem rows : Upto test 152576 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part149
