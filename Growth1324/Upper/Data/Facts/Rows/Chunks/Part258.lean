import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part109
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part163

/-! Rows 264192 to 265215 of the row test, window 258 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part258` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part258
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[528,529,543,611,793,794,795,805,806,939,941,951,999,1001,1031,1032,
    1033,1034,1035],[258],[66,67,76,99,100,117,118,124,125,128,129],[7737,7738,7739,7740,7741,7742,7743,7889,7890,
    7891,7892,7893,7894,8536,8537,8538,8539,8540,8541,10656,10657,10658,10659,10660,10661,10662,10670,10671,10672,
    10673,10674,10675,10676,10735,10736,10737,10738,10739,10740,12124,12125,12126,12127,12128,12138,12139,12140,12141,
    12142,12204,12205,12548,12561,12746,12747,12748,12749,12750,12751,12752,12753,12754,12755,12756,12757,12758,12759,
    12760,12761,12762],[66,76,117,118,129],[579,580,587,827,828,829],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 939 (.fork 793 (.fork 543 (.fork 529 (.fork 528 (.one 528 Edges.chunk00528) (.one 529
    Edges.chunk00529)) (.one 543 Edges.chunk00543)) (.fork 611 (.one 611 Edges.chunk00611) (.one 793
    Edges.chunk00793))) (.fork 805 (.fork 795 (.fork 794 (.one 794 Edges.chunk00794) (.one 795 Edges.chunk00795))
    (.one 805 Edges.chunk00805)) (.fork 806 (.one 806 Edges.chunk00806) (.one 939 Edges.chunk00939)))) (.fork 1031
    (.fork 999 (.fork 951 (.fork 941 (.one 941 Edges.chunk00941) (.one 951 Edges.chunk00951)) (.one 999
    Edges.chunk00999)) (.fork 1001 (.one 1001 Edges.chunk01001) (.one 1031 Edges.chunk01031))) (.fork 1033
    (.fork 1032 (.one 1032 Edges.chunk01032) (.one 1033 Edges.chunk01033)) (.fork 1034 (.one 1034 Edges.chunk01034)
    (.one 1035 Edges.chunk01035)))))
  gauge := ChunkTree.get (.one 258 Gauges.chunk00258)
  start := ChunkTree.get (.fork 117 (.fork 76 (.fork 67 (.fork 66 (.one 66 OutputStarts.chunk00066) (.one 67
    OutputStarts.chunk00067)) (.one 76 OutputStarts.chunk00076)) (.fork 100 (.fork 99 (.one 99
    OutputStarts.chunk00099) (.one 100 OutputStarts.chunk00100)) (.one 117 OutputStarts.chunk00117))) (.fork 125
    (.fork 124 (.fork 118 (.one 118 OutputStarts.chunk00118) (.one 124 OutputStarts.chunk00124)) (.one 125
    OutputStarts.chunk00125)) (.fork 128 (.one 128 OutputStarts.chunk00128) (.one 129 OutputStarts.chunk00129))))
  out := ChunkTree.get (.fork 10736 (.fork 8540 (.fork 7890 (.fork 7741 (.fork 7739 (.fork 7738 (.fork 7737
    (.one 7737 Outputs.chunk07737) (.one 7738 Outputs.chunk07738)) (.one 7739 Outputs.chunk07739)) (.fork 7740
    (.one 7740 Outputs.chunk07740) (.one 7741 Outputs.chunk07741))) (.fork 7743 (.fork 7742 (.one 7742
    Outputs.chunk07742) (.one 7743 Outputs.chunk07743)) (.fork 7889 (.one 7889 Outputs.chunk07889) (.one 7890
    Outputs.chunk07890)))) (.fork 8536 (.fork 7893 (.fork 7892 (.fork 7891 (.one 7891 Outputs.chunk07891) (.one 7892
    Outputs.chunk07892)) (.one 7893 Outputs.chunk07893)) (.fork 7894 (.one 7894 Outputs.chunk07894) (.one 8536
    Outputs.chunk08536))) (.fork 8538 (.fork 8537 (.one 8537 Outputs.chunk08537) (.one 8538 Outputs.chunk08538))
    (.fork 8539 (.one 8539 Outputs.chunk08539) (.one 8540 Outputs.chunk08540))))) (.fork 10670 (.fork 10659
    (.fork 10657 (.fork 10656 (.fork 8541 (.one 8541 Outputs.chunk08541) (.one 10656 Outputs.chunk10656)) (.one 10657
    Outputs.chunk10657)) (.fork 10658 (.one 10658 Outputs.chunk10658) (.one 10659 Outputs.chunk10659))) (.fork 10661
    (.fork 10660 (.one 10660 Outputs.chunk10660) (.one 10661 Outputs.chunk10661)) (.fork 10662 (.one 10662
    Outputs.chunk10662) (.one 10670 Outputs.chunk10670)))) (.fork 10674 (.fork 10672 (.fork 10671 (.one 10671
    Outputs.chunk10671) (.one 10672 Outputs.chunk10672)) (.fork 10673 (.one 10673 Outputs.chunk10673) (.one 10674
    Outputs.chunk10674))) (.fork 10676 (.fork 10675 (.one 10675 Outputs.chunk10675) (.one 10676 Outputs.chunk10676))
    (.fork 10735 (.one 10735 Outputs.chunk10735) (.one 10736 Outputs.chunk10736)))))) (.fork 12561 (.fork 12128
    (.fork 12124 (.fork 10739 (.fork 10738 (.fork 10737 (.one 10737 Outputs.chunk10737) (.one 10738
    Outputs.chunk10738)) (.one 10739 Outputs.chunk10739)) (.fork 10740 (.one 10740 Outputs.chunk10740) (.one 12124
    Outputs.chunk12124))) (.fork 12126 (.fork 12125 (.one 12125 Outputs.chunk12125) (.one 12126 Outputs.chunk12126))
    (.fork 12127 (.one 12127 Outputs.chunk12127) (.one 12128 Outputs.chunk12128)))) (.fork 12142 (.fork 12140
    (.fork 12139 (.fork 12138 (.one 12138 Outputs.chunk12138) (.one 12139 Outputs.chunk12139)) (.one 12140
    Outputs.chunk12140)) (.fork 12141 (.one 12141 Outputs.chunk12141) (.one 12142 Outputs.chunk12142))) (.fork 12205
    (.fork 12204 (.one 12204 Outputs.chunk12204) (.one 12205 Outputs.chunk12205)) (.fork 12548 (.one 12548
    Outputs.chunk12548) (.one 12561 Outputs.chunk12561))))) (.fork 12754 (.fork 12750 (.fork 12748 (.fork 12747
    (.fork 12746 (.one 12746 Outputs.chunk12746) (.one 12747 Outputs.chunk12747)) (.one 12748 Outputs.chunk12748))
    (.fork 12749 (.one 12749 Outputs.chunk12749) (.one 12750 Outputs.chunk12750))) (.fork 12752 (.fork 12751
    (.one 12751 Outputs.chunk12751) (.one 12752 Outputs.chunk12752)) (.fork 12753 (.one 12753 Outputs.chunk12753)
    (.one 12754 Outputs.chunk12754)))) (.fork 12758 (.fork 12756 (.fork 12755 (.one 12755 Outputs.chunk12755)
    (.one 12756 Outputs.chunk12756)) (.fork 12757 (.one 12757 Outputs.chunk12757) (.one 12758 Outputs.chunk12758)))
    (.fork 12760 (.fork 12759 (.one 12759 Outputs.chunk12759) (.one 12760 Outputs.chunk12760)) (.fork 12761
    (.one 12761 Outputs.chunk12761) (.one 12762 Outputs.chunk12762)))))))
  cstart := ChunkTree.get (.fork 117 (.fork 76 (.fork 66 (.one 66 CopyStarts.chunk00066) (.one 76
    CopyStarts.chunk00076)) (.one 117 CopyStarts.chunk00117)) (.fork 118 (.one 118 CopyStarts.chunk00118) (.one 129
    CopyStarts.chunk00129)))
  copy := ChunkTree.get (.fork 587 (.fork 580 (.fork 579 (.one 579 Copies.chunk00579) (.one 580 Copies.chunk00580))
    (.one 587 Copies.chunk00587)) (.fork 828 (.fork 827 (.one 827 Copies.chunk00827) (.one 828 Copies.chunk00828))
    (.one 829 Copies.chunk00829)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 264192 to 264199. -/
theorem rows000 : run test 264192 8 = true := by decide +kernel
/-- Rows 264200 to 264207. -/
theorem rows001 : run test 264200 8 = true := by decide +kernel
/-- Rows 264208 to 264215. -/
theorem rows002 : run test 264208 8 = true := by decide +kernel
/-- Rows 264216 to 264223. -/
theorem rows003 : run test 264216 8 = true := by decide +kernel
/-- Rows 264224 to 264231. -/
theorem rows004 : run test 264224 8 = true := by decide +kernel
/-- Rows 264232 to 264239. -/
theorem rows005 : run test 264232 8 = true := by decide +kernel
/-- Rows 264240 to 264247. -/
theorem rows006 : run test 264240 8 = true := by decide +kernel
/-- Rows 264248 to 264255. -/
theorem rows007 : run test 264248 8 = true := by decide +kernel
/-- Rows 264256 to 264263. -/
theorem rows008 : run test 264256 8 = true := by decide +kernel
/-- Rows 264264 to 264271. -/
theorem rows009 : run test 264264 8 = true := by decide +kernel
/-- Rows 264272 to 264279. -/
theorem rows010 : run test 264272 8 = true := by decide +kernel
/-- Rows 264280 to 264287. -/
theorem rows011 : run test 264280 8 = true := by decide +kernel
/-- Rows 264288 to 264295. -/
theorem rows012 : run test 264288 8 = true := by decide +kernel
/-- Rows 264296 to 264303. -/
theorem rows013 : run test 264296 8 = true := by decide +kernel
/-- Rows 264304 to 264311. -/
theorem rows014 : run test 264304 8 = true := by decide +kernel
/-- Rows 264312 to 264319. -/
theorem rows015 : run test 264312 8 = true := by decide +kernel
/-- Rows 264320 to 264327. -/
theorem rows016 : run test 264320 8 = true := by decide +kernel
/-- Rows 264328 to 264335. -/
theorem rows017 : run test 264328 8 = true := by decide +kernel
/-- Rows 264336 to 264343. -/
theorem rows018 : run test 264336 8 = true := by decide +kernel
/-- Rows 264344 to 264351. -/
theorem rows019 : run test 264344 8 = true := by decide +kernel
/-- Rows 264352 to 264359. -/
theorem rows020 : run test 264352 8 = true := by decide +kernel
/-- Rows 264360 to 264367. -/
theorem rows021 : run test 264360 8 = true := by decide +kernel
/-- Rows 264368 to 264375. -/
theorem rows022 : run test 264368 8 = true := by decide +kernel
/-- Rows 264376 to 264383. -/
theorem rows023 : run test 264376 8 = true := by decide +kernel
/-- Rows 264384 to 264391. -/
theorem rows024 : run test 264384 8 = true := by decide +kernel
/-- Rows 264392 to 264399. -/
theorem rows025 : run test 264392 8 = true := by decide +kernel
/-- Rows 264400 to 264407. -/
theorem rows026 : run test 264400 8 = true := by decide +kernel
/-- Rows 264408 to 264415. -/
theorem rows027 : run test 264408 8 = true := by decide +kernel
/-- Rows 264416 to 264423. -/
theorem rows028 : run test 264416 8 = true := by decide +kernel
/-- Rows 264424 to 264431. -/
theorem rows029 : run test 264424 8 = true := by decide +kernel
/-- Rows 264432 to 264439. -/
theorem rows030 : run test 264432 8 = true := by decide +kernel
/-- Rows 264440 to 264447. -/
theorem rows031 : run test 264440 8 = true := by decide +kernel
/-- Rows 264448 to 264455. -/
theorem rows032 : run test 264448 8 = true := by decide +kernel
/-- Rows 264456 to 264463. -/
theorem rows033 : run test 264456 8 = true := by decide +kernel
/-- Rows 264464 to 264471. -/
theorem rows034 : run test 264464 8 = true := by decide +kernel
/-- Rows 264472 to 264479. -/
theorem rows035 : run test 264472 8 = true := by decide +kernel
/-- Rows 264480 to 264487. -/
theorem rows036 : run test 264480 8 = true := by decide +kernel
/-- Rows 264488 to 264495. -/
theorem rows037 : run test 264488 8 = true := by decide +kernel
/-- Rows 264496 to 264503. -/
theorem rows038 : run test 264496 8 = true := by decide +kernel
/-- Rows 264504 to 264511. -/
theorem rows039 : run test 264504 8 = true := by decide +kernel
/-- Rows 264512 to 264519. -/
theorem rows040 : run test 264512 8 = true := by decide +kernel
/-- Rows 264520 to 264527. -/
theorem rows041 : run test 264520 8 = true := by decide +kernel
/-- Rows 264528 to 264535. -/
theorem rows042 : run test 264528 8 = true := by decide +kernel
/-- Rows 264536 to 264543. -/
theorem rows043 : run test 264536 8 = true := by decide +kernel
/-- Rows 264544 to 264551. -/
theorem rows044 : run test 264544 8 = true := by decide +kernel
/-- Rows 264552 to 264559. -/
theorem rows045 : run test 264552 8 = true := by decide +kernel
/-- Rows 264560 to 264567. -/
theorem rows046 : run test 264560 8 = true := by decide +kernel
/-- Rows 264568 to 264575. -/
theorem rows047 : run test 264568 8 = true := by decide +kernel
/-- Rows 264576 to 264583. -/
theorem rows048 : run test 264576 8 = true := by decide +kernel
/-- Rows 264584 to 264591. -/
theorem rows049 : run test 264584 8 = true := by decide +kernel
/-- Rows 264592 to 264599. -/
theorem rows050 : run test 264592 8 = true := by decide +kernel
/-- Rows 264600 to 264607. -/
theorem rows051 : run test 264600 8 = true := by decide +kernel
/-- Rows 264608 to 264615. -/
theorem rows052 : run test 264608 8 = true := by decide +kernel
/-- Rows 264616 to 264623. -/
theorem rows053 : run test 264616 8 = true := by decide +kernel
/-- Rows 264624 to 264631. -/
theorem rows054 : run test 264624 8 = true := by decide +kernel
/-- Rows 264632 to 264639. -/
theorem rows055 : run test 264632 8 = true := by decide +kernel
/-- Rows 264640 to 264647. -/
theorem rows056 : run test 264640 8 = true := by decide +kernel
/-- Rows 264648 to 264655. -/
theorem rows057 : run test 264648 8 = true := by decide +kernel
/-- Rows 264656 to 264663. -/
theorem rows058 : run test 264656 8 = true := by decide +kernel
/-- Rows 264664 to 264671. -/
theorem rows059 : run test 264664 8 = true := by decide +kernel
/-- Rows 264672 to 264679. -/
theorem rows060 : run test 264672 8 = true := by decide +kernel
/-- Rows 264680 to 264687. -/
theorem rows061 : run test 264680 8 = true := by decide +kernel
/-- Rows 264688 to 264695. -/
theorem rows062 : run test 264688 8 = true := by decide +kernel
/-- Rows 264696 to 264703. -/
theorem rows063 : run test 264696 8 = true := by decide +kernel
/-- Rows 264704 to 264711. -/
theorem rows064 : run test 264704 8 = true := by decide +kernel
/-- Rows 264712 to 264719. -/
theorem rows065 : run test 264712 8 = true := by decide +kernel
/-- Rows 264720 to 264727. -/
theorem rows066 : run test 264720 8 = true := by decide +kernel
/-- Rows 264728 to 264735. -/
theorem rows067 : run test 264728 8 = true := by decide +kernel
/-- Rows 264736 to 264743. -/
theorem rows068 : run test 264736 8 = true := by decide +kernel
/-- Rows 264744 to 264751. -/
theorem rows069 : run test 264744 8 = true := by decide +kernel
/-- Rows 264752 to 264759. -/
theorem rows070 : run test 264752 8 = true := by decide +kernel
/-- Rows 264760 to 264767. -/
theorem rows071 : run test 264760 8 = true := by decide +kernel
/-- Rows 264768 to 264775. -/
theorem rows072 : run test 264768 8 = true := by decide +kernel
/-- Rows 264776 to 264783. -/
theorem rows073 : run test 264776 8 = true := by decide +kernel
/-- Rows 264784 to 264791. -/
theorem rows074 : run test 264784 8 = true := by decide +kernel
/-- Rows 264792 to 264799. -/
theorem rows075 : run test 264792 8 = true := by decide +kernel
/-- Rows 264800 to 264807. -/
theorem rows076 : run test 264800 8 = true := by decide +kernel
/-- Rows 264808 to 264815. -/
theorem rows077 : run test 264808 8 = true := by decide +kernel
/-- Rows 264816 to 264823. -/
theorem rows078 : run test 264816 8 = true := by decide +kernel
/-- Rows 264824 to 264831. -/
theorem rows079 : run test 264824 8 = true := by decide +kernel
/-- Rows 264832 to 264839. -/
theorem rows080 : run test 264832 8 = true := by decide +kernel
/-- Rows 264840 to 264847. -/
theorem rows081 : run test 264840 8 = true := by decide +kernel
/-- Rows 264848 to 264855. -/
theorem rows082 : run test 264848 8 = true := by decide +kernel
/-- Rows 264856 to 264863. -/
theorem rows083 : run test 264856 8 = true := by decide +kernel
/-- Rows 264864 to 264871. -/
theorem rows084 : run test 264864 8 = true := by decide +kernel
/-- Rows 264872 to 264879. -/
theorem rows085 : run test 264872 8 = true := by decide +kernel
/-- Rows 264880 to 264887. -/
theorem rows086 : run test 264880 8 = true := by decide +kernel
/-- Rows 264888 to 264895. -/
theorem rows087 : run test 264888 8 = true := by decide +kernel
/-- Rows 264896 to 264903. -/
theorem rows088 : run test 264896 8 = true := by decide +kernel
/-- Rows 264904 to 264911. -/
theorem rows089 : run test 264904 8 = true := by decide +kernel
/-- Rows 264912 to 264919. -/
theorem rows090 : run test 264912 8 = true := by decide +kernel
/-- Rows 264920 to 264927. -/
theorem rows091 : run test 264920 8 = true := by decide +kernel
/-- Rows 264928 to 264935. -/
theorem rows092 : run test 264928 8 = true := by decide +kernel
/-- Rows 264936 to 264943. -/
theorem rows093 : run test 264936 8 = true := by decide +kernel
/-- Rows 264944 to 264951. -/
theorem rows094 : run test 264944 8 = true := by decide +kernel
/-- Rows 264952 to 264959. -/
theorem rows095 : run test 264952 8 = true := by decide +kernel
/-- Rows 264960 to 264967. -/
theorem rows096 : run test 264960 8 = true := by decide +kernel
/-- Rows 264968 to 264975. -/
theorem rows097 : run test 264968 8 = true := by decide +kernel
/-- Rows 264976 to 264983. -/
theorem rows098 : run test 264976 8 = true := by decide +kernel
/-- Rows 264984 to 264991. -/
theorem rows099 : run test 264984 8 = true := by decide +kernel
/-- Rows 264992 to 264999. -/
theorem rows100 : run test 264992 8 = true := by decide +kernel
/-- Rows 265000 to 265007. -/
theorem rows101 : run test 265000 8 = true := by decide +kernel
/-- Rows 265008 to 265015. -/
theorem rows102 : run test 265008 8 = true := by decide +kernel
/-- Rows 265016 to 265023. -/
theorem rows103 : run test 265016 8 = true := by decide +kernel
/-- Rows 265024 to 265031. -/
theorem rows104 : run test 265024 8 = true := by decide +kernel
/-- Rows 265032 to 265039. -/
theorem rows105 : run test 265032 8 = true := by decide +kernel
/-- Rows 265040 to 265047. -/
theorem rows106 : run test 265040 8 = true := by decide +kernel
/-- Rows 265048 to 265055. -/
theorem rows107 : run test 265048 8 = true := by decide +kernel
/-- Rows 265056 to 265063. -/
theorem rows108 : run test 265056 8 = true := by decide +kernel
/-- Rows 265064 to 265071. -/
theorem rows109 : run test 265064 8 = true := by decide +kernel
/-- Rows 265072 to 265079. -/
theorem rows110 : run test 265072 8 = true := by decide +kernel
/-- Rows 265080 to 265087. -/
theorem rows111 : run test 265080 8 = true := by decide +kernel
/-- Rows 265088 to 265095. -/
theorem rows112 : run test 265088 8 = true := by decide +kernel
/-- Rows 265096 to 265103. -/
theorem rows113 : run test 265096 8 = true := by decide +kernel
/-- Rows 265104 to 265111. -/
theorem rows114 : run test 265104 8 = true := by decide +kernel
/-- Rows 265112 to 265119. -/
theorem rows115 : run test 265112 8 = true := by decide +kernel
/-- Rows 265120 to 265127. -/
theorem rows116 : run test 265120 8 = true := by decide +kernel
/-- Rows 265128 to 265135. -/
theorem rows117 : run test 265128 8 = true := by decide +kernel
/-- Rows 265136 to 265143. -/
theorem rows118 : run test 265136 8 = true := by decide +kernel
/-- Rows 265144 to 265151. -/
theorem rows119 : run test 265144 8 = true := by decide +kernel
/-- Rows 265152 to 265159. -/
theorem rows120 : run test 265152 8 = true := by decide +kernel
/-- Rows 265160 to 265167. -/
theorem rows121 : run test 265160 8 = true := by decide +kernel
/-- Rows 265168 to 265175. -/
theorem rows122 : run test 265168 8 = true := by decide +kernel
/-- Rows 265176 to 265183. -/
theorem rows123 : run test 265176 8 = true := by decide +kernel
/-- Rows 265184 to 265191. -/
theorem rows124 : run test 265184 8 = true := by decide +kernel
/-- Rows 265192 to 265199. -/
theorem rows125 : run test 265192 8 = true := by decide +kernel
/-- Rows 265200 to 265207. -/
theorem rows126 : run test 265200 8 = true := by decide +kernel
/-- Rows 265208 to 265215. -/
theorem rows127 : run test 265208 8 = true := by decide +kernel

/-- Rows 264192 to 264319 pass. -/
theorem upto0016 : Upto test 264192 128 :=
  Upto.nil (p := test) (a := 264192) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 264192 to 264447 pass. -/
theorem upto0032 : Upto test 264192 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 264192 to 264575 pass. -/
theorem upto0048 : Upto test 264192 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 264192 to 264703 pass. -/
theorem upto0064 : Upto test 264192 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 264192 to 264831 pass. -/
theorem upto0080 : Upto test 264192 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 264192 to 264959 pass. -/
theorem upto0096 : Upto test 264192 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 264192 to 265087 pass. -/
theorem upto0112 : Upto test 264192 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 264192 to 265215 pass. -/
theorem rows : Upto test 264192 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part258
