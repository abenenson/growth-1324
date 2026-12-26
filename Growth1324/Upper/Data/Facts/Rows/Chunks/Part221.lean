import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part148

/-! Rows 226304 to 227327 of the row test, window 221 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part221` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part221
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[359,361,362,712,713,714,715,867,869,883,884,885,886,887],[221],[44,
    45,89,108,110,111],[4815,4816,4817,4818,4819,4820,4821,4822,4823,4824,4825,4826,4827,4883,4884,4885,4886,4887,
    4888,4889,4890,9735,9736,9737,9738,9739,9740,9741,9742,9743,9744,9745,9755,9756,9757,9758,9759,9760,9761,9762,
    9763,11418,11419,11420,11421,11422,11423,11424,11427,11428,11439,11441,11442,11443,11444,11445,11446,11582,11583,
    11584,11585,11586,11587,11588,11589,11590,11591,11592,11593,11594,11595,11596,11597,11598,11599,11600,11601,11602,
    11603,11604,11605],[45,89,108,110,111],[424,683,793,794],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 715 (.fork 712 (.fork 361 (.fork 359 (.one 359 Edges.chunk00359) (.one 361
    Edges.chunk00361)) (.fork 362 (.one 362 Edges.chunk00362) (.one 712 Edges.chunk00712))) (.fork 714 (.fork 713
    (.one 713 Edges.chunk00713) (.one 714 Edges.chunk00714)) (.one 715 Edges.chunk00715))) (.fork 884 (.fork 869
    (.fork 867 (.one 867 Edges.chunk00867) (.one 869 Edges.chunk00869)) (.fork 883 (.one 883 Edges.chunk00883)
    (.one 884 Edges.chunk00884))) (.fork 886 (.fork 885 (.one 885 Edges.chunk00885) (.one 886 Edges.chunk00886))
    (.one 887 Edges.chunk00887))))
  gauge := ChunkTree.get (.one 221 Gauges.chunk00221)
  start := ChunkTree.get (.fork 89 (.fork 45 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 45
    OutputStarts.chunk00045)) (.one 89 OutputStarts.chunk00089)) (.fork 110 (.fork 108 (.one 108
    OutputStarts.chunk00108) (.one 110 OutputStarts.chunk00110)) (.one 111 OutputStarts.chunk00111)))
  out := ChunkTree.get (.fork 9763 (.fork 4890 (.fork 4825 (.fork 4820 (.fork 4817 (.fork 4816 (.fork 4815 (.one 4815
    Outputs.chunk04815) (.one 4816 Outputs.chunk04816)) (.one 4817 Outputs.chunk04817)) (.fork 4819 (.fork 4818
    (.one 4818 Outputs.chunk04818) (.one 4819 Outputs.chunk04819)) (.one 4820 Outputs.chunk04820))) (.fork 4823
    (.fork 4822 (.fork 4821 (.one 4821 Outputs.chunk04821) (.one 4822 Outputs.chunk04822)) (.one 4823
    Outputs.chunk04823)) (.fork 4824 (.one 4824 Outputs.chunk04824) (.one 4825 Outputs.chunk04825)))) (.fork 4885
    (.fork 4883 (.fork 4827 (.fork 4826 (.one 4826 Outputs.chunk04826) (.one 4827 Outputs.chunk04827)) (.one 4883
    Outputs.chunk04883)) (.fork 4884 (.one 4884 Outputs.chunk04884) (.one 4885 Outputs.chunk04885))) (.fork 4888
    (.fork 4887 (.fork 4886 (.one 4886 Outputs.chunk04886) (.one 4887 Outputs.chunk04887)) (.one 4888
    Outputs.chunk04888)) (.fork 4889 (.one 4889 Outputs.chunk04889) (.one 4890 Outputs.chunk04890))))) (.fork 9744
    (.fork 9739 (.fork 9737 (.fork 9736 (.fork 9735 (.one 9735 Outputs.chunk09735) (.one 9736 Outputs.chunk09736))
    (.one 9737 Outputs.chunk09737)) (.fork 9738 (.one 9738 Outputs.chunk09738) (.one 9739 Outputs.chunk09739)))
    (.fork 9742 (.fork 9741 (.fork 9740 (.one 9740 Outputs.chunk09740) (.one 9741 Outputs.chunk09741)) (.one 9742
    Outputs.chunk09742)) (.fork 9743 (.one 9743 Outputs.chunk09743) (.one 9744 Outputs.chunk09744)))) (.fork 9758
    (.fork 9756 (.fork 9755 (.fork 9745 (.one 9745 Outputs.chunk09745) (.one 9755 Outputs.chunk09755)) (.one 9756
    Outputs.chunk09756)) (.fork 9757 (.one 9757 Outputs.chunk09757) (.one 9758 Outputs.chunk09758))) (.fork 9761
    (.fork 9760 (.fork 9759 (.one 9759 Outputs.chunk09759) (.one 9760 Outputs.chunk09760)) (.one 9761
    Outputs.chunk09761)) (.fork 9762 (.one 9762 Outputs.chunk09762) (.one 9763 Outputs.chunk09763)))))) (.fork 11585
    (.fork 11439 (.fork 11422 (.fork 11420 (.fork 11419 (.fork 11418 (.one 11418 Outputs.chunk11418) (.one 11419
    Outputs.chunk11419)) (.one 11420 Outputs.chunk11420)) (.fork 11421 (.one 11421 Outputs.chunk11421) (.one 11422
    Outputs.chunk11422))) (.fork 11427 (.fork 11424 (.fork 11423 (.one 11423 Outputs.chunk11423) (.one 11424
    Outputs.chunk11424)) (.one 11427 Outputs.chunk11427)) (.fork 11428 (.one 11428 Outputs.chunk11428) (.one 11439
    Outputs.chunk11439)))) (.fork 11445 (.fork 11443 (.fork 11442 (.fork 11441 (.one 11441 Outputs.chunk11441)
    (.one 11442 Outputs.chunk11442)) (.one 11443 Outputs.chunk11443)) (.fork 11444 (.one 11444 Outputs.chunk11444)
    (.one 11445 Outputs.chunk11445))) (.fork 11583 (.fork 11582 (.fork 11446 (.one 11446 Outputs.chunk11446)
    (.one 11582 Outputs.chunk11582)) (.one 11583 Outputs.chunk11583)) (.fork 11584 (.one 11584 Outputs.chunk11584)
    (.one 11585 Outputs.chunk11585))))) (.fork 11595 (.fork 11590 (.fork 11588 (.fork 11587 (.fork 11586 (.one 11586
    Outputs.chunk11586) (.one 11587 Outputs.chunk11587)) (.one 11588 Outputs.chunk11588)) (.fork 11589 (.one 11589
    Outputs.chunk11589) (.one 11590 Outputs.chunk11590))) (.fork 11593 (.fork 11592 (.fork 11591 (.one 11591
    Outputs.chunk11591) (.one 11592 Outputs.chunk11592)) (.one 11593 Outputs.chunk11593)) (.fork 11594 (.one 11594
    Outputs.chunk11594) (.one 11595 Outputs.chunk11595)))) (.fork 11600 (.fork 11598 (.fork 11597 (.fork 11596
    (.one 11596 Outputs.chunk11596) (.one 11597 Outputs.chunk11597)) (.one 11598 Outputs.chunk11598)) (.fork 11599
    (.one 11599 Outputs.chunk11599) (.one 11600 Outputs.chunk11600))) (.fork 11603 (.fork 11602 (.fork 11601
    (.one 11601 Outputs.chunk11601) (.one 11602 Outputs.chunk11602)) (.one 11603 Outputs.chunk11603)) (.fork 11604
    (.one 11604 Outputs.chunk11604) (.one 11605 Outputs.chunk11605)))))))
  cstart := ChunkTree.get (.fork 108 (.fork 89 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 89
    CopyStarts.chunk00089)) (.one 108 CopyStarts.chunk00108)) (.fork 110 (.one 110 CopyStarts.chunk00110) (.one 111
    CopyStarts.chunk00111)))
  copy := ChunkTree.get (.fork 683 (.fork 424 (.one 424 Copies.chunk00424) (.one 683 Copies.chunk00683)) (.fork 793
    (.one 793 Copies.chunk00793) (.one 794 Copies.chunk00794)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 226304 to 226311. -/
theorem rows000 : run test 226304 8 = true := by decide +kernel
/-- Rows 226312 to 226319. -/
theorem rows001 : run test 226312 8 = true := by decide +kernel
/-- Rows 226320 to 226327. -/
theorem rows002 : run test 226320 8 = true := by decide +kernel
/-- Rows 226328 to 226335. -/
theorem rows003 : run test 226328 8 = true := by decide +kernel
/-- Rows 226336 to 226343. -/
theorem rows004 : run test 226336 8 = true := by decide +kernel
/-- Rows 226344 to 226351. -/
theorem rows005 : run test 226344 8 = true := by decide +kernel
/-- Rows 226352 to 226359. -/
theorem rows006 : run test 226352 8 = true := by decide +kernel
/-- Rows 226360 to 226367. -/
theorem rows007 : run test 226360 8 = true := by decide +kernel
/-- Rows 226368 to 226375. -/
theorem rows008 : run test 226368 8 = true := by decide +kernel
/-- Rows 226376 to 226383. -/
theorem rows009 : run test 226376 8 = true := by decide +kernel
/-- Rows 226384 to 226391. -/
theorem rows010 : run test 226384 8 = true := by decide +kernel
/-- Rows 226392 to 226399. -/
theorem rows011 : run test 226392 8 = true := by decide +kernel
/-- Rows 226400 to 226407. -/
theorem rows012 : run test 226400 8 = true := by decide +kernel
/-- Rows 226408 to 226415. -/
theorem rows013 : run test 226408 8 = true := by decide +kernel
/-- Rows 226416 to 226423. -/
theorem rows014 : run test 226416 8 = true := by decide +kernel
/-- Rows 226424 to 226431. -/
theorem rows015 : run test 226424 8 = true := by decide +kernel
/-- Rows 226432 to 226439. -/
theorem rows016 : run test 226432 8 = true := by decide +kernel
/-- Rows 226440 to 226447. -/
theorem rows017 : run test 226440 8 = true := by decide +kernel
/-- Rows 226448 to 226455. -/
theorem rows018 : run test 226448 8 = true := by decide +kernel
/-- Rows 226456 to 226463. -/
theorem rows019 : run test 226456 8 = true := by decide +kernel
/-- Rows 226464 to 226471. -/
theorem rows020 : run test 226464 8 = true := by decide +kernel
/-- Rows 226472 to 226479. -/
theorem rows021 : run test 226472 8 = true := by decide +kernel
/-- Rows 226480 to 226487. -/
theorem rows022 : run test 226480 8 = true := by decide +kernel
/-- Rows 226488 to 226495. -/
theorem rows023 : run test 226488 8 = true := by decide +kernel
/-- Rows 226496 to 226503. -/
theorem rows024 : run test 226496 8 = true := by decide +kernel
/-- Rows 226504 to 226511. -/
theorem rows025 : run test 226504 8 = true := by decide +kernel
/-- Rows 226512 to 226519. -/
theorem rows026 : run test 226512 8 = true := by decide +kernel
/-- Rows 226520 to 226527. -/
theorem rows027 : run test 226520 8 = true := by decide +kernel
/-- Rows 226528 to 226535. -/
theorem rows028 : run test 226528 8 = true := by decide +kernel
/-- Rows 226536 to 226543. -/
theorem rows029 : run test 226536 8 = true := by decide +kernel
/-- Rows 226544 to 226551. -/
theorem rows030 : run test 226544 8 = true := by decide +kernel
/-- Rows 226552 to 226559. -/
theorem rows031 : run test 226552 8 = true := by decide +kernel
/-- Rows 226560 to 226567. -/
theorem rows032 : run test 226560 8 = true := by decide +kernel
/-- Rows 226568 to 226575. -/
theorem rows033 : run test 226568 8 = true := by decide +kernel
/-- Rows 226576 to 226583. -/
theorem rows034 : run test 226576 8 = true := by decide +kernel
/-- Rows 226584 to 226591. -/
theorem rows035 : run test 226584 8 = true := by decide +kernel
/-- Rows 226592 to 226599. -/
theorem rows036 : run test 226592 8 = true := by decide +kernel
/-- Rows 226600 to 226607. -/
theorem rows037 : run test 226600 8 = true := by decide +kernel
/-- Rows 226608 to 226615. -/
theorem rows038 : run test 226608 8 = true := by decide +kernel
/-- Rows 226616 to 226623. -/
theorem rows039 : run test 226616 8 = true := by decide +kernel
/-- Rows 226624 to 226631. -/
theorem rows040 : run test 226624 8 = true := by decide +kernel
/-- Rows 226632 to 226639. -/
theorem rows041 : run test 226632 8 = true := by decide +kernel
/-- Rows 226640 to 226647. -/
theorem rows042 : run test 226640 8 = true := by decide +kernel
/-- Rows 226648 to 226655. -/
theorem rows043 : run test 226648 8 = true := by decide +kernel
/-- Rows 226656 to 226663. -/
theorem rows044 : run test 226656 8 = true := by decide +kernel
/-- Rows 226664 to 226671. -/
theorem rows045 : run test 226664 8 = true := by decide +kernel
/-- Rows 226672 to 226679. -/
theorem rows046 : run test 226672 8 = true := by decide +kernel
/-- Rows 226680 to 226687. -/
theorem rows047 : run test 226680 8 = true := by decide +kernel
/-- Rows 226688 to 226695. -/
theorem rows048 : run test 226688 8 = true := by decide +kernel
/-- Rows 226696 to 226703. -/
theorem rows049 : run test 226696 8 = true := by decide +kernel
/-- Rows 226704 to 226711. -/
theorem rows050 : run test 226704 8 = true := by decide +kernel
/-- Rows 226712 to 226719. -/
theorem rows051 : run test 226712 8 = true := by decide +kernel
/-- Rows 226720 to 226727. -/
theorem rows052 : run test 226720 8 = true := by decide +kernel
/-- Rows 226728 to 226735. -/
theorem rows053 : run test 226728 8 = true := by decide +kernel
/-- Rows 226736 to 226743. -/
theorem rows054 : run test 226736 8 = true := by decide +kernel
/-- Rows 226744 to 226751. -/
theorem rows055 : run test 226744 8 = true := by decide +kernel
/-- Rows 226752 to 226759. -/
theorem rows056 : run test 226752 8 = true := by decide +kernel
/-- Rows 226760 to 226767. -/
theorem rows057 : run test 226760 8 = true := by decide +kernel
/-- Rows 226768 to 226775. -/
theorem rows058 : run test 226768 8 = true := by decide +kernel
/-- Rows 226776 to 226783. -/
theorem rows059 : run test 226776 8 = true := by decide +kernel
/-- Rows 226784 to 226791. -/
theorem rows060 : run test 226784 8 = true := by decide +kernel
/-- Rows 226792 to 226799. -/
theorem rows061 : run test 226792 8 = true := by decide +kernel
/-- Rows 226800 to 226807. -/
theorem rows062 : run test 226800 8 = true := by decide +kernel
/-- Rows 226808 to 226815. -/
theorem rows063 : run test 226808 8 = true := by decide +kernel
/-- Rows 226816 to 226823. -/
theorem rows064 : run test 226816 8 = true := by decide +kernel
/-- Rows 226824 to 226831. -/
theorem rows065 : run test 226824 8 = true := by decide +kernel
/-- Rows 226832 to 226839. -/
theorem rows066 : run test 226832 8 = true := by decide +kernel
/-- Rows 226840 to 226847. -/
theorem rows067 : run test 226840 8 = true := by decide +kernel
/-- Rows 226848 to 226855. -/
theorem rows068 : run test 226848 8 = true := by decide +kernel
/-- Rows 226856 to 226863. -/
theorem rows069 : run test 226856 8 = true := by decide +kernel
/-- Rows 226864 to 226871. -/
theorem rows070 : run test 226864 8 = true := by decide +kernel
/-- Rows 226872 to 226879. -/
theorem rows071 : run test 226872 8 = true := by decide +kernel
/-- Rows 226880 to 226887. -/
theorem rows072 : run test 226880 8 = true := by decide +kernel
/-- Rows 226888 to 226895. -/
theorem rows073 : run test 226888 8 = true := by decide +kernel
/-- Rows 226896 to 226903. -/
theorem rows074 : run test 226896 8 = true := by decide +kernel
/-- Rows 226904 to 226911. -/
theorem rows075 : run test 226904 8 = true := by decide +kernel
/-- Rows 226912 to 226919. -/
theorem rows076 : run test 226912 8 = true := by decide +kernel
/-- Rows 226920 to 226927. -/
theorem rows077 : run test 226920 8 = true := by decide +kernel
/-- Rows 226928 to 226935. -/
theorem rows078 : run test 226928 8 = true := by decide +kernel
/-- Rows 226936 to 226943. -/
theorem rows079 : run test 226936 8 = true := by decide +kernel
/-- Rows 226944 to 226951. -/
theorem rows080 : run test 226944 8 = true := by decide +kernel
/-- Rows 226952 to 226959. -/
theorem rows081 : run test 226952 8 = true := by decide +kernel
/-- Rows 226960 to 226967. -/
theorem rows082 : run test 226960 8 = true := by decide +kernel
/-- Rows 226968 to 226975. -/
theorem rows083 : run test 226968 8 = true := by decide +kernel
/-- Rows 226976 to 226983. -/
theorem rows084 : run test 226976 8 = true := by decide +kernel
/-- Rows 226984 to 226991. -/
theorem rows085 : run test 226984 8 = true := by decide +kernel
/-- Rows 226992 to 226999. -/
theorem rows086 : run test 226992 8 = true := by decide +kernel
/-- Rows 227000 to 227007. -/
theorem rows087 : run test 227000 8 = true := by decide +kernel
/-- Rows 227008 to 227015. -/
theorem rows088 : run test 227008 8 = true := by decide +kernel
/-- Rows 227016 to 227023. -/
theorem rows089 : run test 227016 8 = true := by decide +kernel
/-- Rows 227024 to 227031. -/
theorem rows090 : run test 227024 8 = true := by decide +kernel
/-- Rows 227032 to 227039. -/
theorem rows091 : run test 227032 8 = true := by decide +kernel
/-- Rows 227040 to 227047. -/
theorem rows092 : run test 227040 8 = true := by decide +kernel
/-- Rows 227048 to 227055. -/
theorem rows093 : run test 227048 8 = true := by decide +kernel
/-- Rows 227056 to 227063. -/
theorem rows094 : run test 227056 8 = true := by decide +kernel
/-- Rows 227064 to 227071. -/
theorem rows095 : run test 227064 8 = true := by decide +kernel
/-- Rows 227072 to 227079. -/
theorem rows096 : run test 227072 8 = true := by decide +kernel
/-- Rows 227080 to 227087. -/
theorem rows097 : run test 227080 8 = true := by decide +kernel
/-- Rows 227088 to 227095. -/
theorem rows098 : run test 227088 8 = true := by decide +kernel
/-- Rows 227096 to 227103. -/
theorem rows099 : run test 227096 8 = true := by decide +kernel
/-- Rows 227104 to 227111. -/
theorem rows100 : run test 227104 8 = true := by decide +kernel
/-- Rows 227112 to 227119. -/
theorem rows101 : run test 227112 8 = true := by decide +kernel
/-- Rows 227120 to 227127. -/
theorem rows102 : run test 227120 8 = true := by decide +kernel
/-- Rows 227128 to 227135. -/
theorem rows103 : run test 227128 8 = true := by decide +kernel
/-- Rows 227136 to 227143. -/
theorem rows104 : run test 227136 8 = true := by decide +kernel
/-- Rows 227144 to 227151. -/
theorem rows105 : run test 227144 8 = true := by decide +kernel
/-- Rows 227152 to 227159. -/
theorem rows106 : run test 227152 8 = true := by decide +kernel
/-- Rows 227160 to 227167. -/
theorem rows107 : run test 227160 8 = true := by decide +kernel
/-- Rows 227168 to 227175. -/
theorem rows108 : run test 227168 8 = true := by decide +kernel
/-- Rows 227176 to 227183. -/
theorem rows109 : run test 227176 8 = true := by decide +kernel
/-- Rows 227184 to 227191. -/
theorem rows110 : run test 227184 8 = true := by decide +kernel
/-- Rows 227192 to 227199. -/
theorem rows111 : run test 227192 8 = true := by decide +kernel
/-- Rows 227200 to 227207. -/
theorem rows112 : run test 227200 8 = true := by decide +kernel
/-- Rows 227208 to 227215. -/
theorem rows113 : run test 227208 8 = true := by decide +kernel
/-- Rows 227216 to 227223. -/
theorem rows114 : run test 227216 8 = true := by decide +kernel
/-- Rows 227224 to 227231. -/
theorem rows115 : run test 227224 8 = true := by decide +kernel
/-- Rows 227232 to 227239. -/
theorem rows116 : run test 227232 8 = true := by decide +kernel
/-- Rows 227240 to 227247. -/
theorem rows117 : run test 227240 8 = true := by decide +kernel
/-- Rows 227248 to 227255. -/
theorem rows118 : run test 227248 8 = true := by decide +kernel
/-- Rows 227256 to 227263. -/
theorem rows119 : run test 227256 8 = true := by decide +kernel
/-- Rows 227264 to 227271. -/
theorem rows120 : run test 227264 8 = true := by decide +kernel
/-- Rows 227272 to 227279. -/
theorem rows121 : run test 227272 8 = true := by decide +kernel
/-- Rows 227280 to 227287. -/
theorem rows122 : run test 227280 8 = true := by decide +kernel
/-- Rows 227288 to 227295. -/
theorem rows123 : run test 227288 8 = true := by decide +kernel
/-- Rows 227296 to 227303. -/
theorem rows124 : run test 227296 8 = true := by decide +kernel
/-- Rows 227304 to 227311. -/
theorem rows125 : run test 227304 8 = true := by decide +kernel
/-- Rows 227312 to 227319. -/
theorem rows126 : run test 227312 8 = true := by decide +kernel
/-- Rows 227320 to 227327. -/
theorem rows127 : run test 227320 8 = true := by decide +kernel

/-- Rows 226304 to 226431 pass. -/
theorem upto0016 : Upto test 226304 128 :=
  Upto.nil (p := test) (a := 226304) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 226304 to 226559 pass. -/
theorem upto0032 : Upto test 226304 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 226304 to 226687 pass. -/
theorem upto0048 : Upto test 226304 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 226304 to 226815 pass. -/
theorem upto0064 : Upto test 226304 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 226304 to 226943 pass. -/
theorem upto0080 : Upto test 226304 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 226304 to 227071 pass. -/
theorem upto0096 : Upto test 226304 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 226304 to 227199 pass. -/
theorem upto0112 : Upto test 226304 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 226304 to 227327 pass. -/
theorem rows : Upto test 226304 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part221
