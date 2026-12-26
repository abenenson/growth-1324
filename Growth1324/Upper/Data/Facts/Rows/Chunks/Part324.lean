import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part175
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part187
import Growth1324.Upper.Data.Rows.Outputs.Part188
import Growth1324.Upper.Data.Rows.Outputs.Part189

/-! Rows 331776 to 332799 of the row test, window 324 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part324` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part324
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[637,639,640,642,649,650,675,690,691,1140,1141,1142,1143,1144,1145,
    1149,1282,1283,1284,1286,1295,1296,1297,1298,1299],[324],[79,80,81,84,86,142,143,160,161,162],[8924,8932,8941,
    8962,8971,9001,9055,9056,9064,9241,9249,9257,9258,9388,9389,9391,9392,9393,9394,9395,9396,9398,9399,9410,13674,
    13675,13676,13677,13678,13680,13683,13684,13685,13687,13689,13690,13691,13692,13700,13702,13703,13704,13705,13734,
    13735,13736,13737,13738,13739,13740,13743,14661,14663,14665,14667,14670,14672,14674,14676,14678,14687,14689,14691,
    14740,14741,14742,14743,14744,14745,14746,14747,14748,14749,14750,14751,14752,14753,14754,14755,14756,14757,14758,
    14759,14760,14761,14762],[79,80,81,84,86,142,143,162],[607,608,609,610,611,612,613,614,615,619,620,645,646,647,
    648,649,940,941,942,943],[73],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1143 (.fork 675 (.fork 642 (.fork 639 (.fork 637 (.one 637 Edges.chunk00637) (.one 639
    Edges.chunk00639)) (.fork 640 (.one 640 Edges.chunk00640) (.one 642 Edges.chunk00642))) (.fork 650 (.fork 649
    (.one 649 Edges.chunk00649) (.one 650 Edges.chunk00650)) (.one 675 Edges.chunk00675))) (.fork 1140 (.fork 691
    (.fork 690 (.one 690 Edges.chunk00690) (.one 691 Edges.chunk00691)) (.one 1140 Edges.chunk01140)) (.fork 1142
    (.fork 1141 (.one 1141 Edges.chunk01141) (.one 1142 Edges.chunk01142)) (.one 1143 Edges.chunk01143))))
    (.fork 1284 (.fork 1149 (.fork 1145 (.fork 1144 (.one 1144 Edges.chunk01144) (.one 1145 Edges.chunk01145))
    (.one 1149 Edges.chunk01149)) (.fork 1283 (.fork 1282 (.one 1282 Edges.chunk01282) (.one 1283 Edges.chunk01283))
    (.one 1284 Edges.chunk01284))) (.fork 1296 (.fork 1295 (.fork 1286 (.one 1286 Edges.chunk01286) (.one 1295
    Edges.chunk01295)) (.one 1296 Edges.chunk01296)) (.fork 1298 (.fork 1297 (.one 1297 Edges.chunk01297) (.one 1298
    Edges.chunk01298)) (.one 1299 Edges.chunk01299)))))
  gauge := ChunkTree.get (.one 324 Gauges.chunk00324)
  start := ChunkTree.get (.fork 86 (.fork 81 (.fork 80 (.fork 79 (.one 79 OutputStarts.chunk00079) (.one 80
    OutputStarts.chunk00080)) (.one 81 OutputStarts.chunk00081)) (.fork 84 (.one 84 OutputStarts.chunk00084) (.one 86
    OutputStarts.chunk00086))) (.fork 160 (.fork 143 (.fork 142 (.one 142 OutputStarts.chunk00142) (.one 143
    OutputStarts.chunk00143)) (.one 160 OutputStarts.chunk00160)) (.fork 161 (.one 161 OutputStarts.chunk00161)
    (.one 162 OutputStarts.chunk00162))))
  out := ChunkTree.get (.fork 13705 (.fork 9398 (.fork 9249 (.fork 9001 (.fork 8941 (.fork 8932 (.fork 8924
    (.one 8924 Outputs.chunk08924) (.one 8932 Outputs.chunk08932)) (.one 8941 Outputs.chunk08941)) (.fork 8971
    (.fork 8962 (.one 8962 Outputs.chunk08962) (.one 8971 Outputs.chunk08971)) (.one 9001 Outputs.chunk09001)))
    (.fork 9064 (.fork 9056 (.fork 9055 (.one 9055 Outputs.chunk09055) (.one 9056 Outputs.chunk09056)) (.one 9064
    Outputs.chunk09064)) (.fork 9241 (.one 9241 Outputs.chunk09241) (.one 9249 Outputs.chunk09249)))) (.fork 9392
    (.fork 9388 (.fork 9258 (.fork 9257 (.one 9257 Outputs.chunk09257) (.one 9258 Outputs.chunk09258)) (.one 9388
    Outputs.chunk09388)) (.fork 9391 (.fork 9389 (.one 9389 Outputs.chunk09389) (.one 9391 Outputs.chunk09391))
    (.one 9392 Outputs.chunk09392))) (.fork 9395 (.fork 9394 (.fork 9393 (.one 9393 Outputs.chunk09393) (.one 9394
    Outputs.chunk09394)) (.one 9395 Outputs.chunk09395)) (.fork 9396 (.one 9396 Outputs.chunk09396) (.one 9398
    Outputs.chunk09398))))) (.fork 13685 (.fork 13677 (.fork 13674 (.fork 9410 (.fork 9399 (.one 9399
    Outputs.chunk09399) (.one 9410 Outputs.chunk09410)) (.one 13674 Outputs.chunk13674)) (.fork 13676 (.fork 13675
    (.one 13675 Outputs.chunk13675) (.one 13676 Outputs.chunk13676)) (.one 13677 Outputs.chunk13677))) (.fork 13683
    (.fork 13680 (.fork 13678 (.one 13678 Outputs.chunk13678) (.one 13680 Outputs.chunk13680)) (.one 13683
    Outputs.chunk13683)) (.fork 13684 (.one 13684 Outputs.chunk13684) (.one 13685 Outputs.chunk13685)))) (.fork 13692
    (.fork 13690 (.fork 13689 (.fork 13687 (.one 13687 Outputs.chunk13687) (.one 13689 Outputs.chunk13689))
    (.one 13690 Outputs.chunk13690)) (.fork 13691 (.one 13691 Outputs.chunk13691) (.one 13692 Outputs.chunk13692)))
    (.fork 13703 (.fork 13702 (.fork 13700 (.one 13700 Outputs.chunk13700) (.one 13702 Outputs.chunk13702))
    (.one 13703 Outputs.chunk13703)) (.fork 13704 (.one 13704 Outputs.chunk13704) (.one 13705
    Outputs.chunk13705)))))) (.fork 14741 (.fork 14665 (.fork 13739 (.fork 13736 (.fork 13735 (.fork 13734
    (.one 13734 Outputs.chunk13734) (.one 13735 Outputs.chunk13735)) (.one 13736 Outputs.chunk13736)) (.fork 13738
    (.fork 13737 (.one 13737 Outputs.chunk13737) (.one 13738 Outputs.chunk13738)) (.one 13739 Outputs.chunk13739)))
    (.fork 14661 (.fork 13743 (.fork 13740 (.one 13740 Outputs.chunk13740) (.one 13743 Outputs.chunk13743))
    (.one 14661 Outputs.chunk14661)) (.fork 14663 (.one 14663 Outputs.chunk14663) (.one 14665 Outputs.chunk14665))))
    (.fork 14678 (.fork 14672 (.fork 14670 (.fork 14667 (.one 14667 Outputs.chunk14667) (.one 14670
    Outputs.chunk14670)) (.one 14672 Outputs.chunk14672)) (.fork 14676 (.fork 14674 (.one 14674 Outputs.chunk14674)
    (.one 14676 Outputs.chunk14676)) (.one 14678 Outputs.chunk14678))) (.fork 14691 (.fork 14689 (.fork 14687
    (.one 14687 Outputs.chunk14687) (.one 14689 Outputs.chunk14689)) (.one 14691 Outputs.chunk14691)) (.fork 14740
    (.one 14740 Outputs.chunk14740) (.one 14741 Outputs.chunk14741))))) (.fork 14752 (.fork 14747 (.fork 14744
    (.fork 14743 (.fork 14742 (.one 14742 Outputs.chunk14742) (.one 14743 Outputs.chunk14743)) (.one 14744
    Outputs.chunk14744)) (.fork 14746 (.fork 14745 (.one 14745 Outputs.chunk14745) (.one 14746 Outputs.chunk14746))
    (.one 14747 Outputs.chunk14747))) (.fork 14750 (.fork 14749 (.fork 14748 (.one 14748 Outputs.chunk14748)
    (.one 14749 Outputs.chunk14749)) (.one 14750 Outputs.chunk14750)) (.fork 14751 (.one 14751 Outputs.chunk14751)
    (.one 14752 Outputs.chunk14752)))) (.fork 14757 (.fork 14755 (.fork 14754 (.fork 14753 (.one 14753
    Outputs.chunk14753) (.one 14754 Outputs.chunk14754)) (.one 14755 Outputs.chunk14755)) (.fork 14756 (.one 14756
    Outputs.chunk14756) (.one 14757 Outputs.chunk14757))) (.fork 14760 (.fork 14759 (.fork 14758 (.one 14758
    Outputs.chunk14758) (.one 14759 Outputs.chunk14759)) (.one 14760 Outputs.chunk14760)) (.fork 14761 (.one 14761
    Outputs.chunk14761) (.one 14762 Outputs.chunk14762)))))))
  cstart := ChunkTree.get (.fork 84 (.fork 80 (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 80
    CopyStarts.chunk00080)) (.fork 81 (.one 81 CopyStarts.chunk00081) (.one 84 CopyStarts.chunk00084))) (.fork 142
    (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 142 CopyStarts.chunk00142)) (.fork 143 (.one 143
    CopyStarts.chunk00143) (.one 162 CopyStarts.chunk00162))))
  copy := ChunkTree.get (.fork 619 (.fork 611 (.fork 609 (.fork 608 (.fork 607 (.one 607 Copies.chunk00607) (.one 608
    Copies.chunk00608)) (.one 609 Copies.chunk00609)) (.fork 610 (.one 610 Copies.chunk00610) (.one 611
    Copies.chunk00611))) (.fork 614 (.fork 613 (.fork 612 (.one 612 Copies.chunk00612) (.one 613 Copies.chunk00613))
    (.one 614 Copies.chunk00614)) (.fork 615 (.one 615 Copies.chunk00615) (.one 619 Copies.chunk00619)))) (.fork 648
    (.fork 646 (.fork 645 (.fork 620 (.one 620 Copies.chunk00620) (.one 645 Copies.chunk00645)) (.one 646
    Copies.chunk00646)) (.fork 647 (.one 647 Copies.chunk00647) (.one 648 Copies.chunk00648))) (.fork 941 (.fork 940
    (.fork 649 (.one 649 Copies.chunk00649) (.one 940 Copies.chunk00940)) (.one 941 Copies.chunk00941)) (.fork 942
    (.one 942 Copies.chunk00942) (.one 943 Copies.chunk00943)))))
  label := ChunkTree.get (.one 73 Labels.chunk00073)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 331776 to 331783. -/
theorem rows000 : run test 331776 8 = true := by decide +kernel
/-- Rows 331784 to 331791. -/
theorem rows001 : run test 331784 8 = true := by decide +kernel
/-- Rows 331792 to 331799. -/
theorem rows002 : run test 331792 8 = true := by decide +kernel
/-- Rows 331800 to 331807. -/
theorem rows003 : run test 331800 8 = true := by decide +kernel
/-- Rows 331808 to 331815. -/
theorem rows004 : run test 331808 8 = true := by decide +kernel
/-- Rows 331816 to 331823. -/
theorem rows005 : run test 331816 8 = true := by decide +kernel
/-- Rows 331824 to 331831. -/
theorem rows006 : run test 331824 8 = true := by decide +kernel
/-- Rows 331832 to 331839. -/
theorem rows007 : run test 331832 8 = true := by decide +kernel
/-- Rows 331840 to 331847. -/
theorem rows008 : run test 331840 8 = true := by decide +kernel
/-- Rows 331848 to 331855. -/
theorem rows009 : run test 331848 8 = true := by decide +kernel
/-- Rows 331856 to 331863. -/
theorem rows010 : run test 331856 8 = true := by decide +kernel
/-- Rows 331864 to 331871. -/
theorem rows011 : run test 331864 8 = true := by decide +kernel
/-- Rows 331872 to 331879. -/
theorem rows012 : run test 331872 8 = true := by decide +kernel
/-- Rows 331880 to 331887. -/
theorem rows013 : run test 331880 8 = true := by decide +kernel
/-- Rows 331888 to 331895. -/
theorem rows014 : run test 331888 8 = true := by decide +kernel
/-- Rows 331896 to 331903. -/
theorem rows015 : run test 331896 8 = true := by decide +kernel
/-- Rows 331904 to 331911. -/
theorem rows016 : run test 331904 8 = true := by decide +kernel
/-- Rows 331912 to 331919. -/
theorem rows017 : run test 331912 8 = true := by decide +kernel
/-- Rows 331920 to 331927. -/
theorem rows018 : run test 331920 8 = true := by decide +kernel
/-- Rows 331928 to 331935. -/
theorem rows019 : run test 331928 8 = true := by decide +kernel
/-- Rows 331936 to 331943. -/
theorem rows020 : run test 331936 8 = true := by decide +kernel
/-- Rows 331944 to 331951. -/
theorem rows021 : run test 331944 8 = true := by decide +kernel
/-- Rows 331952 to 331959. -/
theorem rows022 : run test 331952 8 = true := by decide +kernel
/-- Rows 331960 to 331967. -/
theorem rows023 : run test 331960 8 = true := by decide +kernel
/-- Rows 331968 to 331975. -/
theorem rows024 : run test 331968 8 = true := by decide +kernel
/-- Rows 331976 to 331983. -/
theorem rows025 : run test 331976 8 = true := by decide +kernel
/-- Rows 331984 to 331991. -/
theorem rows026 : run test 331984 8 = true := by decide +kernel
/-- Rows 331992 to 331999. -/
theorem rows027 : run test 331992 8 = true := by decide +kernel
/-- Rows 332000 to 332007. -/
theorem rows028 : run test 332000 8 = true := by decide +kernel
/-- Rows 332008 to 332015. -/
theorem rows029 : run test 332008 8 = true := by decide +kernel
/-- Rows 332016 to 332023. -/
theorem rows030 : run test 332016 8 = true := by decide +kernel
/-- Rows 332024 to 332031. -/
theorem rows031 : run test 332024 8 = true := by decide +kernel
/-- Rows 332032 to 332039. -/
theorem rows032 : run test 332032 8 = true := by decide +kernel
/-- Rows 332040 to 332047. -/
theorem rows033 : run test 332040 8 = true := by decide +kernel
/-- Rows 332048 to 332055. -/
theorem rows034 : run test 332048 8 = true := by decide +kernel
/-- Rows 332056 to 332063. -/
theorem rows035 : run test 332056 8 = true := by decide +kernel
/-- Rows 332064 to 332071. -/
theorem rows036 : run test 332064 8 = true := by decide +kernel
/-- Rows 332072 to 332079. -/
theorem rows037 : run test 332072 8 = true := by decide +kernel
/-- Rows 332080 to 332087. -/
theorem rows038 : run test 332080 8 = true := by decide +kernel
/-- Rows 332088 to 332095. -/
theorem rows039 : run test 332088 8 = true := by decide +kernel
/-- Rows 332096 to 332103. -/
theorem rows040 : run test 332096 8 = true := by decide +kernel
/-- Rows 332104 to 332111. -/
theorem rows041 : run test 332104 8 = true := by decide +kernel
/-- Rows 332112 to 332119. -/
theorem rows042 : run test 332112 8 = true := by decide +kernel
/-- Rows 332120 to 332127. -/
theorem rows043 : run test 332120 8 = true := by decide +kernel
/-- Rows 332128 to 332135. -/
theorem rows044 : run test 332128 8 = true := by decide +kernel
/-- Rows 332136 to 332143. -/
theorem rows045 : run test 332136 8 = true := by decide +kernel
/-- Rows 332144 to 332151. -/
theorem rows046 : run test 332144 8 = true := by decide +kernel
/-- Rows 332152 to 332159. -/
theorem rows047 : run test 332152 8 = true := by decide +kernel
/-- Rows 332160 to 332167. -/
theorem rows048 : run test 332160 8 = true := by decide +kernel
/-- Rows 332168 to 332175. -/
theorem rows049 : run test 332168 8 = true := by decide +kernel
/-- Rows 332176 to 332183. -/
theorem rows050 : run test 332176 8 = true := by decide +kernel
/-- Rows 332184 to 332191. -/
theorem rows051 : run test 332184 8 = true := by decide +kernel
/-- Rows 332192 to 332199. -/
theorem rows052 : run test 332192 8 = true := by decide +kernel
/-- Rows 332200 to 332207. -/
theorem rows053 : run test 332200 8 = true := by decide +kernel
/-- Rows 332208 to 332215. -/
theorem rows054 : run test 332208 8 = true := by decide +kernel
/-- Rows 332216 to 332223. -/
theorem rows055 : run test 332216 8 = true := by decide +kernel
/-- Rows 332224 to 332231. -/
theorem rows056 : run test 332224 8 = true := by decide +kernel
/-- Rows 332232 to 332239. -/
theorem rows057 : run test 332232 8 = true := by decide +kernel
/-- Rows 332240 to 332247. -/
theorem rows058 : run test 332240 8 = true := by decide +kernel
/-- Rows 332248 to 332255. -/
theorem rows059 : run test 332248 8 = true := by decide +kernel
/-- Rows 332256 to 332263. -/
theorem rows060 : run test 332256 8 = true := by decide +kernel
/-- Rows 332264 to 332271. -/
theorem rows061 : run test 332264 8 = true := by decide +kernel
/-- Rows 332272 to 332279. -/
theorem rows062 : run test 332272 8 = true := by decide +kernel
/-- Rows 332280 to 332287. -/
theorem rows063 : run test 332280 8 = true := by decide +kernel
/-- Rows 332288 to 332295. -/
theorem rows064 : run test 332288 8 = true := by decide +kernel
/-- Rows 332296 to 332303. -/
theorem rows065 : run test 332296 8 = true := by decide +kernel
/-- Rows 332304 to 332311. -/
theorem rows066 : run test 332304 8 = true := by decide +kernel
/-- Rows 332312 to 332319. -/
theorem rows067 : run test 332312 8 = true := by decide +kernel
/-- Rows 332320 to 332327. -/
theorem rows068 : run test 332320 8 = true := by decide +kernel
/-- Rows 332328 to 332335. -/
theorem rows069 : run test 332328 8 = true := by decide +kernel
/-- Rows 332336 to 332343. -/
theorem rows070 : run test 332336 8 = true := by decide +kernel
/-- Rows 332344 to 332351. -/
theorem rows071 : run test 332344 8 = true := by decide +kernel
/-- Rows 332352 to 332359. -/
theorem rows072 : run test 332352 8 = true := by decide +kernel
/-- Rows 332360 to 332367. -/
theorem rows073 : run test 332360 8 = true := by decide +kernel
/-- Rows 332368 to 332375. -/
theorem rows074 : run test 332368 8 = true := by decide +kernel
/-- Rows 332376 to 332383. -/
theorem rows075 : run test 332376 8 = true := by decide +kernel
/-- Rows 332384 to 332391. -/
theorem rows076 : run test 332384 8 = true := by decide +kernel
/-- Rows 332392 to 332399. -/
theorem rows077 : run test 332392 8 = true := by decide +kernel
/-- Rows 332400 to 332407. -/
theorem rows078 : run test 332400 8 = true := by decide +kernel
/-- Rows 332408 to 332415. -/
theorem rows079 : run test 332408 8 = true := by decide +kernel
/-- Rows 332416 to 332423. -/
theorem rows080 : run test 332416 8 = true := by decide +kernel
/-- Rows 332424 to 332431. -/
theorem rows081 : run test 332424 8 = true := by decide +kernel
/-- Rows 332432 to 332439. -/
theorem rows082 : run test 332432 8 = true := by decide +kernel
/-- Rows 332440 to 332447. -/
theorem rows083 : run test 332440 8 = true := by decide +kernel
/-- Rows 332448 to 332455. -/
theorem rows084 : run test 332448 8 = true := by decide +kernel
/-- Rows 332456 to 332463. -/
theorem rows085 : run test 332456 8 = true := by decide +kernel
/-- Rows 332464 to 332471. -/
theorem rows086 : run test 332464 8 = true := by decide +kernel
/-- Rows 332472 to 332479. -/
theorem rows087 : run test 332472 8 = true := by decide +kernel
/-- Rows 332480 to 332487. -/
theorem rows088 : run test 332480 8 = true := by decide +kernel
/-- Rows 332488 to 332495. -/
theorem rows089 : run test 332488 8 = true := by decide +kernel
/-- Rows 332496 to 332503. -/
theorem rows090 : run test 332496 8 = true := by decide +kernel
/-- Rows 332504 to 332511. -/
theorem rows091 : run test 332504 8 = true := by decide +kernel
/-- Rows 332512 to 332519. -/
theorem rows092 : run test 332512 8 = true := by decide +kernel
/-- Rows 332520 to 332527. -/
theorem rows093 : run test 332520 8 = true := by decide +kernel
/-- Rows 332528 to 332535. -/
theorem rows094 : run test 332528 8 = true := by decide +kernel
/-- Rows 332536 to 332543. -/
theorem rows095 : run test 332536 8 = true := by decide +kernel
/-- Rows 332544 to 332551. -/
theorem rows096 : run test 332544 8 = true := by decide +kernel
/-- Rows 332552 to 332559. -/
theorem rows097 : run test 332552 8 = true := by decide +kernel
/-- Rows 332560 to 332567. -/
theorem rows098 : run test 332560 8 = true := by decide +kernel
/-- Rows 332568 to 332575. -/
theorem rows099 : run test 332568 8 = true := by decide +kernel
/-- Rows 332576 to 332583. -/
theorem rows100 : run test 332576 8 = true := by decide +kernel
/-- Rows 332584 to 332591. -/
theorem rows101 : run test 332584 8 = true := by decide +kernel
/-- Rows 332592 to 332599. -/
theorem rows102 : run test 332592 8 = true := by decide +kernel
/-- Rows 332600 to 332607. -/
theorem rows103 : run test 332600 8 = true := by decide +kernel
/-- Rows 332608 to 332615. -/
theorem rows104 : run test 332608 8 = true := by decide +kernel
/-- Rows 332616 to 332623. -/
theorem rows105 : run test 332616 8 = true := by decide +kernel
/-- Rows 332624 to 332631. -/
theorem rows106 : run test 332624 8 = true := by decide +kernel
/-- Rows 332632 to 332639. -/
theorem rows107 : run test 332632 8 = true := by decide +kernel
/-- Rows 332640 to 332647. -/
theorem rows108 : run test 332640 8 = true := by decide +kernel
/-- Rows 332648 to 332655. -/
theorem rows109 : run test 332648 8 = true := by decide +kernel
/-- Rows 332656 to 332663. -/
theorem rows110 : run test 332656 8 = true := by decide +kernel
/-- Rows 332664 to 332671. -/
theorem rows111 : run test 332664 8 = true := by decide +kernel
/-- Rows 332672 to 332679. -/
theorem rows112 : run test 332672 8 = true := by decide +kernel
/-- Rows 332680 to 332687. -/
theorem rows113 : run test 332680 8 = true := by decide +kernel
/-- Rows 332688 to 332695. -/
theorem rows114 : run test 332688 8 = true := by decide +kernel
/-- Rows 332696 to 332703. -/
theorem rows115 : run test 332696 8 = true := by decide +kernel
/-- Rows 332704 to 332711. -/
theorem rows116 : run test 332704 8 = true := by decide +kernel
/-- Rows 332712 to 332719. -/
theorem rows117 : run test 332712 8 = true := by decide +kernel
/-- Rows 332720 to 332727. -/
theorem rows118 : run test 332720 8 = true := by decide +kernel
/-- Rows 332728 to 332735. -/
theorem rows119 : run test 332728 8 = true := by decide +kernel
/-- Rows 332736 to 332743. -/
theorem rows120 : run test 332736 8 = true := by decide +kernel
/-- Rows 332744 to 332751. -/
theorem rows121 : run test 332744 8 = true := by decide +kernel
/-- Rows 332752 to 332759. -/
theorem rows122 : run test 332752 8 = true := by decide +kernel
/-- Rows 332760 to 332767. -/
theorem rows123 : run test 332760 8 = true := by decide +kernel
/-- Rows 332768 to 332775. -/
theorem rows124 : run test 332768 8 = true := by decide +kernel
/-- Rows 332776 to 332783. -/
theorem rows125 : run test 332776 8 = true := by decide +kernel
/-- Rows 332784 to 332791. -/
theorem rows126 : run test 332784 8 = true := by decide +kernel
/-- Rows 332792 to 332799. -/
theorem rows127 : run test 332792 8 = true := by decide +kernel

/-- Rows 331776 to 331903 pass. -/
theorem upto0016 : Upto test 331776 128 :=
  Upto.nil (p := test) (a := 331776) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 331776 to 332031 pass. -/
theorem upto0032 : Upto test 331776 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 331776 to 332159 pass. -/
theorem upto0048 : Upto test 331776 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 331776 to 332287 pass. -/
theorem upto0064 : Upto test 331776 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 331776 to 332415 pass. -/
theorem upto0080 : Upto test 331776 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 331776 to 332543 pass. -/
theorem upto0096 : Upto test 331776 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 331776 to 332671 pass. -/
theorem upto0112 : Upto test 331776 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 331776 to 332799 pass. -/
theorem rows : Upto test 331776 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part324
