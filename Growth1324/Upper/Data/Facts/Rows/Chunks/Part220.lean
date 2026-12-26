import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part148

/-! Rows 225280 to 226303 of the row test, window 220 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part220` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part220
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[358,359,712,866,867,874,876,880,881,882,883],[220],[44,89,108,109,
    110],[4796,4797,4798,4799,4800,4801,4802,4803,4805,4806,4807,4808,4809,4810,4811,4812,4813,4815,9717,9718,9719,
    9720,9721,9722,9723,9724,9725,9726,9727,9728,9729,9730,9731,9732,9733,9734,11401,11402,11403,11404,11405,11406,
    11407,11408,11409,11410,11411,11412,11413,11414,11415,11416,11417,11502,11503,11504,11505,11515,11516,11517,11518,
    11519,11548,11549,11550,11551,11552,11553,11554,11555,11556,11557,11558,11559,11560,11561,11562,11563,11564,11565,
    11566,11567,11568,11569,11570,11571,11572,11573,11574,11575,11576,11577,11578,11579,11580,11581,11582,11583],[44,
    89,109,110],[420,421,422,423,681,682,683,797],[37],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 874 (.fork 712 (.fork 359 (.fork 358 (.one 358 Edges.chunk00358) (.one 359
    Edges.chunk00359)) (.one 712 Edges.chunk00712)) (.fork 867 (.fork 866 (.one 866 Edges.chunk00866) (.one 867
    Edges.chunk00867)) (.one 874 Edges.chunk00874))) (.fork 881 (.fork 880 (.fork 876 (.one 876 Edges.chunk00876)
    (.one 880 Edges.chunk00880)) (.one 881 Edges.chunk00881)) (.fork 882 (.one 882 Edges.chunk00882) (.one 883
    Edges.chunk00883))))
  gauge := ChunkTree.get (.one 220 Gauges.chunk00220)
  start := ChunkTree.get (.fork 108 (.fork 89 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 89
    OutputStarts.chunk00089)) (.one 108 OutputStarts.chunk00108)) (.fork 109 (.one 109 OutputStarts.chunk00109)
    (.one 110 OutputStarts.chunk00110)))
  out := ChunkTree.get (.fork 11413 (.fork 9723 (.fork 4809 (.fork 4802 (.fork 4799 (.fork 4797 (.fork 4796
    (.one 4796 Outputs.chunk04796) (.one 4797 Outputs.chunk04797)) (.fork 4798 (.one 4798 Outputs.chunk04798)
    (.one 4799 Outputs.chunk04799))) (.fork 4801 (.fork 4800 (.one 4800 Outputs.chunk04800) (.one 4801
    Outputs.chunk04801)) (.one 4802 Outputs.chunk04802))) (.fork 4806 (.fork 4805 (.fork 4803 (.one 4803
    Outputs.chunk04803) (.one 4805 Outputs.chunk04805)) (.one 4806 Outputs.chunk04806)) (.fork 4808 (.fork 4807
    (.one 4807 Outputs.chunk04807) (.one 4808 Outputs.chunk04808)) (.one 4809 Outputs.chunk04809)))) (.fork 9717
    (.fork 4812 (.fork 4811 (.fork 4810 (.one 4810 Outputs.chunk04810) (.one 4811 Outputs.chunk04811)) (.one 4812
    Outputs.chunk04812)) (.fork 4815 (.fork 4813 (.one 4813 Outputs.chunk04813) (.one 4815 Outputs.chunk04815))
    (.one 9717 Outputs.chunk09717))) (.fork 9720 (.fork 9719 (.fork 9718 (.one 9718 Outputs.chunk09718) (.one 9719
    Outputs.chunk09719)) (.one 9720 Outputs.chunk09720)) (.fork 9722 (.fork 9721 (.one 9721 Outputs.chunk09721)
    (.one 9722 Outputs.chunk09722)) (.one 9723 Outputs.chunk09723))))) (.fork 11401 (.fork 9729 (.fork 9726
    (.fork 9725 (.fork 9724 (.one 9724 Outputs.chunk09724) (.one 9725 Outputs.chunk09725)) (.one 9726
    Outputs.chunk09726)) (.fork 9728 (.fork 9727 (.one 9727 Outputs.chunk09727) (.one 9728 Outputs.chunk09728))
    (.one 9729 Outputs.chunk09729))) (.fork 9732 (.fork 9731 (.fork 9730 (.one 9730 Outputs.chunk09730) (.one 9731
    Outputs.chunk09731)) (.one 9732 Outputs.chunk09732)) (.fork 9734 (.fork 9733 (.one 9733 Outputs.chunk09733)
    (.one 9734 Outputs.chunk09734)) (.one 11401 Outputs.chunk11401)))) (.fork 11407 (.fork 11404 (.fork 11403
    (.fork 11402 (.one 11402 Outputs.chunk11402) (.one 11403 Outputs.chunk11403)) (.one 11404 Outputs.chunk11404))
    (.fork 11406 (.fork 11405 (.one 11405 Outputs.chunk11405) (.one 11406 Outputs.chunk11406)) (.one 11407
    Outputs.chunk11407))) (.fork 11410 (.fork 11409 (.fork 11408 (.one 11408 Outputs.chunk11408) (.one 11409
    Outputs.chunk11409)) (.one 11410 Outputs.chunk11410)) (.fork 11412 (.fork 11411 (.one 11411 Outputs.chunk11411)
    (.one 11412 Outputs.chunk11412)) (.one 11413 Outputs.chunk11413)))))) (.fork 11559 (.fork 11519 (.fork 11504
    (.fork 11417 (.fork 11415 (.fork 11414 (.one 11414 Outputs.chunk11414) (.one 11415 Outputs.chunk11415))
    (.fork 11416 (.one 11416 Outputs.chunk11416) (.one 11417 Outputs.chunk11417))) (.fork 11503 (.fork 11502
    (.one 11502 Outputs.chunk11502) (.one 11503 Outputs.chunk11503)) (.one 11504 Outputs.chunk11504))) (.fork 11516
    (.fork 11515 (.fork 11505 (.one 11505 Outputs.chunk11505) (.one 11515 Outputs.chunk11515)) (.one 11516
    Outputs.chunk11516)) (.fork 11518 (.fork 11517 (.one 11517 Outputs.chunk11517) (.one 11518 Outputs.chunk11518))
    (.one 11519 Outputs.chunk11519)))) (.fork 11553 (.fork 11550 (.fork 11549 (.fork 11548 (.one 11548
    Outputs.chunk11548) (.one 11549 Outputs.chunk11549)) (.one 11550 Outputs.chunk11550)) (.fork 11552 (.fork 11551
    (.one 11551 Outputs.chunk11551) (.one 11552 Outputs.chunk11552)) (.one 11553 Outputs.chunk11553))) (.fork 11556
    (.fork 11555 (.fork 11554 (.one 11554 Outputs.chunk11554) (.one 11555 Outputs.chunk11555)) (.one 11556
    Outputs.chunk11556)) (.fork 11558 (.fork 11557 (.one 11557 Outputs.chunk11557) (.one 11558 Outputs.chunk11558))
    (.one 11559 Outputs.chunk11559))))) (.fork 11571 (.fork 11565 (.fork 11562 (.fork 11561 (.fork 11560 (.one 11560
    Outputs.chunk11560) (.one 11561 Outputs.chunk11561)) (.one 11562 Outputs.chunk11562)) (.fork 11564 (.fork 11563
    (.one 11563 Outputs.chunk11563) (.one 11564 Outputs.chunk11564)) (.one 11565 Outputs.chunk11565))) (.fork 11568
    (.fork 11567 (.fork 11566 (.one 11566 Outputs.chunk11566) (.one 11567 Outputs.chunk11567)) (.one 11568
    Outputs.chunk11568)) (.fork 11570 (.fork 11569 (.one 11569 Outputs.chunk11569) (.one 11570 Outputs.chunk11570))
    (.one 11571 Outputs.chunk11571)))) (.fork 11577 (.fork 11574 (.fork 11573 (.fork 11572 (.one 11572
    Outputs.chunk11572) (.one 11573 Outputs.chunk11573)) (.one 11574 Outputs.chunk11574)) (.fork 11576 (.fork 11575
    (.one 11575 Outputs.chunk11575) (.one 11576 Outputs.chunk11576)) (.one 11577 Outputs.chunk11577))) (.fork 11580
    (.fork 11579 (.fork 11578 (.one 11578 Outputs.chunk11578) (.one 11579 Outputs.chunk11579)) (.one 11580
    Outputs.chunk11580)) (.fork 11582 (.fork 11581 (.one 11581 Outputs.chunk11581) (.one 11582 Outputs.chunk11582))
    (.one 11583 Outputs.chunk11583)))))))
  cstart := ChunkTree.get (.fork 89 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 89 CopyStarts.chunk00089))
    (.fork 109 (.one 109 CopyStarts.chunk00109) (.one 110 CopyStarts.chunk00110)))
  copy := ChunkTree.get (.fork 423 (.fork 421 (.fork 420 (.one 420 Copies.chunk00420) (.one 421 Copies.chunk00421))
    (.fork 422 (.one 422 Copies.chunk00422) (.one 423 Copies.chunk00423))) (.fork 682 (.fork 681 (.one 681
    Copies.chunk00681) (.one 682 Copies.chunk00682)) (.fork 683 (.one 683 Copies.chunk00683) (.one 797
    Copies.chunk00797))))
  label := ChunkTree.get (.one 37 Labels.chunk00037)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 225280 to 225287. -/
theorem rows000 : run test 225280 8 = true := by decide +kernel
/-- Rows 225288 to 225295. -/
theorem rows001 : run test 225288 8 = true := by decide +kernel
/-- Rows 225296 to 225303. -/
theorem rows002 : run test 225296 8 = true := by decide +kernel
/-- Rows 225304 to 225311. -/
theorem rows003 : run test 225304 8 = true := by decide +kernel
/-- Rows 225312 to 225319. -/
theorem rows004 : run test 225312 8 = true := by decide +kernel
/-- Rows 225320 to 225327. -/
theorem rows005 : run test 225320 8 = true := by decide +kernel
/-- Rows 225328 to 225335. -/
theorem rows006 : run test 225328 8 = true := by decide +kernel
/-- Rows 225336 to 225343. -/
theorem rows007 : run test 225336 8 = true := by decide +kernel
/-- Rows 225344 to 225351. -/
theorem rows008 : run test 225344 8 = true := by decide +kernel
/-- Rows 225352 to 225359. -/
theorem rows009 : run test 225352 8 = true := by decide +kernel
/-- Rows 225360 to 225367. -/
theorem rows010 : run test 225360 8 = true := by decide +kernel
/-- Rows 225368 to 225375. -/
theorem rows011 : run test 225368 8 = true := by decide +kernel
/-- Rows 225376 to 225383. -/
theorem rows012 : run test 225376 8 = true := by decide +kernel
/-- Rows 225384 to 225391. -/
theorem rows013 : run test 225384 8 = true := by decide +kernel
/-- Rows 225392 to 225399. -/
theorem rows014 : run test 225392 8 = true := by decide +kernel
/-- Rows 225400 to 225407. -/
theorem rows015 : run test 225400 8 = true := by decide +kernel
/-- Rows 225408 to 225415. -/
theorem rows016 : run test 225408 8 = true := by decide +kernel
/-- Rows 225416 to 225423. -/
theorem rows017 : run test 225416 8 = true := by decide +kernel
/-- Rows 225424 to 225431. -/
theorem rows018 : run test 225424 8 = true := by decide +kernel
/-- Rows 225432 to 225439. -/
theorem rows019 : run test 225432 8 = true := by decide +kernel
/-- Rows 225440 to 225447. -/
theorem rows020 : run test 225440 8 = true := by decide +kernel
/-- Rows 225448 to 225455. -/
theorem rows021 : run test 225448 8 = true := by decide +kernel
/-- Rows 225456 to 225463. -/
theorem rows022 : run test 225456 8 = true := by decide +kernel
/-- Rows 225464 to 225471. -/
theorem rows023 : run test 225464 8 = true := by decide +kernel
/-- Rows 225472 to 225479. -/
theorem rows024 : run test 225472 8 = true := by decide +kernel
/-- Rows 225480 to 225487. -/
theorem rows025 : run test 225480 8 = true := by decide +kernel
/-- Rows 225488 to 225495. -/
theorem rows026 : run test 225488 8 = true := by decide +kernel
/-- Rows 225496 to 225503. -/
theorem rows027 : run test 225496 8 = true := by decide +kernel
/-- Rows 225504 to 225511. -/
theorem rows028 : run test 225504 8 = true := by decide +kernel
/-- Rows 225512 to 225519. -/
theorem rows029 : run test 225512 8 = true := by decide +kernel
/-- Rows 225520 to 225527. -/
theorem rows030 : run test 225520 8 = true := by decide +kernel
/-- Rows 225528 to 225535. -/
theorem rows031 : run test 225528 8 = true := by decide +kernel
/-- Rows 225536 to 225543. -/
theorem rows032 : run test 225536 8 = true := by decide +kernel
/-- Rows 225544 to 225551. -/
theorem rows033 : run test 225544 8 = true := by decide +kernel
/-- Rows 225552 to 225559. -/
theorem rows034 : run test 225552 8 = true := by decide +kernel
/-- Rows 225560 to 225567. -/
theorem rows035 : run test 225560 8 = true := by decide +kernel
/-- Rows 225568 to 225575. -/
theorem rows036 : run test 225568 8 = true := by decide +kernel
/-- Rows 225576 to 225583. -/
theorem rows037 : run test 225576 8 = true := by decide +kernel
/-- Rows 225584 to 225591. -/
theorem rows038 : run test 225584 8 = true := by decide +kernel
/-- Rows 225592 to 225599. -/
theorem rows039 : run test 225592 8 = true := by decide +kernel
/-- Rows 225600 to 225607. -/
theorem rows040 : run test 225600 8 = true := by decide +kernel
/-- Rows 225608 to 225615. -/
theorem rows041 : run test 225608 8 = true := by decide +kernel
/-- Rows 225616 to 225623. -/
theorem rows042 : run test 225616 8 = true := by decide +kernel
/-- Rows 225624 to 225631. -/
theorem rows043 : run test 225624 8 = true := by decide +kernel
/-- Rows 225632 to 225639. -/
theorem rows044 : run test 225632 8 = true := by decide +kernel
/-- Rows 225640 to 225647. -/
theorem rows045 : run test 225640 8 = true := by decide +kernel
/-- Rows 225648 to 225655. -/
theorem rows046 : run test 225648 8 = true := by decide +kernel
/-- Rows 225656 to 225663. -/
theorem rows047 : run test 225656 8 = true := by decide +kernel
/-- Rows 225664 to 225671. -/
theorem rows048 : run test 225664 8 = true := by decide +kernel
/-- Rows 225672 to 225679. -/
theorem rows049 : run test 225672 8 = true := by decide +kernel
/-- Rows 225680 to 225687. -/
theorem rows050 : run test 225680 8 = true := by decide +kernel
/-- Rows 225688 to 225695. -/
theorem rows051 : run test 225688 8 = true := by decide +kernel
/-- Rows 225696 to 225703. -/
theorem rows052 : run test 225696 8 = true := by decide +kernel
/-- Rows 225704 to 225711. -/
theorem rows053 : run test 225704 8 = true := by decide +kernel
/-- Rows 225712 to 225719. -/
theorem rows054 : run test 225712 8 = true := by decide +kernel
/-- Rows 225720 to 225727. -/
theorem rows055 : run test 225720 8 = true := by decide +kernel
/-- Rows 225728 to 225735. -/
theorem rows056 : run test 225728 8 = true := by decide +kernel
/-- Rows 225736 to 225743. -/
theorem rows057 : run test 225736 8 = true := by decide +kernel
/-- Rows 225744 to 225751. -/
theorem rows058 : run test 225744 8 = true := by decide +kernel
/-- Rows 225752 to 225759. -/
theorem rows059 : run test 225752 8 = true := by decide +kernel
/-- Rows 225760 to 225767. -/
theorem rows060 : run test 225760 8 = true := by decide +kernel
/-- Rows 225768 to 225775. -/
theorem rows061 : run test 225768 8 = true := by decide +kernel
/-- Rows 225776 to 225783. -/
theorem rows062 : run test 225776 8 = true := by decide +kernel
/-- Rows 225784 to 225791. -/
theorem rows063 : run test 225784 8 = true := by decide +kernel
/-- Rows 225792 to 225799. -/
theorem rows064 : run test 225792 8 = true := by decide +kernel
/-- Rows 225800 to 225807. -/
theorem rows065 : run test 225800 8 = true := by decide +kernel
/-- Rows 225808 to 225815. -/
theorem rows066 : run test 225808 8 = true := by decide +kernel
/-- Rows 225816 to 225823. -/
theorem rows067 : run test 225816 8 = true := by decide +kernel
/-- Rows 225824 to 225831. -/
theorem rows068 : run test 225824 8 = true := by decide +kernel
/-- Rows 225832 to 225839. -/
theorem rows069 : run test 225832 8 = true := by decide +kernel
/-- Rows 225840 to 225847. -/
theorem rows070 : run test 225840 8 = true := by decide +kernel
/-- Rows 225848 to 225855. -/
theorem rows071 : run test 225848 8 = true := by decide +kernel
/-- Rows 225856 to 225863. -/
theorem rows072 : run test 225856 8 = true := by decide +kernel
/-- Rows 225864 to 225871. -/
theorem rows073 : run test 225864 8 = true := by decide +kernel
/-- Rows 225872 to 225879. -/
theorem rows074 : run test 225872 8 = true := by decide +kernel
/-- Rows 225880 to 225887. -/
theorem rows075 : run test 225880 8 = true := by decide +kernel
/-- Rows 225888 to 225895. -/
theorem rows076 : run test 225888 8 = true := by decide +kernel
/-- Rows 225896 to 225903. -/
theorem rows077 : run test 225896 8 = true := by decide +kernel
/-- Rows 225904 to 225911. -/
theorem rows078 : run test 225904 8 = true := by decide +kernel
/-- Rows 225912 to 225919. -/
theorem rows079 : run test 225912 8 = true := by decide +kernel
/-- Rows 225920 to 225927. -/
theorem rows080 : run test 225920 8 = true := by decide +kernel
/-- Rows 225928 to 225935. -/
theorem rows081 : run test 225928 8 = true := by decide +kernel
/-- Rows 225936 to 225943. -/
theorem rows082 : run test 225936 8 = true := by decide +kernel
/-- Rows 225944 to 225951. -/
theorem rows083 : run test 225944 8 = true := by decide +kernel
/-- Rows 225952 to 225959. -/
theorem rows084 : run test 225952 8 = true := by decide +kernel
/-- Rows 225960 to 225967. -/
theorem rows085 : run test 225960 8 = true := by decide +kernel
/-- Rows 225968 to 225975. -/
theorem rows086 : run test 225968 8 = true := by decide +kernel
/-- Rows 225976 to 225983. -/
theorem rows087 : run test 225976 8 = true := by decide +kernel
/-- Rows 225984 to 225991. -/
theorem rows088 : run test 225984 8 = true := by decide +kernel
/-- Rows 225992 to 225999. -/
theorem rows089 : run test 225992 8 = true := by decide +kernel
/-- Rows 226000 to 226007. -/
theorem rows090 : run test 226000 8 = true := by decide +kernel
/-- Rows 226008 to 226015. -/
theorem rows091 : run test 226008 8 = true := by decide +kernel
/-- Rows 226016 to 226023. -/
theorem rows092 : run test 226016 8 = true := by decide +kernel
/-- Rows 226024 to 226031. -/
theorem rows093 : run test 226024 8 = true := by decide +kernel
/-- Rows 226032 to 226039. -/
theorem rows094 : run test 226032 8 = true := by decide +kernel
/-- Rows 226040 to 226047. -/
theorem rows095 : run test 226040 8 = true := by decide +kernel
/-- Rows 226048 to 226055. -/
theorem rows096 : run test 226048 8 = true := by decide +kernel
/-- Rows 226056 to 226063. -/
theorem rows097 : run test 226056 8 = true := by decide +kernel
/-- Rows 226064 to 226071. -/
theorem rows098 : run test 226064 8 = true := by decide +kernel
/-- Rows 226072 to 226079. -/
theorem rows099 : run test 226072 8 = true := by decide +kernel
/-- Rows 226080 to 226087. -/
theorem rows100 : run test 226080 8 = true := by decide +kernel
/-- Rows 226088 to 226095. -/
theorem rows101 : run test 226088 8 = true := by decide +kernel
/-- Rows 226096 to 226103. -/
theorem rows102 : run test 226096 8 = true := by decide +kernel
/-- Rows 226104 to 226111. -/
theorem rows103 : run test 226104 8 = true := by decide +kernel
/-- Rows 226112 to 226119. -/
theorem rows104 : run test 226112 8 = true := by decide +kernel
/-- Rows 226120 to 226127. -/
theorem rows105 : run test 226120 8 = true := by decide +kernel
/-- Rows 226128 to 226135. -/
theorem rows106 : run test 226128 8 = true := by decide +kernel
/-- Rows 226136 to 226143. -/
theorem rows107 : run test 226136 8 = true := by decide +kernel
/-- Rows 226144 to 226151. -/
theorem rows108 : run test 226144 8 = true := by decide +kernel
/-- Rows 226152 to 226159. -/
theorem rows109 : run test 226152 8 = true := by decide +kernel
/-- Rows 226160 to 226167. -/
theorem rows110 : run test 226160 8 = true := by decide +kernel
/-- Rows 226168 to 226175. -/
theorem rows111 : run test 226168 8 = true := by decide +kernel
/-- Rows 226176 to 226183. -/
theorem rows112 : run test 226176 8 = true := by decide +kernel
/-- Rows 226184 to 226191. -/
theorem rows113 : run test 226184 8 = true := by decide +kernel
/-- Rows 226192 to 226199. -/
theorem rows114 : run test 226192 8 = true := by decide +kernel
/-- Rows 226200 to 226207. -/
theorem rows115 : run test 226200 8 = true := by decide +kernel
/-- Rows 226208 to 226215. -/
theorem rows116 : run test 226208 8 = true := by decide +kernel
/-- Rows 226216 to 226223. -/
theorem rows117 : run test 226216 8 = true := by decide +kernel
/-- Rows 226224 to 226231. -/
theorem rows118 : run test 226224 8 = true := by decide +kernel
/-- Rows 226232 to 226239. -/
theorem rows119 : run test 226232 8 = true := by decide +kernel
/-- Rows 226240 to 226247. -/
theorem rows120 : run test 226240 8 = true := by decide +kernel
/-- Rows 226248 to 226255. -/
theorem rows121 : run test 226248 8 = true := by decide +kernel
/-- Rows 226256 to 226263. -/
theorem rows122 : run test 226256 8 = true := by decide +kernel
/-- Rows 226264 to 226271. -/
theorem rows123 : run test 226264 8 = true := by decide +kernel
/-- Rows 226272 to 226279. -/
theorem rows124 : run test 226272 8 = true := by decide +kernel
/-- Rows 226280 to 226287. -/
theorem rows125 : run test 226280 8 = true := by decide +kernel
/-- Rows 226288 to 226295. -/
theorem rows126 : run test 226288 8 = true := by decide +kernel
/-- Rows 226296 to 226303. -/
theorem rows127 : run test 226296 8 = true := by decide +kernel

/-- Rows 225280 to 225407 pass. -/
theorem upto0016 : Upto test 225280 128 :=
  Upto.nil (p := test) (a := 225280) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 225280 to 225535 pass. -/
theorem upto0032 : Upto test 225280 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 225280 to 225663 pass. -/
theorem upto0048 : Upto test 225280 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 225280 to 225791 pass. -/
theorem upto0064 : Upto test 225280 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 225280 to 225919 pass. -/
theorem upto0080 : Upto test 225280 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 225280 to 226047 pass. -/
theorem upto0096 : Upto test 225280 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 225280 to 226175 pass. -/
theorem upto0112 : Upto test 225280 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 225280 to 226303 pass. -/
theorem rows : Upto test 225280 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part220
