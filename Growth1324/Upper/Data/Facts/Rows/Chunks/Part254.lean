import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162

/-! Rows 260096 to 261119 of the row test, window 254 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part254` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part254
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[505,507,521,618,782,784,786,814,928,929,930,931,959,1004,1006,1008,
    1015,1016,1017,1018,1019],[254],[63,65,77,97,98,101,116,119,125,126,127],[7335,7336,7337,7338,7388,7389,7390,7391,
    7392,7393,7394,7395,7539,7540,7541,7542,7543,7544,7545,7546,8673,8674,10570,10571,10572,10579,10580,10581,10582,
    10583,10584,10585,10586,10592,10593,10594,10595,10596,10597,10598,10599,10781,10782,12036,12037,12038,12045,12049,
    12050,12051,12061,12062,12063,12064,12065,12247,12581,12594,12608,12648,12649,12650,12651,12652,12653,12654,12655,
    12656,12657,12658,12659,12660,12661,12662,12663,12664,12665,12666,12667,12668,12669,12670,12671,12672,12673],[63,
    65,77,98,101,116,127],[572,573,574,590,591,746,751,824,825],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 930 (.fork 784 (.fork 521 (.fork 507 (.fork 505 (.one 505 Edges.chunk00505) (.one 507
    Edges.chunk00507)) (.one 521 Edges.chunk00521)) (.fork 782 (.fork 618 (.one 618 Edges.chunk00618) (.one 782
    Edges.chunk00782)) (.one 784 Edges.chunk00784))) (.fork 928 (.fork 814 (.fork 786 (.one 786 Edges.chunk00786)
    (.one 814 Edges.chunk00814)) (.one 928 Edges.chunk00928)) (.fork 929 (.one 929 Edges.chunk00929) (.one 930
    Edges.chunk00930)))) (.fork 1008 (.fork 1004 (.fork 959 (.fork 931 (.one 931 Edges.chunk00931) (.one 959
    Edges.chunk00959)) (.one 1004 Edges.chunk01004)) (.fork 1006 (.one 1006 Edges.chunk01006) (.one 1008
    Edges.chunk01008))) (.fork 1017 (.fork 1016 (.fork 1015 (.one 1015 Edges.chunk01015) (.one 1016
    Edges.chunk01016)) (.one 1017 Edges.chunk01017)) (.fork 1018 (.one 1018 Edges.chunk01018) (.one 1019
    Edges.chunk01019)))))
  gauge := ChunkTree.get (.one 254 Gauges.chunk00254)
  start := ChunkTree.get (.fork 101 (.fork 77 (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65
    OutputStarts.chunk00065)) (.one 77 OutputStarts.chunk00077)) (.fork 98 (.fork 97 (.one 97
    OutputStarts.chunk00097) (.one 98 OutputStarts.chunk00098)) (.one 101 OutputStarts.chunk00101))) (.fork 125
    (.fork 119 (.fork 116 (.one 116 OutputStarts.chunk00116) (.one 119 OutputStarts.chunk00119)) (.one 125
    OutputStarts.chunk00125)) (.fork 126 (.one 126 OutputStarts.chunk00126) (.one 127 OutputStarts.chunk00127))))
  out := ChunkTree.get (.fork 10782 (.fork 8674 (.fork 7394 (.fork 7389 (.fork 7337 (.fork 7336 (.fork 7335
    (.one 7335 Outputs.chunk07335) (.one 7336 Outputs.chunk07336)) (.one 7337 Outputs.chunk07337)) (.fork 7388
    (.fork 7338 (.one 7338 Outputs.chunk07338) (.one 7388 Outputs.chunk07388)) (.one 7389 Outputs.chunk07389)))
    (.fork 7392 (.fork 7391 (.fork 7390 (.one 7390 Outputs.chunk07390) (.one 7391 Outputs.chunk07391)) (.one 7392
    Outputs.chunk07392)) (.fork 7393 (.one 7393 Outputs.chunk07393) (.one 7394 Outputs.chunk07394)))) (.fork 7543
    (.fork 7540 (.fork 7539 (.fork 7395 (.one 7395 Outputs.chunk07395) (.one 7539 Outputs.chunk07539)) (.one 7540
    Outputs.chunk07540)) (.fork 7542 (.fork 7541 (.one 7541 Outputs.chunk07541) (.one 7542 Outputs.chunk07542))
    (.one 7543 Outputs.chunk07543))) (.fork 7546 (.fork 7545 (.fork 7544 (.one 7544 Outputs.chunk07544) (.one 7545
    Outputs.chunk07545)) (.one 7546 Outputs.chunk07546)) (.fork 8673 (.one 8673 Outputs.chunk08673) (.one 8674
    Outputs.chunk08674))))) (.fork 10586 (.fork 10581 (.fork 10572 (.fork 10571 (.fork 10570 (.one 10570
    Outputs.chunk10570) (.one 10571 Outputs.chunk10571)) (.one 10572 Outputs.chunk10572)) (.fork 10580 (.fork 10579
    (.one 10579 Outputs.chunk10579) (.one 10580 Outputs.chunk10580)) (.one 10581 Outputs.chunk10581))) (.fork 10584
    (.fork 10583 (.fork 10582 (.one 10582 Outputs.chunk10582) (.one 10583 Outputs.chunk10583)) (.one 10584
    Outputs.chunk10584)) (.fork 10585 (.one 10585 Outputs.chunk10585) (.one 10586 Outputs.chunk10586)))) (.fork 10596
    (.fork 10594 (.fork 10593 (.fork 10592 (.one 10592 Outputs.chunk10592) (.one 10593 Outputs.chunk10593))
    (.one 10594 Outputs.chunk10594)) (.fork 10595 (.one 10595 Outputs.chunk10595) (.one 10596 Outputs.chunk10596)))
    (.fork 10599 (.fork 10598 (.fork 10597 (.one 10597 Outputs.chunk10597) (.one 10598 Outputs.chunk10598))
    (.one 10599 Outputs.chunk10599)) (.fork 10781 (.one 10781 Outputs.chunk10781) (.one 10782
    Outputs.chunk10782)))))) (.fork 12652 (.fork 12064 (.fork 12050 (.fork 12038 (.fork 12037 (.fork 12036
    (.one 12036 Outputs.chunk12036) (.one 12037 Outputs.chunk12037)) (.one 12038 Outputs.chunk12038)) (.fork 12049
    (.fork 12045 (.one 12045 Outputs.chunk12045) (.one 12049 Outputs.chunk12049)) (.one 12050 Outputs.chunk12050)))
    (.fork 12062 (.fork 12061 (.fork 12051 (.one 12051 Outputs.chunk12051) (.one 12061 Outputs.chunk12061))
    (.one 12062 Outputs.chunk12062)) (.fork 12063 (.one 12063 Outputs.chunk12063) (.one 12064 Outputs.chunk12064))))
    (.fork 12608 (.fork 12581 (.fork 12247 (.fork 12065 (.one 12065 Outputs.chunk12065) (.one 12247
    Outputs.chunk12247)) (.one 12581 Outputs.chunk12581)) (.fork 12594 (.one 12594 Outputs.chunk12594) (.one 12608
    Outputs.chunk12608))) (.fork 12650 (.fork 12649 (.fork 12648 (.one 12648 Outputs.chunk12648) (.one 12649
    Outputs.chunk12649)) (.one 12650 Outputs.chunk12650)) (.fork 12651 (.one 12651 Outputs.chunk12651) (.one 12652
    Outputs.chunk12652))))) (.fork 12663 (.fork 12658 (.fork 12655 (.fork 12654 (.fork 12653 (.one 12653
    Outputs.chunk12653) (.one 12654 Outputs.chunk12654)) (.one 12655 Outputs.chunk12655)) (.fork 12657 (.fork 12656
    (.one 12656 Outputs.chunk12656) (.one 12657 Outputs.chunk12657)) (.one 12658 Outputs.chunk12658))) (.fork 12661
    (.fork 12660 (.fork 12659 (.one 12659 Outputs.chunk12659) (.one 12660 Outputs.chunk12660)) (.one 12661
    Outputs.chunk12661)) (.fork 12662 (.one 12662 Outputs.chunk12662) (.one 12663 Outputs.chunk12663)))) (.fork 12668
    (.fork 12666 (.fork 12665 (.fork 12664 (.one 12664 Outputs.chunk12664) (.one 12665 Outputs.chunk12665))
    (.one 12666 Outputs.chunk12666)) (.fork 12667 (.one 12667 Outputs.chunk12667) (.one 12668 Outputs.chunk12668)))
    (.fork 12671 (.fork 12670 (.fork 12669 (.one 12669 Outputs.chunk12669) (.one 12670 Outputs.chunk12670))
    (.one 12671 Outputs.chunk12671)) (.fork 12672 (.one 12672 Outputs.chunk12672) (.one 12673
    Outputs.chunk12673)))))))
  cstart := ChunkTree.get (.fork 98 (.fork 65 (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 65
    CopyStarts.chunk00065)) (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 98 CopyStarts.chunk00098))) (.fork 116
    (.fork 101 (.one 101 CopyStarts.chunk00101) (.one 116 CopyStarts.chunk00116)) (.one 127 CopyStarts.chunk00127)))
  copy := ChunkTree.get (.fork 591 (.fork 574 (.fork 573 (.fork 572 (.one 572 Copies.chunk00572) (.one 573
    Copies.chunk00573)) (.one 574 Copies.chunk00574)) (.fork 590 (.one 590 Copies.chunk00590) (.one 591
    Copies.chunk00591))) (.fork 751 (.fork 746 (.one 746 Copies.chunk00746) (.one 751 Copies.chunk00751)) (.fork 824
    (.one 824 Copies.chunk00824) (.one 825 Copies.chunk00825))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 260096 to 260103. -/
theorem rows000 : run test 260096 8 = true := by decide +kernel
/-- Rows 260104 to 260111. -/
theorem rows001 : run test 260104 8 = true := by decide +kernel
/-- Rows 260112 to 260119. -/
theorem rows002 : run test 260112 8 = true := by decide +kernel
/-- Rows 260120 to 260127. -/
theorem rows003 : run test 260120 8 = true := by decide +kernel
/-- Rows 260128 to 260135. -/
theorem rows004 : run test 260128 8 = true := by decide +kernel
/-- Rows 260136 to 260143. -/
theorem rows005 : run test 260136 8 = true := by decide +kernel
/-- Rows 260144 to 260151. -/
theorem rows006 : run test 260144 8 = true := by decide +kernel
/-- Rows 260152 to 260159. -/
theorem rows007 : run test 260152 8 = true := by decide +kernel
/-- Rows 260160 to 260167. -/
theorem rows008 : run test 260160 8 = true := by decide +kernel
/-- Rows 260168 to 260175. -/
theorem rows009 : run test 260168 8 = true := by decide +kernel
/-- Rows 260176 to 260183. -/
theorem rows010 : run test 260176 8 = true := by decide +kernel
/-- Rows 260184 to 260191. -/
theorem rows011 : run test 260184 8 = true := by decide +kernel
/-- Rows 260192 to 260199. -/
theorem rows012 : run test 260192 8 = true := by decide +kernel
/-- Rows 260200 to 260207. -/
theorem rows013 : run test 260200 8 = true := by decide +kernel
/-- Rows 260208 to 260215. -/
theorem rows014 : run test 260208 8 = true := by decide +kernel
/-- Rows 260216 to 260223. -/
theorem rows015 : run test 260216 8 = true := by decide +kernel
/-- Rows 260224 to 260231. -/
theorem rows016 : run test 260224 8 = true := by decide +kernel
/-- Rows 260232 to 260239. -/
theorem rows017 : run test 260232 8 = true := by decide +kernel
/-- Rows 260240 to 260247. -/
theorem rows018 : run test 260240 8 = true := by decide +kernel
/-- Rows 260248 to 260255. -/
theorem rows019 : run test 260248 8 = true := by decide +kernel
/-- Rows 260256 to 260263. -/
theorem rows020 : run test 260256 8 = true := by decide +kernel
/-- Rows 260264 to 260271. -/
theorem rows021 : run test 260264 8 = true := by decide +kernel
/-- Rows 260272 to 260279. -/
theorem rows022 : run test 260272 8 = true := by decide +kernel
/-- Rows 260280 to 260287. -/
theorem rows023 : run test 260280 8 = true := by decide +kernel
/-- Rows 260288 to 260295. -/
theorem rows024 : run test 260288 8 = true := by decide +kernel
/-- Rows 260296 to 260303. -/
theorem rows025 : run test 260296 8 = true := by decide +kernel
/-- Rows 260304 to 260311. -/
theorem rows026 : run test 260304 8 = true := by decide +kernel
/-- Rows 260312 to 260319. -/
theorem rows027 : run test 260312 8 = true := by decide +kernel
/-- Rows 260320 to 260327. -/
theorem rows028 : run test 260320 8 = true := by decide +kernel
/-- Rows 260328 to 260335. -/
theorem rows029 : run test 260328 8 = true := by decide +kernel
/-- Rows 260336 to 260343. -/
theorem rows030 : run test 260336 8 = true := by decide +kernel
/-- Rows 260344 to 260351. -/
theorem rows031 : run test 260344 8 = true := by decide +kernel
/-- Rows 260352 to 260359. -/
theorem rows032 : run test 260352 8 = true := by decide +kernel
/-- Rows 260360 to 260367. -/
theorem rows033 : run test 260360 8 = true := by decide +kernel
/-- Rows 260368 to 260375. -/
theorem rows034 : run test 260368 8 = true := by decide +kernel
/-- Rows 260376 to 260383. -/
theorem rows035 : run test 260376 8 = true := by decide +kernel
/-- Rows 260384 to 260391. -/
theorem rows036 : run test 260384 8 = true := by decide +kernel
/-- Rows 260392 to 260399. -/
theorem rows037 : run test 260392 8 = true := by decide +kernel
/-- Rows 260400 to 260407. -/
theorem rows038 : run test 260400 8 = true := by decide +kernel
/-- Rows 260408 to 260415. -/
theorem rows039 : run test 260408 8 = true := by decide +kernel
/-- Rows 260416 to 260423. -/
theorem rows040 : run test 260416 8 = true := by decide +kernel
/-- Rows 260424 to 260431. -/
theorem rows041 : run test 260424 8 = true := by decide +kernel
/-- Rows 260432 to 260439. -/
theorem rows042 : run test 260432 8 = true := by decide +kernel
/-- Rows 260440 to 260447. -/
theorem rows043 : run test 260440 8 = true := by decide +kernel
/-- Rows 260448 to 260455. -/
theorem rows044 : run test 260448 8 = true := by decide +kernel
/-- Rows 260456 to 260463. -/
theorem rows045 : run test 260456 8 = true := by decide +kernel
/-- Rows 260464 to 260471. -/
theorem rows046 : run test 260464 8 = true := by decide +kernel
/-- Rows 260472 to 260479. -/
theorem rows047 : run test 260472 8 = true := by decide +kernel
/-- Rows 260480 to 260487. -/
theorem rows048 : run test 260480 8 = true := by decide +kernel
/-- Rows 260488 to 260495. -/
theorem rows049 : run test 260488 8 = true := by decide +kernel
/-- Rows 260496 to 260503. -/
theorem rows050 : run test 260496 8 = true := by decide +kernel
/-- Rows 260504 to 260511. -/
theorem rows051 : run test 260504 8 = true := by decide +kernel
/-- Rows 260512 to 260519. -/
theorem rows052 : run test 260512 8 = true := by decide +kernel
/-- Rows 260520 to 260527. -/
theorem rows053 : run test 260520 8 = true := by decide +kernel
/-- Rows 260528 to 260535. -/
theorem rows054 : run test 260528 8 = true := by decide +kernel
/-- Rows 260536 to 260543. -/
theorem rows055 : run test 260536 8 = true := by decide +kernel
/-- Rows 260544 to 260551. -/
theorem rows056 : run test 260544 8 = true := by decide +kernel
/-- Rows 260552 to 260559. -/
theorem rows057 : run test 260552 8 = true := by decide +kernel
/-- Rows 260560 to 260567. -/
theorem rows058 : run test 260560 8 = true := by decide +kernel
/-- Rows 260568 to 260575. -/
theorem rows059 : run test 260568 8 = true := by decide +kernel
/-- Rows 260576 to 260583. -/
theorem rows060 : run test 260576 8 = true := by decide +kernel
/-- Rows 260584 to 260591. -/
theorem rows061 : run test 260584 8 = true := by decide +kernel
/-- Rows 260592 to 260599. -/
theorem rows062 : run test 260592 8 = true := by decide +kernel
/-- Rows 260600 to 260607. -/
theorem rows063 : run test 260600 8 = true := by decide +kernel
/-- Rows 260608 to 260615. -/
theorem rows064 : run test 260608 8 = true := by decide +kernel
/-- Rows 260616 to 260623. -/
theorem rows065 : run test 260616 8 = true := by decide +kernel
/-- Rows 260624 to 260631. -/
theorem rows066 : run test 260624 8 = true := by decide +kernel
/-- Rows 260632 to 260639. -/
theorem rows067 : run test 260632 8 = true := by decide +kernel
/-- Rows 260640 to 260647. -/
theorem rows068 : run test 260640 8 = true := by decide +kernel
/-- Rows 260648 to 260655. -/
theorem rows069 : run test 260648 8 = true := by decide +kernel
/-- Rows 260656 to 260663. -/
theorem rows070 : run test 260656 8 = true := by decide +kernel
/-- Rows 260664 to 260671. -/
theorem rows071 : run test 260664 8 = true := by decide +kernel
/-- Rows 260672 to 260679. -/
theorem rows072 : run test 260672 8 = true := by decide +kernel
/-- Rows 260680 to 260687. -/
theorem rows073 : run test 260680 8 = true := by decide +kernel
/-- Rows 260688 to 260695. -/
theorem rows074 : run test 260688 8 = true := by decide +kernel
/-- Rows 260696 to 260703. -/
theorem rows075 : run test 260696 8 = true := by decide +kernel
/-- Rows 260704 to 260711. -/
theorem rows076 : run test 260704 8 = true := by decide +kernel
/-- Rows 260712 to 260719. -/
theorem rows077 : run test 260712 8 = true := by decide +kernel
/-- Rows 260720 to 260727. -/
theorem rows078 : run test 260720 8 = true := by decide +kernel
/-- Rows 260728 to 260735. -/
theorem rows079 : run test 260728 8 = true := by decide +kernel
/-- Rows 260736 to 260743. -/
theorem rows080 : run test 260736 8 = true := by decide +kernel
/-- Rows 260744 to 260751. -/
theorem rows081 : run test 260744 8 = true := by decide +kernel
/-- Rows 260752 to 260759. -/
theorem rows082 : run test 260752 8 = true := by decide +kernel
/-- Rows 260760 to 260767. -/
theorem rows083 : run test 260760 8 = true := by decide +kernel
/-- Rows 260768 to 260775. -/
theorem rows084 : run test 260768 8 = true := by decide +kernel
/-- Rows 260776 to 260783. -/
theorem rows085 : run test 260776 8 = true := by decide +kernel
/-- Rows 260784 to 260791. -/
theorem rows086 : run test 260784 8 = true := by decide +kernel
/-- Rows 260792 to 260799. -/
theorem rows087 : run test 260792 8 = true := by decide +kernel
/-- Rows 260800 to 260807. -/
theorem rows088 : run test 260800 8 = true := by decide +kernel
/-- Rows 260808 to 260815. -/
theorem rows089 : run test 260808 8 = true := by decide +kernel
/-- Rows 260816 to 260823. -/
theorem rows090 : run test 260816 8 = true := by decide +kernel
/-- Rows 260824 to 260831. -/
theorem rows091 : run test 260824 8 = true := by decide +kernel
/-- Rows 260832 to 260839. -/
theorem rows092 : run test 260832 8 = true := by decide +kernel
/-- Rows 260840 to 260847. -/
theorem rows093 : run test 260840 8 = true := by decide +kernel
/-- Rows 260848 to 260855. -/
theorem rows094 : run test 260848 8 = true := by decide +kernel
/-- Rows 260856 to 260863. -/
theorem rows095 : run test 260856 8 = true := by decide +kernel
/-- Rows 260864 to 260871. -/
theorem rows096 : run test 260864 8 = true := by decide +kernel
/-- Rows 260872 to 260879. -/
theorem rows097 : run test 260872 8 = true := by decide +kernel
/-- Rows 260880 to 260887. -/
theorem rows098 : run test 260880 8 = true := by decide +kernel
/-- Rows 260888 to 260895. -/
theorem rows099 : run test 260888 8 = true := by decide +kernel
/-- Rows 260896 to 260903. -/
theorem rows100 : run test 260896 8 = true := by decide +kernel
/-- Rows 260904 to 260911. -/
theorem rows101 : run test 260904 8 = true := by decide +kernel
/-- Rows 260912 to 260919. -/
theorem rows102 : run test 260912 8 = true := by decide +kernel
/-- Rows 260920 to 260927. -/
theorem rows103 : run test 260920 8 = true := by decide +kernel
/-- Rows 260928 to 260935. -/
theorem rows104 : run test 260928 8 = true := by decide +kernel
/-- Rows 260936 to 260943. -/
theorem rows105 : run test 260936 8 = true := by decide +kernel
/-- Rows 260944 to 260951. -/
theorem rows106 : run test 260944 8 = true := by decide +kernel
/-- Rows 260952 to 260959. -/
theorem rows107 : run test 260952 8 = true := by decide +kernel
/-- Rows 260960 to 260967. -/
theorem rows108 : run test 260960 8 = true := by decide +kernel
/-- Rows 260968 to 260975. -/
theorem rows109 : run test 260968 8 = true := by decide +kernel
/-- Rows 260976 to 260983. -/
theorem rows110 : run test 260976 8 = true := by decide +kernel
/-- Rows 260984 to 260991. -/
theorem rows111 : run test 260984 8 = true := by decide +kernel
/-- Rows 260992 to 260999. -/
theorem rows112 : run test 260992 8 = true := by decide +kernel
/-- Rows 261000 to 261007. -/
theorem rows113 : run test 261000 8 = true := by decide +kernel
/-- Rows 261008 to 261015. -/
theorem rows114 : run test 261008 8 = true := by decide +kernel
/-- Rows 261016 to 261023. -/
theorem rows115 : run test 261016 8 = true := by decide +kernel
/-- Rows 261024 to 261031. -/
theorem rows116 : run test 261024 8 = true := by decide +kernel
/-- Rows 261032 to 261039. -/
theorem rows117 : run test 261032 8 = true := by decide +kernel
/-- Rows 261040 to 261047. -/
theorem rows118 : run test 261040 8 = true := by decide +kernel
/-- Rows 261048 to 261055. -/
theorem rows119 : run test 261048 8 = true := by decide +kernel
/-- Rows 261056 to 261063. -/
theorem rows120 : run test 261056 8 = true := by decide +kernel
/-- Rows 261064 to 261071. -/
theorem rows121 : run test 261064 8 = true := by decide +kernel
/-- Rows 261072 to 261079. -/
theorem rows122 : run test 261072 8 = true := by decide +kernel
/-- Rows 261080 to 261087. -/
theorem rows123 : run test 261080 8 = true := by decide +kernel
/-- Rows 261088 to 261095. -/
theorem rows124 : run test 261088 8 = true := by decide +kernel
/-- Rows 261096 to 261103. -/
theorem rows125 : run test 261096 8 = true := by decide +kernel
/-- Rows 261104 to 261111. -/
theorem rows126 : run test 261104 8 = true := by decide +kernel
/-- Rows 261112 to 261119. -/
theorem rows127 : run test 261112 8 = true := by decide +kernel

/-- Rows 260096 to 260223 pass. -/
theorem upto0016 : Upto test 260096 128 :=
  Upto.nil (p := test) (a := 260096) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 260096 to 260351 pass. -/
theorem upto0032 : Upto test 260096 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 260096 to 260479 pass. -/
theorem upto0048 : Upto test 260096 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 260096 to 260607 pass. -/
theorem upto0064 : Upto test 260096 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 260096 to 260735 pass. -/
theorem upto0080 : Upto test 260096 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 260096 to 260863 pass. -/
theorem upto0096 : Upto test 260096 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 260096 to 260991 pass. -/
theorem upto0112 : Upto test 260096 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 260096 to 261119 pass. -/
theorem rows : Upto test 260096 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part254
