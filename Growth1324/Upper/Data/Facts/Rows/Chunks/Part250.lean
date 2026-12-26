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
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161

/-! Rows 256000 to 257023 of the row test, window 250 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part250` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part250
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[499,500,501,502,777,779,923,925,999,1000,1001,1002,1003],[250],[62,
    97,115,124,125],[7168,7169,7170,7171,7172,7173,7175,7176,7177,7178,7179,7235,7236,7237,7238,7239,7240,7241,7242,
    10500,10501,10502,10503,10504,10505,10506,10507,10508,10509,10510,10519,10520,10521,10522,10523,10524,10525,10526,
    11966,11967,11968,11969,11970,11971,11974,11975,11985,11987,11988,11989,11990,11991,11992,12548,12549,12550,12551,
    12552,12553,12554,12555,12556,12557,12558,12559,12560,12561,12562,12563,12564,12565,12566,12567,12568,12569,12570,
    12571,12572],[62,97,115,125],[563,564,565,742,819,820],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 923 (.fork 502 (.fork 500 (.fork 499 (.one 499 Edges.chunk00499) (.one 500
    Edges.chunk00500)) (.fork 501 (.one 501 Edges.chunk00501) (.one 502 Edges.chunk00502))) (.fork 779 (.fork 777
    (.one 777 Edges.chunk00777) (.one 779 Edges.chunk00779)) (.one 923 Edges.chunk00923))) (.fork 1000 (.fork 999
    (.fork 925 (.one 925 Edges.chunk00925) (.one 999 Edges.chunk00999)) (.one 1000 Edges.chunk01000)) (.fork 1002
    (.fork 1001 (.one 1001 Edges.chunk01001) (.one 1002 Edges.chunk01002)) (.one 1003 Edges.chunk01003))))
  gauge := ChunkTree.get (.one 250 Gauges.chunk00250)
  start := ChunkTree.get (.fork 115 (.fork 97 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 97
    OutputStarts.chunk00097)) (.one 115 OutputStarts.chunk00115)) (.fork 124 (.one 124 OutputStarts.chunk00124)
    (.one 125 OutputStarts.chunk00125)))
  out := ChunkTree.get (.fork 11966 (.fork 10500 (.fork 7178 (.fork 7172 (.fork 7170 (.fork 7169 (.fork 7168
    (.one 7168 Outputs.chunk07168) (.one 7169 Outputs.chunk07169)) (.one 7170 Outputs.chunk07170)) (.fork 7171
    (.one 7171 Outputs.chunk07171) (.one 7172 Outputs.chunk07172))) (.fork 7176 (.fork 7175 (.fork 7173 (.one 7173
    Outputs.chunk07173) (.one 7175 Outputs.chunk07175)) (.one 7176 Outputs.chunk07176)) (.fork 7177 (.one 7177
    Outputs.chunk07177) (.one 7178 Outputs.chunk07178)))) (.fork 7238 (.fork 7236 (.fork 7235 (.fork 7179 (.one 7179
    Outputs.chunk07179) (.one 7235 Outputs.chunk07235)) (.one 7236 Outputs.chunk07236)) (.fork 7237 (.one 7237
    Outputs.chunk07237) (.one 7238 Outputs.chunk07238))) (.fork 7241 (.fork 7240 (.fork 7239 (.one 7239
    Outputs.chunk07239) (.one 7240 Outputs.chunk07240)) (.one 7241 Outputs.chunk07241)) (.fork 7242 (.one 7242
    Outputs.chunk07242) (.one 10500 Outputs.chunk10500))))) (.fork 10510 (.fork 10505 (.fork 10503 (.fork 10502
    (.fork 10501 (.one 10501 Outputs.chunk10501) (.one 10502 Outputs.chunk10502)) (.one 10503 Outputs.chunk10503))
    (.fork 10504 (.one 10504 Outputs.chunk10504) (.one 10505 Outputs.chunk10505))) (.fork 10508 (.fork 10507
    (.fork 10506 (.one 10506 Outputs.chunk10506) (.one 10507 Outputs.chunk10507)) (.one 10508 Outputs.chunk10508))
    (.fork 10509 (.one 10509 Outputs.chunk10509) (.one 10510 Outputs.chunk10510)))) (.fork 10523 (.fork 10521
    (.fork 10520 (.fork 10519 (.one 10519 Outputs.chunk10519) (.one 10520 Outputs.chunk10520)) (.one 10521
    Outputs.chunk10521)) (.fork 10522 (.one 10522 Outputs.chunk10522) (.one 10523 Outputs.chunk10523))) (.fork 10525
    (.fork 10524 (.one 10524 Outputs.chunk10524) (.one 10525 Outputs.chunk10525)) (.fork 10526 (.one 10526
    Outputs.chunk10526) (.one 11966 Outputs.chunk11966)))))) (.fork 12553 (.fork 11988 (.fork 11971 (.fork 11969
    (.fork 11968 (.fork 11967 (.one 11967 Outputs.chunk11967) (.one 11968 Outputs.chunk11968)) (.one 11969
    Outputs.chunk11969)) (.fork 11970 (.one 11970 Outputs.chunk11970) (.one 11971 Outputs.chunk11971))) (.fork 11985
    (.fork 11975 (.fork 11974 (.one 11974 Outputs.chunk11974) (.one 11975 Outputs.chunk11975)) (.one 11985
    Outputs.chunk11985)) (.fork 11987 (.one 11987 Outputs.chunk11987) (.one 11988 Outputs.chunk11988)))) (.fork 12548
    (.fork 11991 (.fork 11990 (.fork 11989 (.one 11989 Outputs.chunk11989) (.one 11990 Outputs.chunk11990))
    (.one 11991 Outputs.chunk11991)) (.fork 11992 (.one 11992 Outputs.chunk11992) (.one 12548 Outputs.chunk12548)))
    (.fork 12551 (.fork 12550 (.fork 12549 (.one 12549 Outputs.chunk12549) (.one 12550 Outputs.chunk12550))
    (.one 12551 Outputs.chunk12551)) (.fork 12552 (.one 12552 Outputs.chunk12552) (.one 12553 Outputs.chunk12553)))))
    (.fork 12563 (.fork 12558 (.fork 12556 (.fork 12555 (.fork 12554 (.one 12554 Outputs.chunk12554) (.one 12555
    Outputs.chunk12555)) (.one 12556 Outputs.chunk12556)) (.fork 12557 (.one 12557 Outputs.chunk12557) (.one 12558
    Outputs.chunk12558))) (.fork 12561 (.fork 12560 (.fork 12559 (.one 12559 Outputs.chunk12559) (.one 12560
    Outputs.chunk12560)) (.one 12561 Outputs.chunk12561)) (.fork 12562 (.one 12562 Outputs.chunk12562) (.one 12563
    Outputs.chunk12563)))) (.fork 12568 (.fork 12566 (.fork 12565 (.fork 12564 (.one 12564 Outputs.chunk12564)
    (.one 12565 Outputs.chunk12565)) (.one 12566 Outputs.chunk12566)) (.fork 12567 (.one 12567 Outputs.chunk12567)
    (.one 12568 Outputs.chunk12568))) (.fork 12570 (.fork 12569 (.one 12569 Outputs.chunk12569) (.one 12570
    Outputs.chunk12570)) (.fork 12571 (.one 12571 Outputs.chunk12571) (.one 12572 Outputs.chunk12572)))))))
  cstart := ChunkTree.get (.fork 97 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 97 CopyStarts.chunk00097))
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 125 CopyStarts.chunk00125)))
  copy := ChunkTree.get (.fork 565 (.fork 564 (.fork 563 (.one 563 Copies.chunk00563) (.one 564 Copies.chunk00564))
    (.one 565 Copies.chunk00565)) (.fork 819 (.fork 742 (.one 742 Copies.chunk00742) (.one 819 Copies.chunk00819))
    (.one 820 Copies.chunk00820)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 256000 to 256007. -/
theorem rows000 : run test 256000 8 = true := by decide +kernel
/-- Rows 256008 to 256015. -/
theorem rows001 : run test 256008 8 = true := by decide +kernel
/-- Rows 256016 to 256023. -/
theorem rows002 : run test 256016 8 = true := by decide +kernel
/-- Rows 256024 to 256031. -/
theorem rows003 : run test 256024 8 = true := by decide +kernel
/-- Rows 256032 to 256039. -/
theorem rows004 : run test 256032 8 = true := by decide +kernel
/-- Rows 256040 to 256047. -/
theorem rows005 : run test 256040 8 = true := by decide +kernel
/-- Rows 256048 to 256055. -/
theorem rows006 : run test 256048 8 = true := by decide +kernel
/-- Rows 256056 to 256063. -/
theorem rows007 : run test 256056 8 = true := by decide +kernel
/-- Rows 256064 to 256071. -/
theorem rows008 : run test 256064 8 = true := by decide +kernel
/-- Rows 256072 to 256079. -/
theorem rows009 : run test 256072 8 = true := by decide +kernel
/-- Rows 256080 to 256087. -/
theorem rows010 : run test 256080 8 = true := by decide +kernel
/-- Rows 256088 to 256095. -/
theorem rows011 : run test 256088 8 = true := by decide +kernel
/-- Rows 256096 to 256103. -/
theorem rows012 : run test 256096 8 = true := by decide +kernel
/-- Rows 256104 to 256111. -/
theorem rows013 : run test 256104 8 = true := by decide +kernel
/-- Rows 256112 to 256119. -/
theorem rows014 : run test 256112 8 = true := by decide +kernel
/-- Rows 256120 to 256127. -/
theorem rows015 : run test 256120 8 = true := by decide +kernel
/-- Rows 256128 to 256135. -/
theorem rows016 : run test 256128 8 = true := by decide +kernel
/-- Rows 256136 to 256143. -/
theorem rows017 : run test 256136 8 = true := by decide +kernel
/-- Rows 256144 to 256151. -/
theorem rows018 : run test 256144 8 = true := by decide +kernel
/-- Rows 256152 to 256159. -/
theorem rows019 : run test 256152 8 = true := by decide +kernel
/-- Rows 256160 to 256167. -/
theorem rows020 : run test 256160 8 = true := by decide +kernel
/-- Rows 256168 to 256175. -/
theorem rows021 : run test 256168 8 = true := by decide +kernel
/-- Rows 256176 to 256183. -/
theorem rows022 : run test 256176 8 = true := by decide +kernel
/-- Rows 256184 to 256191. -/
theorem rows023 : run test 256184 8 = true := by decide +kernel
/-- Rows 256192 to 256199. -/
theorem rows024 : run test 256192 8 = true := by decide +kernel
/-- Rows 256200 to 256207. -/
theorem rows025 : run test 256200 8 = true := by decide +kernel
/-- Rows 256208 to 256215. -/
theorem rows026 : run test 256208 8 = true := by decide +kernel
/-- Rows 256216 to 256223. -/
theorem rows027 : run test 256216 8 = true := by decide +kernel
/-- Rows 256224 to 256231. -/
theorem rows028 : run test 256224 8 = true := by decide +kernel
/-- Rows 256232 to 256239. -/
theorem rows029 : run test 256232 8 = true := by decide +kernel
/-- Rows 256240 to 256247. -/
theorem rows030 : run test 256240 8 = true := by decide +kernel
/-- Rows 256248 to 256255. -/
theorem rows031 : run test 256248 8 = true := by decide +kernel
/-- Rows 256256 to 256263. -/
theorem rows032 : run test 256256 8 = true := by decide +kernel
/-- Rows 256264 to 256271. -/
theorem rows033 : run test 256264 8 = true := by decide +kernel
/-- Rows 256272 to 256279. -/
theorem rows034 : run test 256272 8 = true := by decide +kernel
/-- Rows 256280 to 256287. -/
theorem rows035 : run test 256280 8 = true := by decide +kernel
/-- Rows 256288 to 256295. -/
theorem rows036 : run test 256288 8 = true := by decide +kernel
/-- Rows 256296 to 256303. -/
theorem rows037 : run test 256296 8 = true := by decide +kernel
/-- Rows 256304 to 256311. -/
theorem rows038 : run test 256304 8 = true := by decide +kernel
/-- Rows 256312 to 256319. -/
theorem rows039 : run test 256312 8 = true := by decide +kernel
/-- Rows 256320 to 256327. -/
theorem rows040 : run test 256320 8 = true := by decide +kernel
/-- Rows 256328 to 256335. -/
theorem rows041 : run test 256328 8 = true := by decide +kernel
/-- Rows 256336 to 256343. -/
theorem rows042 : run test 256336 8 = true := by decide +kernel
/-- Rows 256344 to 256351. -/
theorem rows043 : run test 256344 8 = true := by decide +kernel
/-- Rows 256352 to 256359. -/
theorem rows044 : run test 256352 8 = true := by decide +kernel
/-- Rows 256360 to 256367. -/
theorem rows045 : run test 256360 8 = true := by decide +kernel
/-- Rows 256368 to 256375. -/
theorem rows046 : run test 256368 8 = true := by decide +kernel
/-- Rows 256376 to 256383. -/
theorem rows047 : run test 256376 8 = true := by decide +kernel
/-- Rows 256384 to 256391. -/
theorem rows048 : run test 256384 8 = true := by decide +kernel
/-- Rows 256392 to 256399. -/
theorem rows049 : run test 256392 8 = true := by decide +kernel
/-- Rows 256400 to 256407. -/
theorem rows050 : run test 256400 8 = true := by decide +kernel
/-- Rows 256408 to 256415. -/
theorem rows051 : run test 256408 8 = true := by decide +kernel
/-- Rows 256416 to 256423. -/
theorem rows052 : run test 256416 8 = true := by decide +kernel
/-- Rows 256424 to 256431. -/
theorem rows053 : run test 256424 8 = true := by decide +kernel
/-- Rows 256432 to 256439. -/
theorem rows054 : run test 256432 8 = true := by decide +kernel
/-- Rows 256440 to 256447. -/
theorem rows055 : run test 256440 8 = true := by decide +kernel
/-- Rows 256448 to 256455. -/
theorem rows056 : run test 256448 8 = true := by decide +kernel
/-- Rows 256456 to 256463. -/
theorem rows057 : run test 256456 8 = true := by decide +kernel
/-- Rows 256464 to 256471. -/
theorem rows058 : run test 256464 8 = true := by decide +kernel
/-- Rows 256472 to 256479. -/
theorem rows059 : run test 256472 8 = true := by decide +kernel
/-- Rows 256480 to 256487. -/
theorem rows060 : run test 256480 8 = true := by decide +kernel
/-- Rows 256488 to 256495. -/
theorem rows061 : run test 256488 8 = true := by decide +kernel
/-- Rows 256496 to 256503. -/
theorem rows062 : run test 256496 8 = true := by decide +kernel
/-- Rows 256504 to 256511. -/
theorem rows063 : run test 256504 8 = true := by decide +kernel
/-- Rows 256512 to 256519. -/
theorem rows064 : run test 256512 8 = true := by decide +kernel
/-- Rows 256520 to 256527. -/
theorem rows065 : run test 256520 8 = true := by decide +kernel
/-- Rows 256528 to 256535. -/
theorem rows066 : run test 256528 8 = true := by decide +kernel
/-- Rows 256536 to 256543. -/
theorem rows067 : run test 256536 8 = true := by decide +kernel
/-- Rows 256544 to 256551. -/
theorem rows068 : run test 256544 8 = true := by decide +kernel
/-- Rows 256552 to 256559. -/
theorem rows069 : run test 256552 8 = true := by decide +kernel
/-- Rows 256560 to 256567. -/
theorem rows070 : run test 256560 8 = true := by decide +kernel
/-- Rows 256568 to 256575. -/
theorem rows071 : run test 256568 8 = true := by decide +kernel
/-- Rows 256576 to 256583. -/
theorem rows072 : run test 256576 8 = true := by decide +kernel
/-- Rows 256584 to 256591. -/
theorem rows073 : run test 256584 8 = true := by decide +kernel
/-- Rows 256592 to 256599. -/
theorem rows074 : run test 256592 8 = true := by decide +kernel
/-- Rows 256600 to 256607. -/
theorem rows075 : run test 256600 8 = true := by decide +kernel
/-- Rows 256608 to 256615. -/
theorem rows076 : run test 256608 8 = true := by decide +kernel
/-- Rows 256616 to 256623. -/
theorem rows077 : run test 256616 8 = true := by decide +kernel
/-- Rows 256624 to 256631. -/
theorem rows078 : run test 256624 8 = true := by decide +kernel
/-- Rows 256632 to 256639. -/
theorem rows079 : run test 256632 8 = true := by decide +kernel
/-- Rows 256640 to 256647. -/
theorem rows080 : run test 256640 8 = true := by decide +kernel
/-- Rows 256648 to 256655. -/
theorem rows081 : run test 256648 8 = true := by decide +kernel
/-- Rows 256656 to 256663. -/
theorem rows082 : run test 256656 8 = true := by decide +kernel
/-- Rows 256664 to 256671. -/
theorem rows083 : run test 256664 8 = true := by decide +kernel
/-- Rows 256672 to 256679. -/
theorem rows084 : run test 256672 8 = true := by decide +kernel
/-- Rows 256680 to 256687. -/
theorem rows085 : run test 256680 8 = true := by decide +kernel
/-- Rows 256688 to 256695. -/
theorem rows086 : run test 256688 8 = true := by decide +kernel
/-- Rows 256696 to 256703. -/
theorem rows087 : run test 256696 8 = true := by decide +kernel
/-- Rows 256704 to 256711. -/
theorem rows088 : run test 256704 8 = true := by decide +kernel
/-- Rows 256712 to 256719. -/
theorem rows089 : run test 256712 8 = true := by decide +kernel
/-- Rows 256720 to 256727. -/
theorem rows090 : run test 256720 8 = true := by decide +kernel
/-- Rows 256728 to 256735. -/
theorem rows091 : run test 256728 8 = true := by decide +kernel
/-- Rows 256736 to 256743. -/
theorem rows092 : run test 256736 8 = true := by decide +kernel
/-- Rows 256744 to 256751. -/
theorem rows093 : run test 256744 8 = true := by decide +kernel
/-- Rows 256752 to 256759. -/
theorem rows094 : run test 256752 8 = true := by decide +kernel
/-- Rows 256760 to 256767. -/
theorem rows095 : run test 256760 8 = true := by decide +kernel
/-- Rows 256768 to 256775. -/
theorem rows096 : run test 256768 8 = true := by decide +kernel
/-- Rows 256776 to 256783. -/
theorem rows097 : run test 256776 8 = true := by decide +kernel
/-- Rows 256784 to 256791. -/
theorem rows098 : run test 256784 8 = true := by decide +kernel
/-- Rows 256792 to 256799. -/
theorem rows099 : run test 256792 8 = true := by decide +kernel
/-- Rows 256800 to 256807. -/
theorem rows100 : run test 256800 8 = true := by decide +kernel
/-- Rows 256808 to 256815. -/
theorem rows101 : run test 256808 8 = true := by decide +kernel
/-- Rows 256816 to 256823. -/
theorem rows102 : run test 256816 8 = true := by decide +kernel
/-- Rows 256824 to 256831. -/
theorem rows103 : run test 256824 8 = true := by decide +kernel
/-- Rows 256832 to 256839. -/
theorem rows104 : run test 256832 8 = true := by decide +kernel
/-- Rows 256840 to 256847. -/
theorem rows105 : run test 256840 8 = true := by decide +kernel
/-- Rows 256848 to 256855. -/
theorem rows106 : run test 256848 8 = true := by decide +kernel
/-- Rows 256856 to 256863. -/
theorem rows107 : run test 256856 8 = true := by decide +kernel
/-- Rows 256864 to 256871. -/
theorem rows108 : run test 256864 8 = true := by decide +kernel
/-- Rows 256872 to 256879. -/
theorem rows109 : run test 256872 8 = true := by decide +kernel
/-- Rows 256880 to 256887. -/
theorem rows110 : run test 256880 8 = true := by decide +kernel
/-- Rows 256888 to 256895. -/
theorem rows111 : run test 256888 8 = true := by decide +kernel
/-- Rows 256896 to 256903. -/
theorem rows112 : run test 256896 8 = true := by decide +kernel
/-- Rows 256904 to 256911. -/
theorem rows113 : run test 256904 8 = true := by decide +kernel
/-- Rows 256912 to 256919. -/
theorem rows114 : run test 256912 8 = true := by decide +kernel
/-- Rows 256920 to 256927. -/
theorem rows115 : run test 256920 8 = true := by decide +kernel
/-- Rows 256928 to 256935. -/
theorem rows116 : run test 256928 8 = true := by decide +kernel
/-- Rows 256936 to 256943. -/
theorem rows117 : run test 256936 8 = true := by decide +kernel
/-- Rows 256944 to 256951. -/
theorem rows118 : run test 256944 8 = true := by decide +kernel
/-- Rows 256952 to 256959. -/
theorem rows119 : run test 256952 8 = true := by decide +kernel
/-- Rows 256960 to 256967. -/
theorem rows120 : run test 256960 8 = true := by decide +kernel
/-- Rows 256968 to 256975. -/
theorem rows121 : run test 256968 8 = true := by decide +kernel
/-- Rows 256976 to 256983. -/
theorem rows122 : run test 256976 8 = true := by decide +kernel
/-- Rows 256984 to 256991. -/
theorem rows123 : run test 256984 8 = true := by decide +kernel
/-- Rows 256992 to 256999. -/
theorem rows124 : run test 256992 8 = true := by decide +kernel
/-- Rows 257000 to 257007. -/
theorem rows125 : run test 257000 8 = true := by decide +kernel
/-- Rows 257008 to 257015. -/
theorem rows126 : run test 257008 8 = true := by decide +kernel
/-- Rows 257016 to 257023. -/
theorem rows127 : run test 257016 8 = true := by decide +kernel

/-- Rows 256000 to 256127 pass. -/
theorem upto0016 : Upto test 256000 128 :=
  Upto.nil (p := test) (a := 256000) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 256000 to 256255 pass. -/
theorem upto0032 : Upto test 256000 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 256000 to 256383 pass. -/
theorem upto0048 : Upto test 256000 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 256000 to 256511 pass. -/
theorem upto0064 : Upto test 256000 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 256000 to 256639 pass. -/
theorem upto0080 : Upto test 256000 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 256000 to 256767 pass. -/
theorem upto0096 : Upto test 256000 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 256000 to 256895 pass. -/
theorem upto0112 : Upto test 256000 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 256000 to 257023 pass. -/
theorem rows : Upto test 256000 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part250
