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
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161

/-! Rows 257024 to 258047 of the row test, window 251 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part251` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part251
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[500,502,777,778,779,780,923,925,999,1003,1004,1005,1006,1007],[251],
    [62,97,115,124,125,126],[7179,7180,7181,7182,7244,7245,7246,7247,7248,7249,7250,7251,7253,7254,7255,7256,7257,
    7258,7259,7260,10510,10511,10512,10527,10528,10529,10530,10531,10532,10533,10534,10535,10536,10537,10538,10539,
    10540,10541,10542,10543,11976,11977,11978,11994,11996,11997,11998,11999,12000,12001,12002,12004,12005,12006,12007,
    12008,12548,12568,12569,12570,12571,12572,12573,12574,12575,12576,12577,12578,12579,12580,12581,12582,12583,12584,
    12585,12586,12587,12588,12589,12590,12591,12592,12593,12594,12595,12596,12597,12598,12599,12600],[62,97,115,125,
    126],[565,566,567,743,744,821,822],[40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 923 (.fork 778 (.fork 502 (.fork 500 (.one 500 Edges.chunk00500) (.one 502
    Edges.chunk00502)) (.fork 777 (.one 777 Edges.chunk00777) (.one 778 Edges.chunk00778))) (.fork 780 (.fork 779
    (.one 779 Edges.chunk00779) (.one 780 Edges.chunk00780)) (.one 923 Edges.chunk00923))) (.fork 1004 (.fork 999
    (.fork 925 (.one 925 Edges.chunk00925) (.one 999 Edges.chunk00999)) (.fork 1003 (.one 1003 Edges.chunk01003)
    (.one 1004 Edges.chunk01004))) (.fork 1006 (.fork 1005 (.one 1005 Edges.chunk01005) (.one 1006 Edges.chunk01006))
    (.one 1007 Edges.chunk01007))))
  gauge := ChunkTree.get (.one 251 Gauges.chunk00251)
  start := ChunkTree.get (.fork 115 (.fork 97 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 97
    OutputStarts.chunk00097)) (.one 115 OutputStarts.chunk00115)) (.fork 125 (.fork 124 (.one 124
    OutputStarts.chunk00124) (.one 125 OutputStarts.chunk00125)) (.one 126 OutputStarts.chunk00126)))
  out := ChunkTree.get (.fork 11996 (.fork 10512 (.fork 7251 (.fork 7245 (.fork 7181 (.fork 7180 (.fork 7179
    (.one 7179 Outputs.chunk07179) (.one 7180 Outputs.chunk07180)) (.one 7181 Outputs.chunk07181)) (.fork 7244
    (.fork 7182 (.one 7182 Outputs.chunk07182) (.one 7244 Outputs.chunk07244)) (.one 7245 Outputs.chunk07245)))
    (.fork 7248 (.fork 7247 (.fork 7246 (.one 7246 Outputs.chunk07246) (.one 7247 Outputs.chunk07247)) (.one 7248
    Outputs.chunk07248)) (.fork 7250 (.fork 7249 (.one 7249 Outputs.chunk07249) (.one 7250 Outputs.chunk07250))
    (.one 7251 Outputs.chunk07251)))) (.fork 7258 (.fork 7255 (.fork 7254 (.fork 7253 (.one 7253 Outputs.chunk07253)
    (.one 7254 Outputs.chunk07254)) (.one 7255 Outputs.chunk07255)) (.fork 7257 (.fork 7256 (.one 7256
    Outputs.chunk07256) (.one 7257 Outputs.chunk07257)) (.one 7258 Outputs.chunk07258))) (.fork 10510 (.fork 7260
    (.fork 7259 (.one 7259 Outputs.chunk07259) (.one 7260 Outputs.chunk07260)) (.one 10510 Outputs.chunk10510))
    (.fork 10511 (.one 10511 Outputs.chunk10511) (.one 10512 Outputs.chunk10512))))) (.fork 10537 (.fork 10532
    (.fork 10529 (.fork 10528 (.fork 10527 (.one 10527 Outputs.chunk10527) (.one 10528 Outputs.chunk10528))
    (.one 10529 Outputs.chunk10529)) (.fork 10531 (.fork 10530 (.one 10530 Outputs.chunk10530) (.one 10531
    Outputs.chunk10531)) (.one 10532 Outputs.chunk10532))) (.fork 10535 (.fork 10534 (.fork 10533 (.one 10533
    Outputs.chunk10533) (.one 10534 Outputs.chunk10534)) (.one 10535 Outputs.chunk10535)) (.fork 10536 (.one 10536
    Outputs.chunk10536) (.one 10537 Outputs.chunk10537)))) (.fork 10543 (.fork 10540 (.fork 10539 (.fork 10538
    (.one 10538 Outputs.chunk10538) (.one 10539 Outputs.chunk10539)) (.one 10540 Outputs.chunk10540)) (.fork 10542
    (.fork 10541 (.one 10541 Outputs.chunk10541) (.one 10542 Outputs.chunk10542)) (.one 10543 Outputs.chunk10543)))
    (.fork 11978 (.fork 11977 (.fork 11976 (.one 11976 Outputs.chunk11976) (.one 11977 Outputs.chunk11977))
    (.one 11978 Outputs.chunk11978)) (.fork 11994 (.one 11994 Outputs.chunk11994) (.one 11996
    Outputs.chunk11996)))))) (.fork 12578 (.fork 12548 (.fork 12002 (.fork 11999 (.fork 11998 (.fork 11997
    (.one 11997 Outputs.chunk11997) (.one 11998 Outputs.chunk11998)) (.one 11999 Outputs.chunk11999)) (.fork 12001
    (.fork 12000 (.one 12000 Outputs.chunk12000) (.one 12001 Outputs.chunk12001)) (.one 12002 Outputs.chunk12002)))
    (.fork 12006 (.fork 12005 (.fork 12004 (.one 12004 Outputs.chunk12004) (.one 12005 Outputs.chunk12005))
    (.one 12006 Outputs.chunk12006)) (.fork 12008 (.fork 12007 (.one 12007 Outputs.chunk12007) (.one 12008
    Outputs.chunk12008)) (.one 12548 Outputs.chunk12548)))) (.fork 12573 (.fork 12570 (.fork 12569 (.fork 12568
    (.one 12568 Outputs.chunk12568) (.one 12569 Outputs.chunk12569)) (.one 12570 Outputs.chunk12570)) (.fork 12572
    (.fork 12571 (.one 12571 Outputs.chunk12571) (.one 12572 Outputs.chunk12572)) (.one 12573 Outputs.chunk12573)))
    (.fork 12576 (.fork 12575 (.fork 12574 (.one 12574 Outputs.chunk12574) (.one 12575 Outputs.chunk12575))
    (.one 12576 Outputs.chunk12576)) (.fork 12577 (.one 12577 Outputs.chunk12577) (.one 12578 Outputs.chunk12578)))))
    (.fork 12589 (.fork 12584 (.fork 12581 (.fork 12580 (.fork 12579 (.one 12579 Outputs.chunk12579) (.one 12580
    Outputs.chunk12580)) (.one 12581 Outputs.chunk12581)) (.fork 12583 (.fork 12582 (.one 12582 Outputs.chunk12582)
    (.one 12583 Outputs.chunk12583)) (.one 12584 Outputs.chunk12584))) (.fork 12587 (.fork 12586 (.fork 12585
    (.one 12585 Outputs.chunk12585) (.one 12586 Outputs.chunk12586)) (.one 12587 Outputs.chunk12587)) (.fork 12588
    (.one 12588 Outputs.chunk12588) (.one 12589 Outputs.chunk12589)))) (.fork 12595 (.fork 12592 (.fork 12591
    (.fork 12590 (.one 12590 Outputs.chunk12590) (.one 12591 Outputs.chunk12591)) (.one 12592 Outputs.chunk12592))
    (.fork 12594 (.fork 12593 (.one 12593 Outputs.chunk12593) (.one 12594 Outputs.chunk12594)) (.one 12595
    Outputs.chunk12595))) (.fork 12598 (.fork 12597 (.fork 12596 (.one 12596 Outputs.chunk12596) (.one 12597
    Outputs.chunk12597)) (.one 12598 Outputs.chunk12598)) (.fork 12599 (.one 12599 Outputs.chunk12599) (.one 12600
    Outputs.chunk12600)))))))
  cstart := ChunkTree.get (.fork 115 (.fork 97 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 97
    CopyStarts.chunk00097)) (.one 115 CopyStarts.chunk00115)) (.fork 125 (.one 125 CopyStarts.chunk00125) (.one 126
    CopyStarts.chunk00126)))
  copy := ChunkTree.get (.fork 743 (.fork 566 (.fork 565 (.one 565 Copies.chunk00565) (.one 566 Copies.chunk00566))
    (.fork 567 (.one 567 Copies.chunk00567) (.one 743 Copies.chunk00743))) (.fork 821 (.fork 744 (.one 744
    Copies.chunk00744) (.one 821 Copies.chunk00821)) (.one 822 Copies.chunk00822)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 257024 to 257031. -/
theorem rows000 : run test 257024 8 = true := by decide +kernel
/-- Rows 257032 to 257039. -/
theorem rows001 : run test 257032 8 = true := by decide +kernel
/-- Rows 257040 to 257047. -/
theorem rows002 : run test 257040 8 = true := by decide +kernel
/-- Rows 257048 to 257055. -/
theorem rows003 : run test 257048 8 = true := by decide +kernel
/-- Rows 257056 to 257063. -/
theorem rows004 : run test 257056 8 = true := by decide +kernel
/-- Rows 257064 to 257071. -/
theorem rows005 : run test 257064 8 = true := by decide +kernel
/-- Rows 257072 to 257079. -/
theorem rows006 : run test 257072 8 = true := by decide +kernel
/-- Rows 257080 to 257087. -/
theorem rows007 : run test 257080 8 = true := by decide +kernel
/-- Rows 257088 to 257095. -/
theorem rows008 : run test 257088 8 = true := by decide +kernel
/-- Rows 257096 to 257103. -/
theorem rows009 : run test 257096 8 = true := by decide +kernel
/-- Rows 257104 to 257111. -/
theorem rows010 : run test 257104 8 = true := by decide +kernel
/-- Rows 257112 to 257119. -/
theorem rows011 : run test 257112 8 = true := by decide +kernel
/-- Rows 257120 to 257127. -/
theorem rows012 : run test 257120 8 = true := by decide +kernel
/-- Rows 257128 to 257135. -/
theorem rows013 : run test 257128 8 = true := by decide +kernel
/-- Rows 257136 to 257143. -/
theorem rows014 : run test 257136 8 = true := by decide +kernel
/-- Rows 257144 to 257151. -/
theorem rows015 : run test 257144 8 = true := by decide +kernel
/-- Rows 257152 to 257159. -/
theorem rows016 : run test 257152 8 = true := by decide +kernel
/-- Rows 257160 to 257167. -/
theorem rows017 : run test 257160 8 = true := by decide +kernel
/-- Rows 257168 to 257175. -/
theorem rows018 : run test 257168 8 = true := by decide +kernel
/-- Rows 257176 to 257183. -/
theorem rows019 : run test 257176 8 = true := by decide +kernel
/-- Rows 257184 to 257191. -/
theorem rows020 : run test 257184 8 = true := by decide +kernel
/-- Rows 257192 to 257199. -/
theorem rows021 : run test 257192 8 = true := by decide +kernel
/-- Rows 257200 to 257207. -/
theorem rows022 : run test 257200 8 = true := by decide +kernel
/-- Rows 257208 to 257215. -/
theorem rows023 : run test 257208 8 = true := by decide +kernel
/-- Rows 257216 to 257223. -/
theorem rows024 : run test 257216 8 = true := by decide +kernel
/-- Rows 257224 to 257231. -/
theorem rows025 : run test 257224 8 = true := by decide +kernel
/-- Rows 257232 to 257239. -/
theorem rows026 : run test 257232 8 = true := by decide +kernel
/-- Rows 257240 to 257247. -/
theorem rows027 : run test 257240 8 = true := by decide +kernel
/-- Rows 257248 to 257255. -/
theorem rows028 : run test 257248 8 = true := by decide +kernel
/-- Rows 257256 to 257263. -/
theorem rows029 : run test 257256 8 = true := by decide +kernel
/-- Rows 257264 to 257271. -/
theorem rows030 : run test 257264 8 = true := by decide +kernel
/-- Rows 257272 to 257279. -/
theorem rows031 : run test 257272 8 = true := by decide +kernel
/-- Rows 257280 to 257287. -/
theorem rows032 : run test 257280 8 = true := by decide +kernel
/-- Rows 257288 to 257295. -/
theorem rows033 : run test 257288 8 = true := by decide +kernel
/-- Rows 257296 to 257303. -/
theorem rows034 : run test 257296 8 = true := by decide +kernel
/-- Rows 257304 to 257311. -/
theorem rows035 : run test 257304 8 = true := by decide +kernel
/-- Rows 257312 to 257319. -/
theorem rows036 : run test 257312 8 = true := by decide +kernel
/-- Rows 257320 to 257327. -/
theorem rows037 : run test 257320 8 = true := by decide +kernel
/-- Rows 257328 to 257335. -/
theorem rows038 : run test 257328 8 = true := by decide +kernel
/-- Rows 257336 to 257343. -/
theorem rows039 : run test 257336 8 = true := by decide +kernel
/-- Rows 257344 to 257351. -/
theorem rows040 : run test 257344 8 = true := by decide +kernel
/-- Rows 257352 to 257359. -/
theorem rows041 : run test 257352 8 = true := by decide +kernel
/-- Rows 257360 to 257367. -/
theorem rows042 : run test 257360 8 = true := by decide +kernel
/-- Rows 257368 to 257375. -/
theorem rows043 : run test 257368 8 = true := by decide +kernel
/-- Rows 257376 to 257383. -/
theorem rows044 : run test 257376 8 = true := by decide +kernel
/-- Rows 257384 to 257391. -/
theorem rows045 : run test 257384 8 = true := by decide +kernel
/-- Rows 257392 to 257399. -/
theorem rows046 : run test 257392 8 = true := by decide +kernel
/-- Rows 257400 to 257407. -/
theorem rows047 : run test 257400 8 = true := by decide +kernel
/-- Rows 257408 to 257415. -/
theorem rows048 : run test 257408 8 = true := by decide +kernel
/-- Rows 257416 to 257423. -/
theorem rows049 : run test 257416 8 = true := by decide +kernel
/-- Rows 257424 to 257431. -/
theorem rows050 : run test 257424 8 = true := by decide +kernel
/-- Rows 257432 to 257439. -/
theorem rows051 : run test 257432 8 = true := by decide +kernel
/-- Rows 257440 to 257447. -/
theorem rows052 : run test 257440 8 = true := by decide +kernel
/-- Rows 257448 to 257455. -/
theorem rows053 : run test 257448 8 = true := by decide +kernel
/-- Rows 257456 to 257463. -/
theorem rows054 : run test 257456 8 = true := by decide +kernel
/-- Rows 257464 to 257471. -/
theorem rows055 : run test 257464 8 = true := by decide +kernel
/-- Rows 257472 to 257479. -/
theorem rows056 : run test 257472 8 = true := by decide +kernel
/-- Rows 257480 to 257487. -/
theorem rows057 : run test 257480 8 = true := by decide +kernel
/-- Rows 257488 to 257495. -/
theorem rows058 : run test 257488 8 = true := by decide +kernel
/-- Rows 257496 to 257503. -/
theorem rows059 : run test 257496 8 = true := by decide +kernel
/-- Rows 257504 to 257511. -/
theorem rows060 : run test 257504 8 = true := by decide +kernel
/-- Rows 257512 to 257519. -/
theorem rows061 : run test 257512 8 = true := by decide +kernel
/-- Rows 257520 to 257527. -/
theorem rows062 : run test 257520 8 = true := by decide +kernel
/-- Rows 257528 to 257535. -/
theorem rows063 : run test 257528 8 = true := by decide +kernel
/-- Rows 257536 to 257543. -/
theorem rows064 : run test 257536 8 = true := by decide +kernel
/-- Rows 257544 to 257551. -/
theorem rows065 : run test 257544 8 = true := by decide +kernel
/-- Rows 257552 to 257559. -/
theorem rows066 : run test 257552 8 = true := by decide +kernel
/-- Rows 257560 to 257567. -/
theorem rows067 : run test 257560 8 = true := by decide +kernel
/-- Rows 257568 to 257575. -/
theorem rows068 : run test 257568 8 = true := by decide +kernel
/-- Rows 257576 to 257583. -/
theorem rows069 : run test 257576 8 = true := by decide +kernel
/-- Rows 257584 to 257591. -/
theorem rows070 : run test 257584 8 = true := by decide +kernel
/-- Rows 257592 to 257599. -/
theorem rows071 : run test 257592 8 = true := by decide +kernel
/-- Rows 257600 to 257607. -/
theorem rows072 : run test 257600 8 = true := by decide +kernel
/-- Rows 257608 to 257615. -/
theorem rows073 : run test 257608 8 = true := by decide +kernel
/-- Rows 257616 to 257623. -/
theorem rows074 : run test 257616 8 = true := by decide +kernel
/-- Rows 257624 to 257631. -/
theorem rows075 : run test 257624 8 = true := by decide +kernel
/-- Rows 257632 to 257639. -/
theorem rows076 : run test 257632 8 = true := by decide +kernel
/-- Rows 257640 to 257647. -/
theorem rows077 : run test 257640 8 = true := by decide +kernel
/-- Rows 257648 to 257655. -/
theorem rows078 : run test 257648 8 = true := by decide +kernel
/-- Rows 257656 to 257663. -/
theorem rows079 : run test 257656 8 = true := by decide +kernel
/-- Rows 257664 to 257671. -/
theorem rows080 : run test 257664 8 = true := by decide +kernel
/-- Rows 257672 to 257679. -/
theorem rows081 : run test 257672 8 = true := by decide +kernel
/-- Rows 257680 to 257687. -/
theorem rows082 : run test 257680 8 = true := by decide +kernel
/-- Rows 257688 to 257695. -/
theorem rows083 : run test 257688 8 = true := by decide +kernel
/-- Rows 257696 to 257703. -/
theorem rows084 : run test 257696 8 = true := by decide +kernel
/-- Rows 257704 to 257711. -/
theorem rows085 : run test 257704 8 = true := by decide +kernel
/-- Rows 257712 to 257719. -/
theorem rows086 : run test 257712 8 = true := by decide +kernel
/-- Rows 257720 to 257727. -/
theorem rows087 : run test 257720 8 = true := by decide +kernel
/-- Rows 257728 to 257735. -/
theorem rows088 : run test 257728 8 = true := by decide +kernel
/-- Rows 257736 to 257743. -/
theorem rows089 : run test 257736 8 = true := by decide +kernel
/-- Rows 257744 to 257751. -/
theorem rows090 : run test 257744 8 = true := by decide +kernel
/-- Rows 257752 to 257759. -/
theorem rows091 : run test 257752 8 = true := by decide +kernel
/-- Rows 257760 to 257767. -/
theorem rows092 : run test 257760 8 = true := by decide +kernel
/-- Rows 257768 to 257775. -/
theorem rows093 : run test 257768 8 = true := by decide +kernel
/-- Rows 257776 to 257783. -/
theorem rows094 : run test 257776 8 = true := by decide +kernel
/-- Rows 257784 to 257791. -/
theorem rows095 : run test 257784 8 = true := by decide +kernel
/-- Rows 257792 to 257799. -/
theorem rows096 : run test 257792 8 = true := by decide +kernel
/-- Rows 257800 to 257807. -/
theorem rows097 : run test 257800 8 = true := by decide +kernel
/-- Rows 257808 to 257815. -/
theorem rows098 : run test 257808 8 = true := by decide +kernel
/-- Rows 257816 to 257823. -/
theorem rows099 : run test 257816 8 = true := by decide +kernel
/-- Rows 257824 to 257831. -/
theorem rows100 : run test 257824 8 = true := by decide +kernel
/-- Rows 257832 to 257839. -/
theorem rows101 : run test 257832 8 = true := by decide +kernel
/-- Rows 257840 to 257847. -/
theorem rows102 : run test 257840 8 = true := by decide +kernel
/-- Rows 257848 to 257855. -/
theorem rows103 : run test 257848 8 = true := by decide +kernel
/-- Rows 257856 to 257863. -/
theorem rows104 : run test 257856 8 = true := by decide +kernel
/-- Rows 257864 to 257871. -/
theorem rows105 : run test 257864 8 = true := by decide +kernel
/-- Rows 257872 to 257879. -/
theorem rows106 : run test 257872 8 = true := by decide +kernel
/-- Rows 257880 to 257887. -/
theorem rows107 : run test 257880 8 = true := by decide +kernel
/-- Rows 257888 to 257895. -/
theorem rows108 : run test 257888 8 = true := by decide +kernel
/-- Rows 257896 to 257903. -/
theorem rows109 : run test 257896 8 = true := by decide +kernel
/-- Rows 257904 to 257911. -/
theorem rows110 : run test 257904 8 = true := by decide +kernel
/-- Rows 257912 to 257919. -/
theorem rows111 : run test 257912 8 = true := by decide +kernel
/-- Rows 257920 to 257927. -/
theorem rows112 : run test 257920 8 = true := by decide +kernel
/-- Rows 257928 to 257935. -/
theorem rows113 : run test 257928 8 = true := by decide +kernel
/-- Rows 257936 to 257943. -/
theorem rows114 : run test 257936 8 = true := by decide +kernel
/-- Rows 257944 to 257951. -/
theorem rows115 : run test 257944 8 = true := by decide +kernel
/-- Rows 257952 to 257959. -/
theorem rows116 : run test 257952 8 = true := by decide +kernel
/-- Rows 257960 to 257967. -/
theorem rows117 : run test 257960 8 = true := by decide +kernel
/-- Rows 257968 to 257975. -/
theorem rows118 : run test 257968 8 = true := by decide +kernel
/-- Rows 257976 to 257983. -/
theorem rows119 : run test 257976 8 = true := by decide +kernel
/-- Rows 257984 to 257991. -/
theorem rows120 : run test 257984 8 = true := by decide +kernel
/-- Rows 257992 to 257999. -/
theorem rows121 : run test 257992 8 = true := by decide +kernel
/-- Rows 258000 to 258007. -/
theorem rows122 : run test 258000 8 = true := by decide +kernel
/-- Rows 258008 to 258015. -/
theorem rows123 : run test 258008 8 = true := by decide +kernel
/-- Rows 258016 to 258023. -/
theorem rows124 : run test 258016 8 = true := by decide +kernel
/-- Rows 258024 to 258031. -/
theorem rows125 : run test 258024 8 = true := by decide +kernel
/-- Rows 258032 to 258039. -/
theorem rows126 : run test 258032 8 = true := by decide +kernel
/-- Rows 258040 to 258047. -/
theorem rows127 : run test 258040 8 = true := by decide +kernel

/-- Rows 257024 to 257151 pass. -/
theorem upto0016 : Upto test 257024 128 :=
  Upto.nil (p := test) (a := 257024) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 257024 to 257279 pass. -/
theorem upto0032 : Upto test 257024 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 257024 to 257407 pass. -/
theorem upto0048 : Upto test 257024 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 257024 to 257535 pass. -/
theorem upto0064 : Upto test 257024 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 257024 to 257663 pass. -/
theorem upto0080 : Upto test 257024 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 257024 to 257791 pass. -/
theorem upto0096 : Upto test 257024 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 257024 to 257919 pass. -/
theorem upto0112 : Upto test 257024 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 257024 to 258047 pass. -/
theorem rows : Upto test 257024 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part251
