import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part161

/-! Rows 258048 to 259071 of the row test, window 252 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part252` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part252
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[502,503,505,524,780,782,789,925,926,927,935,1006,1007,1008,1009,1010,
    1011],[252],[62,63,65,97,98,115,116,125,126],[7260,7261,7262,7263,7264,7265,7266,7267,7268,7269,7322,7323,7324,
    7325,7326,7327,7328,7329,7604,7605,7606,10543,10544,10545,10546,10547,10548,10549,10550,10551,10557,10558,10559,
    10560,10561,10562,10563,10564,10565,10612,10613,10614,12009,12013,12014,12015,12016,12024,12027,12028,12029,12030,
    12031,12078,12594,12595,12596,12597,12598,12599,12600,12601,12602,12603,12604,12605,12606,12607,12608,12609,12610,
    12611,12612,12613,12614,12615,12616,12617,12618,12619,12620,12621,12622,12623,12624,12625,12626,12627,12628,
    12629],[62,63,65,97,98,115,116,126],[568,569,570,575,576,745,747,822,823,825],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 926 (.fork 780 (.fork 505 (.fork 503 (.fork 502 (.one 502 Edges.chunk00502) (.one 503
    Edges.chunk00503)) (.one 505 Edges.chunk00505)) (.fork 524 (.one 524 Edges.chunk00524) (.one 780
    Edges.chunk00780))) (.fork 789 (.fork 782 (.one 782 Edges.chunk00782) (.one 789 Edges.chunk00789)) (.fork 925
    (.one 925 Edges.chunk00925) (.one 926 Edges.chunk00926)))) (.fork 1007 (.fork 935 (.fork 927 (.one 927
    Edges.chunk00927) (.one 935 Edges.chunk00935)) (.fork 1006 (.one 1006 Edges.chunk01006) (.one 1007
    Edges.chunk01007))) (.fork 1009 (.fork 1008 (.one 1008 Edges.chunk01008) (.one 1009 Edges.chunk01009))
    (.fork 1010 (.one 1010 Edges.chunk01010) (.one 1011 Edges.chunk01011)))))
  gauge := ChunkTree.get (.one 252 Gauges.chunk00252)
  start := ChunkTree.get (.fork 98 (.fork 65 (.fork 63 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63
    OutputStarts.chunk00063)) (.one 65 OutputStarts.chunk00065)) (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098))) (.fork 116 (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 116
    OutputStarts.chunk00116)) (.fork 125 (.one 125 OutputStarts.chunk00125) (.one 126 OutputStarts.chunk00126))))
  out := ChunkTree.get (.fork 12014 (.fork 10544 (.fork 7323 (.fork 7265 (.fork 7262 (.fork 7261 (.fork 7260
    (.one 7260 Outputs.chunk07260) (.one 7261 Outputs.chunk07261)) (.one 7262 Outputs.chunk07262)) (.fork 7264
    (.fork 7263 (.one 7263 Outputs.chunk07263) (.one 7264 Outputs.chunk07264)) (.one 7265 Outputs.chunk07265)))
    (.fork 7268 (.fork 7267 (.fork 7266 (.one 7266 Outputs.chunk07266) (.one 7267 Outputs.chunk07267)) (.one 7268
    Outputs.chunk07268)) (.fork 7322 (.fork 7269 (.one 7269 Outputs.chunk07269) (.one 7322 Outputs.chunk07322))
    (.one 7323 Outputs.chunk07323)))) (.fork 7329 (.fork 7326 (.fork 7325 (.fork 7324 (.one 7324 Outputs.chunk07324)
    (.one 7325 Outputs.chunk07325)) (.one 7326 Outputs.chunk07326)) (.fork 7328 (.fork 7327 (.one 7327
    Outputs.chunk07327) (.one 7328 Outputs.chunk07328)) (.one 7329 Outputs.chunk07329))) (.fork 7606 (.fork 7605
    (.fork 7604 (.one 7604 Outputs.chunk07604) (.one 7605 Outputs.chunk07605)) (.one 7606 Outputs.chunk07606))
    (.fork 10543 (.one 10543 Outputs.chunk10543) (.one 10544 Outputs.chunk10544))))) (.fork 10560 (.fork 10550
    (.fork 10547 (.fork 10546 (.fork 10545 (.one 10545 Outputs.chunk10545) (.one 10546 Outputs.chunk10546))
    (.one 10547 Outputs.chunk10547)) (.fork 10549 (.fork 10548 (.one 10548 Outputs.chunk10548) (.one 10549
    Outputs.chunk10549)) (.one 10550 Outputs.chunk10550))) (.fork 10558 (.fork 10557 (.fork 10551 (.one 10551
    Outputs.chunk10551) (.one 10557 Outputs.chunk10557)) (.one 10558 Outputs.chunk10558)) (.fork 10559 (.one 10559
    Outputs.chunk10559) (.one 10560 Outputs.chunk10560)))) (.fork 10612 (.fork 10563 (.fork 10562 (.fork 10561
    (.one 10561 Outputs.chunk10561) (.one 10562 Outputs.chunk10562)) (.one 10563 Outputs.chunk10563)) (.fork 10565
    (.fork 10564 (.one 10564 Outputs.chunk10564) (.one 10565 Outputs.chunk10565)) (.one 10612 Outputs.chunk10612)))
    (.fork 12009 (.fork 10614 (.fork 10613 (.one 10613 Outputs.chunk10613) (.one 10614 Outputs.chunk10614))
    (.one 12009 Outputs.chunk12009)) (.fork 12013 (.one 12013 Outputs.chunk12013) (.one 12014
    Outputs.chunk12014)))))) (.fork 12607 (.fork 12596 (.fork 12029 (.fork 12024 (.fork 12016 (.fork 12015
    (.one 12015 Outputs.chunk12015) (.one 12016 Outputs.chunk12016)) (.one 12024 Outputs.chunk12024)) (.fork 12028
    (.fork 12027 (.one 12027 Outputs.chunk12027) (.one 12028 Outputs.chunk12028)) (.one 12029 Outputs.chunk12029)))
    (.fork 12078 (.fork 12031 (.fork 12030 (.one 12030 Outputs.chunk12030) (.one 12031 Outputs.chunk12031))
    (.one 12078 Outputs.chunk12078)) (.fork 12595 (.fork 12594 (.one 12594 Outputs.chunk12594) (.one 12595
    Outputs.chunk12595)) (.one 12596 Outputs.chunk12596)))) (.fork 12602 (.fork 12599 (.fork 12598 (.fork 12597
    (.one 12597 Outputs.chunk12597) (.one 12598 Outputs.chunk12598)) (.one 12599 Outputs.chunk12599)) (.fork 12601
    (.fork 12600 (.one 12600 Outputs.chunk12600) (.one 12601 Outputs.chunk12601)) (.one 12602 Outputs.chunk12602)))
    (.fork 12605 (.fork 12604 (.fork 12603 (.one 12603 Outputs.chunk12603) (.one 12604 Outputs.chunk12604))
    (.one 12605 Outputs.chunk12605)) (.fork 12606 (.one 12606 Outputs.chunk12606) (.one 12607 Outputs.chunk12607)))))
    (.fork 12618 (.fork 12613 (.fork 12610 (.fork 12609 (.fork 12608 (.one 12608 Outputs.chunk12608) (.one 12609
    Outputs.chunk12609)) (.one 12610 Outputs.chunk12610)) (.fork 12612 (.fork 12611 (.one 12611 Outputs.chunk12611)
    (.one 12612 Outputs.chunk12612)) (.one 12613 Outputs.chunk12613))) (.fork 12616 (.fork 12615 (.fork 12614
    (.one 12614 Outputs.chunk12614) (.one 12615 Outputs.chunk12615)) (.one 12616 Outputs.chunk12616)) (.fork 12617
    (.one 12617 Outputs.chunk12617) (.one 12618 Outputs.chunk12618)))) (.fork 12624 (.fork 12621 (.fork 12620
    (.fork 12619 (.one 12619 Outputs.chunk12619) (.one 12620 Outputs.chunk12620)) (.one 12621 Outputs.chunk12621))
    (.fork 12623 (.fork 12622 (.one 12622 Outputs.chunk12622) (.one 12623 Outputs.chunk12623)) (.one 12624
    Outputs.chunk12624))) (.fork 12627 (.fork 12626 (.fork 12625 (.one 12625 Outputs.chunk12625) (.one 12626
    Outputs.chunk12626)) (.one 12627 Outputs.chunk12627)) (.fork 12628 (.one 12628 Outputs.chunk12628) (.one 12629
    Outputs.chunk12629)))))))
  cstart := ChunkTree.get (.fork 97 (.fork 63 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63
    CopyStarts.chunk00063)) (.fork 65 (.one 65 CopyStarts.chunk00065) (.one 97 CopyStarts.chunk00097))) (.fork 115
    (.fork 98 (.one 98 CopyStarts.chunk00098) (.one 115 CopyStarts.chunk00115)) (.fork 116 (.one 116
    CopyStarts.chunk00116) (.one 126 CopyStarts.chunk00126))))
  copy := ChunkTree.get (.fork 576 (.fork 570 (.fork 569 (.fork 568 (.one 568 Copies.chunk00568) (.one 569
    Copies.chunk00569)) (.one 570 Copies.chunk00570)) (.fork 575 (.one 575 Copies.chunk00575) (.one 576
    Copies.chunk00576))) (.fork 822 (.fork 747 (.fork 745 (.one 745 Copies.chunk00745) (.one 747 Copies.chunk00747))
    (.one 822 Copies.chunk00822)) (.fork 823 (.one 823 Copies.chunk00823) (.one 825 Copies.chunk00825))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 258048 to 258055. -/
theorem rows000 : run test 258048 8 = true := by decide +kernel
/-- Rows 258056 to 258063. -/
theorem rows001 : run test 258056 8 = true := by decide +kernel
/-- Rows 258064 to 258071. -/
theorem rows002 : run test 258064 8 = true := by decide +kernel
/-- Rows 258072 to 258079. -/
theorem rows003 : run test 258072 8 = true := by decide +kernel
/-- Rows 258080 to 258087. -/
theorem rows004 : run test 258080 8 = true := by decide +kernel
/-- Rows 258088 to 258095. -/
theorem rows005 : run test 258088 8 = true := by decide +kernel
/-- Rows 258096 to 258103. -/
theorem rows006 : run test 258096 8 = true := by decide +kernel
/-- Rows 258104 to 258111. -/
theorem rows007 : run test 258104 8 = true := by decide +kernel
/-- Rows 258112 to 258119. -/
theorem rows008 : run test 258112 8 = true := by decide +kernel
/-- Rows 258120 to 258127. -/
theorem rows009 : run test 258120 8 = true := by decide +kernel
/-- Rows 258128 to 258135. -/
theorem rows010 : run test 258128 8 = true := by decide +kernel
/-- Rows 258136 to 258143. -/
theorem rows011 : run test 258136 8 = true := by decide +kernel
/-- Rows 258144 to 258151. -/
theorem rows012 : run test 258144 8 = true := by decide +kernel
/-- Rows 258152 to 258159. -/
theorem rows013 : run test 258152 8 = true := by decide +kernel
/-- Rows 258160 to 258167. -/
theorem rows014 : run test 258160 8 = true := by decide +kernel
/-- Rows 258168 to 258175. -/
theorem rows015 : run test 258168 8 = true := by decide +kernel
/-- Rows 258176 to 258183. -/
theorem rows016 : run test 258176 8 = true := by decide +kernel
/-- Rows 258184 to 258191. -/
theorem rows017 : run test 258184 8 = true := by decide +kernel
/-- Rows 258192 to 258199. -/
theorem rows018 : run test 258192 8 = true := by decide +kernel
/-- Rows 258200 to 258207. -/
theorem rows019 : run test 258200 8 = true := by decide +kernel
/-- Rows 258208 to 258215. -/
theorem rows020 : run test 258208 8 = true := by decide +kernel
/-- Rows 258216 to 258223. -/
theorem rows021 : run test 258216 8 = true := by decide +kernel
/-- Rows 258224 to 258231. -/
theorem rows022 : run test 258224 8 = true := by decide +kernel
/-- Rows 258232 to 258239. -/
theorem rows023 : run test 258232 8 = true := by decide +kernel
/-- Rows 258240 to 258247. -/
theorem rows024 : run test 258240 8 = true := by decide +kernel
/-- Rows 258248 to 258255. -/
theorem rows025 : run test 258248 8 = true := by decide +kernel
/-- Rows 258256 to 258263. -/
theorem rows026 : run test 258256 8 = true := by decide +kernel
/-- Rows 258264 to 258271. -/
theorem rows027 : run test 258264 8 = true := by decide +kernel
/-- Rows 258272 to 258279. -/
theorem rows028 : run test 258272 8 = true := by decide +kernel
/-- Rows 258280 to 258287. -/
theorem rows029 : run test 258280 8 = true := by decide +kernel
/-- Rows 258288 to 258295. -/
theorem rows030 : run test 258288 8 = true := by decide +kernel
/-- Rows 258296 to 258303. -/
theorem rows031 : run test 258296 8 = true := by decide +kernel
/-- Rows 258304 to 258311. -/
theorem rows032 : run test 258304 8 = true := by decide +kernel
/-- Rows 258312 to 258319. -/
theorem rows033 : run test 258312 8 = true := by decide +kernel
/-- Rows 258320 to 258327. -/
theorem rows034 : run test 258320 8 = true := by decide +kernel
/-- Rows 258328 to 258335. -/
theorem rows035 : run test 258328 8 = true := by decide +kernel
/-- Rows 258336 to 258343. -/
theorem rows036 : run test 258336 8 = true := by decide +kernel
/-- Rows 258344 to 258351. -/
theorem rows037 : run test 258344 8 = true := by decide +kernel
/-- Rows 258352 to 258359. -/
theorem rows038 : run test 258352 8 = true := by decide +kernel
/-- Rows 258360 to 258367. -/
theorem rows039 : run test 258360 8 = true := by decide +kernel
/-- Rows 258368 to 258375. -/
theorem rows040 : run test 258368 8 = true := by decide +kernel
/-- Rows 258376 to 258383. -/
theorem rows041 : run test 258376 8 = true := by decide +kernel
/-- Rows 258384 to 258391. -/
theorem rows042 : run test 258384 8 = true := by decide +kernel
/-- Rows 258392 to 258399. -/
theorem rows043 : run test 258392 8 = true := by decide +kernel
/-- Rows 258400 to 258407. -/
theorem rows044 : run test 258400 8 = true := by decide +kernel
/-- Rows 258408 to 258415. -/
theorem rows045 : run test 258408 8 = true := by decide +kernel
/-- Rows 258416 to 258423. -/
theorem rows046 : run test 258416 8 = true := by decide +kernel
/-- Rows 258424 to 258431. -/
theorem rows047 : run test 258424 8 = true := by decide +kernel
/-- Rows 258432 to 258439. -/
theorem rows048 : run test 258432 8 = true := by decide +kernel
/-- Rows 258440 to 258447. -/
theorem rows049 : run test 258440 8 = true := by decide +kernel
/-- Rows 258448 to 258455. -/
theorem rows050 : run test 258448 8 = true := by decide +kernel
/-- Rows 258456 to 258463. -/
theorem rows051 : run test 258456 8 = true := by decide +kernel
/-- Rows 258464 to 258471. -/
theorem rows052 : run test 258464 8 = true := by decide +kernel
/-- Rows 258472 to 258479. -/
theorem rows053 : run test 258472 8 = true := by decide +kernel
/-- Rows 258480 to 258487. -/
theorem rows054 : run test 258480 8 = true := by decide +kernel
/-- Rows 258488 to 258495. -/
theorem rows055 : run test 258488 8 = true := by decide +kernel
/-- Rows 258496 to 258503. -/
theorem rows056 : run test 258496 8 = true := by decide +kernel
/-- Rows 258504 to 258511. -/
theorem rows057 : run test 258504 8 = true := by decide +kernel
/-- Rows 258512 to 258519. -/
theorem rows058 : run test 258512 8 = true := by decide +kernel
/-- Rows 258520 to 258527. -/
theorem rows059 : run test 258520 8 = true := by decide +kernel
/-- Rows 258528 to 258535. -/
theorem rows060 : run test 258528 8 = true := by decide +kernel
/-- Rows 258536 to 258543. -/
theorem rows061 : run test 258536 8 = true := by decide +kernel
/-- Rows 258544 to 258551. -/
theorem rows062 : run test 258544 8 = true := by decide +kernel
/-- Rows 258552 to 258559. -/
theorem rows063 : run test 258552 8 = true := by decide +kernel
/-- Rows 258560 to 258567. -/
theorem rows064 : run test 258560 8 = true := by decide +kernel
/-- Rows 258568 to 258575. -/
theorem rows065 : run test 258568 8 = true := by decide +kernel
/-- Rows 258576 to 258583. -/
theorem rows066 : run test 258576 8 = true := by decide +kernel
/-- Rows 258584 to 258591. -/
theorem rows067 : run test 258584 8 = true := by decide +kernel
/-- Rows 258592 to 258599. -/
theorem rows068 : run test 258592 8 = true := by decide +kernel
/-- Rows 258600 to 258607. -/
theorem rows069 : run test 258600 8 = true := by decide +kernel
/-- Rows 258608 to 258615. -/
theorem rows070 : run test 258608 8 = true := by decide +kernel
/-- Rows 258616 to 258623. -/
theorem rows071 : run test 258616 8 = true := by decide +kernel
/-- Rows 258624 to 258631. -/
theorem rows072 : run test 258624 8 = true := by decide +kernel
/-- Rows 258632 to 258639. -/
theorem rows073 : run test 258632 8 = true := by decide +kernel
/-- Rows 258640 to 258647. -/
theorem rows074 : run test 258640 8 = true := by decide +kernel
/-- Rows 258648 to 258655. -/
theorem rows075 : run test 258648 8 = true := by decide +kernel
/-- Rows 258656 to 258663. -/
theorem rows076 : run test 258656 8 = true := by decide +kernel
/-- Rows 258664 to 258671. -/
theorem rows077 : run test 258664 8 = true := by decide +kernel
/-- Rows 258672 to 258679. -/
theorem rows078 : run test 258672 8 = true := by decide +kernel
/-- Rows 258680 to 258687. -/
theorem rows079 : run test 258680 8 = true := by decide +kernel
/-- Rows 258688 to 258695. -/
theorem rows080 : run test 258688 8 = true := by decide +kernel
/-- Rows 258696 to 258703. -/
theorem rows081 : run test 258696 8 = true := by decide +kernel
/-- Rows 258704 to 258711. -/
theorem rows082 : run test 258704 8 = true := by decide +kernel
/-- Rows 258712 to 258719. -/
theorem rows083 : run test 258712 8 = true := by decide +kernel
/-- Rows 258720 to 258727. -/
theorem rows084 : run test 258720 8 = true := by decide +kernel
/-- Rows 258728 to 258735. -/
theorem rows085 : run test 258728 8 = true := by decide +kernel
/-- Rows 258736 to 258743. -/
theorem rows086 : run test 258736 8 = true := by decide +kernel
/-- Rows 258744 to 258751. -/
theorem rows087 : run test 258744 8 = true := by decide +kernel
/-- Rows 258752 to 258759. -/
theorem rows088 : run test 258752 8 = true := by decide +kernel
/-- Rows 258760 to 258767. -/
theorem rows089 : run test 258760 8 = true := by decide +kernel
/-- Rows 258768 to 258775. -/
theorem rows090 : run test 258768 8 = true := by decide +kernel
/-- Rows 258776 to 258783. -/
theorem rows091 : run test 258776 8 = true := by decide +kernel
/-- Rows 258784 to 258791. -/
theorem rows092 : run test 258784 8 = true := by decide +kernel
/-- Rows 258792 to 258799. -/
theorem rows093 : run test 258792 8 = true := by decide +kernel
/-- Rows 258800 to 258807. -/
theorem rows094 : run test 258800 8 = true := by decide +kernel
/-- Rows 258808 to 258815. -/
theorem rows095 : run test 258808 8 = true := by decide +kernel
/-- Rows 258816 to 258823. -/
theorem rows096 : run test 258816 8 = true := by decide +kernel
/-- Rows 258824 to 258831. -/
theorem rows097 : run test 258824 8 = true := by decide +kernel
/-- Rows 258832 to 258839. -/
theorem rows098 : run test 258832 8 = true := by decide +kernel
/-- Rows 258840 to 258847. -/
theorem rows099 : run test 258840 8 = true := by decide +kernel
/-- Rows 258848 to 258855. -/
theorem rows100 : run test 258848 8 = true := by decide +kernel
/-- Rows 258856 to 258863. -/
theorem rows101 : run test 258856 8 = true := by decide +kernel
/-- Rows 258864 to 258871. -/
theorem rows102 : run test 258864 8 = true := by decide +kernel
/-- Rows 258872 to 258879. -/
theorem rows103 : run test 258872 8 = true := by decide +kernel
/-- Rows 258880 to 258887. -/
theorem rows104 : run test 258880 8 = true := by decide +kernel
/-- Rows 258888 to 258895. -/
theorem rows105 : run test 258888 8 = true := by decide +kernel
/-- Rows 258896 to 258903. -/
theorem rows106 : run test 258896 8 = true := by decide +kernel
/-- Rows 258904 to 258911. -/
theorem rows107 : run test 258904 8 = true := by decide +kernel
/-- Rows 258912 to 258919. -/
theorem rows108 : run test 258912 8 = true := by decide +kernel
/-- Rows 258920 to 258927. -/
theorem rows109 : run test 258920 8 = true := by decide +kernel
/-- Rows 258928 to 258935. -/
theorem rows110 : run test 258928 8 = true := by decide +kernel
/-- Rows 258936 to 258943. -/
theorem rows111 : run test 258936 8 = true := by decide +kernel
/-- Rows 258944 to 258951. -/
theorem rows112 : run test 258944 8 = true := by decide +kernel
/-- Rows 258952 to 258959. -/
theorem rows113 : run test 258952 8 = true := by decide +kernel
/-- Rows 258960 to 258967. -/
theorem rows114 : run test 258960 8 = true := by decide +kernel
/-- Rows 258968 to 258975. -/
theorem rows115 : run test 258968 8 = true := by decide +kernel
/-- Rows 258976 to 258983. -/
theorem rows116 : run test 258976 8 = true := by decide +kernel
/-- Rows 258984 to 258991. -/
theorem rows117 : run test 258984 8 = true := by decide +kernel
/-- Rows 258992 to 258999. -/
theorem rows118 : run test 258992 8 = true := by decide +kernel
/-- Rows 259000 to 259007. -/
theorem rows119 : run test 259000 8 = true := by decide +kernel
/-- Rows 259008 to 259015. -/
theorem rows120 : run test 259008 8 = true := by decide +kernel
/-- Rows 259016 to 259023. -/
theorem rows121 : run test 259016 8 = true := by decide +kernel
/-- Rows 259024 to 259031. -/
theorem rows122 : run test 259024 8 = true := by decide +kernel
/-- Rows 259032 to 259039. -/
theorem rows123 : run test 259032 8 = true := by decide +kernel
/-- Rows 259040 to 259047. -/
theorem rows124 : run test 259040 8 = true := by decide +kernel
/-- Rows 259048 to 259055. -/
theorem rows125 : run test 259048 8 = true := by decide +kernel
/-- Rows 259056 to 259063. -/
theorem rows126 : run test 259056 8 = true := by decide +kernel
/-- Rows 259064 to 259071. -/
theorem rows127 : run test 259064 8 = true := by decide +kernel

/-- Rows 258048 to 258175 pass. -/
theorem upto0016 : Upto test 258048 128 :=
  Upto.nil (p := test) (a := 258048) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 258048 to 258303 pass. -/
theorem upto0032 : Upto test 258048 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 258048 to 258431 pass. -/
theorem upto0048 : Upto test 258048 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 258048 to 258559 pass. -/
theorem upto0064 : Upto test 258048 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 258048 to 258687 pass. -/
theorem upto0080 : Upto test 258048 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 258048 to 258815 pass. -/
theorem upto0096 : Upto test 258048 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 258048 to 258943 pass. -/
theorem upto0112 : Upto test 258048 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 258048 to 259071 pass. -/
theorem rows : Upto test 258048 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part252
