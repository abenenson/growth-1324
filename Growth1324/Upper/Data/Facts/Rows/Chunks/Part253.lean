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
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162

/-! Rows 259072 to 260095 of the row test, window 253 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part253` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part253
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[505,524,782,789,790,928,935,1011,1012,1013,1014,1015],[253],[63,65,
    97,98,116,126,127],[7331,7332,7333,7334,7335,7605,7606,7607,7608,7609,7610,7611,7613,7614,7615,7616,7617,7618,
    7619,7620,10566,10567,10568,10569,10570,10614,10615,10616,10617,10618,10619,10620,10621,10622,10623,10624,10625,
    10626,10627,10628,12034,12035,12081,12082,12083,12084,12085,12087,12090,12091,12092,12093,12094,12627,12628,12629,
    12630,12631,12632,12633,12634,12635,12636,12637,12638,12639,12640,12641,12642,12643,12644,12645,12646,12647,12648,
    12649,12650,12651],[63,65,98,116,126,127],[571,576,577,748,824,826,827],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 928 (.fork 782 (.fork 524 (.fork 505 (.one 505 Edges.chunk00505) (.one 524
    Edges.chunk00524)) (.one 782 Edges.chunk00782)) (.fork 790 (.fork 789 (.one 789 Edges.chunk00789) (.one 790
    Edges.chunk00790)) (.one 928 Edges.chunk00928))) (.fork 1012 (.fork 1011 (.fork 935 (.one 935 Edges.chunk00935)
    (.one 1011 Edges.chunk01011)) (.one 1012 Edges.chunk01012)) (.fork 1014 (.fork 1013 (.one 1013 Edges.chunk01013)
    (.one 1014 Edges.chunk01014)) (.one 1015 Edges.chunk01015))))
  gauge := ChunkTree.get (.one 253 Gauges.chunk00253)
  start := ChunkTree.get (.fork 98 (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65
    OutputStarts.chunk00065)) (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98 OutputStarts.chunk00098)))
    (.fork 126 (.fork 116 (.one 116 OutputStarts.chunk00116) (.one 126 OutputStarts.chunk00126)) (.one 127
    OutputStarts.chunk00127)))
  out := ChunkTree.get (.fork 10627 (.fork 7620 (.fork 7609 (.fork 7335 (.fork 7333 (.fork 7332 (.fork 7331
    (.one 7331 Outputs.chunk07331) (.one 7332 Outputs.chunk07332)) (.one 7333 Outputs.chunk07333)) (.fork 7334
    (.one 7334 Outputs.chunk07334) (.one 7335 Outputs.chunk07335))) (.fork 7607 (.fork 7606 (.fork 7605 (.one 7605
    Outputs.chunk07605) (.one 7606 Outputs.chunk07606)) (.one 7607 Outputs.chunk07607)) (.fork 7608 (.one 7608
    Outputs.chunk07608) (.one 7609 Outputs.chunk07609)))) (.fork 7615 (.fork 7613 (.fork 7611 (.fork 7610 (.one 7610
    Outputs.chunk07610) (.one 7611 Outputs.chunk07611)) (.one 7613 Outputs.chunk07613)) (.fork 7614 (.one 7614
    Outputs.chunk07614) (.one 7615 Outputs.chunk07615))) (.fork 7618 (.fork 7617 (.fork 7616 (.one 7616
    Outputs.chunk07616) (.one 7617 Outputs.chunk07617)) (.one 7618 Outputs.chunk07618)) (.fork 7619 (.one 7619
    Outputs.chunk07619) (.one 7620 Outputs.chunk07620))))) (.fork 10618 (.fork 10570 (.fork 10568 (.fork 10567
    (.fork 10566 (.one 10566 Outputs.chunk10566) (.one 10567 Outputs.chunk10567)) (.one 10568 Outputs.chunk10568))
    (.fork 10569 (.one 10569 Outputs.chunk10569) (.one 10570 Outputs.chunk10570))) (.fork 10616 (.fork 10615
    (.fork 10614 (.one 10614 Outputs.chunk10614) (.one 10615 Outputs.chunk10615)) (.one 10616 Outputs.chunk10616))
    (.fork 10617 (.one 10617 Outputs.chunk10617) (.one 10618 Outputs.chunk10618)))) (.fork 10623 (.fork 10621
    (.fork 10620 (.fork 10619 (.one 10619 Outputs.chunk10619) (.one 10620 Outputs.chunk10620)) (.one 10621
    Outputs.chunk10621)) (.fork 10622 (.one 10622 Outputs.chunk10622) (.one 10623 Outputs.chunk10623))) (.fork 10625
    (.fork 10624 (.one 10624 Outputs.chunk10624) (.one 10625 Outputs.chunk10625)) (.fork 10626 (.one 10626
    Outputs.chunk10626) (.one 10627 Outputs.chunk10627)))))) (.fork 12632 (.fork 12090 (.fork 12082 (.fork 12035
    (.fork 12034 (.fork 10628 (.one 10628 Outputs.chunk10628) (.one 12034 Outputs.chunk12034)) (.one 12035
    Outputs.chunk12035)) (.fork 12081 (.one 12081 Outputs.chunk12081) (.one 12082 Outputs.chunk12082))) (.fork 12085
    (.fork 12084 (.fork 12083 (.one 12083 Outputs.chunk12083) (.one 12084 Outputs.chunk12084)) (.one 12085
    Outputs.chunk12085)) (.fork 12087 (.one 12087 Outputs.chunk12087) (.one 12090 Outputs.chunk12090)))) (.fork 12627
    (.fork 12093 (.fork 12092 (.fork 12091 (.one 12091 Outputs.chunk12091) (.one 12092 Outputs.chunk12092))
    (.one 12093 Outputs.chunk12093)) (.fork 12094 (.one 12094 Outputs.chunk12094) (.one 12627 Outputs.chunk12627)))
    (.fork 12630 (.fork 12629 (.fork 12628 (.one 12628 Outputs.chunk12628) (.one 12629 Outputs.chunk12629))
    (.one 12630 Outputs.chunk12630)) (.fork 12631 (.one 12631 Outputs.chunk12631) (.one 12632 Outputs.chunk12632)))))
    (.fork 12642 (.fork 12637 (.fork 12635 (.fork 12634 (.fork 12633 (.one 12633 Outputs.chunk12633) (.one 12634
    Outputs.chunk12634)) (.one 12635 Outputs.chunk12635)) (.fork 12636 (.one 12636 Outputs.chunk12636) (.one 12637
    Outputs.chunk12637))) (.fork 12640 (.fork 12639 (.fork 12638 (.one 12638 Outputs.chunk12638) (.one 12639
    Outputs.chunk12639)) (.one 12640 Outputs.chunk12640)) (.fork 12641 (.one 12641 Outputs.chunk12641) (.one 12642
    Outputs.chunk12642)))) (.fork 12647 (.fork 12645 (.fork 12644 (.fork 12643 (.one 12643 Outputs.chunk12643)
    (.one 12644 Outputs.chunk12644)) (.one 12645 Outputs.chunk12645)) (.fork 12646 (.one 12646 Outputs.chunk12646)
    (.one 12647 Outputs.chunk12647))) (.fork 12649 (.fork 12648 (.one 12648 Outputs.chunk12648) (.one 12649
    Outputs.chunk12649)) (.fork 12650 (.one 12650 Outputs.chunk12650) (.one 12651 Outputs.chunk12651)))))))
  cstart := ChunkTree.get (.fork 98 (.fork 65 (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 65
    CopyStarts.chunk00065)) (.one 98 CopyStarts.chunk00098)) (.fork 126 (.fork 116 (.one 116 CopyStarts.chunk00116)
    (.one 126 CopyStarts.chunk00126)) (.one 127 CopyStarts.chunk00127)))
  copy := ChunkTree.get (.fork 748 (.fork 576 (.fork 571 (.one 571 Copies.chunk00571) (.one 576 Copies.chunk00576))
    (.fork 577 (.one 577 Copies.chunk00577) (.one 748 Copies.chunk00748))) (.fork 826 (.fork 824 (.one 824
    Copies.chunk00824) (.one 826 Copies.chunk00826)) (.one 827 Copies.chunk00827)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 259072 to 259079. -/
theorem rows000 : run test 259072 8 = true := by decide +kernel
/-- Rows 259080 to 259087. -/
theorem rows001 : run test 259080 8 = true := by decide +kernel
/-- Rows 259088 to 259095. -/
theorem rows002 : run test 259088 8 = true := by decide +kernel
/-- Rows 259096 to 259103. -/
theorem rows003 : run test 259096 8 = true := by decide +kernel
/-- Rows 259104 to 259111. -/
theorem rows004 : run test 259104 8 = true := by decide +kernel
/-- Rows 259112 to 259119. -/
theorem rows005 : run test 259112 8 = true := by decide +kernel
/-- Rows 259120 to 259127. -/
theorem rows006 : run test 259120 8 = true := by decide +kernel
/-- Rows 259128 to 259135. -/
theorem rows007 : run test 259128 8 = true := by decide +kernel
/-- Rows 259136 to 259143. -/
theorem rows008 : run test 259136 8 = true := by decide +kernel
/-- Rows 259144 to 259151. -/
theorem rows009 : run test 259144 8 = true := by decide +kernel
/-- Rows 259152 to 259159. -/
theorem rows010 : run test 259152 8 = true := by decide +kernel
/-- Rows 259160 to 259167. -/
theorem rows011 : run test 259160 8 = true := by decide +kernel
/-- Rows 259168 to 259175. -/
theorem rows012 : run test 259168 8 = true := by decide +kernel
/-- Rows 259176 to 259183. -/
theorem rows013 : run test 259176 8 = true := by decide +kernel
/-- Rows 259184 to 259191. -/
theorem rows014 : run test 259184 8 = true := by decide +kernel
/-- Rows 259192 to 259199. -/
theorem rows015 : run test 259192 8 = true := by decide +kernel
/-- Rows 259200 to 259207. -/
theorem rows016 : run test 259200 8 = true := by decide +kernel
/-- Rows 259208 to 259215. -/
theorem rows017 : run test 259208 8 = true := by decide +kernel
/-- Rows 259216 to 259223. -/
theorem rows018 : run test 259216 8 = true := by decide +kernel
/-- Rows 259224 to 259231. -/
theorem rows019 : run test 259224 8 = true := by decide +kernel
/-- Rows 259232 to 259239. -/
theorem rows020 : run test 259232 8 = true := by decide +kernel
/-- Rows 259240 to 259247. -/
theorem rows021 : run test 259240 8 = true := by decide +kernel
/-- Rows 259248 to 259255. -/
theorem rows022 : run test 259248 8 = true := by decide +kernel
/-- Rows 259256 to 259263. -/
theorem rows023 : run test 259256 8 = true := by decide +kernel
/-- Rows 259264 to 259271. -/
theorem rows024 : run test 259264 8 = true := by decide +kernel
/-- Rows 259272 to 259279. -/
theorem rows025 : run test 259272 8 = true := by decide +kernel
/-- Rows 259280 to 259287. -/
theorem rows026 : run test 259280 8 = true := by decide +kernel
/-- Rows 259288 to 259295. -/
theorem rows027 : run test 259288 8 = true := by decide +kernel
/-- Rows 259296 to 259303. -/
theorem rows028 : run test 259296 8 = true := by decide +kernel
/-- Rows 259304 to 259311. -/
theorem rows029 : run test 259304 8 = true := by decide +kernel
/-- Rows 259312 to 259319. -/
theorem rows030 : run test 259312 8 = true := by decide +kernel
/-- Rows 259320 to 259327. -/
theorem rows031 : run test 259320 8 = true := by decide +kernel
/-- Rows 259328 to 259335. -/
theorem rows032 : run test 259328 8 = true := by decide +kernel
/-- Rows 259336 to 259343. -/
theorem rows033 : run test 259336 8 = true := by decide +kernel
/-- Rows 259344 to 259351. -/
theorem rows034 : run test 259344 8 = true := by decide +kernel
/-- Rows 259352 to 259359. -/
theorem rows035 : run test 259352 8 = true := by decide +kernel
/-- Rows 259360 to 259367. -/
theorem rows036 : run test 259360 8 = true := by decide +kernel
/-- Rows 259368 to 259375. -/
theorem rows037 : run test 259368 8 = true := by decide +kernel
/-- Rows 259376 to 259383. -/
theorem rows038 : run test 259376 8 = true := by decide +kernel
/-- Rows 259384 to 259391. -/
theorem rows039 : run test 259384 8 = true := by decide +kernel
/-- Rows 259392 to 259399. -/
theorem rows040 : run test 259392 8 = true := by decide +kernel
/-- Rows 259400 to 259407. -/
theorem rows041 : run test 259400 8 = true := by decide +kernel
/-- Rows 259408 to 259415. -/
theorem rows042 : run test 259408 8 = true := by decide +kernel
/-- Rows 259416 to 259423. -/
theorem rows043 : run test 259416 8 = true := by decide +kernel
/-- Rows 259424 to 259431. -/
theorem rows044 : run test 259424 8 = true := by decide +kernel
/-- Rows 259432 to 259439. -/
theorem rows045 : run test 259432 8 = true := by decide +kernel
/-- Rows 259440 to 259447. -/
theorem rows046 : run test 259440 8 = true := by decide +kernel
/-- Rows 259448 to 259455. -/
theorem rows047 : run test 259448 8 = true := by decide +kernel
/-- Rows 259456 to 259463. -/
theorem rows048 : run test 259456 8 = true := by decide +kernel
/-- Rows 259464 to 259471. -/
theorem rows049 : run test 259464 8 = true := by decide +kernel
/-- Rows 259472 to 259479. -/
theorem rows050 : run test 259472 8 = true := by decide +kernel
/-- Rows 259480 to 259487. -/
theorem rows051 : run test 259480 8 = true := by decide +kernel
/-- Rows 259488 to 259495. -/
theorem rows052 : run test 259488 8 = true := by decide +kernel
/-- Rows 259496 to 259503. -/
theorem rows053 : run test 259496 8 = true := by decide +kernel
/-- Rows 259504 to 259511. -/
theorem rows054 : run test 259504 8 = true := by decide +kernel
/-- Rows 259512 to 259519. -/
theorem rows055 : run test 259512 8 = true := by decide +kernel
/-- Rows 259520 to 259527. -/
theorem rows056 : run test 259520 8 = true := by decide +kernel
/-- Rows 259528 to 259535. -/
theorem rows057 : run test 259528 8 = true := by decide +kernel
/-- Rows 259536 to 259543. -/
theorem rows058 : run test 259536 8 = true := by decide +kernel
/-- Rows 259544 to 259551. -/
theorem rows059 : run test 259544 8 = true := by decide +kernel
/-- Rows 259552 to 259559. -/
theorem rows060 : run test 259552 8 = true := by decide +kernel
/-- Rows 259560 to 259567. -/
theorem rows061 : run test 259560 8 = true := by decide +kernel
/-- Rows 259568 to 259575. -/
theorem rows062 : run test 259568 8 = true := by decide +kernel
/-- Rows 259576 to 259583. -/
theorem rows063 : run test 259576 8 = true := by decide +kernel
/-- Rows 259584 to 259591. -/
theorem rows064 : run test 259584 8 = true := by decide +kernel
/-- Rows 259592 to 259599. -/
theorem rows065 : run test 259592 8 = true := by decide +kernel
/-- Rows 259600 to 259607. -/
theorem rows066 : run test 259600 8 = true := by decide +kernel
/-- Rows 259608 to 259615. -/
theorem rows067 : run test 259608 8 = true := by decide +kernel
/-- Rows 259616 to 259623. -/
theorem rows068 : run test 259616 8 = true := by decide +kernel
/-- Rows 259624 to 259631. -/
theorem rows069 : run test 259624 8 = true := by decide +kernel
/-- Rows 259632 to 259639. -/
theorem rows070 : run test 259632 8 = true := by decide +kernel
/-- Rows 259640 to 259647. -/
theorem rows071 : run test 259640 8 = true := by decide +kernel
/-- Rows 259648 to 259655. -/
theorem rows072 : run test 259648 8 = true := by decide +kernel
/-- Rows 259656 to 259663. -/
theorem rows073 : run test 259656 8 = true := by decide +kernel
/-- Rows 259664 to 259671. -/
theorem rows074 : run test 259664 8 = true := by decide +kernel
/-- Rows 259672 to 259679. -/
theorem rows075 : run test 259672 8 = true := by decide +kernel
/-- Rows 259680 to 259687. -/
theorem rows076 : run test 259680 8 = true := by decide +kernel
/-- Rows 259688 to 259695. -/
theorem rows077 : run test 259688 8 = true := by decide +kernel
/-- Rows 259696 to 259703. -/
theorem rows078 : run test 259696 8 = true := by decide +kernel
/-- Rows 259704 to 259711. -/
theorem rows079 : run test 259704 8 = true := by decide +kernel
/-- Rows 259712 to 259719. -/
theorem rows080 : run test 259712 8 = true := by decide +kernel
/-- Rows 259720 to 259727. -/
theorem rows081 : run test 259720 8 = true := by decide +kernel
/-- Rows 259728 to 259735. -/
theorem rows082 : run test 259728 8 = true := by decide +kernel
/-- Rows 259736 to 259743. -/
theorem rows083 : run test 259736 8 = true := by decide +kernel
/-- Rows 259744 to 259751. -/
theorem rows084 : run test 259744 8 = true := by decide +kernel
/-- Rows 259752 to 259759. -/
theorem rows085 : run test 259752 8 = true := by decide +kernel
/-- Rows 259760 to 259767. -/
theorem rows086 : run test 259760 8 = true := by decide +kernel
/-- Rows 259768 to 259775. -/
theorem rows087 : run test 259768 8 = true := by decide +kernel
/-- Rows 259776 to 259783. -/
theorem rows088 : run test 259776 8 = true := by decide +kernel
/-- Rows 259784 to 259791. -/
theorem rows089 : run test 259784 8 = true := by decide +kernel
/-- Rows 259792 to 259799. -/
theorem rows090 : run test 259792 8 = true := by decide +kernel
/-- Rows 259800 to 259807. -/
theorem rows091 : run test 259800 8 = true := by decide +kernel
/-- Rows 259808 to 259815. -/
theorem rows092 : run test 259808 8 = true := by decide +kernel
/-- Rows 259816 to 259823. -/
theorem rows093 : run test 259816 8 = true := by decide +kernel
/-- Rows 259824 to 259831. -/
theorem rows094 : run test 259824 8 = true := by decide +kernel
/-- Rows 259832 to 259839. -/
theorem rows095 : run test 259832 8 = true := by decide +kernel
/-- Rows 259840 to 259847. -/
theorem rows096 : run test 259840 8 = true := by decide +kernel
/-- Rows 259848 to 259855. -/
theorem rows097 : run test 259848 8 = true := by decide +kernel
/-- Rows 259856 to 259863. -/
theorem rows098 : run test 259856 8 = true := by decide +kernel
/-- Rows 259864 to 259871. -/
theorem rows099 : run test 259864 8 = true := by decide +kernel
/-- Rows 259872 to 259879. -/
theorem rows100 : run test 259872 8 = true := by decide +kernel
/-- Rows 259880 to 259887. -/
theorem rows101 : run test 259880 8 = true := by decide +kernel
/-- Rows 259888 to 259895. -/
theorem rows102 : run test 259888 8 = true := by decide +kernel
/-- Rows 259896 to 259903. -/
theorem rows103 : run test 259896 8 = true := by decide +kernel
/-- Rows 259904 to 259911. -/
theorem rows104 : run test 259904 8 = true := by decide +kernel
/-- Rows 259912 to 259919. -/
theorem rows105 : run test 259912 8 = true := by decide +kernel
/-- Rows 259920 to 259927. -/
theorem rows106 : run test 259920 8 = true := by decide +kernel
/-- Rows 259928 to 259935. -/
theorem rows107 : run test 259928 8 = true := by decide +kernel
/-- Rows 259936 to 259943. -/
theorem rows108 : run test 259936 8 = true := by decide +kernel
/-- Rows 259944 to 259951. -/
theorem rows109 : run test 259944 8 = true := by decide +kernel
/-- Rows 259952 to 259959. -/
theorem rows110 : run test 259952 8 = true := by decide +kernel
/-- Rows 259960 to 259967. -/
theorem rows111 : run test 259960 8 = true := by decide +kernel
/-- Rows 259968 to 259975. -/
theorem rows112 : run test 259968 8 = true := by decide +kernel
/-- Rows 259976 to 259983. -/
theorem rows113 : run test 259976 8 = true := by decide +kernel
/-- Rows 259984 to 259991. -/
theorem rows114 : run test 259984 8 = true := by decide +kernel
/-- Rows 259992 to 259999. -/
theorem rows115 : run test 259992 8 = true := by decide +kernel
/-- Rows 260000 to 260007. -/
theorem rows116 : run test 260000 8 = true := by decide +kernel
/-- Rows 260008 to 260015. -/
theorem rows117 : run test 260008 8 = true := by decide +kernel
/-- Rows 260016 to 260023. -/
theorem rows118 : run test 260016 8 = true := by decide +kernel
/-- Rows 260024 to 260031. -/
theorem rows119 : run test 260024 8 = true := by decide +kernel
/-- Rows 260032 to 260039. -/
theorem rows120 : run test 260032 8 = true := by decide +kernel
/-- Rows 260040 to 260047. -/
theorem rows121 : run test 260040 8 = true := by decide +kernel
/-- Rows 260048 to 260055. -/
theorem rows122 : run test 260048 8 = true := by decide +kernel
/-- Rows 260056 to 260063. -/
theorem rows123 : run test 260056 8 = true := by decide +kernel
/-- Rows 260064 to 260071. -/
theorem rows124 : run test 260064 8 = true := by decide +kernel
/-- Rows 260072 to 260079. -/
theorem rows125 : run test 260072 8 = true := by decide +kernel
/-- Rows 260080 to 260087. -/
theorem rows126 : run test 260080 8 = true := by decide +kernel
/-- Rows 260088 to 260095. -/
theorem rows127 : run test 260088 8 = true := by decide +kernel

/-- Rows 259072 to 259199 pass. -/
theorem upto0016 : Upto test 259072 128 :=
  Upto.nil (p := test) (a := 259072) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 259072 to 259327 pass. -/
theorem upto0032 : Upto test 259072 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 259072 to 259455 pass. -/
theorem upto0048 : Upto test 259072 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 259072 to 259583 pass. -/
theorem upto0064 : Upto test 259072 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 259072 to 259711 pass. -/
theorem upto0080 : Upto test 259072 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 259072 to 259839 pass. -/
theorem upto0096 : Upto test 259072 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 259072 to 259967 pass. -/
theorem upto0112 : Upto test 259072 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 259072 to 260095 pass. -/
theorem rows : Upto test 259072 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part253
