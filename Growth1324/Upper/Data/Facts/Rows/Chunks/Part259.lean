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
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part109
import Growth1324.Upper.Data.Rows.Outputs.Part110
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part163

/-! Rows 265216 to 266239 of the row test, window 259 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part259` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part259
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[545,561,611,613,798,799,802,806,807,944,948,951,953,1004,1011,1013,
    1035,1036,1037,1038,1039],[259],[68,70,76,99,100,118,119,125,126,129,130],[7945,7946,7947,7948,7949,7950,7951,
    7952,8154,8155,8541,8542,8543,8593,8594,8595,8596,8597,8598,8599,8600,10689,10690,10691,10692,10693,10694,10695,
    10696,10716,10717,10740,10741,10742,10749,10750,10751,10752,10753,10754,10755,12157,12158,12159,12160,12161,12206,
    12207,12208,12217,12218,12219,12220,12221,12581,12627,12641,12758,12759,12760,12761,12762,12763,12764,12765,12766,
    12767,12768,12769,12770,12771,12772,12773,12774,12775,12776,12777,12778],[68,70,76,118,119,129,130],[581,585,587,
    588,828,829],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 948 (.fork 799 (.fork 611 (.fork 561 (.fork 545 (.one 545 Edges.chunk00545) (.one 561
    Edges.chunk00561)) (.one 611 Edges.chunk00611)) (.fork 798 (.fork 613 (.one 613 Edges.chunk00613) (.one 798
    Edges.chunk00798)) (.one 799 Edges.chunk00799))) (.fork 807 (.fork 806 (.fork 802 (.one 802 Edges.chunk00802)
    (.one 806 Edges.chunk00806)) (.one 807 Edges.chunk00807)) (.fork 944 (.one 944 Edges.chunk00944) (.one 948
    Edges.chunk00948)))) (.fork 1013 (.fork 1004 (.fork 953 (.fork 951 (.one 951 Edges.chunk00951) (.one 953
    Edges.chunk00953)) (.one 1004 Edges.chunk01004)) (.fork 1011 (.one 1011 Edges.chunk01011) (.one 1013
    Edges.chunk01013))) (.fork 1037 (.fork 1036 (.fork 1035 (.one 1035 Edges.chunk01035) (.one 1036
    Edges.chunk01036)) (.one 1037 Edges.chunk01037)) (.fork 1038 (.one 1038 Edges.chunk01038) (.one 1039
    Edges.chunk01039)))))
  gauge := ChunkTree.get (.one 259 Gauges.chunk00259)
  start := ChunkTree.get (.fork 118 (.fork 76 (.fork 70 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 70
    OutputStarts.chunk00070)) (.one 76 OutputStarts.chunk00076)) (.fork 100 (.fork 99 (.one 99
    OutputStarts.chunk00099) (.one 100 OutputStarts.chunk00100)) (.one 118 OutputStarts.chunk00118))) (.fork 126
    (.fork 125 (.fork 119 (.one 119 OutputStarts.chunk00119) (.one 125 OutputStarts.chunk00125)) (.one 126
    OutputStarts.chunk00126)) (.fork 129 (.one 129 OutputStarts.chunk00129) (.one 130 OutputStarts.chunk00130))))
  out := ChunkTree.get (.fork 10753 (.fork 8599 (.fork 8155 (.fork 7949 (.fork 7947 (.fork 7946 (.fork 7945
    (.one 7945 Outputs.chunk07945) (.one 7946 Outputs.chunk07946)) (.one 7947 Outputs.chunk07947)) (.fork 7948
    (.one 7948 Outputs.chunk07948) (.one 7949 Outputs.chunk07949))) (.fork 7952 (.fork 7951 (.fork 7950 (.one 7950
    Outputs.chunk07950) (.one 7951 Outputs.chunk07951)) (.one 7952 Outputs.chunk07952)) (.fork 8154 (.one 8154
    Outputs.chunk08154) (.one 8155 Outputs.chunk08155)))) (.fork 8594 (.fork 8543 (.fork 8542 (.fork 8541 (.one 8541
    Outputs.chunk08541) (.one 8542 Outputs.chunk08542)) (.one 8543 Outputs.chunk08543)) (.fork 8593 (.one 8593
    Outputs.chunk08593) (.one 8594 Outputs.chunk08594))) (.fork 8597 (.fork 8596 (.fork 8595 (.one 8595
    Outputs.chunk08595) (.one 8596 Outputs.chunk08596)) (.one 8597 Outputs.chunk08597)) (.fork 8598 (.one 8598
    Outputs.chunk08598) (.one 8599 Outputs.chunk08599))))) (.fork 10716 (.fork 10692 (.fork 10690 (.fork 10689
    (.fork 8600 (.one 8600 Outputs.chunk08600) (.one 10689 Outputs.chunk10689)) (.one 10690 Outputs.chunk10690))
    (.fork 10691 (.one 10691 Outputs.chunk10691) (.one 10692 Outputs.chunk10692))) (.fork 10695 (.fork 10694
    (.fork 10693 (.one 10693 Outputs.chunk10693) (.one 10694 Outputs.chunk10694)) (.one 10695 Outputs.chunk10695))
    (.fork 10696 (.one 10696 Outputs.chunk10696) (.one 10716 Outputs.chunk10716)))) (.fork 10749 (.fork 10741
    (.fork 10740 (.fork 10717 (.one 10717 Outputs.chunk10717) (.one 10740 Outputs.chunk10740)) (.one 10741
    Outputs.chunk10741)) (.fork 10742 (.one 10742 Outputs.chunk10742) (.one 10749 Outputs.chunk10749))) (.fork 10751
    (.fork 10750 (.one 10750 Outputs.chunk10750) (.one 10751 Outputs.chunk10751)) (.fork 10752 (.one 10752
    Outputs.chunk10752) (.one 10753 Outputs.chunk10753)))))) (.fork 12759 (.fork 12208 (.fork 12159 (.fork 12157
    (.fork 10755 (.fork 10754 (.one 10754 Outputs.chunk10754) (.one 10755 Outputs.chunk10755)) (.one 12157
    Outputs.chunk12157)) (.fork 12158 (.one 12158 Outputs.chunk12158) (.one 12159 Outputs.chunk12159))) (.fork 12206
    (.fork 12161 (.fork 12160 (.one 12160 Outputs.chunk12160) (.one 12161 Outputs.chunk12161)) (.one 12206
    Outputs.chunk12206)) (.fork 12207 (.one 12207 Outputs.chunk12207) (.one 12208 Outputs.chunk12208)))) (.fork 12221
    (.fork 12219 (.fork 12218 (.fork 12217 (.one 12217 Outputs.chunk12217) (.one 12218 Outputs.chunk12218))
    (.one 12219 Outputs.chunk12219)) (.fork 12220 (.one 12220 Outputs.chunk12220) (.one 12221 Outputs.chunk12221)))
    (.fork 12641 (.fork 12627 (.fork 12581 (.one 12581 Outputs.chunk12581) (.one 12627 Outputs.chunk12627))
    (.one 12641 Outputs.chunk12641)) (.fork 12758 (.one 12758 Outputs.chunk12758) (.one 12759 Outputs.chunk12759)))))
    (.fork 12769 (.fork 12764 (.fork 12762 (.fork 12761 (.fork 12760 (.one 12760 Outputs.chunk12760) (.one 12761
    Outputs.chunk12761)) (.one 12762 Outputs.chunk12762)) (.fork 12763 (.one 12763 Outputs.chunk12763) (.one 12764
    Outputs.chunk12764))) (.fork 12767 (.fork 12766 (.fork 12765 (.one 12765 Outputs.chunk12765) (.one 12766
    Outputs.chunk12766)) (.one 12767 Outputs.chunk12767)) (.fork 12768 (.one 12768 Outputs.chunk12768) (.one 12769
    Outputs.chunk12769)))) (.fork 12774 (.fork 12772 (.fork 12771 (.fork 12770 (.one 12770 Outputs.chunk12770)
    (.one 12771 Outputs.chunk12771)) (.one 12772 Outputs.chunk12772)) (.fork 12773 (.one 12773 Outputs.chunk12773)
    (.one 12774 Outputs.chunk12774))) (.fork 12776 (.fork 12775 (.one 12775 Outputs.chunk12775) (.one 12776
    Outputs.chunk12776)) (.fork 12777 (.one 12777 Outputs.chunk12777) (.one 12778 Outputs.chunk12778)))))))
  cstart := ChunkTree.get (.fork 118 (.fork 70 (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 70
    CopyStarts.chunk00070)) (.fork 76 (.one 76 CopyStarts.chunk00076) (.one 118 CopyStarts.chunk00118))) (.fork 129
    (.fork 119 (.one 119 CopyStarts.chunk00119) (.one 129 CopyStarts.chunk00129)) (.one 130 CopyStarts.chunk00130)))
  copy := ChunkTree.get (.fork 587 (.fork 585 (.fork 581 (.one 581 Copies.chunk00581) (.one 585 Copies.chunk00585))
    (.one 587 Copies.chunk00587)) (.fork 828 (.fork 588 (.one 588 Copies.chunk00588) (.one 828 Copies.chunk00828))
    (.one 829 Copies.chunk00829)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 265216 to 265223. -/
theorem rows000 : run test 265216 8 = true := by decide +kernel
/-- Rows 265224 to 265231. -/
theorem rows001 : run test 265224 8 = true := by decide +kernel
/-- Rows 265232 to 265239. -/
theorem rows002 : run test 265232 8 = true := by decide +kernel
/-- Rows 265240 to 265247. -/
theorem rows003 : run test 265240 8 = true := by decide +kernel
/-- Rows 265248 to 265255. -/
theorem rows004 : run test 265248 8 = true := by decide +kernel
/-- Rows 265256 to 265263. -/
theorem rows005 : run test 265256 8 = true := by decide +kernel
/-- Rows 265264 to 265271. -/
theorem rows006 : run test 265264 8 = true := by decide +kernel
/-- Rows 265272 to 265279. -/
theorem rows007 : run test 265272 8 = true := by decide +kernel
/-- Rows 265280 to 265287. -/
theorem rows008 : run test 265280 8 = true := by decide +kernel
/-- Rows 265288 to 265295. -/
theorem rows009 : run test 265288 8 = true := by decide +kernel
/-- Rows 265296 to 265303. -/
theorem rows010 : run test 265296 8 = true := by decide +kernel
/-- Rows 265304 to 265311. -/
theorem rows011 : run test 265304 8 = true := by decide +kernel
/-- Rows 265312 to 265319. -/
theorem rows012 : run test 265312 8 = true := by decide +kernel
/-- Rows 265320 to 265327. -/
theorem rows013 : run test 265320 8 = true := by decide +kernel
/-- Rows 265328 to 265335. -/
theorem rows014 : run test 265328 8 = true := by decide +kernel
/-- Rows 265336 to 265343. -/
theorem rows015 : run test 265336 8 = true := by decide +kernel
/-- Rows 265344 to 265351. -/
theorem rows016 : run test 265344 8 = true := by decide +kernel
/-- Rows 265352 to 265359. -/
theorem rows017 : run test 265352 8 = true := by decide +kernel
/-- Rows 265360 to 265367. -/
theorem rows018 : run test 265360 8 = true := by decide +kernel
/-- Rows 265368 to 265375. -/
theorem rows019 : run test 265368 8 = true := by decide +kernel
/-- Rows 265376 to 265383. -/
theorem rows020 : run test 265376 8 = true := by decide +kernel
/-- Rows 265384 to 265391. -/
theorem rows021 : run test 265384 8 = true := by decide +kernel
/-- Rows 265392 to 265399. -/
theorem rows022 : run test 265392 8 = true := by decide +kernel
/-- Rows 265400 to 265407. -/
theorem rows023 : run test 265400 8 = true := by decide +kernel
/-- Rows 265408 to 265415. -/
theorem rows024 : run test 265408 8 = true := by decide +kernel
/-- Rows 265416 to 265423. -/
theorem rows025 : run test 265416 8 = true := by decide +kernel
/-- Rows 265424 to 265431. -/
theorem rows026 : run test 265424 8 = true := by decide +kernel
/-- Rows 265432 to 265439. -/
theorem rows027 : run test 265432 8 = true := by decide +kernel
/-- Rows 265440 to 265447. -/
theorem rows028 : run test 265440 8 = true := by decide +kernel
/-- Rows 265448 to 265455. -/
theorem rows029 : run test 265448 8 = true := by decide +kernel
/-- Rows 265456 to 265463. -/
theorem rows030 : run test 265456 8 = true := by decide +kernel
/-- Rows 265464 to 265471. -/
theorem rows031 : run test 265464 8 = true := by decide +kernel
/-- Rows 265472 to 265479. -/
theorem rows032 : run test 265472 8 = true := by decide +kernel
/-- Rows 265480 to 265487. -/
theorem rows033 : run test 265480 8 = true := by decide +kernel
/-- Rows 265488 to 265495. -/
theorem rows034 : run test 265488 8 = true := by decide +kernel
/-- Rows 265496 to 265503. -/
theorem rows035 : run test 265496 8 = true := by decide +kernel
/-- Rows 265504 to 265511. -/
theorem rows036 : run test 265504 8 = true := by decide +kernel
/-- Rows 265512 to 265519. -/
theorem rows037 : run test 265512 8 = true := by decide +kernel
/-- Rows 265520 to 265527. -/
theorem rows038 : run test 265520 8 = true := by decide +kernel
/-- Rows 265528 to 265535. -/
theorem rows039 : run test 265528 8 = true := by decide +kernel
/-- Rows 265536 to 265543. -/
theorem rows040 : run test 265536 8 = true := by decide +kernel
/-- Rows 265544 to 265551. -/
theorem rows041 : run test 265544 8 = true := by decide +kernel
/-- Rows 265552 to 265559. -/
theorem rows042 : run test 265552 8 = true := by decide +kernel
/-- Rows 265560 to 265567. -/
theorem rows043 : run test 265560 8 = true := by decide +kernel
/-- Rows 265568 to 265575. -/
theorem rows044 : run test 265568 8 = true := by decide +kernel
/-- Rows 265576 to 265583. -/
theorem rows045 : run test 265576 8 = true := by decide +kernel
/-- Rows 265584 to 265591. -/
theorem rows046 : run test 265584 8 = true := by decide +kernel
/-- Rows 265592 to 265599. -/
theorem rows047 : run test 265592 8 = true := by decide +kernel
/-- Rows 265600 to 265607. -/
theorem rows048 : run test 265600 8 = true := by decide +kernel
/-- Rows 265608 to 265615. -/
theorem rows049 : run test 265608 8 = true := by decide +kernel
/-- Rows 265616 to 265623. -/
theorem rows050 : run test 265616 8 = true := by decide +kernel
/-- Rows 265624 to 265631. -/
theorem rows051 : run test 265624 8 = true := by decide +kernel
/-- Rows 265632 to 265639. -/
theorem rows052 : run test 265632 8 = true := by decide +kernel
/-- Rows 265640 to 265647. -/
theorem rows053 : run test 265640 8 = true := by decide +kernel
/-- Rows 265648 to 265655. -/
theorem rows054 : run test 265648 8 = true := by decide +kernel
/-- Rows 265656 to 265663. -/
theorem rows055 : run test 265656 8 = true := by decide +kernel
/-- Rows 265664 to 265671. -/
theorem rows056 : run test 265664 8 = true := by decide +kernel
/-- Rows 265672 to 265679. -/
theorem rows057 : run test 265672 8 = true := by decide +kernel
/-- Rows 265680 to 265687. -/
theorem rows058 : run test 265680 8 = true := by decide +kernel
/-- Rows 265688 to 265695. -/
theorem rows059 : run test 265688 8 = true := by decide +kernel
/-- Rows 265696 to 265703. -/
theorem rows060 : run test 265696 8 = true := by decide +kernel
/-- Rows 265704 to 265711. -/
theorem rows061 : run test 265704 8 = true := by decide +kernel
/-- Rows 265712 to 265719. -/
theorem rows062 : run test 265712 8 = true := by decide +kernel
/-- Rows 265720 to 265727. -/
theorem rows063 : run test 265720 8 = true := by decide +kernel
/-- Rows 265728 to 265735. -/
theorem rows064 : run test 265728 8 = true := by decide +kernel
/-- Rows 265736 to 265743. -/
theorem rows065 : run test 265736 8 = true := by decide +kernel
/-- Rows 265744 to 265751. -/
theorem rows066 : run test 265744 8 = true := by decide +kernel
/-- Rows 265752 to 265759. -/
theorem rows067 : run test 265752 8 = true := by decide +kernel
/-- Rows 265760 to 265767. -/
theorem rows068 : run test 265760 8 = true := by decide +kernel
/-- Rows 265768 to 265775. -/
theorem rows069 : run test 265768 8 = true := by decide +kernel
/-- Rows 265776 to 265783. -/
theorem rows070 : run test 265776 8 = true := by decide +kernel
/-- Rows 265784 to 265791. -/
theorem rows071 : run test 265784 8 = true := by decide +kernel
/-- Rows 265792 to 265799. -/
theorem rows072 : run test 265792 8 = true := by decide +kernel
/-- Rows 265800 to 265807. -/
theorem rows073 : run test 265800 8 = true := by decide +kernel
/-- Rows 265808 to 265815. -/
theorem rows074 : run test 265808 8 = true := by decide +kernel
/-- Rows 265816 to 265823. -/
theorem rows075 : run test 265816 8 = true := by decide +kernel
/-- Rows 265824 to 265831. -/
theorem rows076 : run test 265824 8 = true := by decide +kernel
/-- Rows 265832 to 265839. -/
theorem rows077 : run test 265832 8 = true := by decide +kernel
/-- Rows 265840 to 265847. -/
theorem rows078 : run test 265840 8 = true := by decide +kernel
/-- Rows 265848 to 265855. -/
theorem rows079 : run test 265848 8 = true := by decide +kernel
/-- Rows 265856 to 265863. -/
theorem rows080 : run test 265856 8 = true := by decide +kernel
/-- Rows 265864 to 265871. -/
theorem rows081 : run test 265864 8 = true := by decide +kernel
/-- Rows 265872 to 265879. -/
theorem rows082 : run test 265872 8 = true := by decide +kernel
/-- Rows 265880 to 265887. -/
theorem rows083 : run test 265880 8 = true := by decide +kernel
/-- Rows 265888 to 265895. -/
theorem rows084 : run test 265888 8 = true := by decide +kernel
/-- Rows 265896 to 265903. -/
theorem rows085 : run test 265896 8 = true := by decide +kernel
/-- Rows 265904 to 265911. -/
theorem rows086 : run test 265904 8 = true := by decide +kernel
/-- Rows 265912 to 265919. -/
theorem rows087 : run test 265912 8 = true := by decide +kernel
/-- Rows 265920 to 265927. -/
theorem rows088 : run test 265920 8 = true := by decide +kernel
/-- Rows 265928 to 265935. -/
theorem rows089 : run test 265928 8 = true := by decide +kernel
/-- Rows 265936 to 265943. -/
theorem rows090 : run test 265936 8 = true := by decide +kernel
/-- Rows 265944 to 265951. -/
theorem rows091 : run test 265944 8 = true := by decide +kernel
/-- Rows 265952 to 265959. -/
theorem rows092 : run test 265952 8 = true := by decide +kernel
/-- Rows 265960 to 265967. -/
theorem rows093 : run test 265960 8 = true := by decide +kernel
/-- Rows 265968 to 265975. -/
theorem rows094 : run test 265968 8 = true := by decide +kernel
/-- Rows 265976 to 265983. -/
theorem rows095 : run test 265976 8 = true := by decide +kernel
/-- Rows 265984 to 265991. -/
theorem rows096 : run test 265984 8 = true := by decide +kernel
/-- Rows 265992 to 265999. -/
theorem rows097 : run test 265992 8 = true := by decide +kernel
/-- Rows 266000 to 266007. -/
theorem rows098 : run test 266000 8 = true := by decide +kernel
/-- Rows 266008 to 266015. -/
theorem rows099 : run test 266008 8 = true := by decide +kernel
/-- Rows 266016 to 266023. -/
theorem rows100 : run test 266016 8 = true := by decide +kernel
/-- Rows 266024 to 266031. -/
theorem rows101 : run test 266024 8 = true := by decide +kernel
/-- Rows 266032 to 266039. -/
theorem rows102 : run test 266032 8 = true := by decide +kernel
/-- Rows 266040 to 266047. -/
theorem rows103 : run test 266040 8 = true := by decide +kernel
/-- Rows 266048 to 266055. -/
theorem rows104 : run test 266048 8 = true := by decide +kernel
/-- Rows 266056 to 266063. -/
theorem rows105 : run test 266056 8 = true := by decide +kernel
/-- Rows 266064 to 266071. -/
theorem rows106 : run test 266064 8 = true := by decide +kernel
/-- Rows 266072 to 266079. -/
theorem rows107 : run test 266072 8 = true := by decide +kernel
/-- Rows 266080 to 266087. -/
theorem rows108 : run test 266080 8 = true := by decide +kernel
/-- Rows 266088 to 266095. -/
theorem rows109 : run test 266088 8 = true := by decide +kernel
/-- Rows 266096 to 266103. -/
theorem rows110 : run test 266096 8 = true := by decide +kernel
/-- Rows 266104 to 266111. -/
theorem rows111 : run test 266104 8 = true := by decide +kernel
/-- Rows 266112 to 266119. -/
theorem rows112 : run test 266112 8 = true := by decide +kernel
/-- Rows 266120 to 266127. -/
theorem rows113 : run test 266120 8 = true := by decide +kernel
/-- Rows 266128 to 266135. -/
theorem rows114 : run test 266128 8 = true := by decide +kernel
/-- Rows 266136 to 266143. -/
theorem rows115 : run test 266136 8 = true := by decide +kernel
/-- Rows 266144 to 266151. -/
theorem rows116 : run test 266144 8 = true := by decide +kernel
/-- Rows 266152 to 266159. -/
theorem rows117 : run test 266152 8 = true := by decide +kernel
/-- Rows 266160 to 266167. -/
theorem rows118 : run test 266160 8 = true := by decide +kernel
/-- Rows 266168 to 266175. -/
theorem rows119 : run test 266168 8 = true := by decide +kernel
/-- Rows 266176 to 266183. -/
theorem rows120 : run test 266176 8 = true := by decide +kernel
/-- Rows 266184 to 266191. -/
theorem rows121 : run test 266184 8 = true := by decide +kernel
/-- Rows 266192 to 266199. -/
theorem rows122 : run test 266192 8 = true := by decide +kernel
/-- Rows 266200 to 266207. -/
theorem rows123 : run test 266200 8 = true := by decide +kernel
/-- Rows 266208 to 266215. -/
theorem rows124 : run test 266208 8 = true := by decide +kernel
/-- Rows 266216 to 266223. -/
theorem rows125 : run test 266216 8 = true := by decide +kernel
/-- Rows 266224 to 266231. -/
theorem rows126 : run test 266224 8 = true := by decide +kernel
/-- Rows 266232 to 266239. -/
theorem rows127 : run test 266232 8 = true := by decide +kernel

/-- Rows 265216 to 265343 pass. -/
theorem upto0016 : Upto test 265216 128 :=
  Upto.nil (p := test) (a := 265216) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 265216 to 265471 pass. -/
theorem upto0032 : Upto test 265216 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 265216 to 265599 pass. -/
theorem upto0048 : Upto test 265216 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 265216 to 265727 pass. -/
theorem upto0064 : Upto test 265216 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 265216 to 265855 pass. -/
theorem upto0080 : Upto test 265216 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 265216 to 265983 pass. -/
theorem upto0096 : Upto test 265216 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 265216 to 266111 pass. -/
theorem upto0112 : Upto test 265216 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 265216 to 266239 pass. -/
theorem rows : Upto test 265216 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part259
