import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part010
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
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part163

/-! Rows 262144 to 263167 of the row test, window 256 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part256` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part256
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[525,619,790,814,815,935,960,996,1023,1024,1025,1026,1027],[256],[65,
    77,98,101,116,120,124,127,128],[7622,7623,7624,7625,7626,7627,7628,7629,8694,8695,8696,8697,8698,8699,8701,8702,
    8703,8704,8705,8706,10629,10630,10631,10632,10633,10634,10635,10636,10800,10801,10802,10803,10804,10805,10806,
    10807,10808,10809,10810,10811,10812,12096,12097,12098,12099,12100,12101,12267,12268,12269,12270,12271,12272,12275,
    12276,12277,12521,12699,12700,12701,12702,12703,12704,12705,12706,12707,12708,12709,12710,12711,12712,12713,12714,
    12715,12716,12717,12718,12719,12720,12721,12722,12723,12724],[65,77,101,116,120,128],[578,594,595,753,827,833],[],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 960 (.fork 814 (.fork 619 (.fork 525 (.one 525 Edges.chunk00525) (.one 619
    Edges.chunk00619)) (.fork 790 (.one 790 Edges.chunk00790) (.one 814 Edges.chunk00814))) (.fork 935 (.fork 815
    (.one 815 Edges.chunk00815) (.one 935 Edges.chunk00935)) (.one 960 Edges.chunk00960))) (.fork 1024 (.fork 1023
    (.fork 996 (.one 996 Edges.chunk00996) (.one 1023 Edges.chunk01023)) (.one 1024 Edges.chunk01024)) (.fork 1026
    (.fork 1025 (.one 1025 Edges.chunk01025) (.one 1026 Edges.chunk01026)) (.one 1027 Edges.chunk01027))))
  gauge := ChunkTree.get (.one 256 Gauges.chunk00256)
  start := ChunkTree.get (.fork 116 (.fork 98 (.fork 77 (.fork 65 (.one 65 OutputStarts.chunk00065) (.one 77
    OutputStarts.chunk00077)) (.one 98 OutputStarts.chunk00098)) (.fork 101 (.one 101 OutputStarts.chunk00101)
    (.one 116 OutputStarts.chunk00116))) (.fork 124 (.fork 120 (.one 120 OutputStarts.chunk00120) (.one 124
    OutputStarts.chunk00124)) (.fork 127 (.one 127 OutputStarts.chunk00127) (.one 128 OutputStarts.chunk00128))))
  out := ChunkTree.get (.fork 12096 (.fork 10629 (.fork 8696 (.fork 7627 (.fork 7624 (.fork 7623 (.fork 7622
    (.one 7622 Outputs.chunk07622) (.one 7623 Outputs.chunk07623)) (.one 7624 Outputs.chunk07624)) (.fork 7626
    (.fork 7625 (.one 7625 Outputs.chunk07625) (.one 7626 Outputs.chunk07626)) (.one 7627 Outputs.chunk07627)))
    (.fork 8694 (.fork 7629 (.fork 7628 (.one 7628 Outputs.chunk07628) (.one 7629 Outputs.chunk07629)) (.one 8694
    Outputs.chunk08694)) (.fork 8695 (.one 8695 Outputs.chunk08695) (.one 8696 Outputs.chunk08696)))) (.fork 8702
    (.fork 8699 (.fork 8698 (.fork 8697 (.one 8697 Outputs.chunk08697) (.one 8698 Outputs.chunk08698)) (.one 8699
    Outputs.chunk08699)) (.fork 8701 (.one 8701 Outputs.chunk08701) (.one 8702 Outputs.chunk08702))) (.fork 8705
    (.fork 8704 (.fork 8703 (.one 8703 Outputs.chunk08703) (.one 8704 Outputs.chunk08704)) (.one 8705
    Outputs.chunk08705)) (.fork 8706 (.one 8706 Outputs.chunk08706) (.one 10629 Outputs.chunk10629))))) (.fork 10803
    (.fork 10635 (.fork 10632 (.fork 10631 (.fork 10630 (.one 10630 Outputs.chunk10630) (.one 10631
    Outputs.chunk10631)) (.one 10632 Outputs.chunk10632)) (.fork 10634 (.fork 10633 (.one 10633 Outputs.chunk10633)
    (.one 10634 Outputs.chunk10634)) (.one 10635 Outputs.chunk10635))) (.fork 10801 (.fork 10800 (.fork 10636
    (.one 10636 Outputs.chunk10636) (.one 10800 Outputs.chunk10800)) (.one 10801 Outputs.chunk10801)) (.fork 10802
    (.one 10802 Outputs.chunk10802) (.one 10803 Outputs.chunk10803)))) (.fork 10808 (.fork 10806 (.fork 10805
    (.fork 10804 (.one 10804 Outputs.chunk10804) (.one 10805 Outputs.chunk10805)) (.one 10806 Outputs.chunk10806))
    (.fork 10807 (.one 10807 Outputs.chunk10807) (.one 10808 Outputs.chunk10808))) (.fork 10811 (.fork 10810
    (.fork 10809 (.one 10809 Outputs.chunk10809) (.one 10810 Outputs.chunk10810)) (.one 10811 Outputs.chunk10811))
    (.fork 10812 (.one 10812 Outputs.chunk10812) (.one 12096 Outputs.chunk12096)))))) (.fork 12704 (.fork 12272
    (.fork 12267 (.fork 12099 (.fork 12098 (.fork 12097 (.one 12097 Outputs.chunk12097) (.one 12098
    Outputs.chunk12098)) (.one 12099 Outputs.chunk12099)) (.fork 12101 (.fork 12100 (.one 12100 Outputs.chunk12100)
    (.one 12101 Outputs.chunk12101)) (.one 12267 Outputs.chunk12267))) (.fork 12270 (.fork 12269 (.fork 12268
    (.one 12268 Outputs.chunk12268) (.one 12269 Outputs.chunk12269)) (.one 12270 Outputs.chunk12270)) (.fork 12271
    (.one 12271 Outputs.chunk12271) (.one 12272 Outputs.chunk12272)))) (.fork 12699 (.fork 12277 (.fork 12276
    (.fork 12275 (.one 12275 Outputs.chunk12275) (.one 12276 Outputs.chunk12276)) (.one 12277 Outputs.chunk12277))
    (.fork 12521 (.one 12521 Outputs.chunk12521) (.one 12699 Outputs.chunk12699))) (.fork 12702 (.fork 12701
    (.fork 12700 (.one 12700 Outputs.chunk12700) (.one 12701 Outputs.chunk12701)) (.one 12702 Outputs.chunk12702))
    (.fork 12703 (.one 12703 Outputs.chunk12703) (.one 12704 Outputs.chunk12704))))) (.fork 12714 (.fork 12709
    (.fork 12707 (.fork 12706 (.fork 12705 (.one 12705 Outputs.chunk12705) (.one 12706 Outputs.chunk12706))
    (.one 12707 Outputs.chunk12707)) (.fork 12708 (.one 12708 Outputs.chunk12708) (.one 12709 Outputs.chunk12709)))
    (.fork 12712 (.fork 12711 (.fork 12710 (.one 12710 Outputs.chunk12710) (.one 12711 Outputs.chunk12711))
    (.one 12712 Outputs.chunk12712)) (.fork 12713 (.one 12713 Outputs.chunk12713) (.one 12714 Outputs.chunk12714))))
    (.fork 12719 (.fork 12717 (.fork 12716 (.fork 12715 (.one 12715 Outputs.chunk12715) (.one 12716
    Outputs.chunk12716)) (.one 12717 Outputs.chunk12717)) (.fork 12718 (.one 12718 Outputs.chunk12718) (.one 12719
    Outputs.chunk12719))) (.fork 12722 (.fork 12721 (.fork 12720 (.one 12720 Outputs.chunk12720) (.one 12721
    Outputs.chunk12721)) (.one 12722 Outputs.chunk12722)) (.fork 12723 (.one 12723 Outputs.chunk12723) (.one 12724
    Outputs.chunk12724)))))))
  cstart := ChunkTree.get (.fork 101 (.fork 77 (.fork 65 (.one 65 CopyStarts.chunk00065) (.one 77
    CopyStarts.chunk00077)) (.one 101 CopyStarts.chunk00101)) (.fork 120 (.fork 116 (.one 116 CopyStarts.chunk00116)
    (.one 120 CopyStarts.chunk00120)) (.one 128 CopyStarts.chunk00128)))
  copy := ChunkTree.get (.fork 595 (.fork 594 (.fork 578 (.one 578 Copies.chunk00578) (.one 594 Copies.chunk00594))
    (.one 595 Copies.chunk00595)) (.fork 827 (.fork 753 (.one 753 Copies.chunk00753) (.one 827 Copies.chunk00827))
    (.one 833 Copies.chunk00833)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 262144 to 262151. -/
theorem rows000 : run test 262144 8 = true := by decide +kernel
/-- Rows 262152 to 262159. -/
theorem rows001 : run test 262152 8 = true := by decide +kernel
/-- Rows 262160 to 262167. -/
theorem rows002 : run test 262160 8 = true := by decide +kernel
/-- Rows 262168 to 262175. -/
theorem rows003 : run test 262168 8 = true := by decide +kernel
/-- Rows 262176 to 262183. -/
theorem rows004 : run test 262176 8 = true := by decide +kernel
/-- Rows 262184 to 262191. -/
theorem rows005 : run test 262184 8 = true := by decide +kernel
/-- Rows 262192 to 262199. -/
theorem rows006 : run test 262192 8 = true := by decide +kernel
/-- Rows 262200 to 262207. -/
theorem rows007 : run test 262200 8 = true := by decide +kernel
/-- Rows 262208 to 262215. -/
theorem rows008 : run test 262208 8 = true := by decide +kernel
/-- Rows 262216 to 262223. -/
theorem rows009 : run test 262216 8 = true := by decide +kernel
/-- Rows 262224 to 262231. -/
theorem rows010 : run test 262224 8 = true := by decide +kernel
/-- Rows 262232 to 262239. -/
theorem rows011 : run test 262232 8 = true := by decide +kernel
/-- Rows 262240 to 262247. -/
theorem rows012 : run test 262240 8 = true := by decide +kernel
/-- Rows 262248 to 262255. -/
theorem rows013 : run test 262248 8 = true := by decide +kernel
/-- Rows 262256 to 262263. -/
theorem rows014 : run test 262256 8 = true := by decide +kernel
/-- Rows 262264 to 262271. -/
theorem rows015 : run test 262264 8 = true := by decide +kernel
/-- Rows 262272 to 262279. -/
theorem rows016 : run test 262272 8 = true := by decide +kernel
/-- Rows 262280 to 262287. -/
theorem rows017 : run test 262280 8 = true := by decide +kernel
/-- Rows 262288 to 262295. -/
theorem rows018 : run test 262288 8 = true := by decide +kernel
/-- Rows 262296 to 262303. -/
theorem rows019 : run test 262296 8 = true := by decide +kernel
/-- Rows 262304 to 262311. -/
theorem rows020 : run test 262304 8 = true := by decide +kernel
/-- Rows 262312 to 262319. -/
theorem rows021 : run test 262312 8 = true := by decide +kernel
/-- Rows 262320 to 262327. -/
theorem rows022 : run test 262320 8 = true := by decide +kernel
/-- Rows 262328 to 262335. -/
theorem rows023 : run test 262328 8 = true := by decide +kernel
/-- Rows 262336 to 262343. -/
theorem rows024 : run test 262336 8 = true := by decide +kernel
/-- Rows 262344 to 262351. -/
theorem rows025 : run test 262344 8 = true := by decide +kernel
/-- Rows 262352 to 262359. -/
theorem rows026 : run test 262352 8 = true := by decide +kernel
/-- Rows 262360 to 262367. -/
theorem rows027 : run test 262360 8 = true := by decide +kernel
/-- Rows 262368 to 262375. -/
theorem rows028 : run test 262368 8 = true := by decide +kernel
/-- Rows 262376 to 262383. -/
theorem rows029 : run test 262376 8 = true := by decide +kernel
/-- Rows 262384 to 262391. -/
theorem rows030 : run test 262384 8 = true := by decide +kernel
/-- Rows 262392 to 262399. -/
theorem rows031 : run test 262392 8 = true := by decide +kernel
/-- Rows 262400 to 262407. -/
theorem rows032 : run test 262400 8 = true := by decide +kernel
/-- Rows 262408 to 262415. -/
theorem rows033 : run test 262408 8 = true := by decide +kernel
/-- Rows 262416 to 262423. -/
theorem rows034 : run test 262416 8 = true := by decide +kernel
/-- Rows 262424 to 262431. -/
theorem rows035 : run test 262424 8 = true := by decide +kernel
/-- Rows 262432 to 262439. -/
theorem rows036 : run test 262432 8 = true := by decide +kernel
/-- Rows 262440 to 262447. -/
theorem rows037 : run test 262440 8 = true := by decide +kernel
/-- Rows 262448 to 262455. -/
theorem rows038 : run test 262448 8 = true := by decide +kernel
/-- Rows 262456 to 262463. -/
theorem rows039 : run test 262456 8 = true := by decide +kernel
/-- Rows 262464 to 262471. -/
theorem rows040 : run test 262464 8 = true := by decide +kernel
/-- Rows 262472 to 262479. -/
theorem rows041 : run test 262472 8 = true := by decide +kernel
/-- Rows 262480 to 262487. -/
theorem rows042 : run test 262480 8 = true := by decide +kernel
/-- Rows 262488 to 262495. -/
theorem rows043 : run test 262488 8 = true := by decide +kernel
/-- Rows 262496 to 262503. -/
theorem rows044 : run test 262496 8 = true := by decide +kernel
/-- Rows 262504 to 262511. -/
theorem rows045 : run test 262504 8 = true := by decide +kernel
/-- Rows 262512 to 262519. -/
theorem rows046 : run test 262512 8 = true := by decide +kernel
/-- Rows 262520 to 262527. -/
theorem rows047 : run test 262520 8 = true := by decide +kernel
/-- Rows 262528 to 262535. -/
theorem rows048 : run test 262528 8 = true := by decide +kernel
/-- Rows 262536 to 262543. -/
theorem rows049 : run test 262536 8 = true := by decide +kernel
/-- Rows 262544 to 262551. -/
theorem rows050 : run test 262544 8 = true := by decide +kernel
/-- Rows 262552 to 262559. -/
theorem rows051 : run test 262552 8 = true := by decide +kernel
/-- Rows 262560 to 262567. -/
theorem rows052 : run test 262560 8 = true := by decide +kernel
/-- Rows 262568 to 262575. -/
theorem rows053 : run test 262568 8 = true := by decide +kernel
/-- Rows 262576 to 262583. -/
theorem rows054 : run test 262576 8 = true := by decide +kernel
/-- Rows 262584 to 262591. -/
theorem rows055 : run test 262584 8 = true := by decide +kernel
/-- Rows 262592 to 262599. -/
theorem rows056 : run test 262592 8 = true := by decide +kernel
/-- Rows 262600 to 262607. -/
theorem rows057 : run test 262600 8 = true := by decide +kernel
/-- Rows 262608 to 262615. -/
theorem rows058 : run test 262608 8 = true := by decide +kernel
/-- Rows 262616 to 262623. -/
theorem rows059 : run test 262616 8 = true := by decide +kernel
/-- Rows 262624 to 262631. -/
theorem rows060 : run test 262624 8 = true := by decide +kernel
/-- Rows 262632 to 262639. -/
theorem rows061 : run test 262632 8 = true := by decide +kernel
/-- Rows 262640 to 262647. -/
theorem rows062 : run test 262640 8 = true := by decide +kernel
/-- Rows 262648 to 262655. -/
theorem rows063 : run test 262648 8 = true := by decide +kernel
/-- Rows 262656 to 262663. -/
theorem rows064 : run test 262656 8 = true := by decide +kernel
/-- Rows 262664 to 262671. -/
theorem rows065 : run test 262664 8 = true := by decide +kernel
/-- Rows 262672 to 262679. -/
theorem rows066 : run test 262672 8 = true := by decide +kernel
/-- Rows 262680 to 262687. -/
theorem rows067 : run test 262680 8 = true := by decide +kernel
/-- Rows 262688 to 262695. -/
theorem rows068 : run test 262688 8 = true := by decide +kernel
/-- Rows 262696 to 262703. -/
theorem rows069 : run test 262696 8 = true := by decide +kernel
/-- Rows 262704 to 262711. -/
theorem rows070 : run test 262704 8 = true := by decide +kernel
/-- Rows 262712 to 262719. -/
theorem rows071 : run test 262712 8 = true := by decide +kernel
/-- Rows 262720 to 262727. -/
theorem rows072 : run test 262720 8 = true := by decide +kernel
/-- Rows 262728 to 262735. -/
theorem rows073 : run test 262728 8 = true := by decide +kernel
/-- Rows 262736 to 262743. -/
theorem rows074 : run test 262736 8 = true := by decide +kernel
/-- Rows 262744 to 262751. -/
theorem rows075 : run test 262744 8 = true := by decide +kernel
/-- Rows 262752 to 262759. -/
theorem rows076 : run test 262752 8 = true := by decide +kernel
/-- Rows 262760 to 262767. -/
theorem rows077 : run test 262760 8 = true := by decide +kernel
/-- Rows 262768 to 262775. -/
theorem rows078 : run test 262768 8 = true := by decide +kernel
/-- Rows 262776 to 262783. -/
theorem rows079 : run test 262776 8 = true := by decide +kernel
/-- Rows 262784 to 262791. -/
theorem rows080 : run test 262784 8 = true := by decide +kernel
/-- Rows 262792 to 262799. -/
theorem rows081 : run test 262792 8 = true := by decide +kernel
/-- Rows 262800 to 262807. -/
theorem rows082 : run test 262800 8 = true := by decide +kernel
/-- Rows 262808 to 262815. -/
theorem rows083 : run test 262808 8 = true := by decide +kernel
/-- Rows 262816 to 262823. -/
theorem rows084 : run test 262816 8 = true := by decide +kernel
/-- Rows 262824 to 262831. -/
theorem rows085 : run test 262824 8 = true := by decide +kernel
/-- Rows 262832 to 262839. -/
theorem rows086 : run test 262832 8 = true := by decide +kernel
/-- Rows 262840 to 262847. -/
theorem rows087 : run test 262840 8 = true := by decide +kernel
/-- Rows 262848 to 262855. -/
theorem rows088 : run test 262848 8 = true := by decide +kernel
/-- Rows 262856 to 262863. -/
theorem rows089 : run test 262856 8 = true := by decide +kernel
/-- Rows 262864 to 262871. -/
theorem rows090 : run test 262864 8 = true := by decide +kernel
/-- Rows 262872 to 262879. -/
theorem rows091 : run test 262872 8 = true := by decide +kernel
/-- Rows 262880 to 262887. -/
theorem rows092 : run test 262880 8 = true := by decide +kernel
/-- Rows 262888 to 262895. -/
theorem rows093 : run test 262888 8 = true := by decide +kernel
/-- Rows 262896 to 262903. -/
theorem rows094 : run test 262896 8 = true := by decide +kernel
/-- Rows 262904 to 262911. -/
theorem rows095 : run test 262904 8 = true := by decide +kernel
/-- Rows 262912 to 262919. -/
theorem rows096 : run test 262912 8 = true := by decide +kernel
/-- Rows 262920 to 262927. -/
theorem rows097 : run test 262920 8 = true := by decide +kernel
/-- Rows 262928 to 262935. -/
theorem rows098 : run test 262928 8 = true := by decide +kernel
/-- Rows 262936 to 262943. -/
theorem rows099 : run test 262936 8 = true := by decide +kernel
/-- Rows 262944 to 262951. -/
theorem rows100 : run test 262944 8 = true := by decide +kernel
/-- Rows 262952 to 262959. -/
theorem rows101 : run test 262952 8 = true := by decide +kernel
/-- Rows 262960 to 262967. -/
theorem rows102 : run test 262960 8 = true := by decide +kernel
/-- Rows 262968 to 262975. -/
theorem rows103 : run test 262968 8 = true := by decide +kernel
/-- Rows 262976 to 262983. -/
theorem rows104 : run test 262976 8 = true := by decide +kernel
/-- Rows 262984 to 262991. -/
theorem rows105 : run test 262984 8 = true := by decide +kernel
/-- Rows 262992 to 262999. -/
theorem rows106 : run test 262992 8 = true := by decide +kernel
/-- Rows 263000 to 263007. -/
theorem rows107 : run test 263000 8 = true := by decide +kernel
/-- Rows 263008 to 263015. -/
theorem rows108 : run test 263008 8 = true := by decide +kernel
/-- Rows 263016 to 263023. -/
theorem rows109 : run test 263016 8 = true := by decide +kernel
/-- Rows 263024 to 263031. -/
theorem rows110 : run test 263024 8 = true := by decide +kernel
/-- Rows 263032 to 263039. -/
theorem rows111 : run test 263032 8 = true := by decide +kernel
/-- Rows 263040 to 263047. -/
theorem rows112 : run test 263040 8 = true := by decide +kernel
/-- Rows 263048 to 263055. -/
theorem rows113 : run test 263048 8 = true := by decide +kernel
/-- Rows 263056 to 263063. -/
theorem rows114 : run test 263056 8 = true := by decide +kernel
/-- Rows 263064 to 263071. -/
theorem rows115 : run test 263064 8 = true := by decide +kernel
/-- Rows 263072 to 263079. -/
theorem rows116 : run test 263072 8 = true := by decide +kernel
/-- Rows 263080 to 263087. -/
theorem rows117 : run test 263080 8 = true := by decide +kernel
/-- Rows 263088 to 263095. -/
theorem rows118 : run test 263088 8 = true := by decide +kernel
/-- Rows 263096 to 263103. -/
theorem rows119 : run test 263096 8 = true := by decide +kernel
/-- Rows 263104 to 263111. -/
theorem rows120 : run test 263104 8 = true := by decide +kernel
/-- Rows 263112 to 263119. -/
theorem rows121 : run test 263112 8 = true := by decide +kernel
/-- Rows 263120 to 263127. -/
theorem rows122 : run test 263120 8 = true := by decide +kernel
/-- Rows 263128 to 263135. -/
theorem rows123 : run test 263128 8 = true := by decide +kernel
/-- Rows 263136 to 263143. -/
theorem rows124 : run test 263136 8 = true := by decide +kernel
/-- Rows 263144 to 263151. -/
theorem rows125 : run test 263144 8 = true := by decide +kernel
/-- Rows 263152 to 263159. -/
theorem rows126 : run test 263152 8 = true := by decide +kernel
/-- Rows 263160 to 263167. -/
theorem rows127 : run test 263160 8 = true := by decide +kernel

/-- Rows 262144 to 262271 pass. -/
theorem upto0016 : Upto test 262144 128 :=
  Upto.nil (p := test) (a := 262144) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 262144 to 262399 pass. -/
theorem upto0032 : Upto test 262144 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 262144 to 262527 pass. -/
theorem upto0048 : Upto test 262144 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 262144 to 262655 pass. -/
theorem upto0064 : Upto test 262144 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 262144 to 262783 pass. -/
theorem upto0080 : Upto test 262144 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 262144 to 262911 pass. -/
theorem upto0096 : Upto test 262144 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 262144 to 263039 pass. -/
theorem upto0112 : Upto test 262144 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 262144 to 263167 pass. -/
theorem rows : Upto test 262144 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part256
