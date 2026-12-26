import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part162

/-! Rows 261120 to 262143 of the row test, window 255 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part255` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part255
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[618,619,814,959,960,1019,1020,1021,1022,1023],[255],[77,101,119,120,
    127,128],[8674,8675,8676,8677,8678,8679,8680,8682,8683,8684,8685,8686,8687,8688,8689,8690,8692,8693,8694,10782,
    10783,10784,10785,10786,10787,10788,10789,10790,10791,10792,10793,10794,10795,10796,10797,10798,10799,10800,12249,
    12250,12251,12252,12253,12254,12255,12258,12259,12260,12261,12262,12264,12265,12266,12673,12674,12675,12676,12677,
    12678,12679,12680,12681,12682,12683,12684,12685,12686,12687,12688,12689,12690,12691,12692,12693,12694,12695,12696,
    12697,12698,12699,12700,12701,12702],[77,101,119,127,128],[592,593,594,752,753,830,831],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 960 (.fork 814 (.fork 619 (.fork 618 (.one 618 Edges.chunk00618) (.one 619
    Edges.chunk00619)) (.one 814 Edges.chunk00814)) (.fork 959 (.one 959 Edges.chunk00959) (.one 960
    Edges.chunk00960))) (.fork 1021 (.fork 1020 (.fork 1019 (.one 1019 Edges.chunk01019) (.one 1020
    Edges.chunk01020)) (.one 1021 Edges.chunk01021)) (.fork 1022 (.one 1022 Edges.chunk01022) (.one 1023
    Edges.chunk01023))))
  gauge := ChunkTree.get (.one 255 Gauges.chunk00255)
  start := ChunkTree.get (.fork 119 (.fork 101 (.fork 77 (.one 77 OutputStarts.chunk00077) (.one 101
    OutputStarts.chunk00101)) (.one 119 OutputStarts.chunk00119)) (.fork 127 (.fork 120 (.one 120
    OutputStarts.chunk00120) (.one 127 OutputStarts.chunk00127)) (.one 128 OutputStarts.chunk00128)))
  out := ChunkTree.get (.fork 12252 (.fork 10783 (.fork 8685 (.fork 8679 (.fork 8676 (.fork 8675 (.fork 8674
    (.one 8674 Outputs.chunk08674) (.one 8675 Outputs.chunk08675)) (.one 8676 Outputs.chunk08676)) (.fork 8678
    (.fork 8677 (.one 8677 Outputs.chunk08677) (.one 8678 Outputs.chunk08678)) (.one 8679 Outputs.chunk08679)))
    (.fork 8683 (.fork 8682 (.fork 8680 (.one 8680 Outputs.chunk08680) (.one 8682 Outputs.chunk08682)) (.one 8683
    Outputs.chunk08683)) (.fork 8684 (.one 8684 Outputs.chunk08684) (.one 8685 Outputs.chunk08685)))) (.fork 8690
    (.fork 8688 (.fork 8687 (.fork 8686 (.one 8686 Outputs.chunk08686) (.one 8687 Outputs.chunk08687)) (.one 8688
    Outputs.chunk08688)) (.fork 8689 (.one 8689 Outputs.chunk08689) (.one 8690 Outputs.chunk08690))) (.fork 8694
    (.fork 8693 (.fork 8692 (.one 8692 Outputs.chunk08692) (.one 8693 Outputs.chunk08693)) (.one 8694
    Outputs.chunk08694)) (.fork 10782 (.one 10782 Outputs.chunk10782) (.one 10783 Outputs.chunk10783)))))
    (.fork 10794 (.fork 10789 (.fork 10786 (.fork 10785 (.fork 10784 (.one 10784 Outputs.chunk10784) (.one 10785
    Outputs.chunk10785)) (.one 10786 Outputs.chunk10786)) (.fork 10788 (.fork 10787 (.one 10787 Outputs.chunk10787)
    (.one 10788 Outputs.chunk10788)) (.one 10789 Outputs.chunk10789))) (.fork 10792 (.fork 10791 (.fork 10790
    (.one 10790 Outputs.chunk10790) (.one 10791 Outputs.chunk10791)) (.one 10792 Outputs.chunk10792)) (.fork 10793
    (.one 10793 Outputs.chunk10793) (.one 10794 Outputs.chunk10794)))) (.fork 10799 (.fork 10797 (.fork 10796
    (.fork 10795 (.one 10795 Outputs.chunk10795) (.one 10796 Outputs.chunk10796)) (.one 10797 Outputs.chunk10797))
    (.fork 10798 (.one 10798 Outputs.chunk10798) (.one 10799 Outputs.chunk10799))) (.fork 12250 (.fork 12249
    (.fork 10800 (.one 10800 Outputs.chunk10800) (.one 12249 Outputs.chunk12249)) (.one 12250 Outputs.chunk12250))
    (.fork 12251 (.one 12251 Outputs.chunk12251) (.one 12252 Outputs.chunk12252)))))) (.fork 12682 (.fork 12266
    (.fork 12260 (.fork 12255 (.fork 12254 (.fork 12253 (.one 12253 Outputs.chunk12253) (.one 12254
    Outputs.chunk12254)) (.one 12255 Outputs.chunk12255)) (.fork 12259 (.fork 12258 (.one 12258 Outputs.chunk12258)
    (.one 12259 Outputs.chunk12259)) (.one 12260 Outputs.chunk12260))) (.fork 12264 (.fork 12262 (.fork 12261
    (.one 12261 Outputs.chunk12261) (.one 12262 Outputs.chunk12262)) (.one 12264 Outputs.chunk12264)) (.fork 12265
    (.one 12265 Outputs.chunk12265) (.one 12266 Outputs.chunk12266)))) (.fork 12677 (.fork 12675 (.fork 12674
    (.fork 12673 (.one 12673 Outputs.chunk12673) (.one 12674 Outputs.chunk12674)) (.one 12675 Outputs.chunk12675))
    (.fork 12676 (.one 12676 Outputs.chunk12676) (.one 12677 Outputs.chunk12677))) (.fork 12680 (.fork 12679
    (.fork 12678 (.one 12678 Outputs.chunk12678) (.one 12679 Outputs.chunk12679)) (.one 12680 Outputs.chunk12680))
    (.fork 12681 (.one 12681 Outputs.chunk12681) (.one 12682 Outputs.chunk12682))))) (.fork 12692 (.fork 12687
    (.fork 12685 (.fork 12684 (.fork 12683 (.one 12683 Outputs.chunk12683) (.one 12684 Outputs.chunk12684))
    (.one 12685 Outputs.chunk12685)) (.fork 12686 (.one 12686 Outputs.chunk12686) (.one 12687 Outputs.chunk12687)))
    (.fork 12690 (.fork 12689 (.fork 12688 (.one 12688 Outputs.chunk12688) (.one 12689 Outputs.chunk12689))
    (.one 12690 Outputs.chunk12690)) (.fork 12691 (.one 12691 Outputs.chunk12691) (.one 12692 Outputs.chunk12692))))
    (.fork 12697 (.fork 12695 (.fork 12694 (.fork 12693 (.one 12693 Outputs.chunk12693) (.one 12694
    Outputs.chunk12694)) (.one 12695 Outputs.chunk12695)) (.fork 12696 (.one 12696 Outputs.chunk12696) (.one 12697
    Outputs.chunk12697))) (.fork 12700 (.fork 12699 (.fork 12698 (.one 12698 Outputs.chunk12698) (.one 12699
    Outputs.chunk12699)) (.one 12700 Outputs.chunk12700)) (.fork 12701 (.one 12701 Outputs.chunk12701) (.one 12702
    Outputs.chunk12702)))))))
  cstart := ChunkTree.get (.fork 119 (.fork 101 (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 101
    CopyStarts.chunk00101)) (.one 119 CopyStarts.chunk00119)) (.fork 127 (.one 127 CopyStarts.chunk00127) (.one 128
    CopyStarts.chunk00128)))
  copy := ChunkTree.get (.fork 752 (.fork 593 (.fork 592 (.one 592 Copies.chunk00592) (.one 593 Copies.chunk00593))
    (.fork 594 (.one 594 Copies.chunk00594) (.one 752 Copies.chunk00752))) (.fork 830 (.fork 753 (.one 753
    Copies.chunk00753) (.one 830 Copies.chunk00830)) (.one 831 Copies.chunk00831)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 261120 to 261127. -/
theorem rows000 : run test 261120 8 = true := by decide +kernel
/-- Rows 261128 to 261135. -/
theorem rows001 : run test 261128 8 = true := by decide +kernel
/-- Rows 261136 to 261143. -/
theorem rows002 : run test 261136 8 = true := by decide +kernel
/-- Rows 261144 to 261151. -/
theorem rows003 : run test 261144 8 = true := by decide +kernel
/-- Rows 261152 to 261159. -/
theorem rows004 : run test 261152 8 = true := by decide +kernel
/-- Rows 261160 to 261167. -/
theorem rows005 : run test 261160 8 = true := by decide +kernel
/-- Rows 261168 to 261175. -/
theorem rows006 : run test 261168 8 = true := by decide +kernel
/-- Rows 261176 to 261183. -/
theorem rows007 : run test 261176 8 = true := by decide +kernel
/-- Rows 261184 to 261191. -/
theorem rows008 : run test 261184 8 = true := by decide +kernel
/-- Rows 261192 to 261199. -/
theorem rows009 : run test 261192 8 = true := by decide +kernel
/-- Rows 261200 to 261207. -/
theorem rows010 : run test 261200 8 = true := by decide +kernel
/-- Rows 261208 to 261215. -/
theorem rows011 : run test 261208 8 = true := by decide +kernel
/-- Rows 261216 to 261223. -/
theorem rows012 : run test 261216 8 = true := by decide +kernel
/-- Rows 261224 to 261231. -/
theorem rows013 : run test 261224 8 = true := by decide +kernel
/-- Rows 261232 to 261239. -/
theorem rows014 : run test 261232 8 = true := by decide +kernel
/-- Rows 261240 to 261247. -/
theorem rows015 : run test 261240 8 = true := by decide +kernel
/-- Rows 261248 to 261255. -/
theorem rows016 : run test 261248 8 = true := by decide +kernel
/-- Rows 261256 to 261263. -/
theorem rows017 : run test 261256 8 = true := by decide +kernel
/-- Rows 261264 to 261271. -/
theorem rows018 : run test 261264 8 = true := by decide +kernel
/-- Rows 261272 to 261279. -/
theorem rows019 : run test 261272 8 = true := by decide +kernel
/-- Rows 261280 to 261287. -/
theorem rows020 : run test 261280 8 = true := by decide +kernel
/-- Rows 261288 to 261295. -/
theorem rows021 : run test 261288 8 = true := by decide +kernel
/-- Rows 261296 to 261303. -/
theorem rows022 : run test 261296 8 = true := by decide +kernel
/-- Rows 261304 to 261311. -/
theorem rows023 : run test 261304 8 = true := by decide +kernel
/-- Rows 261312 to 261319. -/
theorem rows024 : run test 261312 8 = true := by decide +kernel
/-- Rows 261320 to 261327. -/
theorem rows025 : run test 261320 8 = true := by decide +kernel
/-- Rows 261328 to 261335. -/
theorem rows026 : run test 261328 8 = true := by decide +kernel
/-- Rows 261336 to 261343. -/
theorem rows027 : run test 261336 8 = true := by decide +kernel
/-- Rows 261344 to 261351. -/
theorem rows028 : run test 261344 8 = true := by decide +kernel
/-- Rows 261352 to 261359. -/
theorem rows029 : run test 261352 8 = true := by decide +kernel
/-- Rows 261360 to 261367. -/
theorem rows030 : run test 261360 8 = true := by decide +kernel
/-- Rows 261368 to 261375. -/
theorem rows031 : run test 261368 8 = true := by decide +kernel
/-- Rows 261376 to 261383. -/
theorem rows032 : run test 261376 8 = true := by decide +kernel
/-- Rows 261384 to 261391. -/
theorem rows033 : run test 261384 8 = true := by decide +kernel
/-- Rows 261392 to 261399. -/
theorem rows034 : run test 261392 8 = true := by decide +kernel
/-- Rows 261400 to 261407. -/
theorem rows035 : run test 261400 8 = true := by decide +kernel
/-- Rows 261408 to 261415. -/
theorem rows036 : run test 261408 8 = true := by decide +kernel
/-- Rows 261416 to 261423. -/
theorem rows037 : run test 261416 8 = true := by decide +kernel
/-- Rows 261424 to 261431. -/
theorem rows038 : run test 261424 8 = true := by decide +kernel
/-- Rows 261432 to 261439. -/
theorem rows039 : run test 261432 8 = true := by decide +kernel
/-- Rows 261440 to 261447. -/
theorem rows040 : run test 261440 8 = true := by decide +kernel
/-- Rows 261448 to 261455. -/
theorem rows041 : run test 261448 8 = true := by decide +kernel
/-- Rows 261456 to 261463. -/
theorem rows042 : run test 261456 8 = true := by decide +kernel
/-- Rows 261464 to 261471. -/
theorem rows043 : run test 261464 8 = true := by decide +kernel
/-- Rows 261472 to 261479. -/
theorem rows044 : run test 261472 8 = true := by decide +kernel
/-- Rows 261480 to 261487. -/
theorem rows045 : run test 261480 8 = true := by decide +kernel
/-- Rows 261488 to 261495. -/
theorem rows046 : run test 261488 8 = true := by decide +kernel
/-- Rows 261496 to 261503. -/
theorem rows047 : run test 261496 8 = true := by decide +kernel
/-- Rows 261504 to 261511. -/
theorem rows048 : run test 261504 8 = true := by decide +kernel
/-- Rows 261512 to 261519. -/
theorem rows049 : run test 261512 8 = true := by decide +kernel
/-- Rows 261520 to 261527. -/
theorem rows050 : run test 261520 8 = true := by decide +kernel
/-- Rows 261528 to 261535. -/
theorem rows051 : run test 261528 8 = true := by decide +kernel
/-- Rows 261536 to 261543. -/
theorem rows052 : run test 261536 8 = true := by decide +kernel
/-- Rows 261544 to 261551. -/
theorem rows053 : run test 261544 8 = true := by decide +kernel
/-- Rows 261552 to 261559. -/
theorem rows054 : run test 261552 8 = true := by decide +kernel
/-- Rows 261560 to 261567. -/
theorem rows055 : run test 261560 8 = true := by decide +kernel
/-- Rows 261568 to 261575. -/
theorem rows056 : run test 261568 8 = true := by decide +kernel
/-- Rows 261576 to 261583. -/
theorem rows057 : run test 261576 8 = true := by decide +kernel
/-- Rows 261584 to 261591. -/
theorem rows058 : run test 261584 8 = true := by decide +kernel
/-- Rows 261592 to 261599. -/
theorem rows059 : run test 261592 8 = true := by decide +kernel
/-- Rows 261600 to 261607. -/
theorem rows060 : run test 261600 8 = true := by decide +kernel
/-- Rows 261608 to 261615. -/
theorem rows061 : run test 261608 8 = true := by decide +kernel
/-- Rows 261616 to 261623. -/
theorem rows062 : run test 261616 8 = true := by decide +kernel
/-- Rows 261624 to 261631. -/
theorem rows063 : run test 261624 8 = true := by decide +kernel
/-- Rows 261632 to 261639. -/
theorem rows064 : run test 261632 8 = true := by decide +kernel
/-- Rows 261640 to 261647. -/
theorem rows065 : run test 261640 8 = true := by decide +kernel
/-- Rows 261648 to 261655. -/
theorem rows066 : run test 261648 8 = true := by decide +kernel
/-- Rows 261656 to 261663. -/
theorem rows067 : run test 261656 8 = true := by decide +kernel
/-- Rows 261664 to 261671. -/
theorem rows068 : run test 261664 8 = true := by decide +kernel
/-- Rows 261672 to 261679. -/
theorem rows069 : run test 261672 8 = true := by decide +kernel
/-- Rows 261680 to 261687. -/
theorem rows070 : run test 261680 8 = true := by decide +kernel
/-- Rows 261688 to 261695. -/
theorem rows071 : run test 261688 8 = true := by decide +kernel
/-- Rows 261696 to 261703. -/
theorem rows072 : run test 261696 8 = true := by decide +kernel
/-- Rows 261704 to 261711. -/
theorem rows073 : run test 261704 8 = true := by decide +kernel
/-- Rows 261712 to 261719. -/
theorem rows074 : run test 261712 8 = true := by decide +kernel
/-- Rows 261720 to 261727. -/
theorem rows075 : run test 261720 8 = true := by decide +kernel
/-- Rows 261728 to 261735. -/
theorem rows076 : run test 261728 8 = true := by decide +kernel
/-- Rows 261736 to 261743. -/
theorem rows077 : run test 261736 8 = true := by decide +kernel
/-- Rows 261744 to 261751. -/
theorem rows078 : run test 261744 8 = true := by decide +kernel
/-- Rows 261752 to 261759. -/
theorem rows079 : run test 261752 8 = true := by decide +kernel
/-- Rows 261760 to 261767. -/
theorem rows080 : run test 261760 8 = true := by decide +kernel
/-- Rows 261768 to 261775. -/
theorem rows081 : run test 261768 8 = true := by decide +kernel
/-- Rows 261776 to 261783. -/
theorem rows082 : run test 261776 8 = true := by decide +kernel
/-- Rows 261784 to 261791. -/
theorem rows083 : run test 261784 8 = true := by decide +kernel
/-- Rows 261792 to 261799. -/
theorem rows084 : run test 261792 8 = true := by decide +kernel
/-- Rows 261800 to 261807. -/
theorem rows085 : run test 261800 8 = true := by decide +kernel
/-- Rows 261808 to 261815. -/
theorem rows086 : run test 261808 8 = true := by decide +kernel
/-- Rows 261816 to 261823. -/
theorem rows087 : run test 261816 8 = true := by decide +kernel
/-- Rows 261824 to 261831. -/
theorem rows088 : run test 261824 8 = true := by decide +kernel
/-- Rows 261832 to 261839. -/
theorem rows089 : run test 261832 8 = true := by decide +kernel
/-- Rows 261840 to 261847. -/
theorem rows090 : run test 261840 8 = true := by decide +kernel
/-- Rows 261848 to 261855. -/
theorem rows091 : run test 261848 8 = true := by decide +kernel
/-- Rows 261856 to 261863. -/
theorem rows092 : run test 261856 8 = true := by decide +kernel
/-- Rows 261864 to 261871. -/
theorem rows093 : run test 261864 8 = true := by decide +kernel
/-- Rows 261872 to 261879. -/
theorem rows094 : run test 261872 8 = true := by decide +kernel
/-- Rows 261880 to 261887. -/
theorem rows095 : run test 261880 8 = true := by decide +kernel
/-- Rows 261888 to 261895. -/
theorem rows096 : run test 261888 8 = true := by decide +kernel
/-- Rows 261896 to 261903. -/
theorem rows097 : run test 261896 8 = true := by decide +kernel
/-- Rows 261904 to 261911. -/
theorem rows098 : run test 261904 8 = true := by decide +kernel
/-- Rows 261912 to 261919. -/
theorem rows099 : run test 261912 8 = true := by decide +kernel
/-- Rows 261920 to 261927. -/
theorem rows100 : run test 261920 8 = true := by decide +kernel
/-- Rows 261928 to 261935. -/
theorem rows101 : run test 261928 8 = true := by decide +kernel
/-- Rows 261936 to 261943. -/
theorem rows102 : run test 261936 8 = true := by decide +kernel
/-- Rows 261944 to 261951. -/
theorem rows103 : run test 261944 8 = true := by decide +kernel
/-- Rows 261952 to 261959. -/
theorem rows104 : run test 261952 8 = true := by decide +kernel
/-- Rows 261960 to 261967. -/
theorem rows105 : run test 261960 8 = true := by decide +kernel
/-- Rows 261968 to 261975. -/
theorem rows106 : run test 261968 8 = true := by decide +kernel
/-- Rows 261976 to 261983. -/
theorem rows107 : run test 261976 8 = true := by decide +kernel
/-- Rows 261984 to 261991. -/
theorem rows108 : run test 261984 8 = true := by decide +kernel
/-- Rows 261992 to 261999. -/
theorem rows109 : run test 261992 8 = true := by decide +kernel
/-- Rows 262000 to 262007. -/
theorem rows110 : run test 262000 8 = true := by decide +kernel
/-- Rows 262008 to 262015. -/
theorem rows111 : run test 262008 8 = true := by decide +kernel
/-- Rows 262016 to 262023. -/
theorem rows112 : run test 262016 8 = true := by decide +kernel
/-- Rows 262024 to 262031. -/
theorem rows113 : run test 262024 8 = true := by decide +kernel
/-- Rows 262032 to 262039. -/
theorem rows114 : run test 262032 8 = true := by decide +kernel
/-- Rows 262040 to 262047. -/
theorem rows115 : run test 262040 8 = true := by decide +kernel
/-- Rows 262048 to 262055. -/
theorem rows116 : run test 262048 8 = true := by decide +kernel
/-- Rows 262056 to 262063. -/
theorem rows117 : run test 262056 8 = true := by decide +kernel
/-- Rows 262064 to 262071. -/
theorem rows118 : run test 262064 8 = true := by decide +kernel
/-- Rows 262072 to 262079. -/
theorem rows119 : run test 262072 8 = true := by decide +kernel
/-- Rows 262080 to 262087. -/
theorem rows120 : run test 262080 8 = true := by decide +kernel
/-- Rows 262088 to 262095. -/
theorem rows121 : run test 262088 8 = true := by decide +kernel
/-- Rows 262096 to 262103. -/
theorem rows122 : run test 262096 8 = true := by decide +kernel
/-- Rows 262104 to 262111. -/
theorem rows123 : run test 262104 8 = true := by decide +kernel
/-- Rows 262112 to 262119. -/
theorem rows124 : run test 262112 8 = true := by decide +kernel
/-- Rows 262120 to 262127. -/
theorem rows125 : run test 262120 8 = true := by decide +kernel
/-- Rows 262128 to 262135. -/
theorem rows126 : run test 262128 8 = true := by decide +kernel
/-- Rows 262136 to 262143. -/
theorem rows127 : run test 262136 8 = true := by decide +kernel

/-- Rows 261120 to 261247 pass. -/
theorem upto0016 : Upto test 261120 128 :=
  Upto.nil (p := test) (a := 261120) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 261120 to 261375 pass. -/
theorem upto0032 : Upto test 261120 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 261120 to 261503 pass. -/
theorem upto0048 : Upto test 261120 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 261120 to 261631 pass. -/
theorem upto0064 : Upto test 261120 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 261120 to 261759 pass. -/
theorem upto0080 : Upto test 261120 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 261120 to 261887 pass. -/
theorem upto0096 : Upto test 261120 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 261120 to 262015 pass. -/
theorem upto0112 : Upto test 261120 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 261120 to 262143 pass. -/
theorem rows : Upto test 261120 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part255
