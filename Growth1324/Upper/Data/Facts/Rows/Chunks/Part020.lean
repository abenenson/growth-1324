import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part029

/-! Rows 20480 to 21503 of the row test, window 20 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part020` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part020
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,5,21,22,26,27,29,30,79,80,81,82,83],[20],[0,2,3,9,10],[159,160,161,
    162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,702,703,704,705,706,707,708,709,710,711,712,713,
    714,715,716,717,718,719,720,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,956,963,2269,2270,
    2271,2272,2273,2274,2275,2276,2277,2278,2279,2280,2281,2282,2283,2284,2285],[10],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 29 (.fork 22 (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5 Edges.chunk00005))
    (.fork 21 (.one 21 Edges.chunk00021) (.one 22 Edges.chunk00022))) (.fork 27 (.fork 26 (.one 26 Edges.chunk00026)
    (.one 27 Edges.chunk00027)) (.one 29 Edges.chunk00029))) (.fork 80 (.fork 79 (.fork 30 (.one 30 Edges.chunk00030)
    (.one 79 Edges.chunk00079)) (.one 80 Edges.chunk00080)) (.fork 82 (.fork 81 (.one 81 Edges.chunk00081) (.one 82
    Edges.chunk00082)) (.one 83 Edges.chunk00083))))
  gauge := ChunkTree.get (.one 20 Gauges.chunk00020)
  start := ChunkTree.get (.fork 3 (.fork 2 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 2
    OutputStarts.chunk00002)) (.one 3 OutputStarts.chunk00003)) (.fork 9 (.one 9 OutputStarts.chunk00009) (.one 10
    OutputStarts.chunk00010)))
  out := ChunkTree.get (.fork 719 (.fork 177 (.fork 168 (.fork 163 (.fork 161 (.fork 160 (.fork 159 (.one 159
    Outputs.chunk00159) (.one 160 Outputs.chunk00160)) (.one 161 Outputs.chunk00161)) (.fork 162 (.one 162
    Outputs.chunk00162) (.one 163 Outputs.chunk00163))) (.fork 166 (.fork 165 (.fork 164 (.one 164
    Outputs.chunk00164) (.one 165 Outputs.chunk00165)) (.one 166 Outputs.chunk00166)) (.fork 167 (.one 167
    Outputs.chunk00167) (.one 168 Outputs.chunk00168)))) (.fork 173 (.fork 171 (.fork 170 (.fork 169 (.one 169
    Outputs.chunk00169) (.one 170 Outputs.chunk00170)) (.one 171 Outputs.chunk00171)) (.fork 172 (.one 172
    Outputs.chunk00172) (.one 173 Outputs.chunk00173))) (.fork 175 (.fork 174 (.one 174 Outputs.chunk00174) (.one 175
    Outputs.chunk00175)) (.fork 176 (.one 176 Outputs.chunk00176) (.one 177 Outputs.chunk00177))))) (.fork 710
    (.fork 706 (.fork 704 (.fork 703 (.fork 702 (.one 702 Outputs.chunk00702) (.one 703 Outputs.chunk00703))
    (.one 704 Outputs.chunk00704)) (.fork 705 (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)))
    (.fork 708 (.fork 707 (.one 707 Outputs.chunk00707) (.one 708 Outputs.chunk00708)) (.fork 709 (.one 709
    Outputs.chunk00709) (.one 710 Outputs.chunk00710)))) (.fork 715 (.fork 713 (.fork 712 (.fork 711 (.one 711
    Outputs.chunk00711) (.one 712 Outputs.chunk00712)) (.one 713 Outputs.chunk00713)) (.fork 714 (.one 714
    Outputs.chunk00714) (.one 715 Outputs.chunk00715))) (.fork 717 (.fork 716 (.one 716 Outputs.chunk00716) (.one 717
    Outputs.chunk00717)) (.fork 718 (.one 718 Outputs.chunk00718) (.one 719 Outputs.chunk00719)))))) (.fork 956
    (.fork 857 (.fork 852 (.fork 850 (.fork 849 (.fork 720 (.one 720 Outputs.chunk00720) (.one 849
    Outputs.chunk00849)) (.one 850 Outputs.chunk00850)) (.fork 851 (.one 851 Outputs.chunk00851) (.one 852
    Outputs.chunk00852))) (.fork 855 (.fork 854 (.fork 853 (.one 853 Outputs.chunk00853) (.one 854
    Outputs.chunk00854)) (.one 855 Outputs.chunk00855)) (.fork 856 (.one 856 Outputs.chunk00856) (.one 857
    Outputs.chunk00857)))) (.fork 862 (.fork 860 (.fork 859 (.fork 858 (.one 858 Outputs.chunk00858) (.one 859
    Outputs.chunk00859)) (.one 860 Outputs.chunk00860)) (.fork 861 (.one 861 Outputs.chunk00861) (.one 862
    Outputs.chunk00862))) (.fork 864 (.fork 863 (.one 863 Outputs.chunk00863) (.one 864 Outputs.chunk00864))
    (.fork 865 (.one 865 Outputs.chunk00865) (.one 956 Outputs.chunk00956))))) (.fork 2276 (.fork 2272 (.fork 2270
    (.fork 2269 (.fork 963 (.one 963 Outputs.chunk00963) (.one 2269 Outputs.chunk02269)) (.one 2270
    Outputs.chunk02270)) (.fork 2271 (.one 2271 Outputs.chunk02271) (.one 2272 Outputs.chunk02272))) (.fork 2274
    (.fork 2273 (.one 2273 Outputs.chunk02273) (.one 2274 Outputs.chunk02274)) (.fork 2275 (.one 2275
    Outputs.chunk02275) (.one 2276 Outputs.chunk02276)))) (.fork 2281 (.fork 2279 (.fork 2278 (.fork 2277 (.one 2277
    Outputs.chunk02277) (.one 2278 Outputs.chunk02278)) (.one 2279 Outputs.chunk02279)) (.fork 2280 (.one 2280
    Outputs.chunk02280) (.one 2281 Outputs.chunk02281))) (.fork 2283 (.fork 2282 (.one 2282 Outputs.chunk02282)
    (.one 2283 Outputs.chunk02283)) (.fork 2284 (.one 2284 Outputs.chunk02284) (.one 2285 Outputs.chunk02285)))))))
  cstart := ChunkTree.get (.one 10 CopyStarts.chunk00010)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 20480 to 20487. -/
theorem rows000 : run test 20480 8 = true := by decide +kernel
/-- Rows 20488 to 20495. -/
theorem rows001 : run test 20488 8 = true := by decide +kernel
/-- Rows 20496 to 20503. -/
theorem rows002 : run test 20496 8 = true := by decide +kernel
/-- Rows 20504 to 20511. -/
theorem rows003 : run test 20504 8 = true := by decide +kernel
/-- Rows 20512 to 20519. -/
theorem rows004 : run test 20512 8 = true := by decide +kernel
/-- Rows 20520 to 20527. -/
theorem rows005 : run test 20520 8 = true := by decide +kernel
/-- Rows 20528 to 20535. -/
theorem rows006 : run test 20528 8 = true := by decide +kernel
/-- Rows 20536 to 20543. -/
theorem rows007 : run test 20536 8 = true := by decide +kernel
/-- Rows 20544 to 20551. -/
theorem rows008 : run test 20544 8 = true := by decide +kernel
/-- Rows 20552 to 20559. -/
theorem rows009 : run test 20552 8 = true := by decide +kernel
/-- Rows 20560 to 20567. -/
theorem rows010 : run test 20560 8 = true := by decide +kernel
/-- Rows 20568 to 20575. -/
theorem rows011 : run test 20568 8 = true := by decide +kernel
/-- Rows 20576 to 20583. -/
theorem rows012 : run test 20576 8 = true := by decide +kernel
/-- Rows 20584 to 20591. -/
theorem rows013 : run test 20584 8 = true := by decide +kernel
/-- Rows 20592 to 20599. -/
theorem rows014 : run test 20592 8 = true := by decide +kernel
/-- Rows 20600 to 20607. -/
theorem rows015 : run test 20600 8 = true := by decide +kernel
/-- Rows 20608 to 20615. -/
theorem rows016 : run test 20608 8 = true := by decide +kernel
/-- Rows 20616 to 20623. -/
theorem rows017 : run test 20616 8 = true := by decide +kernel
/-- Rows 20624 to 20631. -/
theorem rows018 : run test 20624 8 = true := by decide +kernel
/-- Rows 20632 to 20639. -/
theorem rows019 : run test 20632 8 = true := by decide +kernel
/-- Rows 20640 to 20647. -/
theorem rows020 : run test 20640 8 = true := by decide +kernel
/-- Rows 20648 to 20655. -/
theorem rows021 : run test 20648 8 = true := by decide +kernel
/-- Rows 20656 to 20663. -/
theorem rows022 : run test 20656 8 = true := by decide +kernel
/-- Rows 20664 to 20671. -/
theorem rows023 : run test 20664 8 = true := by decide +kernel
/-- Rows 20672 to 20679. -/
theorem rows024 : run test 20672 8 = true := by decide +kernel
/-- Rows 20680 to 20687. -/
theorem rows025 : run test 20680 8 = true := by decide +kernel
/-- Rows 20688 to 20695. -/
theorem rows026 : run test 20688 8 = true := by decide +kernel
/-- Rows 20696 to 20703. -/
theorem rows027 : run test 20696 8 = true := by decide +kernel
/-- Rows 20704 to 20711. -/
theorem rows028 : run test 20704 8 = true := by decide +kernel
/-- Rows 20712 to 20719. -/
theorem rows029 : run test 20712 8 = true := by decide +kernel
/-- Rows 20720 to 20727. -/
theorem rows030 : run test 20720 8 = true := by decide +kernel
/-- Rows 20728 to 20735. -/
theorem rows031 : run test 20728 8 = true := by decide +kernel
/-- Rows 20736 to 20743. -/
theorem rows032 : run test 20736 8 = true := by decide +kernel
/-- Rows 20744 to 20751. -/
theorem rows033 : run test 20744 8 = true := by decide +kernel
/-- Rows 20752 to 20759. -/
theorem rows034 : run test 20752 8 = true := by decide +kernel
/-- Rows 20760 to 20767. -/
theorem rows035 : run test 20760 8 = true := by decide +kernel
/-- Rows 20768 to 20775. -/
theorem rows036 : run test 20768 8 = true := by decide +kernel
/-- Rows 20776 to 20783. -/
theorem rows037 : run test 20776 8 = true := by decide +kernel
/-- Rows 20784 to 20791. -/
theorem rows038 : run test 20784 8 = true := by decide +kernel
/-- Rows 20792 to 20799. -/
theorem rows039 : run test 20792 8 = true := by decide +kernel
/-- Rows 20800 to 20807. -/
theorem rows040 : run test 20800 8 = true := by decide +kernel
/-- Rows 20808 to 20815. -/
theorem rows041 : run test 20808 8 = true := by decide +kernel
/-- Rows 20816 to 20823. -/
theorem rows042 : run test 20816 8 = true := by decide +kernel
/-- Rows 20824 to 20831. -/
theorem rows043 : run test 20824 8 = true := by decide +kernel
/-- Rows 20832 to 20839. -/
theorem rows044 : run test 20832 8 = true := by decide +kernel
/-- Rows 20840 to 20847. -/
theorem rows045 : run test 20840 8 = true := by decide +kernel
/-- Rows 20848 to 20855. -/
theorem rows046 : run test 20848 8 = true := by decide +kernel
/-- Rows 20856 to 20863. -/
theorem rows047 : run test 20856 8 = true := by decide +kernel
/-- Rows 20864 to 20871. -/
theorem rows048 : run test 20864 8 = true := by decide +kernel
/-- Rows 20872 to 20879. -/
theorem rows049 : run test 20872 8 = true := by decide +kernel
/-- Rows 20880 to 20887. -/
theorem rows050 : run test 20880 8 = true := by decide +kernel
/-- Rows 20888 to 20895. -/
theorem rows051 : run test 20888 8 = true := by decide +kernel
/-- Rows 20896 to 20903. -/
theorem rows052 : run test 20896 8 = true := by decide +kernel
/-- Rows 20904 to 20911. -/
theorem rows053 : run test 20904 8 = true := by decide +kernel
/-- Rows 20912 to 20919. -/
theorem rows054 : run test 20912 8 = true := by decide +kernel
/-- Rows 20920 to 20927. -/
theorem rows055 : run test 20920 8 = true := by decide +kernel
/-- Rows 20928 to 20935. -/
theorem rows056 : run test 20928 8 = true := by decide +kernel
/-- Rows 20936 to 20943. -/
theorem rows057 : run test 20936 8 = true := by decide +kernel
/-- Rows 20944 to 20951. -/
theorem rows058 : run test 20944 8 = true := by decide +kernel
/-- Rows 20952 to 20959. -/
theorem rows059 : run test 20952 8 = true := by decide +kernel
/-- Rows 20960 to 20967. -/
theorem rows060 : run test 20960 8 = true := by decide +kernel
/-- Rows 20968 to 20975. -/
theorem rows061 : run test 20968 8 = true := by decide +kernel
/-- Rows 20976 to 20983. -/
theorem rows062 : run test 20976 8 = true := by decide +kernel
/-- Rows 20984 to 20991. -/
theorem rows063 : run test 20984 8 = true := by decide +kernel
/-- Rows 20992 to 20999. -/
theorem rows064 : run test 20992 8 = true := by decide +kernel
/-- Rows 21000 to 21007. -/
theorem rows065 : run test 21000 8 = true := by decide +kernel
/-- Rows 21008 to 21015. -/
theorem rows066 : run test 21008 8 = true := by decide +kernel
/-- Rows 21016 to 21023. -/
theorem rows067 : run test 21016 8 = true := by decide +kernel
/-- Rows 21024 to 21031. -/
theorem rows068 : run test 21024 8 = true := by decide +kernel
/-- Rows 21032 to 21039. -/
theorem rows069 : run test 21032 8 = true := by decide +kernel
/-- Rows 21040 to 21047. -/
theorem rows070 : run test 21040 8 = true := by decide +kernel
/-- Rows 21048 to 21055. -/
theorem rows071 : run test 21048 8 = true := by decide +kernel
/-- Rows 21056 to 21063. -/
theorem rows072 : run test 21056 8 = true := by decide +kernel
/-- Rows 21064 to 21071. -/
theorem rows073 : run test 21064 8 = true := by decide +kernel
/-- Rows 21072 to 21079. -/
theorem rows074 : run test 21072 8 = true := by decide +kernel
/-- Rows 21080 to 21087. -/
theorem rows075 : run test 21080 8 = true := by decide +kernel
/-- Rows 21088 to 21095. -/
theorem rows076 : run test 21088 8 = true := by decide +kernel
/-- Rows 21096 to 21103. -/
theorem rows077 : run test 21096 8 = true := by decide +kernel
/-- Rows 21104 to 21111. -/
theorem rows078 : run test 21104 8 = true := by decide +kernel
/-- Rows 21112 to 21119. -/
theorem rows079 : run test 21112 8 = true := by decide +kernel
/-- Rows 21120 to 21127. -/
theorem rows080 : run test 21120 8 = true := by decide +kernel
/-- Rows 21128 to 21135. -/
theorem rows081 : run test 21128 8 = true := by decide +kernel
/-- Rows 21136 to 21143. -/
theorem rows082 : run test 21136 8 = true := by decide +kernel
/-- Rows 21144 to 21151. -/
theorem rows083 : run test 21144 8 = true := by decide +kernel
/-- Rows 21152 to 21159. -/
theorem rows084 : run test 21152 8 = true := by decide +kernel
/-- Rows 21160 to 21167. -/
theorem rows085 : run test 21160 8 = true := by decide +kernel
/-- Rows 21168 to 21175. -/
theorem rows086 : run test 21168 8 = true := by decide +kernel
/-- Rows 21176 to 21183. -/
theorem rows087 : run test 21176 8 = true := by decide +kernel
/-- Rows 21184 to 21191. -/
theorem rows088 : run test 21184 8 = true := by decide +kernel
/-- Rows 21192 to 21199. -/
theorem rows089 : run test 21192 8 = true := by decide +kernel
/-- Rows 21200 to 21207. -/
theorem rows090 : run test 21200 8 = true := by decide +kernel
/-- Rows 21208 to 21215. -/
theorem rows091 : run test 21208 8 = true := by decide +kernel
/-- Rows 21216 to 21223. -/
theorem rows092 : run test 21216 8 = true := by decide +kernel
/-- Rows 21224 to 21231. -/
theorem rows093 : run test 21224 8 = true := by decide +kernel
/-- Rows 21232 to 21239. -/
theorem rows094 : run test 21232 8 = true := by decide +kernel
/-- Rows 21240 to 21247. -/
theorem rows095 : run test 21240 8 = true := by decide +kernel
/-- Rows 21248 to 21255. -/
theorem rows096 : run test 21248 8 = true := by decide +kernel
/-- Rows 21256 to 21263. -/
theorem rows097 : run test 21256 8 = true := by decide +kernel
/-- Rows 21264 to 21271. -/
theorem rows098 : run test 21264 8 = true := by decide +kernel
/-- Rows 21272 to 21279. -/
theorem rows099 : run test 21272 8 = true := by decide +kernel
/-- Rows 21280 to 21287. -/
theorem rows100 : run test 21280 8 = true := by decide +kernel
/-- Rows 21288 to 21295. -/
theorem rows101 : run test 21288 8 = true := by decide +kernel
/-- Rows 21296 to 21303. -/
theorem rows102 : run test 21296 8 = true := by decide +kernel
/-- Rows 21304 to 21311. -/
theorem rows103 : run test 21304 8 = true := by decide +kernel
/-- Rows 21312 to 21319. -/
theorem rows104 : run test 21312 8 = true := by decide +kernel
/-- Rows 21320 to 21327. -/
theorem rows105 : run test 21320 8 = true := by decide +kernel
/-- Rows 21328 to 21335. -/
theorem rows106 : run test 21328 8 = true := by decide +kernel
/-- Rows 21336 to 21343. -/
theorem rows107 : run test 21336 8 = true := by decide +kernel
/-- Rows 21344 to 21351. -/
theorem rows108 : run test 21344 8 = true := by decide +kernel
/-- Rows 21352 to 21359. -/
theorem rows109 : run test 21352 8 = true := by decide +kernel
/-- Rows 21360 to 21367. -/
theorem rows110 : run test 21360 8 = true := by decide +kernel
/-- Rows 21368 to 21375. -/
theorem rows111 : run test 21368 8 = true := by decide +kernel
/-- Rows 21376 to 21383. -/
theorem rows112 : run test 21376 8 = true := by decide +kernel
/-- Rows 21384 to 21391. -/
theorem rows113 : run test 21384 8 = true := by decide +kernel
/-- Rows 21392 to 21399. -/
theorem rows114 : run test 21392 8 = true := by decide +kernel
/-- Rows 21400 to 21407. -/
theorem rows115 : run test 21400 8 = true := by decide +kernel
/-- Rows 21408 to 21415. -/
theorem rows116 : run test 21408 8 = true := by decide +kernel
/-- Rows 21416 to 21423. -/
theorem rows117 : run test 21416 8 = true := by decide +kernel
/-- Rows 21424 to 21431. -/
theorem rows118 : run test 21424 8 = true := by decide +kernel
/-- Rows 21432 to 21439. -/
theorem rows119 : run test 21432 8 = true := by decide +kernel
/-- Rows 21440 to 21447. -/
theorem rows120 : run test 21440 8 = true := by decide +kernel
/-- Rows 21448 to 21455. -/
theorem rows121 : run test 21448 8 = true := by decide +kernel
/-- Rows 21456 to 21463. -/
theorem rows122 : run test 21456 8 = true := by decide +kernel
/-- Rows 21464 to 21471. -/
theorem rows123 : run test 21464 8 = true := by decide +kernel
/-- Rows 21472 to 21479. -/
theorem rows124 : run test 21472 8 = true := by decide +kernel
/-- Rows 21480 to 21487. -/
theorem rows125 : run test 21480 8 = true := by decide +kernel
/-- Rows 21488 to 21495. -/
theorem rows126 : run test 21488 8 = true := by decide +kernel
/-- Rows 21496 to 21503. -/
theorem rows127 : run test 21496 8 = true := by decide +kernel

/-- Rows 20480 to 20607 pass. -/
theorem upto0016 : Upto test 20480 128 :=
  Upto.nil (p := test) (a := 20480) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 20480 to 20735 pass. -/
theorem upto0032 : Upto test 20480 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 20480 to 20863 pass. -/
theorem upto0048 : Upto test 20480 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 20480 to 20991 pass. -/
theorem upto0064 : Upto test 20480 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 20480 to 21119 pass. -/
theorem upto0080 : Upto test 20480 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 20480 to 21247 pass. -/
theorem upto0096 : Upto test 20480 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 20480 to 21375 pass. -/
theorem upto0112 : Upto test 20480 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 20480 to 21503 pass. -/
theorem rows : Upto test 20480 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part020
