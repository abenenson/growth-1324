import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part090

/-! Rows 124928 to 125951 of the row test, window 122 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part122` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part122
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[304,305,408,409,477,481,482,487,488,489,490,491],[122],[38,51,59,60,
    61],[3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424,3425,3426,3427,3428,3429,3430,3431,5605,5606,
    5607,5608,5609,5610,5611,5612,5613,5614,5615,5616,5617,5618,5619,5620,5621,5622,5623,6811,6812,6813,6814,6815,
    6816,6817,6818,6819,6820,6821,6822,6823,6824,6825,6826,6827,6828,6941,6948,7034,7035,7036,7037,7038,7039,7040,
    7041,7042,7043,7044,7045,7046,7047,7048,7049,7050,7051],[61],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 481 (.fork 408 (.fork 305 (.fork 304 (.one 304 Edges.chunk00304) (.one 305
    Edges.chunk00305)) (.one 408 Edges.chunk00408)) (.fork 477 (.fork 409 (.one 409 Edges.chunk00409) (.one 477
    Edges.chunk00477)) (.one 481 Edges.chunk00481))) (.fork 488 (.fork 487 (.fork 482 (.one 482 Edges.chunk00482)
    (.one 487 Edges.chunk00487)) (.one 488 Edges.chunk00488)) (.fork 490 (.fork 489 (.one 489 Edges.chunk00489)
    (.one 490 Edges.chunk00490)) (.one 491 Edges.chunk00491))))
  gauge := ChunkTree.get (.one 122 Gauges.chunk00122)
  start := ChunkTree.get (.fork 59 (.fork 51 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 51
    OutputStarts.chunk00051)) (.one 59 OutputStarts.chunk00059)) (.fork 60 (.one 60 OutputStarts.chunk00060) (.one 61
    OutputStarts.chunk00061)))
  out := ChunkTree.get (.fork 5623 (.fork 3431 (.fork 3422 (.fork 3417 (.fork 3415 (.fork 3414 (.fork 3413 (.one 3413
    Outputs.chunk03413) (.one 3414 Outputs.chunk03414)) (.one 3415 Outputs.chunk03415)) (.fork 3416 (.one 3416
    Outputs.chunk03416) (.one 3417 Outputs.chunk03417))) (.fork 3420 (.fork 3419 (.fork 3418 (.one 3418
    Outputs.chunk03418) (.one 3419 Outputs.chunk03419)) (.one 3420 Outputs.chunk03420)) (.fork 3421 (.one 3421
    Outputs.chunk03421) (.one 3422 Outputs.chunk03422)))) (.fork 3427 (.fork 3425 (.fork 3424 (.fork 3423 (.one 3423
    Outputs.chunk03423) (.one 3424 Outputs.chunk03424)) (.one 3425 Outputs.chunk03425)) (.fork 3426 (.one 3426
    Outputs.chunk03426) (.one 3427 Outputs.chunk03427))) (.fork 3429 (.fork 3428 (.one 3428 Outputs.chunk03428)
    (.one 3429 Outputs.chunk03429)) (.fork 3430 (.one 3430 Outputs.chunk03430) (.one 3431 Outputs.chunk03431)))))
    (.fork 5614 (.fork 5609 (.fork 5607 (.fork 5606 (.fork 5605 (.one 5605 Outputs.chunk05605) (.one 5606
    Outputs.chunk05606)) (.one 5607 Outputs.chunk05607)) (.fork 5608 (.one 5608 Outputs.chunk05608) (.one 5609
    Outputs.chunk05609))) (.fork 5612 (.fork 5611 (.fork 5610 (.one 5610 Outputs.chunk05610) (.one 5611
    Outputs.chunk05611)) (.one 5612 Outputs.chunk05612)) (.fork 5613 (.one 5613 Outputs.chunk05613) (.one 5614
    Outputs.chunk05614)))) (.fork 5619 (.fork 5617 (.fork 5616 (.fork 5615 (.one 5615 Outputs.chunk05615) (.one 5616
    Outputs.chunk05616)) (.one 5617 Outputs.chunk05617)) (.fork 5618 (.one 5618 Outputs.chunk05618) (.one 5619
    Outputs.chunk05619))) (.fork 5621 (.fork 5620 (.one 5620 Outputs.chunk05620) (.one 5621 Outputs.chunk05621))
    (.fork 5622 (.one 5622 Outputs.chunk05622) (.one 5623 Outputs.chunk05623)))))) (.fork 6941 (.fork 6820
    (.fork 6815 (.fork 6813 (.fork 6812 (.fork 6811 (.one 6811 Outputs.chunk06811) (.one 6812 Outputs.chunk06812))
    (.one 6813 Outputs.chunk06813)) (.fork 6814 (.one 6814 Outputs.chunk06814) (.one 6815 Outputs.chunk06815)))
    (.fork 6818 (.fork 6817 (.fork 6816 (.one 6816 Outputs.chunk06816) (.one 6817 Outputs.chunk06817)) (.one 6818
    Outputs.chunk06818)) (.fork 6819 (.one 6819 Outputs.chunk06819) (.one 6820 Outputs.chunk06820)))) (.fork 6825
    (.fork 6823 (.fork 6822 (.fork 6821 (.one 6821 Outputs.chunk06821) (.one 6822 Outputs.chunk06822)) (.one 6823
    Outputs.chunk06823)) (.fork 6824 (.one 6824 Outputs.chunk06824) (.one 6825 Outputs.chunk06825))) (.fork 6827
    (.fork 6826 (.one 6826 Outputs.chunk06826) (.one 6827 Outputs.chunk06827)) (.fork 6828 (.one 6828
    Outputs.chunk06828) (.one 6941 Outputs.chunk06941))))) (.fork 7042 (.fork 7037 (.fork 7035 (.fork 7034
    (.fork 6948 (.one 6948 Outputs.chunk06948) (.one 7034 Outputs.chunk07034)) (.one 7035 Outputs.chunk07035))
    (.fork 7036 (.one 7036 Outputs.chunk07036) (.one 7037 Outputs.chunk07037))) (.fork 7040 (.fork 7039 (.fork 7038
    (.one 7038 Outputs.chunk07038) (.one 7039 Outputs.chunk07039)) (.one 7040 Outputs.chunk07040)) (.fork 7041
    (.one 7041 Outputs.chunk07041) (.one 7042 Outputs.chunk07042)))) (.fork 7047 (.fork 7045 (.fork 7044 (.fork 7043
    (.one 7043 Outputs.chunk07043) (.one 7044 Outputs.chunk07044)) (.one 7045 Outputs.chunk07045)) (.fork 7046
    (.one 7046 Outputs.chunk07046) (.one 7047 Outputs.chunk07047))) (.fork 7049 (.fork 7048 (.one 7048
    Outputs.chunk07048) (.one 7049 Outputs.chunk07049)) (.fork 7050 (.one 7050 Outputs.chunk07050) (.one 7051
    Outputs.chunk07051)))))))
  cstart := ChunkTree.get (.one 61 CopyStarts.chunk00061)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 124928 to 124935. -/
theorem rows000 : run test 124928 8 = true := by decide +kernel
/-- Rows 124936 to 124943. -/
theorem rows001 : run test 124936 8 = true := by decide +kernel
/-- Rows 124944 to 124951. -/
theorem rows002 : run test 124944 8 = true := by decide +kernel
/-- Rows 124952 to 124959. -/
theorem rows003 : run test 124952 8 = true := by decide +kernel
/-- Rows 124960 to 124967. -/
theorem rows004 : run test 124960 8 = true := by decide +kernel
/-- Rows 124968 to 124975. -/
theorem rows005 : run test 124968 8 = true := by decide +kernel
/-- Rows 124976 to 124983. -/
theorem rows006 : run test 124976 8 = true := by decide +kernel
/-- Rows 124984 to 124991. -/
theorem rows007 : run test 124984 8 = true := by decide +kernel
/-- Rows 124992 to 124999. -/
theorem rows008 : run test 124992 8 = true := by decide +kernel
/-- Rows 125000 to 125007. -/
theorem rows009 : run test 125000 8 = true := by decide +kernel
/-- Rows 125008 to 125015. -/
theorem rows010 : run test 125008 8 = true := by decide +kernel
/-- Rows 125016 to 125023. -/
theorem rows011 : run test 125016 8 = true := by decide +kernel
/-- Rows 125024 to 125031. -/
theorem rows012 : run test 125024 8 = true := by decide +kernel
/-- Rows 125032 to 125039. -/
theorem rows013 : run test 125032 8 = true := by decide +kernel
/-- Rows 125040 to 125047. -/
theorem rows014 : run test 125040 8 = true := by decide +kernel
/-- Rows 125048 to 125055. -/
theorem rows015 : run test 125048 8 = true := by decide +kernel
/-- Rows 125056 to 125063. -/
theorem rows016 : run test 125056 8 = true := by decide +kernel
/-- Rows 125064 to 125071. -/
theorem rows017 : run test 125064 8 = true := by decide +kernel
/-- Rows 125072 to 125079. -/
theorem rows018 : run test 125072 8 = true := by decide +kernel
/-- Rows 125080 to 125087. -/
theorem rows019 : run test 125080 8 = true := by decide +kernel
/-- Rows 125088 to 125095. -/
theorem rows020 : run test 125088 8 = true := by decide +kernel
/-- Rows 125096 to 125103. -/
theorem rows021 : run test 125096 8 = true := by decide +kernel
/-- Rows 125104 to 125111. -/
theorem rows022 : run test 125104 8 = true := by decide +kernel
/-- Rows 125112 to 125119. -/
theorem rows023 : run test 125112 8 = true := by decide +kernel
/-- Rows 125120 to 125127. -/
theorem rows024 : run test 125120 8 = true := by decide +kernel
/-- Rows 125128 to 125135. -/
theorem rows025 : run test 125128 8 = true := by decide +kernel
/-- Rows 125136 to 125143. -/
theorem rows026 : run test 125136 8 = true := by decide +kernel
/-- Rows 125144 to 125151. -/
theorem rows027 : run test 125144 8 = true := by decide +kernel
/-- Rows 125152 to 125159. -/
theorem rows028 : run test 125152 8 = true := by decide +kernel
/-- Rows 125160 to 125167. -/
theorem rows029 : run test 125160 8 = true := by decide +kernel
/-- Rows 125168 to 125175. -/
theorem rows030 : run test 125168 8 = true := by decide +kernel
/-- Rows 125176 to 125183. -/
theorem rows031 : run test 125176 8 = true := by decide +kernel
/-- Rows 125184 to 125191. -/
theorem rows032 : run test 125184 8 = true := by decide +kernel
/-- Rows 125192 to 125199. -/
theorem rows033 : run test 125192 8 = true := by decide +kernel
/-- Rows 125200 to 125207. -/
theorem rows034 : run test 125200 8 = true := by decide +kernel
/-- Rows 125208 to 125215. -/
theorem rows035 : run test 125208 8 = true := by decide +kernel
/-- Rows 125216 to 125223. -/
theorem rows036 : run test 125216 8 = true := by decide +kernel
/-- Rows 125224 to 125231. -/
theorem rows037 : run test 125224 8 = true := by decide +kernel
/-- Rows 125232 to 125239. -/
theorem rows038 : run test 125232 8 = true := by decide +kernel
/-- Rows 125240 to 125247. -/
theorem rows039 : run test 125240 8 = true := by decide +kernel
/-- Rows 125248 to 125255. -/
theorem rows040 : run test 125248 8 = true := by decide +kernel
/-- Rows 125256 to 125263. -/
theorem rows041 : run test 125256 8 = true := by decide +kernel
/-- Rows 125264 to 125271. -/
theorem rows042 : run test 125264 8 = true := by decide +kernel
/-- Rows 125272 to 125279. -/
theorem rows043 : run test 125272 8 = true := by decide +kernel
/-- Rows 125280 to 125287. -/
theorem rows044 : run test 125280 8 = true := by decide +kernel
/-- Rows 125288 to 125295. -/
theorem rows045 : run test 125288 8 = true := by decide +kernel
/-- Rows 125296 to 125303. -/
theorem rows046 : run test 125296 8 = true := by decide +kernel
/-- Rows 125304 to 125311. -/
theorem rows047 : run test 125304 8 = true := by decide +kernel
/-- Rows 125312 to 125319. -/
theorem rows048 : run test 125312 8 = true := by decide +kernel
/-- Rows 125320 to 125327. -/
theorem rows049 : run test 125320 8 = true := by decide +kernel
/-- Rows 125328 to 125335. -/
theorem rows050 : run test 125328 8 = true := by decide +kernel
/-- Rows 125336 to 125343. -/
theorem rows051 : run test 125336 8 = true := by decide +kernel
/-- Rows 125344 to 125351. -/
theorem rows052 : run test 125344 8 = true := by decide +kernel
/-- Rows 125352 to 125359. -/
theorem rows053 : run test 125352 8 = true := by decide +kernel
/-- Rows 125360 to 125367. -/
theorem rows054 : run test 125360 8 = true := by decide +kernel
/-- Rows 125368 to 125375. -/
theorem rows055 : run test 125368 8 = true := by decide +kernel
/-- Rows 125376 to 125383. -/
theorem rows056 : run test 125376 8 = true := by decide +kernel
/-- Rows 125384 to 125391. -/
theorem rows057 : run test 125384 8 = true := by decide +kernel
/-- Rows 125392 to 125399. -/
theorem rows058 : run test 125392 8 = true := by decide +kernel
/-- Rows 125400 to 125407. -/
theorem rows059 : run test 125400 8 = true := by decide +kernel
/-- Rows 125408 to 125415. -/
theorem rows060 : run test 125408 8 = true := by decide +kernel
/-- Rows 125416 to 125423. -/
theorem rows061 : run test 125416 8 = true := by decide +kernel
/-- Rows 125424 to 125431. -/
theorem rows062 : run test 125424 8 = true := by decide +kernel
/-- Rows 125432 to 125439. -/
theorem rows063 : run test 125432 8 = true := by decide +kernel
/-- Rows 125440 to 125447. -/
theorem rows064 : run test 125440 8 = true := by decide +kernel
/-- Rows 125448 to 125455. -/
theorem rows065 : run test 125448 8 = true := by decide +kernel
/-- Rows 125456 to 125463. -/
theorem rows066 : run test 125456 8 = true := by decide +kernel
/-- Rows 125464 to 125471. -/
theorem rows067 : run test 125464 8 = true := by decide +kernel
/-- Rows 125472 to 125479. -/
theorem rows068 : run test 125472 8 = true := by decide +kernel
/-- Rows 125480 to 125487. -/
theorem rows069 : run test 125480 8 = true := by decide +kernel
/-- Rows 125488 to 125495. -/
theorem rows070 : run test 125488 8 = true := by decide +kernel
/-- Rows 125496 to 125503. -/
theorem rows071 : run test 125496 8 = true := by decide +kernel
/-- Rows 125504 to 125511. -/
theorem rows072 : run test 125504 8 = true := by decide +kernel
/-- Rows 125512 to 125519. -/
theorem rows073 : run test 125512 8 = true := by decide +kernel
/-- Rows 125520 to 125527. -/
theorem rows074 : run test 125520 8 = true := by decide +kernel
/-- Rows 125528 to 125535. -/
theorem rows075 : run test 125528 8 = true := by decide +kernel
/-- Rows 125536 to 125543. -/
theorem rows076 : run test 125536 8 = true := by decide +kernel
/-- Rows 125544 to 125551. -/
theorem rows077 : run test 125544 8 = true := by decide +kernel
/-- Rows 125552 to 125559. -/
theorem rows078 : run test 125552 8 = true := by decide +kernel
/-- Rows 125560 to 125567. -/
theorem rows079 : run test 125560 8 = true := by decide +kernel
/-- Rows 125568 to 125575. -/
theorem rows080 : run test 125568 8 = true := by decide +kernel
/-- Rows 125576 to 125583. -/
theorem rows081 : run test 125576 8 = true := by decide +kernel
/-- Rows 125584 to 125591. -/
theorem rows082 : run test 125584 8 = true := by decide +kernel
/-- Rows 125592 to 125599. -/
theorem rows083 : run test 125592 8 = true := by decide +kernel
/-- Rows 125600 to 125607. -/
theorem rows084 : run test 125600 8 = true := by decide +kernel
/-- Rows 125608 to 125615. -/
theorem rows085 : run test 125608 8 = true := by decide +kernel
/-- Rows 125616 to 125623. -/
theorem rows086 : run test 125616 8 = true := by decide +kernel
/-- Rows 125624 to 125631. -/
theorem rows087 : run test 125624 8 = true := by decide +kernel
/-- Rows 125632 to 125639. -/
theorem rows088 : run test 125632 8 = true := by decide +kernel
/-- Rows 125640 to 125647. -/
theorem rows089 : run test 125640 8 = true := by decide +kernel
/-- Rows 125648 to 125655. -/
theorem rows090 : run test 125648 8 = true := by decide +kernel
/-- Rows 125656 to 125663. -/
theorem rows091 : run test 125656 8 = true := by decide +kernel
/-- Rows 125664 to 125671. -/
theorem rows092 : run test 125664 8 = true := by decide +kernel
/-- Rows 125672 to 125679. -/
theorem rows093 : run test 125672 8 = true := by decide +kernel
/-- Rows 125680 to 125687. -/
theorem rows094 : run test 125680 8 = true := by decide +kernel
/-- Rows 125688 to 125695. -/
theorem rows095 : run test 125688 8 = true := by decide +kernel
/-- Rows 125696 to 125703. -/
theorem rows096 : run test 125696 8 = true := by decide +kernel
/-- Rows 125704 to 125711. -/
theorem rows097 : run test 125704 8 = true := by decide +kernel
/-- Rows 125712 to 125719. -/
theorem rows098 : run test 125712 8 = true := by decide +kernel
/-- Rows 125720 to 125727. -/
theorem rows099 : run test 125720 8 = true := by decide +kernel
/-- Rows 125728 to 125735. -/
theorem rows100 : run test 125728 8 = true := by decide +kernel
/-- Rows 125736 to 125743. -/
theorem rows101 : run test 125736 8 = true := by decide +kernel
/-- Rows 125744 to 125751. -/
theorem rows102 : run test 125744 8 = true := by decide +kernel
/-- Rows 125752 to 125759. -/
theorem rows103 : run test 125752 8 = true := by decide +kernel
/-- Rows 125760 to 125767. -/
theorem rows104 : run test 125760 8 = true := by decide +kernel
/-- Rows 125768 to 125775. -/
theorem rows105 : run test 125768 8 = true := by decide +kernel
/-- Rows 125776 to 125783. -/
theorem rows106 : run test 125776 8 = true := by decide +kernel
/-- Rows 125784 to 125791. -/
theorem rows107 : run test 125784 8 = true := by decide +kernel
/-- Rows 125792 to 125799. -/
theorem rows108 : run test 125792 8 = true := by decide +kernel
/-- Rows 125800 to 125807. -/
theorem rows109 : run test 125800 8 = true := by decide +kernel
/-- Rows 125808 to 125815. -/
theorem rows110 : run test 125808 8 = true := by decide +kernel
/-- Rows 125816 to 125823. -/
theorem rows111 : run test 125816 8 = true := by decide +kernel
/-- Rows 125824 to 125831. -/
theorem rows112 : run test 125824 8 = true := by decide +kernel
/-- Rows 125832 to 125839. -/
theorem rows113 : run test 125832 8 = true := by decide +kernel
/-- Rows 125840 to 125847. -/
theorem rows114 : run test 125840 8 = true := by decide +kernel
/-- Rows 125848 to 125855. -/
theorem rows115 : run test 125848 8 = true := by decide +kernel
/-- Rows 125856 to 125863. -/
theorem rows116 : run test 125856 8 = true := by decide +kernel
/-- Rows 125864 to 125871. -/
theorem rows117 : run test 125864 8 = true := by decide +kernel
/-- Rows 125872 to 125879. -/
theorem rows118 : run test 125872 8 = true := by decide +kernel
/-- Rows 125880 to 125887. -/
theorem rows119 : run test 125880 8 = true := by decide +kernel
/-- Rows 125888 to 125895. -/
theorem rows120 : run test 125888 8 = true := by decide +kernel
/-- Rows 125896 to 125903. -/
theorem rows121 : run test 125896 8 = true := by decide +kernel
/-- Rows 125904 to 125911. -/
theorem rows122 : run test 125904 8 = true := by decide +kernel
/-- Rows 125912 to 125919. -/
theorem rows123 : run test 125912 8 = true := by decide +kernel
/-- Rows 125920 to 125927. -/
theorem rows124 : run test 125920 8 = true := by decide +kernel
/-- Rows 125928 to 125935. -/
theorem rows125 : run test 125928 8 = true := by decide +kernel
/-- Rows 125936 to 125943. -/
theorem rows126 : run test 125936 8 = true := by decide +kernel
/-- Rows 125944 to 125951. -/
theorem rows127 : run test 125944 8 = true := by decide +kernel

/-- Rows 124928 to 125055 pass. -/
theorem upto0016 : Upto test 124928 128 :=
  Upto.nil (p := test) (a := 124928) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 124928 to 125183 pass. -/
theorem upto0032 : Upto test 124928 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 124928 to 125311 pass. -/
theorem upto0048 : Upto test 124928 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 124928 to 125439 pass. -/
theorem upto0064 : Upto test 124928 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 124928 to 125567 pass. -/
theorem upto0080 : Upto test 124928 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 124928 to 125695 pass. -/
theorem upto0096 : Upto test 124928 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 124928 to 125823 pass. -/
theorem upto0112 : Upto test 124928 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 124928 to 125951 pass. -/
theorem rows : Upto test 124928 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part122
