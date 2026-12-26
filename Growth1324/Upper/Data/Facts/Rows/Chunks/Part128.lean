import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096

/-! Rows 131072 to 132095 of the row test, window 128 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part128` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part128
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[318,319,418,419,503,507,508,510,511,512,513,514,515],[128],[39,52,62,
    63,64],[3736,3737,3738,3739,3740,3741,3742,3743,3744,3745,3746,3747,3748,3749,3750,3751,3752,3753,3754,5796,5797,
    5798,5799,5800,5801,5802,5803,5804,5805,5806,5807,5808,5809,5810,5811,5812,5813,5814,7276,7277,7278,7279,7280,
    7281,7282,7283,7284,7285,7286,7287,7288,7289,7290,7291,7292,7293,7402,7409,7416,7496,7497,7498,7499,7500,7501,
    7502,7503,7504,7505,7506,7507,7508,7509,7510,7511,7512,7513,7514,7515,7516,7517],[64],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 508 (.fork 419 (.fork 319 (.fork 318 (.one 318 Edges.chunk00318) (.one 319
    Edges.chunk00319)) (.fork 418 (.one 418 Edges.chunk00418) (.one 419 Edges.chunk00419))) (.fork 507 (.fork 503
    (.one 503 Edges.chunk00503) (.one 507 Edges.chunk00507)) (.one 508 Edges.chunk00508))) (.fork 512 (.fork 511
    (.fork 510 (.one 510 Edges.chunk00510) (.one 511 Edges.chunk00511)) (.one 512 Edges.chunk00512)) (.fork 514
    (.fork 513 (.one 513 Edges.chunk00513) (.one 514 Edges.chunk00514)) (.one 515 Edges.chunk00515))))
  gauge := ChunkTree.get (.one 128 Gauges.chunk00128)
  start := ChunkTree.get (.fork 62 (.fork 52 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 52
    OutputStarts.chunk00052)) (.one 62 OutputStarts.chunk00062)) (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 64
    OutputStarts.chunk00064)))
  out := ChunkTree.get (.fork 7278 (.fork 5797 (.fork 3746 (.fork 3741 (.fork 3738 (.fork 3737 (.fork 3736 (.one 3736
    Outputs.chunk03736) (.one 3737 Outputs.chunk03737)) (.one 3738 Outputs.chunk03738)) (.fork 3740 (.fork 3739
    (.one 3739 Outputs.chunk03739) (.one 3740 Outputs.chunk03740)) (.one 3741 Outputs.chunk03741))) (.fork 3744
    (.fork 3743 (.fork 3742 (.one 3742 Outputs.chunk03742) (.one 3743 Outputs.chunk03743)) (.one 3744
    Outputs.chunk03744)) (.fork 3745 (.one 3745 Outputs.chunk03745) (.one 3746 Outputs.chunk03746)))) (.fork 3751
    (.fork 3749 (.fork 3748 (.fork 3747 (.one 3747 Outputs.chunk03747) (.one 3748 Outputs.chunk03748)) (.one 3749
    Outputs.chunk03749)) (.fork 3750 (.one 3750 Outputs.chunk03750) (.one 3751 Outputs.chunk03751))) (.fork 3754
    (.fork 3753 (.fork 3752 (.one 3752 Outputs.chunk03752) (.one 3753 Outputs.chunk03753)) (.one 3754
    Outputs.chunk03754)) (.fork 5796 (.one 5796 Outputs.chunk05796) (.one 5797 Outputs.chunk05797))))) (.fork 5807
    (.fork 5802 (.fork 5800 (.fork 5799 (.fork 5798 (.one 5798 Outputs.chunk05798) (.one 5799 Outputs.chunk05799))
    (.one 5800 Outputs.chunk05800)) (.fork 5801 (.one 5801 Outputs.chunk05801) (.one 5802 Outputs.chunk05802)))
    (.fork 5805 (.fork 5804 (.fork 5803 (.one 5803 Outputs.chunk05803) (.one 5804 Outputs.chunk05804)) (.one 5805
    Outputs.chunk05805)) (.fork 5806 (.one 5806 Outputs.chunk05806) (.one 5807 Outputs.chunk05807)))) (.fork 5812
    (.fork 5810 (.fork 5809 (.fork 5808 (.one 5808 Outputs.chunk05808) (.one 5809 Outputs.chunk05809)) (.one 5810
    Outputs.chunk05810)) (.fork 5811 (.one 5811 Outputs.chunk05811) (.one 5812 Outputs.chunk05812))) (.fork 7276
    (.fork 5814 (.fork 5813 (.one 5813 Outputs.chunk05813) (.one 5814 Outputs.chunk05814)) (.one 7276
    Outputs.chunk07276)) (.fork 7277 (.one 7277 Outputs.chunk07277) (.one 7278 Outputs.chunk07278)))))) (.fork 7497
    (.fork 7288 (.fork 7283 (.fork 7281 (.fork 7280 (.fork 7279 (.one 7279 Outputs.chunk07279) (.one 7280
    Outputs.chunk07280)) (.one 7281 Outputs.chunk07281)) (.fork 7282 (.one 7282 Outputs.chunk07282) (.one 7283
    Outputs.chunk07283))) (.fork 7286 (.fork 7285 (.fork 7284 (.one 7284 Outputs.chunk07284) (.one 7285
    Outputs.chunk07285)) (.one 7286 Outputs.chunk07286)) (.fork 7287 (.one 7287 Outputs.chunk07287) (.one 7288
    Outputs.chunk07288)))) (.fork 7293 (.fork 7291 (.fork 7290 (.fork 7289 (.one 7289 Outputs.chunk07289) (.one 7290
    Outputs.chunk07290)) (.one 7291 Outputs.chunk07291)) (.fork 7292 (.one 7292 Outputs.chunk07292) (.one 7293
    Outputs.chunk07293))) (.fork 7416 (.fork 7409 (.fork 7402 (.one 7402 Outputs.chunk07402) (.one 7409
    Outputs.chunk07409)) (.one 7416 Outputs.chunk07416)) (.fork 7496 (.one 7496 Outputs.chunk07496) (.one 7497
    Outputs.chunk07497))))) (.fork 7507 (.fork 7502 (.fork 7500 (.fork 7499 (.fork 7498 (.one 7498
    Outputs.chunk07498) (.one 7499 Outputs.chunk07499)) (.one 7500 Outputs.chunk07500)) (.fork 7501 (.one 7501
    Outputs.chunk07501) (.one 7502 Outputs.chunk07502))) (.fork 7505 (.fork 7504 (.fork 7503 (.one 7503
    Outputs.chunk07503) (.one 7504 Outputs.chunk07504)) (.one 7505 Outputs.chunk07505)) (.fork 7506 (.one 7506
    Outputs.chunk07506) (.one 7507 Outputs.chunk07507)))) (.fork 7512 (.fork 7510 (.fork 7509 (.fork 7508 (.one 7508
    Outputs.chunk07508) (.one 7509 Outputs.chunk07509)) (.one 7510 Outputs.chunk07510)) (.fork 7511 (.one 7511
    Outputs.chunk07511) (.one 7512 Outputs.chunk07512))) (.fork 7515 (.fork 7514 (.fork 7513 (.one 7513
    Outputs.chunk07513) (.one 7514 Outputs.chunk07514)) (.one 7515 Outputs.chunk07515)) (.fork 7516 (.one 7516
    Outputs.chunk07516) (.one 7517 Outputs.chunk07517)))))))
  cstart := ChunkTree.get (.one 64 CopyStarts.chunk00064)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 131072 to 131079. -/
theorem rows000 : run test 131072 8 = true := by decide +kernel
/-- Rows 131080 to 131087. -/
theorem rows001 : run test 131080 8 = true := by decide +kernel
/-- Rows 131088 to 131095. -/
theorem rows002 : run test 131088 8 = true := by decide +kernel
/-- Rows 131096 to 131103. -/
theorem rows003 : run test 131096 8 = true := by decide +kernel
/-- Rows 131104 to 131111. -/
theorem rows004 : run test 131104 8 = true := by decide +kernel
/-- Rows 131112 to 131119. -/
theorem rows005 : run test 131112 8 = true := by decide +kernel
/-- Rows 131120 to 131127. -/
theorem rows006 : run test 131120 8 = true := by decide +kernel
/-- Rows 131128 to 131135. -/
theorem rows007 : run test 131128 8 = true := by decide +kernel
/-- Rows 131136 to 131143. -/
theorem rows008 : run test 131136 8 = true := by decide +kernel
/-- Rows 131144 to 131151. -/
theorem rows009 : run test 131144 8 = true := by decide +kernel
/-- Rows 131152 to 131159. -/
theorem rows010 : run test 131152 8 = true := by decide +kernel
/-- Rows 131160 to 131167. -/
theorem rows011 : run test 131160 8 = true := by decide +kernel
/-- Rows 131168 to 131175. -/
theorem rows012 : run test 131168 8 = true := by decide +kernel
/-- Rows 131176 to 131183. -/
theorem rows013 : run test 131176 8 = true := by decide +kernel
/-- Rows 131184 to 131191. -/
theorem rows014 : run test 131184 8 = true := by decide +kernel
/-- Rows 131192 to 131199. -/
theorem rows015 : run test 131192 8 = true := by decide +kernel
/-- Rows 131200 to 131207. -/
theorem rows016 : run test 131200 8 = true := by decide +kernel
/-- Rows 131208 to 131215. -/
theorem rows017 : run test 131208 8 = true := by decide +kernel
/-- Rows 131216 to 131223. -/
theorem rows018 : run test 131216 8 = true := by decide +kernel
/-- Rows 131224 to 131231. -/
theorem rows019 : run test 131224 8 = true := by decide +kernel
/-- Rows 131232 to 131239. -/
theorem rows020 : run test 131232 8 = true := by decide +kernel
/-- Rows 131240 to 131247. -/
theorem rows021 : run test 131240 8 = true := by decide +kernel
/-- Rows 131248 to 131255. -/
theorem rows022 : run test 131248 8 = true := by decide +kernel
/-- Rows 131256 to 131263. -/
theorem rows023 : run test 131256 8 = true := by decide +kernel
/-- Rows 131264 to 131271. -/
theorem rows024 : run test 131264 8 = true := by decide +kernel
/-- Rows 131272 to 131279. -/
theorem rows025 : run test 131272 8 = true := by decide +kernel
/-- Rows 131280 to 131287. -/
theorem rows026 : run test 131280 8 = true := by decide +kernel
/-- Rows 131288 to 131295. -/
theorem rows027 : run test 131288 8 = true := by decide +kernel
/-- Rows 131296 to 131303. -/
theorem rows028 : run test 131296 8 = true := by decide +kernel
/-- Rows 131304 to 131311. -/
theorem rows029 : run test 131304 8 = true := by decide +kernel
/-- Rows 131312 to 131319. -/
theorem rows030 : run test 131312 8 = true := by decide +kernel
/-- Rows 131320 to 131327. -/
theorem rows031 : run test 131320 8 = true := by decide +kernel
/-- Rows 131328 to 131335. -/
theorem rows032 : run test 131328 8 = true := by decide +kernel
/-- Rows 131336 to 131343. -/
theorem rows033 : run test 131336 8 = true := by decide +kernel
/-- Rows 131344 to 131351. -/
theorem rows034 : run test 131344 8 = true := by decide +kernel
/-- Rows 131352 to 131359. -/
theorem rows035 : run test 131352 8 = true := by decide +kernel
/-- Rows 131360 to 131367. -/
theorem rows036 : run test 131360 8 = true := by decide +kernel
/-- Rows 131368 to 131375. -/
theorem rows037 : run test 131368 8 = true := by decide +kernel
/-- Rows 131376 to 131383. -/
theorem rows038 : run test 131376 8 = true := by decide +kernel
/-- Rows 131384 to 131391. -/
theorem rows039 : run test 131384 8 = true := by decide +kernel
/-- Rows 131392 to 131399. -/
theorem rows040 : run test 131392 8 = true := by decide +kernel
/-- Rows 131400 to 131407. -/
theorem rows041 : run test 131400 8 = true := by decide +kernel
/-- Rows 131408 to 131415. -/
theorem rows042 : run test 131408 8 = true := by decide +kernel
/-- Rows 131416 to 131423. -/
theorem rows043 : run test 131416 8 = true := by decide +kernel
/-- Rows 131424 to 131431. -/
theorem rows044 : run test 131424 8 = true := by decide +kernel
/-- Rows 131432 to 131439. -/
theorem rows045 : run test 131432 8 = true := by decide +kernel
/-- Rows 131440 to 131447. -/
theorem rows046 : run test 131440 8 = true := by decide +kernel
/-- Rows 131448 to 131455. -/
theorem rows047 : run test 131448 8 = true := by decide +kernel
/-- Rows 131456 to 131463. -/
theorem rows048 : run test 131456 8 = true := by decide +kernel
/-- Rows 131464 to 131471. -/
theorem rows049 : run test 131464 8 = true := by decide +kernel
/-- Rows 131472 to 131479. -/
theorem rows050 : run test 131472 8 = true := by decide +kernel
/-- Rows 131480 to 131487. -/
theorem rows051 : run test 131480 8 = true := by decide +kernel
/-- Rows 131488 to 131495. -/
theorem rows052 : run test 131488 8 = true := by decide +kernel
/-- Rows 131496 to 131503. -/
theorem rows053 : run test 131496 8 = true := by decide +kernel
/-- Rows 131504 to 131511. -/
theorem rows054 : run test 131504 8 = true := by decide +kernel
/-- Rows 131512 to 131519. -/
theorem rows055 : run test 131512 8 = true := by decide +kernel
/-- Rows 131520 to 131527. -/
theorem rows056 : run test 131520 8 = true := by decide +kernel
/-- Rows 131528 to 131535. -/
theorem rows057 : run test 131528 8 = true := by decide +kernel
/-- Rows 131536 to 131543. -/
theorem rows058 : run test 131536 8 = true := by decide +kernel
/-- Rows 131544 to 131551. -/
theorem rows059 : run test 131544 8 = true := by decide +kernel
/-- Rows 131552 to 131559. -/
theorem rows060 : run test 131552 8 = true := by decide +kernel
/-- Rows 131560 to 131567. -/
theorem rows061 : run test 131560 8 = true := by decide +kernel
/-- Rows 131568 to 131575. -/
theorem rows062 : run test 131568 8 = true := by decide +kernel
/-- Rows 131576 to 131583. -/
theorem rows063 : run test 131576 8 = true := by decide +kernel
/-- Rows 131584 to 131591. -/
theorem rows064 : run test 131584 8 = true := by decide +kernel
/-- Rows 131592 to 131599. -/
theorem rows065 : run test 131592 8 = true := by decide +kernel
/-- Rows 131600 to 131607. -/
theorem rows066 : run test 131600 8 = true := by decide +kernel
/-- Rows 131608 to 131615. -/
theorem rows067 : run test 131608 8 = true := by decide +kernel
/-- Rows 131616 to 131623. -/
theorem rows068 : run test 131616 8 = true := by decide +kernel
/-- Rows 131624 to 131631. -/
theorem rows069 : run test 131624 8 = true := by decide +kernel
/-- Rows 131632 to 131639. -/
theorem rows070 : run test 131632 8 = true := by decide +kernel
/-- Rows 131640 to 131647. -/
theorem rows071 : run test 131640 8 = true := by decide +kernel
/-- Rows 131648 to 131655. -/
theorem rows072 : run test 131648 8 = true := by decide +kernel
/-- Rows 131656 to 131663. -/
theorem rows073 : run test 131656 8 = true := by decide +kernel
/-- Rows 131664 to 131671. -/
theorem rows074 : run test 131664 8 = true := by decide +kernel
/-- Rows 131672 to 131679. -/
theorem rows075 : run test 131672 8 = true := by decide +kernel
/-- Rows 131680 to 131687. -/
theorem rows076 : run test 131680 8 = true := by decide +kernel
/-- Rows 131688 to 131695. -/
theorem rows077 : run test 131688 8 = true := by decide +kernel
/-- Rows 131696 to 131703. -/
theorem rows078 : run test 131696 8 = true := by decide +kernel
/-- Rows 131704 to 131711. -/
theorem rows079 : run test 131704 8 = true := by decide +kernel
/-- Rows 131712 to 131719. -/
theorem rows080 : run test 131712 8 = true := by decide +kernel
/-- Rows 131720 to 131727. -/
theorem rows081 : run test 131720 8 = true := by decide +kernel
/-- Rows 131728 to 131735. -/
theorem rows082 : run test 131728 8 = true := by decide +kernel
/-- Rows 131736 to 131743. -/
theorem rows083 : run test 131736 8 = true := by decide +kernel
/-- Rows 131744 to 131751. -/
theorem rows084 : run test 131744 8 = true := by decide +kernel
/-- Rows 131752 to 131759. -/
theorem rows085 : run test 131752 8 = true := by decide +kernel
/-- Rows 131760 to 131767. -/
theorem rows086 : run test 131760 8 = true := by decide +kernel
/-- Rows 131768 to 131775. -/
theorem rows087 : run test 131768 8 = true := by decide +kernel
/-- Rows 131776 to 131783. -/
theorem rows088 : run test 131776 8 = true := by decide +kernel
/-- Rows 131784 to 131791. -/
theorem rows089 : run test 131784 8 = true := by decide +kernel
/-- Rows 131792 to 131799. -/
theorem rows090 : run test 131792 8 = true := by decide +kernel
/-- Rows 131800 to 131807. -/
theorem rows091 : run test 131800 8 = true := by decide +kernel
/-- Rows 131808 to 131815. -/
theorem rows092 : run test 131808 8 = true := by decide +kernel
/-- Rows 131816 to 131823. -/
theorem rows093 : run test 131816 8 = true := by decide +kernel
/-- Rows 131824 to 131831. -/
theorem rows094 : run test 131824 8 = true := by decide +kernel
/-- Rows 131832 to 131839. -/
theorem rows095 : run test 131832 8 = true := by decide +kernel
/-- Rows 131840 to 131847. -/
theorem rows096 : run test 131840 8 = true := by decide +kernel
/-- Rows 131848 to 131855. -/
theorem rows097 : run test 131848 8 = true := by decide +kernel
/-- Rows 131856 to 131863. -/
theorem rows098 : run test 131856 8 = true := by decide +kernel
/-- Rows 131864 to 131871. -/
theorem rows099 : run test 131864 8 = true := by decide +kernel
/-- Rows 131872 to 131879. -/
theorem rows100 : run test 131872 8 = true := by decide +kernel
/-- Rows 131880 to 131887. -/
theorem rows101 : run test 131880 8 = true := by decide +kernel
/-- Rows 131888 to 131895. -/
theorem rows102 : run test 131888 8 = true := by decide +kernel
/-- Rows 131896 to 131903. -/
theorem rows103 : run test 131896 8 = true := by decide +kernel
/-- Rows 131904 to 131911. -/
theorem rows104 : run test 131904 8 = true := by decide +kernel
/-- Rows 131912 to 131919. -/
theorem rows105 : run test 131912 8 = true := by decide +kernel
/-- Rows 131920 to 131927. -/
theorem rows106 : run test 131920 8 = true := by decide +kernel
/-- Rows 131928 to 131935. -/
theorem rows107 : run test 131928 8 = true := by decide +kernel
/-- Rows 131936 to 131943. -/
theorem rows108 : run test 131936 8 = true := by decide +kernel
/-- Rows 131944 to 131951. -/
theorem rows109 : run test 131944 8 = true := by decide +kernel
/-- Rows 131952 to 131959. -/
theorem rows110 : run test 131952 8 = true := by decide +kernel
/-- Rows 131960 to 131967. -/
theorem rows111 : run test 131960 8 = true := by decide +kernel
/-- Rows 131968 to 131975. -/
theorem rows112 : run test 131968 8 = true := by decide +kernel
/-- Rows 131976 to 131983. -/
theorem rows113 : run test 131976 8 = true := by decide +kernel
/-- Rows 131984 to 131991. -/
theorem rows114 : run test 131984 8 = true := by decide +kernel
/-- Rows 131992 to 131999. -/
theorem rows115 : run test 131992 8 = true := by decide +kernel
/-- Rows 132000 to 132007. -/
theorem rows116 : run test 132000 8 = true := by decide +kernel
/-- Rows 132008 to 132015. -/
theorem rows117 : run test 132008 8 = true := by decide +kernel
/-- Rows 132016 to 132023. -/
theorem rows118 : run test 132016 8 = true := by decide +kernel
/-- Rows 132024 to 132031. -/
theorem rows119 : run test 132024 8 = true := by decide +kernel
/-- Rows 132032 to 132039. -/
theorem rows120 : run test 132032 8 = true := by decide +kernel
/-- Rows 132040 to 132047. -/
theorem rows121 : run test 132040 8 = true := by decide +kernel
/-- Rows 132048 to 132055. -/
theorem rows122 : run test 132048 8 = true := by decide +kernel
/-- Rows 132056 to 132063. -/
theorem rows123 : run test 132056 8 = true := by decide +kernel
/-- Rows 132064 to 132071. -/
theorem rows124 : run test 132064 8 = true := by decide +kernel
/-- Rows 132072 to 132079. -/
theorem rows125 : run test 132072 8 = true := by decide +kernel
/-- Rows 132080 to 132087. -/
theorem rows126 : run test 132080 8 = true := by decide +kernel
/-- Rows 132088 to 132095. -/
theorem rows127 : run test 132088 8 = true := by decide +kernel

/-- Rows 131072 to 131199 pass. -/
theorem upto0016 : Upto test 131072 128 :=
  Upto.nil (p := test) (a := 131072) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 131072 to 131327 pass. -/
theorem upto0032 : Upto test 131072 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 131072 to 131455 pass. -/
theorem upto0048 : Upto test 131072 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 131072 to 131583 pass. -/
theorem upto0064 : Upto test 131072 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 131072 to 131711 pass. -/
theorem upto0080 : Upto test 131072 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 131072 to 131839 pass. -/
theorem upto0096 : Upto test 131072 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 131072 to 131967 pass. -/
theorem upto0112 : Upto test 131072 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 131072 to 132095 pass. -/
theorem rows : Upto test 131072 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part128
