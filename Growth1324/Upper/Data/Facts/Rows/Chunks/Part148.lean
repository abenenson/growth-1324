import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part108

/-! Rows 151552 to 152575 of the row test, window 148 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part148` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part148
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[353,448,522,561,562,591,592,593,594,595],[148],[44,56,65,70,73,74],
    [4689,4690,4691,4692,4693,4694,4695,4696,4697,4698,4699,4700,4701,4702,4703,4704,4705,4706,4707,6313,6314,6315,
    6316,6317,6318,6319,6320,6321,6322,6323,6324,6325,6326,6327,6328,6329,6330,6331,7557,7558,7559,7560,7561,7562,
    7563,7564,7565,7566,7567,7568,7569,7570,7571,7572,7573,7574,8175,8182,8189,8456,8457,8458,8459,8460,8461,8462,
    8463,8464,8465,8466,8467,8468,8469,8470,8471,8472,8473,8474],[74],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 562 (.fork 522 (.fork 448 (.fork 353 (.one 353 Edges.chunk00353) (.one 448
    Edges.chunk00448)) (.one 522 Edges.chunk00522)) (.fork 561 (.one 561 Edges.chunk00561) (.one 562
    Edges.chunk00562))) (.fork 593 (.fork 592 (.fork 591 (.one 591 Edges.chunk00591) (.one 592 Edges.chunk00592))
    (.one 593 Edges.chunk00593)) (.fork 594 (.one 594 Edges.chunk00594) (.one 595 Edges.chunk00595))))
  gauge := ChunkTree.get (.one 148 Gauges.chunk00148)
  start := ChunkTree.get (.fork 65 (.fork 56 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 56
    OutputStarts.chunk00056)) (.one 65 OutputStarts.chunk00065)) (.fork 73 (.fork 70 (.one 70
    OutputStarts.chunk00070) (.one 73 OutputStarts.chunk00073)) (.one 74 OutputStarts.chunk00074)))
  out := ChunkTree.get (.fork 7557 (.fork 6313 (.fork 4698 (.fork 4693 (.fork 4691 (.fork 4690 (.fork 4689 (.one 4689
    Outputs.chunk04689) (.one 4690 Outputs.chunk04690)) (.one 4691 Outputs.chunk04691)) (.fork 4692 (.one 4692
    Outputs.chunk04692) (.one 4693 Outputs.chunk04693))) (.fork 4696 (.fork 4695 (.fork 4694 (.one 4694
    Outputs.chunk04694) (.one 4695 Outputs.chunk04695)) (.one 4696 Outputs.chunk04696)) (.fork 4697 (.one 4697
    Outputs.chunk04697) (.one 4698 Outputs.chunk04698)))) (.fork 4703 (.fork 4701 (.fork 4700 (.fork 4699 (.one 4699
    Outputs.chunk04699) (.one 4700 Outputs.chunk04700)) (.one 4701 Outputs.chunk04701)) (.fork 4702 (.one 4702
    Outputs.chunk04702) (.one 4703 Outputs.chunk04703))) (.fork 4706 (.fork 4705 (.fork 4704 (.one 4704
    Outputs.chunk04704) (.one 4705 Outputs.chunk04705)) (.one 4706 Outputs.chunk04706)) (.fork 4707 (.one 4707
    Outputs.chunk04707) (.one 6313 Outputs.chunk06313))))) (.fork 6323 (.fork 6318 (.fork 6316 (.fork 6315
    (.fork 6314 (.one 6314 Outputs.chunk06314) (.one 6315 Outputs.chunk06315)) (.one 6316 Outputs.chunk06316))
    (.fork 6317 (.one 6317 Outputs.chunk06317) (.one 6318 Outputs.chunk06318))) (.fork 6321 (.fork 6320 (.fork 6319
    (.one 6319 Outputs.chunk06319) (.one 6320 Outputs.chunk06320)) (.one 6321 Outputs.chunk06321)) (.fork 6322
    (.one 6322 Outputs.chunk06322) (.one 6323 Outputs.chunk06323)))) (.fork 6328 (.fork 6326 (.fork 6325 (.fork 6324
    (.one 6324 Outputs.chunk06324) (.one 6325 Outputs.chunk06325)) (.one 6326 Outputs.chunk06326)) (.fork 6327
    (.one 6327 Outputs.chunk06327) (.one 6328 Outputs.chunk06328))) (.fork 6330 (.fork 6329 (.one 6329
    Outputs.chunk06329) (.one 6330 Outputs.chunk06330)) (.fork 6331 (.one 6331 Outputs.chunk06331) (.one 7557
    Outputs.chunk07557)))))) (.fork 8189 (.fork 7567 (.fork 7562 (.fork 7560 (.fork 7559 (.fork 7558 (.one 7558
    Outputs.chunk07558) (.one 7559 Outputs.chunk07559)) (.one 7560 Outputs.chunk07560)) (.fork 7561 (.one 7561
    Outputs.chunk07561) (.one 7562 Outputs.chunk07562))) (.fork 7565 (.fork 7564 (.fork 7563 (.one 7563
    Outputs.chunk07563) (.one 7564 Outputs.chunk07564)) (.one 7565 Outputs.chunk07565)) (.fork 7566 (.one 7566
    Outputs.chunk07566) (.one 7567 Outputs.chunk07567)))) (.fork 7572 (.fork 7570 (.fork 7569 (.fork 7568 (.one 7568
    Outputs.chunk07568) (.one 7569 Outputs.chunk07569)) (.one 7570 Outputs.chunk07570)) (.fork 7571 (.one 7571
    Outputs.chunk07571) (.one 7572 Outputs.chunk07572))) (.fork 8175 (.fork 7574 (.fork 7573 (.one 7573
    Outputs.chunk07573) (.one 7574 Outputs.chunk07574)) (.one 8175 Outputs.chunk08175)) (.fork 8182 (.one 8182
    Outputs.chunk08182) (.one 8189 Outputs.chunk08189))))) (.fork 8465 (.fork 8460 (.fork 8458 (.fork 8457
    (.fork 8456 (.one 8456 Outputs.chunk08456) (.one 8457 Outputs.chunk08457)) (.one 8458 Outputs.chunk08458))
    (.fork 8459 (.one 8459 Outputs.chunk08459) (.one 8460 Outputs.chunk08460))) (.fork 8463 (.fork 8462 (.fork 8461
    (.one 8461 Outputs.chunk08461) (.one 8462 Outputs.chunk08462)) (.one 8463 Outputs.chunk08463)) (.fork 8464
    (.one 8464 Outputs.chunk08464) (.one 8465 Outputs.chunk08465)))) (.fork 8470 (.fork 8468 (.fork 8467 (.fork 8466
    (.one 8466 Outputs.chunk08466) (.one 8467 Outputs.chunk08467)) (.one 8468 Outputs.chunk08468)) (.fork 8469
    (.one 8469 Outputs.chunk08469) (.one 8470 Outputs.chunk08470))) (.fork 8472 (.fork 8471 (.one 8471
    Outputs.chunk08471) (.one 8472 Outputs.chunk08472)) (.fork 8473 (.one 8473 Outputs.chunk08473) (.one 8474
    Outputs.chunk08474)))))))
  cstart := ChunkTree.get (.one 74 CopyStarts.chunk00074)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 151552 to 151559. -/
theorem rows000 : run test 151552 8 = true := by decide +kernel
/-- Rows 151560 to 151567. -/
theorem rows001 : run test 151560 8 = true := by decide +kernel
/-- Rows 151568 to 151575. -/
theorem rows002 : run test 151568 8 = true := by decide +kernel
/-- Rows 151576 to 151583. -/
theorem rows003 : run test 151576 8 = true := by decide +kernel
/-- Rows 151584 to 151591. -/
theorem rows004 : run test 151584 8 = true := by decide +kernel
/-- Rows 151592 to 151599. -/
theorem rows005 : run test 151592 8 = true := by decide +kernel
/-- Rows 151600 to 151607. -/
theorem rows006 : run test 151600 8 = true := by decide +kernel
/-- Rows 151608 to 151615. -/
theorem rows007 : run test 151608 8 = true := by decide +kernel
/-- Rows 151616 to 151623. -/
theorem rows008 : run test 151616 8 = true := by decide +kernel
/-- Rows 151624 to 151631. -/
theorem rows009 : run test 151624 8 = true := by decide +kernel
/-- Rows 151632 to 151639. -/
theorem rows010 : run test 151632 8 = true := by decide +kernel
/-- Rows 151640 to 151647. -/
theorem rows011 : run test 151640 8 = true := by decide +kernel
/-- Rows 151648 to 151655. -/
theorem rows012 : run test 151648 8 = true := by decide +kernel
/-- Rows 151656 to 151663. -/
theorem rows013 : run test 151656 8 = true := by decide +kernel
/-- Rows 151664 to 151671. -/
theorem rows014 : run test 151664 8 = true := by decide +kernel
/-- Rows 151672 to 151679. -/
theorem rows015 : run test 151672 8 = true := by decide +kernel
/-- Rows 151680 to 151687. -/
theorem rows016 : run test 151680 8 = true := by decide +kernel
/-- Rows 151688 to 151695. -/
theorem rows017 : run test 151688 8 = true := by decide +kernel
/-- Rows 151696 to 151703. -/
theorem rows018 : run test 151696 8 = true := by decide +kernel
/-- Rows 151704 to 151711. -/
theorem rows019 : run test 151704 8 = true := by decide +kernel
/-- Rows 151712 to 151719. -/
theorem rows020 : run test 151712 8 = true := by decide +kernel
/-- Rows 151720 to 151727. -/
theorem rows021 : run test 151720 8 = true := by decide +kernel
/-- Rows 151728 to 151735. -/
theorem rows022 : run test 151728 8 = true := by decide +kernel
/-- Rows 151736 to 151743. -/
theorem rows023 : run test 151736 8 = true := by decide +kernel
/-- Rows 151744 to 151751. -/
theorem rows024 : run test 151744 8 = true := by decide +kernel
/-- Rows 151752 to 151759. -/
theorem rows025 : run test 151752 8 = true := by decide +kernel
/-- Rows 151760 to 151767. -/
theorem rows026 : run test 151760 8 = true := by decide +kernel
/-- Rows 151768 to 151775. -/
theorem rows027 : run test 151768 8 = true := by decide +kernel
/-- Rows 151776 to 151783. -/
theorem rows028 : run test 151776 8 = true := by decide +kernel
/-- Rows 151784 to 151791. -/
theorem rows029 : run test 151784 8 = true := by decide +kernel
/-- Rows 151792 to 151799. -/
theorem rows030 : run test 151792 8 = true := by decide +kernel
/-- Rows 151800 to 151807. -/
theorem rows031 : run test 151800 8 = true := by decide +kernel
/-- Rows 151808 to 151815. -/
theorem rows032 : run test 151808 8 = true := by decide +kernel
/-- Rows 151816 to 151823. -/
theorem rows033 : run test 151816 8 = true := by decide +kernel
/-- Rows 151824 to 151831. -/
theorem rows034 : run test 151824 8 = true := by decide +kernel
/-- Rows 151832 to 151839. -/
theorem rows035 : run test 151832 8 = true := by decide +kernel
/-- Rows 151840 to 151847. -/
theorem rows036 : run test 151840 8 = true := by decide +kernel
/-- Rows 151848 to 151855. -/
theorem rows037 : run test 151848 8 = true := by decide +kernel
/-- Rows 151856 to 151863. -/
theorem rows038 : run test 151856 8 = true := by decide +kernel
/-- Rows 151864 to 151871. -/
theorem rows039 : run test 151864 8 = true := by decide +kernel
/-- Rows 151872 to 151879. -/
theorem rows040 : run test 151872 8 = true := by decide +kernel
/-- Rows 151880 to 151887. -/
theorem rows041 : run test 151880 8 = true := by decide +kernel
/-- Rows 151888 to 151895. -/
theorem rows042 : run test 151888 8 = true := by decide +kernel
/-- Rows 151896 to 151903. -/
theorem rows043 : run test 151896 8 = true := by decide +kernel
/-- Rows 151904 to 151911. -/
theorem rows044 : run test 151904 8 = true := by decide +kernel
/-- Rows 151912 to 151919. -/
theorem rows045 : run test 151912 8 = true := by decide +kernel
/-- Rows 151920 to 151927. -/
theorem rows046 : run test 151920 8 = true := by decide +kernel
/-- Rows 151928 to 151935. -/
theorem rows047 : run test 151928 8 = true := by decide +kernel
/-- Rows 151936 to 151943. -/
theorem rows048 : run test 151936 8 = true := by decide +kernel
/-- Rows 151944 to 151951. -/
theorem rows049 : run test 151944 8 = true := by decide +kernel
/-- Rows 151952 to 151959. -/
theorem rows050 : run test 151952 8 = true := by decide +kernel
/-- Rows 151960 to 151967. -/
theorem rows051 : run test 151960 8 = true := by decide +kernel
/-- Rows 151968 to 151975. -/
theorem rows052 : run test 151968 8 = true := by decide +kernel
/-- Rows 151976 to 151983. -/
theorem rows053 : run test 151976 8 = true := by decide +kernel
/-- Rows 151984 to 151991. -/
theorem rows054 : run test 151984 8 = true := by decide +kernel
/-- Rows 151992 to 151999. -/
theorem rows055 : run test 151992 8 = true := by decide +kernel
/-- Rows 152000 to 152007. -/
theorem rows056 : run test 152000 8 = true := by decide +kernel
/-- Rows 152008 to 152015. -/
theorem rows057 : run test 152008 8 = true := by decide +kernel
/-- Rows 152016 to 152023. -/
theorem rows058 : run test 152016 8 = true := by decide +kernel
/-- Rows 152024 to 152031. -/
theorem rows059 : run test 152024 8 = true := by decide +kernel
/-- Rows 152032 to 152039. -/
theorem rows060 : run test 152032 8 = true := by decide +kernel
/-- Rows 152040 to 152047. -/
theorem rows061 : run test 152040 8 = true := by decide +kernel
/-- Rows 152048 to 152055. -/
theorem rows062 : run test 152048 8 = true := by decide +kernel
/-- Rows 152056 to 152063. -/
theorem rows063 : run test 152056 8 = true := by decide +kernel
/-- Rows 152064 to 152071. -/
theorem rows064 : run test 152064 8 = true := by decide +kernel
/-- Rows 152072 to 152079. -/
theorem rows065 : run test 152072 8 = true := by decide +kernel
/-- Rows 152080 to 152087. -/
theorem rows066 : run test 152080 8 = true := by decide +kernel
/-- Rows 152088 to 152095. -/
theorem rows067 : run test 152088 8 = true := by decide +kernel
/-- Rows 152096 to 152103. -/
theorem rows068 : run test 152096 8 = true := by decide +kernel
/-- Rows 152104 to 152111. -/
theorem rows069 : run test 152104 8 = true := by decide +kernel
/-- Rows 152112 to 152119. -/
theorem rows070 : run test 152112 8 = true := by decide +kernel
/-- Rows 152120 to 152127. -/
theorem rows071 : run test 152120 8 = true := by decide +kernel
/-- Rows 152128 to 152135. -/
theorem rows072 : run test 152128 8 = true := by decide +kernel
/-- Rows 152136 to 152143. -/
theorem rows073 : run test 152136 8 = true := by decide +kernel
/-- Rows 152144 to 152151. -/
theorem rows074 : run test 152144 8 = true := by decide +kernel
/-- Rows 152152 to 152159. -/
theorem rows075 : run test 152152 8 = true := by decide +kernel
/-- Rows 152160 to 152167. -/
theorem rows076 : run test 152160 8 = true := by decide +kernel
/-- Rows 152168 to 152175. -/
theorem rows077 : run test 152168 8 = true := by decide +kernel
/-- Rows 152176 to 152183. -/
theorem rows078 : run test 152176 8 = true := by decide +kernel
/-- Rows 152184 to 152191. -/
theorem rows079 : run test 152184 8 = true := by decide +kernel
/-- Rows 152192 to 152199. -/
theorem rows080 : run test 152192 8 = true := by decide +kernel
/-- Rows 152200 to 152207. -/
theorem rows081 : run test 152200 8 = true := by decide +kernel
/-- Rows 152208 to 152215. -/
theorem rows082 : run test 152208 8 = true := by decide +kernel
/-- Rows 152216 to 152223. -/
theorem rows083 : run test 152216 8 = true := by decide +kernel
/-- Rows 152224 to 152231. -/
theorem rows084 : run test 152224 8 = true := by decide +kernel
/-- Rows 152232 to 152239. -/
theorem rows085 : run test 152232 8 = true := by decide +kernel
/-- Rows 152240 to 152247. -/
theorem rows086 : run test 152240 8 = true := by decide +kernel
/-- Rows 152248 to 152255. -/
theorem rows087 : run test 152248 8 = true := by decide +kernel
/-- Rows 152256 to 152263. -/
theorem rows088 : run test 152256 8 = true := by decide +kernel
/-- Rows 152264 to 152271. -/
theorem rows089 : run test 152264 8 = true := by decide +kernel
/-- Rows 152272 to 152279. -/
theorem rows090 : run test 152272 8 = true := by decide +kernel
/-- Rows 152280 to 152287. -/
theorem rows091 : run test 152280 8 = true := by decide +kernel
/-- Rows 152288 to 152295. -/
theorem rows092 : run test 152288 8 = true := by decide +kernel
/-- Rows 152296 to 152303. -/
theorem rows093 : run test 152296 8 = true := by decide +kernel
/-- Rows 152304 to 152311. -/
theorem rows094 : run test 152304 8 = true := by decide +kernel
/-- Rows 152312 to 152319. -/
theorem rows095 : run test 152312 8 = true := by decide +kernel
/-- Rows 152320 to 152327. -/
theorem rows096 : run test 152320 8 = true := by decide +kernel
/-- Rows 152328 to 152335. -/
theorem rows097 : run test 152328 8 = true := by decide +kernel
/-- Rows 152336 to 152343. -/
theorem rows098 : run test 152336 8 = true := by decide +kernel
/-- Rows 152344 to 152351. -/
theorem rows099 : run test 152344 8 = true := by decide +kernel
/-- Rows 152352 to 152359. -/
theorem rows100 : run test 152352 8 = true := by decide +kernel
/-- Rows 152360 to 152367. -/
theorem rows101 : run test 152360 8 = true := by decide +kernel
/-- Rows 152368 to 152375. -/
theorem rows102 : run test 152368 8 = true := by decide +kernel
/-- Rows 152376 to 152383. -/
theorem rows103 : run test 152376 8 = true := by decide +kernel
/-- Rows 152384 to 152391. -/
theorem rows104 : run test 152384 8 = true := by decide +kernel
/-- Rows 152392 to 152399. -/
theorem rows105 : run test 152392 8 = true := by decide +kernel
/-- Rows 152400 to 152407. -/
theorem rows106 : run test 152400 8 = true := by decide +kernel
/-- Rows 152408 to 152415. -/
theorem rows107 : run test 152408 8 = true := by decide +kernel
/-- Rows 152416 to 152423. -/
theorem rows108 : run test 152416 8 = true := by decide +kernel
/-- Rows 152424 to 152431. -/
theorem rows109 : run test 152424 8 = true := by decide +kernel
/-- Rows 152432 to 152439. -/
theorem rows110 : run test 152432 8 = true := by decide +kernel
/-- Rows 152440 to 152447. -/
theorem rows111 : run test 152440 8 = true := by decide +kernel
/-- Rows 152448 to 152455. -/
theorem rows112 : run test 152448 8 = true := by decide +kernel
/-- Rows 152456 to 152463. -/
theorem rows113 : run test 152456 8 = true := by decide +kernel
/-- Rows 152464 to 152471. -/
theorem rows114 : run test 152464 8 = true := by decide +kernel
/-- Rows 152472 to 152479. -/
theorem rows115 : run test 152472 8 = true := by decide +kernel
/-- Rows 152480 to 152487. -/
theorem rows116 : run test 152480 8 = true := by decide +kernel
/-- Rows 152488 to 152495. -/
theorem rows117 : run test 152488 8 = true := by decide +kernel
/-- Rows 152496 to 152503. -/
theorem rows118 : run test 152496 8 = true := by decide +kernel
/-- Rows 152504 to 152511. -/
theorem rows119 : run test 152504 8 = true := by decide +kernel
/-- Rows 152512 to 152519. -/
theorem rows120 : run test 152512 8 = true := by decide +kernel
/-- Rows 152520 to 152527. -/
theorem rows121 : run test 152520 8 = true := by decide +kernel
/-- Rows 152528 to 152535. -/
theorem rows122 : run test 152528 8 = true := by decide +kernel
/-- Rows 152536 to 152543. -/
theorem rows123 : run test 152536 8 = true := by decide +kernel
/-- Rows 152544 to 152551. -/
theorem rows124 : run test 152544 8 = true := by decide +kernel
/-- Rows 152552 to 152559. -/
theorem rows125 : run test 152552 8 = true := by decide +kernel
/-- Rows 152560 to 152567. -/
theorem rows126 : run test 152560 8 = true := by decide +kernel
/-- Rows 152568 to 152575. -/
theorem rows127 : run test 152568 8 = true := by decide +kernel

/-- Rows 151552 to 151679 pass. -/
theorem upto0016 : Upto test 151552 128 :=
  Upto.nil (p := test) (a := 151552) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 151552 to 151807 pass. -/
theorem upto0032 : Upto test 151552 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 151552 to 151935 pass. -/
theorem upto0048 : Upto test 151552 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 151552 to 152063 pass. -/
theorem upto0064 : Upto test 151552 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 151552 to 152191 pass. -/
theorem upto0080 : Upto test 151552 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 151552 to 152319 pass. -/
theorem upto0096 : Upto test 151552 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 151552 to 152447 pass. -/
theorem upto0112 : Upto test 151552 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 151552 to 152575 pass. -/
theorem rows : Upto test 151552 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part148
