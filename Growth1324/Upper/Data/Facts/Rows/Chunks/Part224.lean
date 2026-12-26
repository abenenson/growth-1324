import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part149

/-! Rows 229376 to 230399 of the row test, window 224 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part224` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part224
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[365,384,717,724,725,872,879,895,896,897,898,899],[224],[45,48,89,90,
    109,111,112],[4979,4980,4981,4982,5253,5254,5255,5256,5257,5258,5259,5261,5262,5263,5264,5265,5266,5267,5268,5269,
    9802,9803,9804,9849,9850,9851,9852,9853,9854,9855,9856,9857,9858,9859,9860,9861,9862,9863,9864,11487,11488,11534,
    11535,11536,11537,11538,11539,11541,11543,11544,11545,11546,11547,11548,11662,11663,11664,11665,11666,11667,11668,
    11669,11670,11671,11672,11673,11674,11675,11676,11677,11678,11679,11680,11681,11682,11683,11684],[45,48,90,109,
    112],[429,434,687,688,797,798,799],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 872 (.fork 717 (.fork 384 (.fork 365 (.one 365 Edges.chunk00365) (.one 384
    Edges.chunk00384)) (.one 717 Edges.chunk00717)) (.fork 725 (.fork 724 (.one 724 Edges.chunk00724) (.one 725
    Edges.chunk00725)) (.one 872 Edges.chunk00872))) (.fork 896 (.fork 895 (.fork 879 (.one 879 Edges.chunk00879)
    (.one 895 Edges.chunk00895)) (.one 896 Edges.chunk00896)) (.fork 898 (.fork 897 (.one 897 Edges.chunk00897)
    (.one 898 Edges.chunk00898)) (.one 899 Edges.chunk00899))))
  gauge := ChunkTree.get (.one 224 Gauges.chunk00224)
  start := ChunkTree.get (.fork 90 (.fork 48 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 48
    OutputStarts.chunk00048)) (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 90 OutputStarts.chunk00090)))
    (.fork 111 (.fork 109 (.one 109 OutputStarts.chunk00109) (.one 111 OutputStarts.chunk00111)) (.one 112
    OutputStarts.chunk00112)))
  out := ChunkTree.get (.fork 9864 (.fork 5269 (.fork 5258 (.fork 5253 (.fork 4981 (.fork 4980 (.fork 4979 (.one 4979
    Outputs.chunk04979) (.one 4980 Outputs.chunk04980)) (.one 4981 Outputs.chunk04981)) (.fork 4982 (.one 4982
    Outputs.chunk04982) (.one 5253 Outputs.chunk05253))) (.fork 5256 (.fork 5255 (.fork 5254 (.one 5254
    Outputs.chunk05254) (.one 5255 Outputs.chunk05255)) (.one 5256 Outputs.chunk05256)) (.fork 5257 (.one 5257
    Outputs.chunk05257) (.one 5258 Outputs.chunk05258)))) (.fork 5264 (.fork 5262 (.fork 5261 (.fork 5259 (.one 5259
    Outputs.chunk05259) (.one 5261 Outputs.chunk05261)) (.one 5262 Outputs.chunk05262)) (.fork 5263 (.one 5263
    Outputs.chunk05263) (.one 5264 Outputs.chunk05264))) (.fork 5267 (.fork 5266 (.fork 5265 (.one 5265
    Outputs.chunk05265) (.one 5266 Outputs.chunk05266)) (.one 5267 Outputs.chunk05267)) (.fork 5268 (.one 5268
    Outputs.chunk05268) (.one 5269 Outputs.chunk05269))))) (.fork 9855 (.fork 9850 (.fork 9804 (.fork 9803
    (.fork 9802 (.one 9802 Outputs.chunk09802) (.one 9803 Outputs.chunk09803)) (.one 9804 Outputs.chunk09804))
    (.fork 9849 (.one 9849 Outputs.chunk09849) (.one 9850 Outputs.chunk09850))) (.fork 9853 (.fork 9852 (.fork 9851
    (.one 9851 Outputs.chunk09851) (.one 9852 Outputs.chunk09852)) (.one 9853 Outputs.chunk09853)) (.fork 9854
    (.one 9854 Outputs.chunk09854) (.one 9855 Outputs.chunk09855)))) (.fork 9860 (.fork 9858 (.fork 9857 (.fork 9856
    (.one 9856 Outputs.chunk09856) (.one 9857 Outputs.chunk09857)) (.one 9858 Outputs.chunk09858)) (.fork 9859
    (.one 9859 Outputs.chunk09859) (.one 9860 Outputs.chunk09860))) (.fork 9862 (.fork 9861 (.one 9861
    Outputs.chunk09861) (.one 9862 Outputs.chunk09862)) (.fork 9863 (.one 9863 Outputs.chunk09863) (.one 9864
    Outputs.chunk09864)))))) (.fork 11665 (.fork 11543 (.fork 11536 (.fork 11534 (.fork 11488 (.fork 11487
    (.one 11487 Outputs.chunk11487) (.one 11488 Outputs.chunk11488)) (.one 11534 Outputs.chunk11534)) (.fork 11535
    (.one 11535 Outputs.chunk11535) (.one 11536 Outputs.chunk11536))) (.fork 11539 (.fork 11538 (.fork 11537
    (.one 11537 Outputs.chunk11537) (.one 11538 Outputs.chunk11538)) (.one 11539 Outputs.chunk11539)) (.fork 11541
    (.one 11541 Outputs.chunk11541) (.one 11543 Outputs.chunk11543)))) (.fork 11548 (.fork 11546 (.fork 11545
    (.fork 11544 (.one 11544 Outputs.chunk11544) (.one 11545 Outputs.chunk11545)) (.one 11546 Outputs.chunk11546))
    (.fork 11547 (.one 11547 Outputs.chunk11547) (.one 11548 Outputs.chunk11548))) (.fork 11663 (.fork 11662
    (.one 11662 Outputs.chunk11662) (.one 11663 Outputs.chunk11663)) (.fork 11664 (.one 11664 Outputs.chunk11664)
    (.one 11665 Outputs.chunk11665))))) (.fork 11675 (.fork 11670 (.fork 11668 (.fork 11667 (.fork 11666 (.one 11666
    Outputs.chunk11666) (.one 11667 Outputs.chunk11667)) (.one 11668 Outputs.chunk11668)) (.fork 11669 (.one 11669
    Outputs.chunk11669) (.one 11670 Outputs.chunk11670))) (.fork 11673 (.fork 11672 (.fork 11671 (.one 11671
    Outputs.chunk11671) (.one 11672 Outputs.chunk11672)) (.one 11673 Outputs.chunk11673)) (.fork 11674 (.one 11674
    Outputs.chunk11674) (.one 11675 Outputs.chunk11675)))) (.fork 11680 (.fork 11678 (.fork 11677 (.fork 11676
    (.one 11676 Outputs.chunk11676) (.one 11677 Outputs.chunk11677)) (.one 11678 Outputs.chunk11678)) (.fork 11679
    (.one 11679 Outputs.chunk11679) (.one 11680 Outputs.chunk11680))) (.fork 11682 (.fork 11681 (.one 11681
    Outputs.chunk11681) (.one 11682 Outputs.chunk11682)) (.fork 11683 (.one 11683 Outputs.chunk11683) (.one 11684
    Outputs.chunk11684)))))))
  cstart := ChunkTree.get (.fork 90 (.fork 48 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 48
    CopyStarts.chunk00048)) (.one 90 CopyStarts.chunk00090)) (.fork 109 (.one 109 CopyStarts.chunk00109) (.one 112
    CopyStarts.chunk00112)))
  copy := ChunkTree.get (.fork 688 (.fork 434 (.fork 429 (.one 429 Copies.chunk00429) (.one 434 Copies.chunk00434))
    (.fork 687 (.one 687 Copies.chunk00687) (.one 688 Copies.chunk00688))) (.fork 798 (.fork 797 (.one 797
    Copies.chunk00797) (.one 798 Copies.chunk00798)) (.one 799 Copies.chunk00799)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 229376 to 229383. -/
theorem rows000 : run test 229376 8 = true := by decide +kernel
/-- Rows 229384 to 229391. -/
theorem rows001 : run test 229384 8 = true := by decide +kernel
/-- Rows 229392 to 229399. -/
theorem rows002 : run test 229392 8 = true := by decide +kernel
/-- Rows 229400 to 229407. -/
theorem rows003 : run test 229400 8 = true := by decide +kernel
/-- Rows 229408 to 229415. -/
theorem rows004 : run test 229408 8 = true := by decide +kernel
/-- Rows 229416 to 229423. -/
theorem rows005 : run test 229416 8 = true := by decide +kernel
/-- Rows 229424 to 229431. -/
theorem rows006 : run test 229424 8 = true := by decide +kernel
/-- Rows 229432 to 229439. -/
theorem rows007 : run test 229432 8 = true := by decide +kernel
/-- Rows 229440 to 229447. -/
theorem rows008 : run test 229440 8 = true := by decide +kernel
/-- Rows 229448 to 229455. -/
theorem rows009 : run test 229448 8 = true := by decide +kernel
/-- Rows 229456 to 229463. -/
theorem rows010 : run test 229456 8 = true := by decide +kernel
/-- Rows 229464 to 229471. -/
theorem rows011 : run test 229464 8 = true := by decide +kernel
/-- Rows 229472 to 229479. -/
theorem rows012 : run test 229472 8 = true := by decide +kernel
/-- Rows 229480 to 229487. -/
theorem rows013 : run test 229480 8 = true := by decide +kernel
/-- Rows 229488 to 229495. -/
theorem rows014 : run test 229488 8 = true := by decide +kernel
/-- Rows 229496 to 229503. -/
theorem rows015 : run test 229496 8 = true := by decide +kernel
/-- Rows 229504 to 229511. -/
theorem rows016 : run test 229504 8 = true := by decide +kernel
/-- Rows 229512 to 229519. -/
theorem rows017 : run test 229512 8 = true := by decide +kernel
/-- Rows 229520 to 229527. -/
theorem rows018 : run test 229520 8 = true := by decide +kernel
/-- Rows 229528 to 229535. -/
theorem rows019 : run test 229528 8 = true := by decide +kernel
/-- Rows 229536 to 229543. -/
theorem rows020 : run test 229536 8 = true := by decide +kernel
/-- Rows 229544 to 229551. -/
theorem rows021 : run test 229544 8 = true := by decide +kernel
/-- Rows 229552 to 229559. -/
theorem rows022 : run test 229552 8 = true := by decide +kernel
/-- Rows 229560 to 229567. -/
theorem rows023 : run test 229560 8 = true := by decide +kernel
/-- Rows 229568 to 229575. -/
theorem rows024 : run test 229568 8 = true := by decide +kernel
/-- Rows 229576 to 229583. -/
theorem rows025 : run test 229576 8 = true := by decide +kernel
/-- Rows 229584 to 229591. -/
theorem rows026 : run test 229584 8 = true := by decide +kernel
/-- Rows 229592 to 229599. -/
theorem rows027 : run test 229592 8 = true := by decide +kernel
/-- Rows 229600 to 229607. -/
theorem rows028 : run test 229600 8 = true := by decide +kernel
/-- Rows 229608 to 229615. -/
theorem rows029 : run test 229608 8 = true := by decide +kernel
/-- Rows 229616 to 229623. -/
theorem rows030 : run test 229616 8 = true := by decide +kernel
/-- Rows 229624 to 229631. -/
theorem rows031 : run test 229624 8 = true := by decide +kernel
/-- Rows 229632 to 229639. -/
theorem rows032 : run test 229632 8 = true := by decide +kernel
/-- Rows 229640 to 229647. -/
theorem rows033 : run test 229640 8 = true := by decide +kernel
/-- Rows 229648 to 229655. -/
theorem rows034 : run test 229648 8 = true := by decide +kernel
/-- Rows 229656 to 229663. -/
theorem rows035 : run test 229656 8 = true := by decide +kernel
/-- Rows 229664 to 229671. -/
theorem rows036 : run test 229664 8 = true := by decide +kernel
/-- Rows 229672 to 229679. -/
theorem rows037 : run test 229672 8 = true := by decide +kernel
/-- Rows 229680 to 229687. -/
theorem rows038 : run test 229680 8 = true := by decide +kernel
/-- Rows 229688 to 229695. -/
theorem rows039 : run test 229688 8 = true := by decide +kernel
/-- Rows 229696 to 229703. -/
theorem rows040 : run test 229696 8 = true := by decide +kernel
/-- Rows 229704 to 229711. -/
theorem rows041 : run test 229704 8 = true := by decide +kernel
/-- Rows 229712 to 229719. -/
theorem rows042 : run test 229712 8 = true := by decide +kernel
/-- Rows 229720 to 229727. -/
theorem rows043 : run test 229720 8 = true := by decide +kernel
/-- Rows 229728 to 229735. -/
theorem rows044 : run test 229728 8 = true := by decide +kernel
/-- Rows 229736 to 229743. -/
theorem rows045 : run test 229736 8 = true := by decide +kernel
/-- Rows 229744 to 229751. -/
theorem rows046 : run test 229744 8 = true := by decide +kernel
/-- Rows 229752 to 229759. -/
theorem rows047 : run test 229752 8 = true := by decide +kernel
/-- Rows 229760 to 229767. -/
theorem rows048 : run test 229760 8 = true := by decide +kernel
/-- Rows 229768 to 229775. -/
theorem rows049 : run test 229768 8 = true := by decide +kernel
/-- Rows 229776 to 229783. -/
theorem rows050 : run test 229776 8 = true := by decide +kernel
/-- Rows 229784 to 229791. -/
theorem rows051 : run test 229784 8 = true := by decide +kernel
/-- Rows 229792 to 229799. -/
theorem rows052 : run test 229792 8 = true := by decide +kernel
/-- Rows 229800 to 229807. -/
theorem rows053 : run test 229800 8 = true := by decide +kernel
/-- Rows 229808 to 229815. -/
theorem rows054 : run test 229808 8 = true := by decide +kernel
/-- Rows 229816 to 229823. -/
theorem rows055 : run test 229816 8 = true := by decide +kernel
/-- Rows 229824 to 229831. -/
theorem rows056 : run test 229824 8 = true := by decide +kernel
/-- Rows 229832 to 229839. -/
theorem rows057 : run test 229832 8 = true := by decide +kernel
/-- Rows 229840 to 229847. -/
theorem rows058 : run test 229840 8 = true := by decide +kernel
/-- Rows 229848 to 229855. -/
theorem rows059 : run test 229848 8 = true := by decide +kernel
/-- Rows 229856 to 229863. -/
theorem rows060 : run test 229856 8 = true := by decide +kernel
/-- Rows 229864 to 229871. -/
theorem rows061 : run test 229864 8 = true := by decide +kernel
/-- Rows 229872 to 229879. -/
theorem rows062 : run test 229872 8 = true := by decide +kernel
/-- Rows 229880 to 229887. -/
theorem rows063 : run test 229880 8 = true := by decide +kernel
/-- Rows 229888 to 229895. -/
theorem rows064 : run test 229888 8 = true := by decide +kernel
/-- Rows 229896 to 229903. -/
theorem rows065 : run test 229896 8 = true := by decide +kernel
/-- Rows 229904 to 229911. -/
theorem rows066 : run test 229904 8 = true := by decide +kernel
/-- Rows 229912 to 229919. -/
theorem rows067 : run test 229912 8 = true := by decide +kernel
/-- Rows 229920 to 229927. -/
theorem rows068 : run test 229920 8 = true := by decide +kernel
/-- Rows 229928 to 229935. -/
theorem rows069 : run test 229928 8 = true := by decide +kernel
/-- Rows 229936 to 229943. -/
theorem rows070 : run test 229936 8 = true := by decide +kernel
/-- Rows 229944 to 229951. -/
theorem rows071 : run test 229944 8 = true := by decide +kernel
/-- Rows 229952 to 229959. -/
theorem rows072 : run test 229952 8 = true := by decide +kernel
/-- Rows 229960 to 229967. -/
theorem rows073 : run test 229960 8 = true := by decide +kernel
/-- Rows 229968 to 229975. -/
theorem rows074 : run test 229968 8 = true := by decide +kernel
/-- Rows 229976 to 229983. -/
theorem rows075 : run test 229976 8 = true := by decide +kernel
/-- Rows 229984 to 229991. -/
theorem rows076 : run test 229984 8 = true := by decide +kernel
/-- Rows 229992 to 229999. -/
theorem rows077 : run test 229992 8 = true := by decide +kernel
/-- Rows 230000 to 230007. -/
theorem rows078 : run test 230000 8 = true := by decide +kernel
/-- Rows 230008 to 230015. -/
theorem rows079 : run test 230008 8 = true := by decide +kernel
/-- Rows 230016 to 230023. -/
theorem rows080 : run test 230016 8 = true := by decide +kernel
/-- Rows 230024 to 230031. -/
theorem rows081 : run test 230024 8 = true := by decide +kernel
/-- Rows 230032 to 230039. -/
theorem rows082 : run test 230032 8 = true := by decide +kernel
/-- Rows 230040 to 230047. -/
theorem rows083 : run test 230040 8 = true := by decide +kernel
/-- Rows 230048 to 230055. -/
theorem rows084 : run test 230048 8 = true := by decide +kernel
/-- Rows 230056 to 230063. -/
theorem rows085 : run test 230056 8 = true := by decide +kernel
/-- Rows 230064 to 230071. -/
theorem rows086 : run test 230064 8 = true := by decide +kernel
/-- Rows 230072 to 230079. -/
theorem rows087 : run test 230072 8 = true := by decide +kernel
/-- Rows 230080 to 230087. -/
theorem rows088 : run test 230080 8 = true := by decide +kernel
/-- Rows 230088 to 230095. -/
theorem rows089 : run test 230088 8 = true := by decide +kernel
/-- Rows 230096 to 230103. -/
theorem rows090 : run test 230096 8 = true := by decide +kernel
/-- Rows 230104 to 230111. -/
theorem rows091 : run test 230104 8 = true := by decide +kernel
/-- Rows 230112 to 230119. -/
theorem rows092 : run test 230112 8 = true := by decide +kernel
/-- Rows 230120 to 230127. -/
theorem rows093 : run test 230120 8 = true := by decide +kernel
/-- Rows 230128 to 230135. -/
theorem rows094 : run test 230128 8 = true := by decide +kernel
/-- Rows 230136 to 230143. -/
theorem rows095 : run test 230136 8 = true := by decide +kernel
/-- Rows 230144 to 230151. -/
theorem rows096 : run test 230144 8 = true := by decide +kernel
/-- Rows 230152 to 230159. -/
theorem rows097 : run test 230152 8 = true := by decide +kernel
/-- Rows 230160 to 230167. -/
theorem rows098 : run test 230160 8 = true := by decide +kernel
/-- Rows 230168 to 230175. -/
theorem rows099 : run test 230168 8 = true := by decide +kernel
/-- Rows 230176 to 230183. -/
theorem rows100 : run test 230176 8 = true := by decide +kernel
/-- Rows 230184 to 230191. -/
theorem rows101 : run test 230184 8 = true := by decide +kernel
/-- Rows 230192 to 230199. -/
theorem rows102 : run test 230192 8 = true := by decide +kernel
/-- Rows 230200 to 230207. -/
theorem rows103 : run test 230200 8 = true := by decide +kernel
/-- Rows 230208 to 230215. -/
theorem rows104 : run test 230208 8 = true := by decide +kernel
/-- Rows 230216 to 230223. -/
theorem rows105 : run test 230216 8 = true := by decide +kernel
/-- Rows 230224 to 230231. -/
theorem rows106 : run test 230224 8 = true := by decide +kernel
/-- Rows 230232 to 230239. -/
theorem rows107 : run test 230232 8 = true := by decide +kernel
/-- Rows 230240 to 230247. -/
theorem rows108 : run test 230240 8 = true := by decide +kernel
/-- Rows 230248 to 230255. -/
theorem rows109 : run test 230248 8 = true := by decide +kernel
/-- Rows 230256 to 230263. -/
theorem rows110 : run test 230256 8 = true := by decide +kernel
/-- Rows 230264 to 230271. -/
theorem rows111 : run test 230264 8 = true := by decide +kernel
/-- Rows 230272 to 230279. -/
theorem rows112 : run test 230272 8 = true := by decide +kernel
/-- Rows 230280 to 230287. -/
theorem rows113 : run test 230280 8 = true := by decide +kernel
/-- Rows 230288 to 230295. -/
theorem rows114 : run test 230288 8 = true := by decide +kernel
/-- Rows 230296 to 230303. -/
theorem rows115 : run test 230296 8 = true := by decide +kernel
/-- Rows 230304 to 230311. -/
theorem rows116 : run test 230304 8 = true := by decide +kernel
/-- Rows 230312 to 230319. -/
theorem rows117 : run test 230312 8 = true := by decide +kernel
/-- Rows 230320 to 230327. -/
theorem rows118 : run test 230320 8 = true := by decide +kernel
/-- Rows 230328 to 230335. -/
theorem rows119 : run test 230328 8 = true := by decide +kernel
/-- Rows 230336 to 230343. -/
theorem rows120 : run test 230336 8 = true := by decide +kernel
/-- Rows 230344 to 230351. -/
theorem rows121 : run test 230344 8 = true := by decide +kernel
/-- Rows 230352 to 230359. -/
theorem rows122 : run test 230352 8 = true := by decide +kernel
/-- Rows 230360 to 230367. -/
theorem rows123 : run test 230360 8 = true := by decide +kernel
/-- Rows 230368 to 230375. -/
theorem rows124 : run test 230368 8 = true := by decide +kernel
/-- Rows 230376 to 230383. -/
theorem rows125 : run test 230376 8 = true := by decide +kernel
/-- Rows 230384 to 230391. -/
theorem rows126 : run test 230384 8 = true := by decide +kernel
/-- Rows 230392 to 230399. -/
theorem rows127 : run test 230392 8 = true := by decide +kernel

/-- Rows 229376 to 229503 pass. -/
theorem upto0016 : Upto test 229376 128 :=
  Upto.nil (p := test) (a := 229376) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 229376 to 229631 pass. -/
theorem upto0032 : Upto test 229376 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 229376 to 229759 pass. -/
theorem upto0048 : Upto test 229376 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 229376 to 229887 pass. -/
theorem upto0064 : Upto test 229376 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 229376 to 230015 pass. -/
theorem upto0080 : Upto test 229376 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 229376 to 230143 pass. -/
theorem upto0096 : Upto test 229376 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 229376 to 230271 pass. -/
theorem upto0112 : Upto test 229376 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 229376 to 230399 pass. -/
theorem rows : Upto test 229376 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part224
