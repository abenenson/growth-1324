import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part149
import Growth1324.Upper.Data.Rows.Outputs.Part150

/-! Rows 230400 to 231423 of the row test, window 225 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part225` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part225
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[365,367,381,401,717,718,719,721,872,874,876,889,890,892,899,900,901,
    902,903],[225],[45,47,50,89,90,109,111,112,113],[4982,4983,4984,4985,4986,5037,5038,5039,5040,5041,5042,5043,5188,
    5189,5190,5191,5192,5193,5194,5442,9805,9806,9807,9808,9815,9816,9817,9818,9819,9820,9821,9822,9828,9829,9830,
    9831,9832,9833,9834,9835,11489,11490,11491,11492,11502,11503,11504,11505,11515,11516,11517,11518,11519,11615,
    11629,11642,11682,11683,11684,11685,11686,11687,11688,11689,11690,11691,11692,11693,11694,11695,11696,11697,11698,
    11699,11700],[45,47,109,112,113],[430,431,797],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 874 (.fork 717 (.fork 381 (.fork 367 (.fork 365 (.one 365 Edges.chunk00365) (.one 367
    Edges.chunk00367)) (.one 381 Edges.chunk00381)) (.fork 401 (.one 401 Edges.chunk00401) (.one 717
    Edges.chunk00717))) (.fork 721 (.fork 719 (.fork 718 (.one 718 Edges.chunk00718) (.one 719 Edges.chunk00719))
    (.one 721 Edges.chunk00721)) (.fork 872 (.one 872 Edges.chunk00872) (.one 874 Edges.chunk00874)))) (.fork 899
    (.fork 890 (.fork 889 (.fork 876 (.one 876 Edges.chunk00876) (.one 889 Edges.chunk00889)) (.one 890
    Edges.chunk00890)) (.fork 892 (.one 892 Edges.chunk00892) (.one 899 Edges.chunk00899))) (.fork 901 (.fork 900
    (.one 900 Edges.chunk00900) (.one 901 Edges.chunk00901)) (.fork 902 (.one 902 Edges.chunk00902) (.one 903
    Edges.chunk00903)))))
  gauge := ChunkTree.get (.one 225 Gauges.chunk00225)
  start := ChunkTree.get (.fork 90 (.fork 50 (.fork 47 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 47
    OutputStarts.chunk00047)) (.one 50 OutputStarts.chunk00050)) (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 90
    OutputStarts.chunk00090))) (.fork 111 (.fork 109 (.one 109 OutputStarts.chunk00109) (.one 111
    OutputStarts.chunk00111)) (.fork 112 (.one 112 OutputStarts.chunk00112) (.one 113 OutputStarts.chunk00113))))
  out := ChunkTree.get (.fork 9833 (.fork 5194 (.fork 5041 (.fork 4986 (.fork 4984 (.fork 4983 (.fork 4982 (.one 4982
    Outputs.chunk04982) (.one 4983 Outputs.chunk04983)) (.one 4984 Outputs.chunk04984)) (.fork 4985 (.one 4985
    Outputs.chunk04985) (.one 4986 Outputs.chunk04986))) (.fork 5039 (.fork 5038 (.fork 5037 (.one 5037
    Outputs.chunk05037) (.one 5038 Outputs.chunk05038)) (.one 5039 Outputs.chunk05039)) (.fork 5040 (.one 5040
    Outputs.chunk05040) (.one 5041 Outputs.chunk05041)))) (.fork 5190 (.fork 5188 (.fork 5043 (.fork 5042 (.one 5042
    Outputs.chunk05042) (.one 5043 Outputs.chunk05043)) (.one 5188 Outputs.chunk05188)) (.fork 5189 (.one 5189
    Outputs.chunk05189) (.one 5190 Outputs.chunk05190))) (.fork 5192 (.fork 5191 (.one 5191 Outputs.chunk05191)
    (.one 5192 Outputs.chunk05192)) (.fork 5193 (.one 5193 Outputs.chunk05193) (.one 5194 Outputs.chunk05194)))))
    (.fork 9819 (.fork 9808 (.fork 9806 (.fork 9805 (.fork 5442 (.one 5442 Outputs.chunk05442) (.one 9805
    Outputs.chunk09805)) (.one 9806 Outputs.chunk09806)) (.fork 9807 (.one 9807 Outputs.chunk09807) (.one 9808
    Outputs.chunk09808))) (.fork 9817 (.fork 9816 (.fork 9815 (.one 9815 Outputs.chunk09815) (.one 9816
    Outputs.chunk09816)) (.one 9817 Outputs.chunk09817)) (.fork 9818 (.one 9818 Outputs.chunk09818) (.one 9819
    Outputs.chunk09819)))) (.fork 9829 (.fork 9822 (.fork 9821 (.fork 9820 (.one 9820 Outputs.chunk09820) (.one 9821
    Outputs.chunk09821)) (.one 9822 Outputs.chunk09822)) (.fork 9828 (.one 9828 Outputs.chunk09828) (.one 9829
    Outputs.chunk09829))) (.fork 9831 (.fork 9830 (.one 9830 Outputs.chunk09830) (.one 9831 Outputs.chunk09831))
    (.fork 9832 (.one 9832 Outputs.chunk09832) (.one 9833 Outputs.chunk09833)))))) (.fork 11682 (.fork 11505
    (.fork 11491 (.fork 11489 (.fork 9835 (.fork 9834 (.one 9834 Outputs.chunk09834) (.one 9835 Outputs.chunk09835))
    (.one 11489 Outputs.chunk11489)) (.fork 11490 (.one 11490 Outputs.chunk11490) (.one 11491 Outputs.chunk11491)))
    (.fork 11503 (.fork 11502 (.fork 11492 (.one 11492 Outputs.chunk11492) (.one 11502 Outputs.chunk11502))
    (.one 11503 Outputs.chunk11503)) (.fork 11504 (.one 11504 Outputs.chunk11504) (.one 11505 Outputs.chunk11505))))
    (.fork 11519 (.fork 11517 (.fork 11516 (.fork 11515 (.one 11515 Outputs.chunk11515) (.one 11516
    Outputs.chunk11516)) (.one 11517 Outputs.chunk11517)) (.fork 11518 (.one 11518 Outputs.chunk11518) (.one 11519
    Outputs.chunk11519))) (.fork 11629 (.fork 11615 (.one 11615 Outputs.chunk11615) (.one 11629 Outputs.chunk11629))
    (.fork 11642 (.one 11642 Outputs.chunk11642) (.one 11682 Outputs.chunk11682))))) (.fork 11691 (.fork 11687
    (.fork 11685 (.fork 11684 (.fork 11683 (.one 11683 Outputs.chunk11683) (.one 11684 Outputs.chunk11684))
    (.one 11685 Outputs.chunk11685)) (.fork 11686 (.one 11686 Outputs.chunk11686) (.one 11687 Outputs.chunk11687)))
    (.fork 11689 (.fork 11688 (.one 11688 Outputs.chunk11688) (.one 11689 Outputs.chunk11689)) (.fork 11690
    (.one 11690 Outputs.chunk11690) (.one 11691 Outputs.chunk11691)))) (.fork 11696 (.fork 11694 (.fork 11693
    (.fork 11692 (.one 11692 Outputs.chunk11692) (.one 11693 Outputs.chunk11693)) (.one 11694 Outputs.chunk11694))
    (.fork 11695 (.one 11695 Outputs.chunk11695) (.one 11696 Outputs.chunk11696))) (.fork 11698 (.fork 11697
    (.one 11697 Outputs.chunk11697) (.one 11698 Outputs.chunk11698)) (.fork 11699 (.one 11699 Outputs.chunk11699)
    (.one 11700 Outputs.chunk11700)))))))
  cstart := ChunkTree.get (.fork 109 (.fork 47 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 47
    CopyStarts.chunk00047)) (.one 109 CopyStarts.chunk00109)) (.fork 112 (.one 112 CopyStarts.chunk00112) (.one 113
    CopyStarts.chunk00113)))
  copy := ChunkTree.get (.fork 431 (.fork 430 (.one 430 Copies.chunk00430) (.one 431 Copies.chunk00431)) (.one 797
    Copies.chunk00797))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 230400 to 230407. -/
theorem rows000 : run test 230400 8 = true := by decide +kernel
/-- Rows 230408 to 230415. -/
theorem rows001 : run test 230408 8 = true := by decide +kernel
/-- Rows 230416 to 230423. -/
theorem rows002 : run test 230416 8 = true := by decide +kernel
/-- Rows 230424 to 230431. -/
theorem rows003 : run test 230424 8 = true := by decide +kernel
/-- Rows 230432 to 230439. -/
theorem rows004 : run test 230432 8 = true := by decide +kernel
/-- Rows 230440 to 230447. -/
theorem rows005 : run test 230440 8 = true := by decide +kernel
/-- Rows 230448 to 230455. -/
theorem rows006 : run test 230448 8 = true := by decide +kernel
/-- Rows 230456 to 230463. -/
theorem rows007 : run test 230456 8 = true := by decide +kernel
/-- Rows 230464 to 230471. -/
theorem rows008 : run test 230464 8 = true := by decide +kernel
/-- Rows 230472 to 230479. -/
theorem rows009 : run test 230472 8 = true := by decide +kernel
/-- Rows 230480 to 230487. -/
theorem rows010 : run test 230480 8 = true := by decide +kernel
/-- Rows 230488 to 230495. -/
theorem rows011 : run test 230488 8 = true := by decide +kernel
/-- Rows 230496 to 230503. -/
theorem rows012 : run test 230496 8 = true := by decide +kernel
/-- Rows 230504 to 230511. -/
theorem rows013 : run test 230504 8 = true := by decide +kernel
/-- Rows 230512 to 230519. -/
theorem rows014 : run test 230512 8 = true := by decide +kernel
/-- Rows 230520 to 230527. -/
theorem rows015 : run test 230520 8 = true := by decide +kernel
/-- Rows 230528 to 230535. -/
theorem rows016 : run test 230528 8 = true := by decide +kernel
/-- Rows 230536 to 230543. -/
theorem rows017 : run test 230536 8 = true := by decide +kernel
/-- Rows 230544 to 230551. -/
theorem rows018 : run test 230544 8 = true := by decide +kernel
/-- Rows 230552 to 230559. -/
theorem rows019 : run test 230552 8 = true := by decide +kernel
/-- Rows 230560 to 230567. -/
theorem rows020 : run test 230560 8 = true := by decide +kernel
/-- Rows 230568 to 230575. -/
theorem rows021 : run test 230568 8 = true := by decide +kernel
/-- Rows 230576 to 230583. -/
theorem rows022 : run test 230576 8 = true := by decide +kernel
/-- Rows 230584 to 230591. -/
theorem rows023 : run test 230584 8 = true := by decide +kernel
/-- Rows 230592 to 230599. -/
theorem rows024 : run test 230592 8 = true := by decide +kernel
/-- Rows 230600 to 230607. -/
theorem rows025 : run test 230600 8 = true := by decide +kernel
/-- Rows 230608 to 230615. -/
theorem rows026 : run test 230608 8 = true := by decide +kernel
/-- Rows 230616 to 230623. -/
theorem rows027 : run test 230616 8 = true := by decide +kernel
/-- Rows 230624 to 230631. -/
theorem rows028 : run test 230624 8 = true := by decide +kernel
/-- Rows 230632 to 230639. -/
theorem rows029 : run test 230632 8 = true := by decide +kernel
/-- Rows 230640 to 230647. -/
theorem rows030 : run test 230640 8 = true := by decide +kernel
/-- Rows 230648 to 230655. -/
theorem rows031 : run test 230648 8 = true := by decide +kernel
/-- Rows 230656 to 230663. -/
theorem rows032 : run test 230656 8 = true := by decide +kernel
/-- Rows 230664 to 230671. -/
theorem rows033 : run test 230664 8 = true := by decide +kernel
/-- Rows 230672 to 230679. -/
theorem rows034 : run test 230672 8 = true := by decide +kernel
/-- Rows 230680 to 230687. -/
theorem rows035 : run test 230680 8 = true := by decide +kernel
/-- Rows 230688 to 230695. -/
theorem rows036 : run test 230688 8 = true := by decide +kernel
/-- Rows 230696 to 230703. -/
theorem rows037 : run test 230696 8 = true := by decide +kernel
/-- Rows 230704 to 230711. -/
theorem rows038 : run test 230704 8 = true := by decide +kernel
/-- Rows 230712 to 230719. -/
theorem rows039 : run test 230712 8 = true := by decide +kernel
/-- Rows 230720 to 230727. -/
theorem rows040 : run test 230720 8 = true := by decide +kernel
/-- Rows 230728 to 230735. -/
theorem rows041 : run test 230728 8 = true := by decide +kernel
/-- Rows 230736 to 230743. -/
theorem rows042 : run test 230736 8 = true := by decide +kernel
/-- Rows 230744 to 230751. -/
theorem rows043 : run test 230744 8 = true := by decide +kernel
/-- Rows 230752 to 230759. -/
theorem rows044 : run test 230752 8 = true := by decide +kernel
/-- Rows 230760 to 230767. -/
theorem rows045 : run test 230760 8 = true := by decide +kernel
/-- Rows 230768 to 230775. -/
theorem rows046 : run test 230768 8 = true := by decide +kernel
/-- Rows 230776 to 230783. -/
theorem rows047 : run test 230776 8 = true := by decide +kernel
/-- Rows 230784 to 230791. -/
theorem rows048 : run test 230784 8 = true := by decide +kernel
/-- Rows 230792 to 230799. -/
theorem rows049 : run test 230792 8 = true := by decide +kernel
/-- Rows 230800 to 230807. -/
theorem rows050 : run test 230800 8 = true := by decide +kernel
/-- Rows 230808 to 230815. -/
theorem rows051 : run test 230808 8 = true := by decide +kernel
/-- Rows 230816 to 230823. -/
theorem rows052 : run test 230816 8 = true := by decide +kernel
/-- Rows 230824 to 230831. -/
theorem rows053 : run test 230824 8 = true := by decide +kernel
/-- Rows 230832 to 230839. -/
theorem rows054 : run test 230832 8 = true := by decide +kernel
/-- Rows 230840 to 230847. -/
theorem rows055 : run test 230840 8 = true := by decide +kernel
/-- Rows 230848 to 230855. -/
theorem rows056 : run test 230848 8 = true := by decide +kernel
/-- Rows 230856 to 230863. -/
theorem rows057 : run test 230856 8 = true := by decide +kernel
/-- Rows 230864 to 230871. -/
theorem rows058 : run test 230864 8 = true := by decide +kernel
/-- Rows 230872 to 230879. -/
theorem rows059 : run test 230872 8 = true := by decide +kernel
/-- Rows 230880 to 230887. -/
theorem rows060 : run test 230880 8 = true := by decide +kernel
/-- Rows 230888 to 230895. -/
theorem rows061 : run test 230888 8 = true := by decide +kernel
/-- Rows 230896 to 230903. -/
theorem rows062 : run test 230896 8 = true := by decide +kernel
/-- Rows 230904 to 230911. -/
theorem rows063 : run test 230904 8 = true := by decide +kernel
/-- Rows 230912 to 230919. -/
theorem rows064 : run test 230912 8 = true := by decide +kernel
/-- Rows 230920 to 230927. -/
theorem rows065 : run test 230920 8 = true := by decide +kernel
/-- Rows 230928 to 230935. -/
theorem rows066 : run test 230928 8 = true := by decide +kernel
/-- Rows 230936 to 230943. -/
theorem rows067 : run test 230936 8 = true := by decide +kernel
/-- Rows 230944 to 230951. -/
theorem rows068 : run test 230944 8 = true := by decide +kernel
/-- Rows 230952 to 230959. -/
theorem rows069 : run test 230952 8 = true := by decide +kernel
/-- Rows 230960 to 230967. -/
theorem rows070 : run test 230960 8 = true := by decide +kernel
/-- Rows 230968 to 230975. -/
theorem rows071 : run test 230968 8 = true := by decide +kernel
/-- Rows 230976 to 230983. -/
theorem rows072 : run test 230976 8 = true := by decide +kernel
/-- Rows 230984 to 230991. -/
theorem rows073 : run test 230984 8 = true := by decide +kernel
/-- Rows 230992 to 230999. -/
theorem rows074 : run test 230992 8 = true := by decide +kernel
/-- Rows 231000 to 231007. -/
theorem rows075 : run test 231000 8 = true := by decide +kernel
/-- Rows 231008 to 231015. -/
theorem rows076 : run test 231008 8 = true := by decide +kernel
/-- Rows 231016 to 231023. -/
theorem rows077 : run test 231016 8 = true := by decide +kernel
/-- Rows 231024 to 231031. -/
theorem rows078 : run test 231024 8 = true := by decide +kernel
/-- Rows 231032 to 231039. -/
theorem rows079 : run test 231032 8 = true := by decide +kernel
/-- Rows 231040 to 231047. -/
theorem rows080 : run test 231040 8 = true := by decide +kernel
/-- Rows 231048 to 231055. -/
theorem rows081 : run test 231048 8 = true := by decide +kernel
/-- Rows 231056 to 231063. -/
theorem rows082 : run test 231056 8 = true := by decide +kernel
/-- Rows 231064 to 231071. -/
theorem rows083 : run test 231064 8 = true := by decide +kernel
/-- Rows 231072 to 231079. -/
theorem rows084 : run test 231072 8 = true := by decide +kernel
/-- Rows 231080 to 231087. -/
theorem rows085 : run test 231080 8 = true := by decide +kernel
/-- Rows 231088 to 231095. -/
theorem rows086 : run test 231088 8 = true := by decide +kernel
/-- Rows 231096 to 231103. -/
theorem rows087 : run test 231096 8 = true := by decide +kernel
/-- Rows 231104 to 231111. -/
theorem rows088 : run test 231104 8 = true := by decide +kernel
/-- Rows 231112 to 231119. -/
theorem rows089 : run test 231112 8 = true := by decide +kernel
/-- Rows 231120 to 231127. -/
theorem rows090 : run test 231120 8 = true := by decide +kernel
/-- Rows 231128 to 231135. -/
theorem rows091 : run test 231128 8 = true := by decide +kernel
/-- Rows 231136 to 231143. -/
theorem rows092 : run test 231136 8 = true := by decide +kernel
/-- Rows 231144 to 231151. -/
theorem rows093 : run test 231144 8 = true := by decide +kernel
/-- Rows 231152 to 231159. -/
theorem rows094 : run test 231152 8 = true := by decide +kernel
/-- Rows 231160 to 231167. -/
theorem rows095 : run test 231160 8 = true := by decide +kernel
/-- Rows 231168 to 231175. -/
theorem rows096 : run test 231168 8 = true := by decide +kernel
/-- Rows 231176 to 231183. -/
theorem rows097 : run test 231176 8 = true := by decide +kernel
/-- Rows 231184 to 231191. -/
theorem rows098 : run test 231184 8 = true := by decide +kernel
/-- Rows 231192 to 231199. -/
theorem rows099 : run test 231192 8 = true := by decide +kernel
/-- Rows 231200 to 231207. -/
theorem rows100 : run test 231200 8 = true := by decide +kernel
/-- Rows 231208 to 231215. -/
theorem rows101 : run test 231208 8 = true := by decide +kernel
/-- Rows 231216 to 231223. -/
theorem rows102 : run test 231216 8 = true := by decide +kernel
/-- Rows 231224 to 231231. -/
theorem rows103 : run test 231224 8 = true := by decide +kernel
/-- Rows 231232 to 231239. -/
theorem rows104 : run test 231232 8 = true := by decide +kernel
/-- Rows 231240 to 231247. -/
theorem rows105 : run test 231240 8 = true := by decide +kernel
/-- Rows 231248 to 231255. -/
theorem rows106 : run test 231248 8 = true := by decide +kernel
/-- Rows 231256 to 231263. -/
theorem rows107 : run test 231256 8 = true := by decide +kernel
/-- Rows 231264 to 231271. -/
theorem rows108 : run test 231264 8 = true := by decide +kernel
/-- Rows 231272 to 231279. -/
theorem rows109 : run test 231272 8 = true := by decide +kernel
/-- Rows 231280 to 231287. -/
theorem rows110 : run test 231280 8 = true := by decide +kernel
/-- Rows 231288 to 231295. -/
theorem rows111 : run test 231288 8 = true := by decide +kernel
/-- Rows 231296 to 231303. -/
theorem rows112 : run test 231296 8 = true := by decide +kernel
/-- Rows 231304 to 231311. -/
theorem rows113 : run test 231304 8 = true := by decide +kernel
/-- Rows 231312 to 231319. -/
theorem rows114 : run test 231312 8 = true := by decide +kernel
/-- Rows 231320 to 231327. -/
theorem rows115 : run test 231320 8 = true := by decide +kernel
/-- Rows 231328 to 231335. -/
theorem rows116 : run test 231328 8 = true := by decide +kernel
/-- Rows 231336 to 231343. -/
theorem rows117 : run test 231336 8 = true := by decide +kernel
/-- Rows 231344 to 231351. -/
theorem rows118 : run test 231344 8 = true := by decide +kernel
/-- Rows 231352 to 231359. -/
theorem rows119 : run test 231352 8 = true := by decide +kernel
/-- Rows 231360 to 231367. -/
theorem rows120 : run test 231360 8 = true := by decide +kernel
/-- Rows 231368 to 231375. -/
theorem rows121 : run test 231368 8 = true := by decide +kernel
/-- Rows 231376 to 231383. -/
theorem rows122 : run test 231376 8 = true := by decide +kernel
/-- Rows 231384 to 231391. -/
theorem rows123 : run test 231384 8 = true := by decide +kernel
/-- Rows 231392 to 231399. -/
theorem rows124 : run test 231392 8 = true := by decide +kernel
/-- Rows 231400 to 231407. -/
theorem rows125 : run test 231400 8 = true := by decide +kernel
/-- Rows 231408 to 231415. -/
theorem rows126 : run test 231408 8 = true := by decide +kernel
/-- Rows 231416 to 231423. -/
theorem rows127 : run test 231416 8 = true := by decide +kernel

/-- Rows 230400 to 230527 pass. -/
theorem upto0016 : Upto test 230400 128 :=
  Upto.nil (p := test) (a := 230400) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 230400 to 230655 pass. -/
theorem upto0032 : Upto test 230400 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 230400 to 230783 pass. -/
theorem upto0048 : Upto test 230400 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 230400 to 230911 pass. -/
theorem upto0064 : Upto test 230400 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 230400 to 231039 pass. -/
theorem upto0080 : Upto test 230400 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 230400 to 231167 pass. -/
theorem upto0096 : Upto test 230400 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 230400 to 231295 pass. -/
theorem upto0112 : Upto test 230400 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 230400 to 231423 pass. -/
theorem rows : Upto test 230400 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part225
