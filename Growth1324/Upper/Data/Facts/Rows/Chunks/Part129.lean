import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096

/-! Rows 132096 to 133119 of the row test, window 129 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part129` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part129
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[319,320,419,503,504,508,515,516,517,518,519],[129],[39,40,52,62,63,
    64,65],[3754,3755,3756,3757,3758,3759,3760,3761,3762,3763,3764,3765,3766,3767,3768,3769,3770,3771,3772,5814,5815,
    5816,5817,5818,5819,5820,5821,5822,5823,5824,5825,5826,5827,5828,5829,5830,5831,5832,7294,7295,7296,7297,7299,
    7300,7301,7302,7303,7304,7305,7306,7307,7308,7309,7310,7311,7312,7423,7431,7515,7516,7517,7518,7519,7520,7521,
    7522,7523,7524,7525,7526,7527,7528,7529,7530,7531,7532,7533],[64,65],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 508 (.fork 419 (.fork 320 (.fork 319 (.one 319 Edges.chunk00319) (.one 320
    Edges.chunk00320)) (.one 419 Edges.chunk00419)) (.fork 504 (.fork 503 (.one 503 Edges.chunk00503) (.one 504
    Edges.chunk00504)) (.one 508 Edges.chunk00508))) (.fork 517 (.fork 516 (.fork 515 (.one 515 Edges.chunk00515)
    (.one 516 Edges.chunk00516)) (.one 517 Edges.chunk00517)) (.fork 518 (.one 518 Edges.chunk00518) (.one 519
    Edges.chunk00519))))
  gauge := ChunkTree.get (.one 129 Gauges.chunk00129)
  start := ChunkTree.get (.fork 62 (.fork 40 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 40
    OutputStarts.chunk00040)) (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 62 OutputStarts.chunk00062)))
    (.fork 64 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 64 OutputStarts.chunk00064)) (.one 65
    OutputStarts.chunk00065)))
  out := ChunkTree.get (.fork 7294 (.fork 5814 (.fork 3763 (.fork 3758 (.fork 3756 (.fork 3755 (.fork 3754 (.one 3754
    Outputs.chunk03754) (.one 3755 Outputs.chunk03755)) (.one 3756 Outputs.chunk03756)) (.fork 3757 (.one 3757
    Outputs.chunk03757) (.one 3758 Outputs.chunk03758))) (.fork 3761 (.fork 3760 (.fork 3759 (.one 3759
    Outputs.chunk03759) (.one 3760 Outputs.chunk03760)) (.one 3761 Outputs.chunk03761)) (.fork 3762 (.one 3762
    Outputs.chunk03762) (.one 3763 Outputs.chunk03763)))) (.fork 3768 (.fork 3766 (.fork 3765 (.fork 3764 (.one 3764
    Outputs.chunk03764) (.one 3765 Outputs.chunk03765)) (.one 3766 Outputs.chunk03766)) (.fork 3767 (.one 3767
    Outputs.chunk03767) (.one 3768 Outputs.chunk03768))) (.fork 3771 (.fork 3770 (.fork 3769 (.one 3769
    Outputs.chunk03769) (.one 3770 Outputs.chunk03770)) (.one 3771 Outputs.chunk03771)) (.fork 3772 (.one 3772
    Outputs.chunk03772) (.one 5814 Outputs.chunk05814))))) (.fork 5824 (.fork 5819 (.fork 5817 (.fork 5816
    (.fork 5815 (.one 5815 Outputs.chunk05815) (.one 5816 Outputs.chunk05816)) (.one 5817 Outputs.chunk05817))
    (.fork 5818 (.one 5818 Outputs.chunk05818) (.one 5819 Outputs.chunk05819))) (.fork 5822 (.fork 5821 (.fork 5820
    (.one 5820 Outputs.chunk05820) (.one 5821 Outputs.chunk05821)) (.one 5822 Outputs.chunk05822)) (.fork 5823
    (.one 5823 Outputs.chunk05823) (.one 5824 Outputs.chunk05824)))) (.fork 5829 (.fork 5827 (.fork 5826 (.fork 5825
    (.one 5825 Outputs.chunk05825) (.one 5826 Outputs.chunk05826)) (.one 5827 Outputs.chunk05827)) (.fork 5828
    (.one 5828 Outputs.chunk05828) (.one 5829 Outputs.chunk05829))) (.fork 5831 (.fork 5830 (.one 5830
    Outputs.chunk05830) (.one 5831 Outputs.chunk05831)) (.fork 5832 (.one 5832 Outputs.chunk05832) (.one 7294
    Outputs.chunk07294)))))) (.fork 7431 (.fork 7305 (.fork 7300 (.fork 7297 (.fork 7296 (.fork 7295 (.one 7295
    Outputs.chunk07295) (.one 7296 Outputs.chunk07296)) (.one 7297 Outputs.chunk07297)) (.fork 7299 (.one 7299
    Outputs.chunk07299) (.one 7300 Outputs.chunk07300))) (.fork 7303 (.fork 7302 (.fork 7301 (.one 7301
    Outputs.chunk07301) (.one 7302 Outputs.chunk07302)) (.one 7303 Outputs.chunk07303)) (.fork 7304 (.one 7304
    Outputs.chunk07304) (.one 7305 Outputs.chunk07305)))) (.fork 7310 (.fork 7308 (.fork 7307 (.fork 7306 (.one 7306
    Outputs.chunk07306) (.one 7307 Outputs.chunk07307)) (.one 7308 Outputs.chunk07308)) (.fork 7309 (.one 7309
    Outputs.chunk07309) (.one 7310 Outputs.chunk07310))) (.fork 7312 (.fork 7311 (.one 7311 Outputs.chunk07311)
    (.one 7312 Outputs.chunk07312)) (.fork 7423 (.one 7423 Outputs.chunk07423) (.one 7431 Outputs.chunk07431)))))
    (.fork 7524 (.fork 7519 (.fork 7517 (.fork 7516 (.fork 7515 (.one 7515 Outputs.chunk07515) (.one 7516
    Outputs.chunk07516)) (.one 7517 Outputs.chunk07517)) (.fork 7518 (.one 7518 Outputs.chunk07518) (.one 7519
    Outputs.chunk07519))) (.fork 7522 (.fork 7521 (.fork 7520 (.one 7520 Outputs.chunk07520) (.one 7521
    Outputs.chunk07521)) (.one 7522 Outputs.chunk07522)) (.fork 7523 (.one 7523 Outputs.chunk07523) (.one 7524
    Outputs.chunk07524)))) (.fork 7529 (.fork 7527 (.fork 7526 (.fork 7525 (.one 7525 Outputs.chunk07525) (.one 7526
    Outputs.chunk07526)) (.one 7527 Outputs.chunk07527)) (.fork 7528 (.one 7528 Outputs.chunk07528) (.one 7529
    Outputs.chunk07529))) (.fork 7531 (.fork 7530 (.one 7530 Outputs.chunk07530) (.one 7531 Outputs.chunk07531))
    (.fork 7532 (.one 7532 Outputs.chunk07532) (.one 7533 Outputs.chunk07533)))))))
  cstart := ChunkTree.get (.fork 64 (.one 64 CopyStarts.chunk00064) (.one 65 CopyStarts.chunk00065))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 132096 to 132103. -/
theorem rows000 : run test 132096 8 = true := by decide +kernel
/-- Rows 132104 to 132111. -/
theorem rows001 : run test 132104 8 = true := by decide +kernel
/-- Rows 132112 to 132119. -/
theorem rows002 : run test 132112 8 = true := by decide +kernel
/-- Rows 132120 to 132127. -/
theorem rows003 : run test 132120 8 = true := by decide +kernel
/-- Rows 132128 to 132135. -/
theorem rows004 : run test 132128 8 = true := by decide +kernel
/-- Rows 132136 to 132143. -/
theorem rows005 : run test 132136 8 = true := by decide +kernel
/-- Rows 132144 to 132151. -/
theorem rows006 : run test 132144 8 = true := by decide +kernel
/-- Rows 132152 to 132159. -/
theorem rows007 : run test 132152 8 = true := by decide +kernel
/-- Rows 132160 to 132167. -/
theorem rows008 : run test 132160 8 = true := by decide +kernel
/-- Rows 132168 to 132175. -/
theorem rows009 : run test 132168 8 = true := by decide +kernel
/-- Rows 132176 to 132183. -/
theorem rows010 : run test 132176 8 = true := by decide +kernel
/-- Rows 132184 to 132191. -/
theorem rows011 : run test 132184 8 = true := by decide +kernel
/-- Rows 132192 to 132199. -/
theorem rows012 : run test 132192 8 = true := by decide +kernel
/-- Rows 132200 to 132207. -/
theorem rows013 : run test 132200 8 = true := by decide +kernel
/-- Rows 132208 to 132215. -/
theorem rows014 : run test 132208 8 = true := by decide +kernel
/-- Rows 132216 to 132223. -/
theorem rows015 : run test 132216 8 = true := by decide +kernel
/-- Rows 132224 to 132231. -/
theorem rows016 : run test 132224 8 = true := by decide +kernel
/-- Rows 132232 to 132239. -/
theorem rows017 : run test 132232 8 = true := by decide +kernel
/-- Rows 132240 to 132247. -/
theorem rows018 : run test 132240 8 = true := by decide +kernel
/-- Rows 132248 to 132255. -/
theorem rows019 : run test 132248 8 = true := by decide +kernel
/-- Rows 132256 to 132263. -/
theorem rows020 : run test 132256 8 = true := by decide +kernel
/-- Rows 132264 to 132271. -/
theorem rows021 : run test 132264 8 = true := by decide +kernel
/-- Rows 132272 to 132279. -/
theorem rows022 : run test 132272 8 = true := by decide +kernel
/-- Rows 132280 to 132287. -/
theorem rows023 : run test 132280 8 = true := by decide +kernel
/-- Rows 132288 to 132295. -/
theorem rows024 : run test 132288 8 = true := by decide +kernel
/-- Rows 132296 to 132303. -/
theorem rows025 : run test 132296 8 = true := by decide +kernel
/-- Rows 132304 to 132311. -/
theorem rows026 : run test 132304 8 = true := by decide +kernel
/-- Rows 132312 to 132319. -/
theorem rows027 : run test 132312 8 = true := by decide +kernel
/-- Rows 132320 to 132327. -/
theorem rows028 : run test 132320 8 = true := by decide +kernel
/-- Rows 132328 to 132335. -/
theorem rows029 : run test 132328 8 = true := by decide +kernel
/-- Rows 132336 to 132343. -/
theorem rows030 : run test 132336 8 = true := by decide +kernel
/-- Rows 132344 to 132351. -/
theorem rows031 : run test 132344 8 = true := by decide +kernel
/-- Rows 132352 to 132359. -/
theorem rows032 : run test 132352 8 = true := by decide +kernel
/-- Rows 132360 to 132367. -/
theorem rows033 : run test 132360 8 = true := by decide +kernel
/-- Rows 132368 to 132375. -/
theorem rows034 : run test 132368 8 = true := by decide +kernel
/-- Rows 132376 to 132383. -/
theorem rows035 : run test 132376 8 = true := by decide +kernel
/-- Rows 132384 to 132391. -/
theorem rows036 : run test 132384 8 = true := by decide +kernel
/-- Rows 132392 to 132399. -/
theorem rows037 : run test 132392 8 = true := by decide +kernel
/-- Rows 132400 to 132407. -/
theorem rows038 : run test 132400 8 = true := by decide +kernel
/-- Rows 132408 to 132415. -/
theorem rows039 : run test 132408 8 = true := by decide +kernel
/-- Rows 132416 to 132423. -/
theorem rows040 : run test 132416 8 = true := by decide +kernel
/-- Rows 132424 to 132431. -/
theorem rows041 : run test 132424 8 = true := by decide +kernel
/-- Rows 132432 to 132439. -/
theorem rows042 : run test 132432 8 = true := by decide +kernel
/-- Rows 132440 to 132447. -/
theorem rows043 : run test 132440 8 = true := by decide +kernel
/-- Rows 132448 to 132455. -/
theorem rows044 : run test 132448 8 = true := by decide +kernel
/-- Rows 132456 to 132463. -/
theorem rows045 : run test 132456 8 = true := by decide +kernel
/-- Rows 132464 to 132471. -/
theorem rows046 : run test 132464 8 = true := by decide +kernel
/-- Rows 132472 to 132479. -/
theorem rows047 : run test 132472 8 = true := by decide +kernel
/-- Rows 132480 to 132487. -/
theorem rows048 : run test 132480 8 = true := by decide +kernel
/-- Rows 132488 to 132495. -/
theorem rows049 : run test 132488 8 = true := by decide +kernel
/-- Rows 132496 to 132503. -/
theorem rows050 : run test 132496 8 = true := by decide +kernel
/-- Rows 132504 to 132511. -/
theorem rows051 : run test 132504 8 = true := by decide +kernel
/-- Rows 132512 to 132519. -/
theorem rows052 : run test 132512 8 = true := by decide +kernel
/-- Rows 132520 to 132527. -/
theorem rows053 : run test 132520 8 = true := by decide +kernel
/-- Rows 132528 to 132535. -/
theorem rows054 : run test 132528 8 = true := by decide +kernel
/-- Rows 132536 to 132543. -/
theorem rows055 : run test 132536 8 = true := by decide +kernel
/-- Rows 132544 to 132551. -/
theorem rows056 : run test 132544 8 = true := by decide +kernel
/-- Rows 132552 to 132559. -/
theorem rows057 : run test 132552 8 = true := by decide +kernel
/-- Rows 132560 to 132567. -/
theorem rows058 : run test 132560 8 = true := by decide +kernel
/-- Rows 132568 to 132575. -/
theorem rows059 : run test 132568 8 = true := by decide +kernel
/-- Rows 132576 to 132583. -/
theorem rows060 : run test 132576 8 = true := by decide +kernel
/-- Rows 132584 to 132591. -/
theorem rows061 : run test 132584 8 = true := by decide +kernel
/-- Rows 132592 to 132599. -/
theorem rows062 : run test 132592 8 = true := by decide +kernel
/-- Rows 132600 to 132607. -/
theorem rows063 : run test 132600 8 = true := by decide +kernel
/-- Rows 132608 to 132615. -/
theorem rows064 : run test 132608 8 = true := by decide +kernel
/-- Rows 132616 to 132623. -/
theorem rows065 : run test 132616 8 = true := by decide +kernel
/-- Rows 132624 to 132631. -/
theorem rows066 : run test 132624 8 = true := by decide +kernel
/-- Rows 132632 to 132639. -/
theorem rows067 : run test 132632 8 = true := by decide +kernel
/-- Rows 132640 to 132647. -/
theorem rows068 : run test 132640 8 = true := by decide +kernel
/-- Rows 132648 to 132655. -/
theorem rows069 : run test 132648 8 = true := by decide +kernel
/-- Rows 132656 to 132663. -/
theorem rows070 : run test 132656 8 = true := by decide +kernel
/-- Rows 132664 to 132671. -/
theorem rows071 : run test 132664 8 = true := by decide +kernel
/-- Rows 132672 to 132679. -/
theorem rows072 : run test 132672 8 = true := by decide +kernel
/-- Rows 132680 to 132687. -/
theorem rows073 : run test 132680 8 = true := by decide +kernel
/-- Rows 132688 to 132695. -/
theorem rows074 : run test 132688 8 = true := by decide +kernel
/-- Rows 132696 to 132703. -/
theorem rows075 : run test 132696 8 = true := by decide +kernel
/-- Rows 132704 to 132711. -/
theorem rows076 : run test 132704 8 = true := by decide +kernel
/-- Rows 132712 to 132719. -/
theorem rows077 : run test 132712 8 = true := by decide +kernel
/-- Rows 132720 to 132727. -/
theorem rows078 : run test 132720 8 = true := by decide +kernel
/-- Rows 132728 to 132735. -/
theorem rows079 : run test 132728 8 = true := by decide +kernel
/-- Rows 132736 to 132743. -/
theorem rows080 : run test 132736 8 = true := by decide +kernel
/-- Rows 132744 to 132751. -/
theorem rows081 : run test 132744 8 = true := by decide +kernel
/-- Rows 132752 to 132759. -/
theorem rows082 : run test 132752 8 = true := by decide +kernel
/-- Rows 132760 to 132767. -/
theorem rows083 : run test 132760 8 = true := by decide +kernel
/-- Rows 132768 to 132775. -/
theorem rows084 : run test 132768 8 = true := by decide +kernel
/-- Rows 132776 to 132783. -/
theorem rows085 : run test 132776 8 = true := by decide +kernel
/-- Rows 132784 to 132791. -/
theorem rows086 : run test 132784 8 = true := by decide +kernel
/-- Rows 132792 to 132799. -/
theorem rows087 : run test 132792 8 = true := by decide +kernel
/-- Rows 132800 to 132807. -/
theorem rows088 : run test 132800 8 = true := by decide +kernel
/-- Rows 132808 to 132815. -/
theorem rows089 : run test 132808 8 = true := by decide +kernel
/-- Rows 132816 to 132823. -/
theorem rows090 : run test 132816 8 = true := by decide +kernel
/-- Rows 132824 to 132831. -/
theorem rows091 : run test 132824 8 = true := by decide +kernel
/-- Rows 132832 to 132839. -/
theorem rows092 : run test 132832 8 = true := by decide +kernel
/-- Rows 132840 to 132847. -/
theorem rows093 : run test 132840 8 = true := by decide +kernel
/-- Rows 132848 to 132855. -/
theorem rows094 : run test 132848 8 = true := by decide +kernel
/-- Rows 132856 to 132863. -/
theorem rows095 : run test 132856 8 = true := by decide +kernel
/-- Rows 132864 to 132871. -/
theorem rows096 : run test 132864 8 = true := by decide +kernel
/-- Rows 132872 to 132879. -/
theorem rows097 : run test 132872 8 = true := by decide +kernel
/-- Rows 132880 to 132887. -/
theorem rows098 : run test 132880 8 = true := by decide +kernel
/-- Rows 132888 to 132895. -/
theorem rows099 : run test 132888 8 = true := by decide +kernel
/-- Rows 132896 to 132903. -/
theorem rows100 : run test 132896 8 = true := by decide +kernel
/-- Rows 132904 to 132911. -/
theorem rows101 : run test 132904 8 = true := by decide +kernel
/-- Rows 132912 to 132919. -/
theorem rows102 : run test 132912 8 = true := by decide +kernel
/-- Rows 132920 to 132927. -/
theorem rows103 : run test 132920 8 = true := by decide +kernel
/-- Rows 132928 to 132935. -/
theorem rows104 : run test 132928 8 = true := by decide +kernel
/-- Rows 132936 to 132943. -/
theorem rows105 : run test 132936 8 = true := by decide +kernel
/-- Rows 132944 to 132951. -/
theorem rows106 : run test 132944 8 = true := by decide +kernel
/-- Rows 132952 to 132959. -/
theorem rows107 : run test 132952 8 = true := by decide +kernel
/-- Rows 132960 to 132967. -/
theorem rows108 : run test 132960 8 = true := by decide +kernel
/-- Rows 132968 to 132975. -/
theorem rows109 : run test 132968 8 = true := by decide +kernel
/-- Rows 132976 to 132983. -/
theorem rows110 : run test 132976 8 = true := by decide +kernel
/-- Rows 132984 to 132991. -/
theorem rows111 : run test 132984 8 = true := by decide +kernel
/-- Rows 132992 to 132999. -/
theorem rows112 : run test 132992 8 = true := by decide +kernel
/-- Rows 133000 to 133007. -/
theorem rows113 : run test 133000 8 = true := by decide +kernel
/-- Rows 133008 to 133015. -/
theorem rows114 : run test 133008 8 = true := by decide +kernel
/-- Rows 133016 to 133023. -/
theorem rows115 : run test 133016 8 = true := by decide +kernel
/-- Rows 133024 to 133031. -/
theorem rows116 : run test 133024 8 = true := by decide +kernel
/-- Rows 133032 to 133039. -/
theorem rows117 : run test 133032 8 = true := by decide +kernel
/-- Rows 133040 to 133047. -/
theorem rows118 : run test 133040 8 = true := by decide +kernel
/-- Rows 133048 to 133055. -/
theorem rows119 : run test 133048 8 = true := by decide +kernel
/-- Rows 133056 to 133063. -/
theorem rows120 : run test 133056 8 = true := by decide +kernel
/-- Rows 133064 to 133071. -/
theorem rows121 : run test 133064 8 = true := by decide +kernel
/-- Rows 133072 to 133079. -/
theorem rows122 : run test 133072 8 = true := by decide +kernel
/-- Rows 133080 to 133087. -/
theorem rows123 : run test 133080 8 = true := by decide +kernel
/-- Rows 133088 to 133095. -/
theorem rows124 : run test 133088 8 = true := by decide +kernel
/-- Rows 133096 to 133103. -/
theorem rows125 : run test 133096 8 = true := by decide +kernel
/-- Rows 133104 to 133111. -/
theorem rows126 : run test 133104 8 = true := by decide +kernel
/-- Rows 133112 to 133119. -/
theorem rows127 : run test 133112 8 = true := by decide +kernel

/-- Rows 132096 to 132223 pass. -/
theorem upto0016 : Upto test 132096 128 :=
  Upto.nil (p := test) (a := 132096) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 132096 to 132351 pass. -/
theorem upto0032 : Upto test 132096 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 132096 to 132479 pass. -/
theorem upto0048 : Upto test 132096 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 132096 to 132607 pass. -/
theorem upto0064 : Upto test 132096 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 132096 to 132735 pass. -/
theorem upto0080 : Upto test 132096 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 132096 to 132863 pass. -/
theorem upto0096 : Upto test 132096 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 132096 to 132991 pass. -/
theorem upto0112 : Upto test 132096 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 132096 to 133119 pass. -/
theorem rows : Upto test 132096 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part129
