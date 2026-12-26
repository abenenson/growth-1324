import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part189

/-! Rows 333824 to 334847 of the row test, window 326 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part326` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part326
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[694,695,697,698,699,700,701,1151,1152,1153,1154,1303,1304,1305,1306,
    1307],[326],[86,87,143,144,162,163],[9459,9460,9470,9472,9480,9502,9516,9517,9519,9520,9521,9522,9524,9525,9526,
    9527,9528,9529,9531,9541,9542,9543,9544,9546,9548,9549,9560,9561,13762,13763,13765,13766,13768,13770,13772,13773,
    13774,13775,13776,13777,13778,13779,13780,13781,13782,13783,13784,13785,13786,13787,13790,14783,14785,14787,14788,
    14789,14790,14791,14792,14793,14794,14795,14796,14797,14798,14799,14800,14801,14802,14803,14804,14805,14806,14807,
    14808,14809,14810,14811,14812,14813,14814],[86,87,143,144,163],[655,656,657,658,659,660,661,662,663,664,665,666,
    949,950,951,952],[74],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1151 (.fork 698 (.fork 695 (.fork 694 (.one 694 Edges.chunk00694) (.one 695
    Edges.chunk00695)) (.fork 697 (.one 697 Edges.chunk00697) (.one 698 Edges.chunk00698))) (.fork 700 (.fork 699
    (.one 699 Edges.chunk00699) (.one 700 Edges.chunk00700)) (.fork 701 (.one 701 Edges.chunk00701) (.one 1151
    Edges.chunk01151)))) (.fork 1303 (.fork 1153 (.fork 1152 (.one 1152 Edges.chunk01152) (.one 1153
    Edges.chunk01153)) (.fork 1154 (.one 1154 Edges.chunk01154) (.one 1303 Edges.chunk01303))) (.fork 1305
    (.fork 1304 (.one 1304 Edges.chunk01304) (.one 1305 Edges.chunk01305)) (.fork 1306 (.one 1306 Edges.chunk01306)
    (.one 1307 Edges.chunk01307)))))
  gauge := ChunkTree.get (.one 326 Gauges.chunk00326)
  start := ChunkTree.get (.fork 143 (.fork 87 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 87
    OutputStarts.chunk00087)) (.one 143 OutputStarts.chunk00143)) (.fork 162 (.fork 144 (.one 144
    OutputStarts.chunk00144) (.one 162 OutputStarts.chunk00162)) (.one 163 OutputStarts.chunk00163)))
  out := ChunkTree.get (.fork 13778 (.fork 9542 (.fork 9521 (.fork 9502 (.fork 9470 (.fork 9460 (.fork 9459
    (.one 9459 Outputs.chunk09459) (.one 9460 Outputs.chunk09460)) (.one 9470 Outputs.chunk09470)) (.fork 9480
    (.fork 9472 (.one 9472 Outputs.chunk09472) (.one 9480 Outputs.chunk09480)) (.one 9502 Outputs.chunk09502)))
    (.fork 9519 (.fork 9517 (.fork 9516 (.one 9516 Outputs.chunk09516) (.one 9517 Outputs.chunk09517)) (.one 9519
    Outputs.chunk09519)) (.fork 9520 (.one 9520 Outputs.chunk09520) (.one 9521 Outputs.chunk09521)))) (.fork 9527
    (.fork 9525 (.fork 9524 (.fork 9522 (.one 9522 Outputs.chunk09522) (.one 9524 Outputs.chunk09524)) (.one 9525
    Outputs.chunk09525)) (.fork 9526 (.one 9526 Outputs.chunk09526) (.one 9527 Outputs.chunk09527))) (.fork 9531
    (.fork 9529 (.fork 9528 (.one 9528 Outputs.chunk09528) (.one 9529 Outputs.chunk09529)) (.one 9531
    Outputs.chunk09531)) (.fork 9541 (.one 9541 Outputs.chunk09541) (.one 9542 Outputs.chunk09542))))) (.fork 13765
    (.fork 9549 (.fork 9546 (.fork 9544 (.fork 9543 (.one 9543 Outputs.chunk09543) (.one 9544 Outputs.chunk09544))
    (.one 9546 Outputs.chunk09546)) (.fork 9548 (.one 9548 Outputs.chunk09548) (.one 9549 Outputs.chunk09549)))
    (.fork 13762 (.fork 9561 (.fork 9560 (.one 9560 Outputs.chunk09560) (.one 9561 Outputs.chunk09561)) (.one 13762
    Outputs.chunk13762)) (.fork 13763 (.one 13763 Outputs.chunk13763) (.one 13765 Outputs.chunk13765)))) (.fork 13773
    (.fork 13770 (.fork 13768 (.fork 13766 (.one 13766 Outputs.chunk13766) (.one 13768 Outputs.chunk13768))
    (.one 13770 Outputs.chunk13770)) (.fork 13772 (.one 13772 Outputs.chunk13772) (.one 13773 Outputs.chunk13773)))
    (.fork 13776 (.fork 13775 (.fork 13774 (.one 13774 Outputs.chunk13774) (.one 13775 Outputs.chunk13775))
    (.one 13776 Outputs.chunk13776)) (.fork 13777 (.one 13777 Outputs.chunk13777) (.one 13778
    Outputs.chunk13778)))))) (.fork 14794 (.fork 13790 (.fork 13783 (.fork 13781 (.fork 13780 (.fork 13779
    (.one 13779 Outputs.chunk13779) (.one 13780 Outputs.chunk13780)) (.one 13781 Outputs.chunk13781)) (.fork 13782
    (.one 13782 Outputs.chunk13782) (.one 13783 Outputs.chunk13783))) (.fork 13786 (.fork 13785 (.fork 13784
    (.one 13784 Outputs.chunk13784) (.one 13785 Outputs.chunk13785)) (.one 13786 Outputs.chunk13786)) (.fork 13787
    (.one 13787 Outputs.chunk13787) (.one 13790 Outputs.chunk13790)))) (.fork 14789 (.fork 14787 (.fork 14785
    (.fork 14783 (.one 14783 Outputs.chunk14783) (.one 14785 Outputs.chunk14785)) (.one 14787 Outputs.chunk14787))
    (.fork 14788 (.one 14788 Outputs.chunk14788) (.one 14789 Outputs.chunk14789))) (.fork 14792 (.fork 14791
    (.fork 14790 (.one 14790 Outputs.chunk14790) (.one 14791 Outputs.chunk14791)) (.one 14792 Outputs.chunk14792))
    (.fork 14793 (.one 14793 Outputs.chunk14793) (.one 14794 Outputs.chunk14794))))) (.fork 14804 (.fork 14799
    (.fork 14797 (.fork 14796 (.fork 14795 (.one 14795 Outputs.chunk14795) (.one 14796 Outputs.chunk14796))
    (.one 14797 Outputs.chunk14797)) (.fork 14798 (.one 14798 Outputs.chunk14798) (.one 14799 Outputs.chunk14799)))
    (.fork 14802 (.fork 14801 (.fork 14800 (.one 14800 Outputs.chunk14800) (.one 14801 Outputs.chunk14801))
    (.one 14802 Outputs.chunk14802)) (.fork 14803 (.one 14803 Outputs.chunk14803) (.one 14804 Outputs.chunk14804))))
    (.fork 14809 (.fork 14807 (.fork 14806 (.fork 14805 (.one 14805 Outputs.chunk14805) (.one 14806
    Outputs.chunk14806)) (.one 14807 Outputs.chunk14807)) (.fork 14808 (.one 14808 Outputs.chunk14808) (.one 14809
    Outputs.chunk14809))) (.fork 14812 (.fork 14811 (.fork 14810 (.one 14810 Outputs.chunk14810) (.one 14811
    Outputs.chunk14811)) (.one 14812 Outputs.chunk14812)) (.fork 14813 (.one 14813 Outputs.chunk14813) (.one 14814
    Outputs.chunk14814)))))))
  cstart := ChunkTree.get (.fork 143 (.fork 87 (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 87
    CopyStarts.chunk00087)) (.one 143 CopyStarts.chunk00143)) (.fork 144 (.one 144 CopyStarts.chunk00144) (.one 163
    CopyStarts.chunk00163)))
  copy := ChunkTree.get (.fork 662 (.fork 658 (.fork 656 (.fork 655 (.one 655 Copies.chunk00655) (.one 656
    Copies.chunk00656)) (.fork 657 (.one 657 Copies.chunk00657) (.one 658 Copies.chunk00658))) (.fork 660 (.fork 659
    (.one 659 Copies.chunk00659) (.one 660 Copies.chunk00660)) (.fork 661 (.one 661 Copies.chunk00661) (.one 662
    Copies.chunk00662)))) (.fork 666 (.fork 664 (.fork 663 (.one 663 Copies.chunk00663) (.one 664 Copies.chunk00664))
    (.fork 665 (.one 665 Copies.chunk00665) (.one 666 Copies.chunk00666))) (.fork 950 (.fork 949 (.one 949
    Copies.chunk00949) (.one 950 Copies.chunk00950)) (.fork 951 (.one 951 Copies.chunk00951) (.one 952
    Copies.chunk00952)))))
  label := ChunkTree.get (.one 74 Labels.chunk00074)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 333824 to 333831. -/
theorem rows000 : run test 333824 8 = true := by decide +kernel
/-- Rows 333832 to 333839. -/
theorem rows001 : run test 333832 8 = true := by decide +kernel
/-- Rows 333840 to 333847. -/
theorem rows002 : run test 333840 8 = true := by decide +kernel
/-- Rows 333848 to 333855. -/
theorem rows003 : run test 333848 8 = true := by decide +kernel
/-- Rows 333856 to 333863. -/
theorem rows004 : run test 333856 8 = true := by decide +kernel
/-- Rows 333864 to 333871. -/
theorem rows005 : run test 333864 8 = true := by decide +kernel
/-- Rows 333872 to 333879. -/
theorem rows006 : run test 333872 8 = true := by decide +kernel
/-- Rows 333880 to 333887. -/
theorem rows007 : run test 333880 8 = true := by decide +kernel
/-- Rows 333888 to 333895. -/
theorem rows008 : run test 333888 8 = true := by decide +kernel
/-- Rows 333896 to 333903. -/
theorem rows009 : run test 333896 8 = true := by decide +kernel
/-- Rows 333904 to 333911. -/
theorem rows010 : run test 333904 8 = true := by decide +kernel
/-- Rows 333912 to 333919. -/
theorem rows011 : run test 333912 8 = true := by decide +kernel
/-- Rows 333920 to 333927. -/
theorem rows012 : run test 333920 8 = true := by decide +kernel
/-- Rows 333928 to 333935. -/
theorem rows013 : run test 333928 8 = true := by decide +kernel
/-- Rows 333936 to 333943. -/
theorem rows014 : run test 333936 8 = true := by decide +kernel
/-- Rows 333944 to 333951. -/
theorem rows015 : run test 333944 8 = true := by decide +kernel
/-- Rows 333952 to 333959. -/
theorem rows016 : run test 333952 8 = true := by decide +kernel
/-- Rows 333960 to 333967. -/
theorem rows017 : run test 333960 8 = true := by decide +kernel
/-- Rows 333968 to 333975. -/
theorem rows018 : run test 333968 8 = true := by decide +kernel
/-- Rows 333976 to 333983. -/
theorem rows019 : run test 333976 8 = true := by decide +kernel
/-- Rows 333984 to 333991. -/
theorem rows020 : run test 333984 8 = true := by decide +kernel
/-- Rows 333992 to 333999. -/
theorem rows021 : run test 333992 8 = true := by decide +kernel
/-- Rows 334000 to 334007. -/
theorem rows022 : run test 334000 8 = true := by decide +kernel
/-- Rows 334008 to 334015. -/
theorem rows023 : run test 334008 8 = true := by decide +kernel
/-- Rows 334016 to 334023. -/
theorem rows024 : run test 334016 8 = true := by decide +kernel
/-- Rows 334024 to 334031. -/
theorem rows025 : run test 334024 8 = true := by decide +kernel
/-- Rows 334032 to 334039. -/
theorem rows026 : run test 334032 8 = true := by decide +kernel
/-- Rows 334040 to 334047. -/
theorem rows027 : run test 334040 8 = true := by decide +kernel
/-- Rows 334048 to 334055. -/
theorem rows028 : run test 334048 8 = true := by decide +kernel
/-- Rows 334056 to 334063. -/
theorem rows029 : run test 334056 8 = true := by decide +kernel
/-- Rows 334064 to 334071. -/
theorem rows030 : run test 334064 8 = true := by decide +kernel
/-- Rows 334072 to 334079. -/
theorem rows031 : run test 334072 8 = true := by decide +kernel
/-- Rows 334080 to 334087. -/
theorem rows032 : run test 334080 8 = true := by decide +kernel
/-- Rows 334088 to 334095. -/
theorem rows033 : run test 334088 8 = true := by decide +kernel
/-- Rows 334096 to 334103. -/
theorem rows034 : run test 334096 8 = true := by decide +kernel
/-- Rows 334104 to 334111. -/
theorem rows035 : run test 334104 8 = true := by decide +kernel
/-- Rows 334112 to 334119. -/
theorem rows036 : run test 334112 8 = true := by decide +kernel
/-- Rows 334120 to 334127. -/
theorem rows037 : run test 334120 8 = true := by decide +kernel
/-- Rows 334128 to 334135. -/
theorem rows038 : run test 334128 8 = true := by decide +kernel
/-- Rows 334136 to 334143. -/
theorem rows039 : run test 334136 8 = true := by decide +kernel
/-- Rows 334144 to 334151. -/
theorem rows040 : run test 334144 8 = true := by decide +kernel
/-- Rows 334152 to 334159. -/
theorem rows041 : run test 334152 8 = true := by decide +kernel
/-- Rows 334160 to 334167. -/
theorem rows042 : run test 334160 8 = true := by decide +kernel
/-- Rows 334168 to 334175. -/
theorem rows043 : run test 334168 8 = true := by decide +kernel
/-- Rows 334176 to 334183. -/
theorem rows044 : run test 334176 8 = true := by decide +kernel
/-- Rows 334184 to 334191. -/
theorem rows045 : run test 334184 8 = true := by decide +kernel
/-- Rows 334192 to 334199. -/
theorem rows046 : run test 334192 8 = true := by decide +kernel
/-- Rows 334200 to 334207. -/
theorem rows047 : run test 334200 8 = true := by decide +kernel
/-- Rows 334208 to 334215. -/
theorem rows048 : run test 334208 8 = true := by decide +kernel
/-- Rows 334216 to 334223. -/
theorem rows049 : run test 334216 8 = true := by decide +kernel
/-- Rows 334224 to 334231. -/
theorem rows050 : run test 334224 8 = true := by decide +kernel
/-- Rows 334232 to 334239. -/
theorem rows051 : run test 334232 8 = true := by decide +kernel
/-- Rows 334240 to 334247. -/
theorem rows052 : run test 334240 8 = true := by decide +kernel
/-- Rows 334248 to 334255. -/
theorem rows053 : run test 334248 8 = true := by decide +kernel
/-- Rows 334256 to 334263. -/
theorem rows054 : run test 334256 8 = true := by decide +kernel
/-- Rows 334264 to 334271. -/
theorem rows055 : run test 334264 8 = true := by decide +kernel
/-- Rows 334272 to 334279. -/
theorem rows056 : run test 334272 8 = true := by decide +kernel
/-- Rows 334280 to 334287. -/
theorem rows057 : run test 334280 8 = true := by decide +kernel
/-- Rows 334288 to 334295. -/
theorem rows058 : run test 334288 8 = true := by decide +kernel
/-- Rows 334296 to 334303. -/
theorem rows059 : run test 334296 8 = true := by decide +kernel
/-- Rows 334304 to 334311. -/
theorem rows060 : run test 334304 8 = true := by decide +kernel
/-- Rows 334312 to 334319. -/
theorem rows061 : run test 334312 8 = true := by decide +kernel
/-- Rows 334320 to 334327. -/
theorem rows062 : run test 334320 8 = true := by decide +kernel
/-- Rows 334328 to 334335. -/
theorem rows063 : run test 334328 8 = true := by decide +kernel
/-- Rows 334336 to 334343. -/
theorem rows064 : run test 334336 8 = true := by decide +kernel
/-- Rows 334344 to 334351. -/
theorem rows065 : run test 334344 8 = true := by decide +kernel
/-- Rows 334352 to 334359. -/
theorem rows066 : run test 334352 8 = true := by decide +kernel
/-- Rows 334360 to 334367. -/
theorem rows067 : run test 334360 8 = true := by decide +kernel
/-- Rows 334368 to 334375. -/
theorem rows068 : run test 334368 8 = true := by decide +kernel
/-- Rows 334376 to 334383. -/
theorem rows069 : run test 334376 8 = true := by decide +kernel
/-- Rows 334384 to 334391. -/
theorem rows070 : run test 334384 8 = true := by decide +kernel
/-- Rows 334392 to 334399. -/
theorem rows071 : run test 334392 8 = true := by decide +kernel
/-- Rows 334400 to 334407. -/
theorem rows072 : run test 334400 8 = true := by decide +kernel
/-- Rows 334408 to 334415. -/
theorem rows073 : run test 334408 8 = true := by decide +kernel
/-- Rows 334416 to 334423. -/
theorem rows074 : run test 334416 8 = true := by decide +kernel
/-- Rows 334424 to 334431. -/
theorem rows075 : run test 334424 8 = true := by decide +kernel
/-- Rows 334432 to 334439. -/
theorem rows076 : run test 334432 8 = true := by decide +kernel
/-- Rows 334440 to 334447. -/
theorem rows077 : run test 334440 8 = true := by decide +kernel
/-- Rows 334448 to 334455. -/
theorem rows078 : run test 334448 8 = true := by decide +kernel
/-- Rows 334456 to 334463. -/
theorem rows079 : run test 334456 8 = true := by decide +kernel
/-- Rows 334464 to 334471. -/
theorem rows080 : run test 334464 8 = true := by decide +kernel
/-- Rows 334472 to 334479. -/
theorem rows081 : run test 334472 8 = true := by decide +kernel
/-- Rows 334480 to 334487. -/
theorem rows082 : run test 334480 8 = true := by decide +kernel
/-- Rows 334488 to 334495. -/
theorem rows083 : run test 334488 8 = true := by decide +kernel
/-- Rows 334496 to 334503. -/
theorem rows084 : run test 334496 8 = true := by decide +kernel
/-- Rows 334504 to 334511. -/
theorem rows085 : run test 334504 8 = true := by decide +kernel
/-- Rows 334512 to 334519. -/
theorem rows086 : run test 334512 8 = true := by decide +kernel
/-- Rows 334520 to 334527. -/
theorem rows087 : run test 334520 8 = true := by decide +kernel
/-- Rows 334528 to 334535. -/
theorem rows088 : run test 334528 8 = true := by decide +kernel
/-- Rows 334536 to 334543. -/
theorem rows089 : run test 334536 8 = true := by decide +kernel
/-- Rows 334544 to 334551. -/
theorem rows090 : run test 334544 8 = true := by decide +kernel
/-- Rows 334552 to 334559. -/
theorem rows091 : run test 334552 8 = true := by decide +kernel
/-- Rows 334560 to 334567. -/
theorem rows092 : run test 334560 8 = true := by decide +kernel
/-- Rows 334568 to 334575. -/
theorem rows093 : run test 334568 8 = true := by decide +kernel
/-- Rows 334576 to 334583. -/
theorem rows094 : run test 334576 8 = true := by decide +kernel
/-- Rows 334584 to 334591. -/
theorem rows095 : run test 334584 8 = true := by decide +kernel
/-- Rows 334592 to 334599. -/
theorem rows096 : run test 334592 8 = true := by decide +kernel
/-- Rows 334600 to 334607. -/
theorem rows097 : run test 334600 8 = true := by decide +kernel
/-- Rows 334608 to 334615. -/
theorem rows098 : run test 334608 8 = true := by decide +kernel
/-- Rows 334616 to 334623. -/
theorem rows099 : run test 334616 8 = true := by decide +kernel
/-- Rows 334624 to 334631. -/
theorem rows100 : run test 334624 8 = true := by decide +kernel
/-- Rows 334632 to 334639. -/
theorem rows101 : run test 334632 8 = true := by decide +kernel
/-- Rows 334640 to 334647. -/
theorem rows102 : run test 334640 8 = true := by decide +kernel
/-- Rows 334648 to 334655. -/
theorem rows103 : run test 334648 8 = true := by decide +kernel
/-- Rows 334656 to 334663. -/
theorem rows104 : run test 334656 8 = true := by decide +kernel
/-- Rows 334664 to 334671. -/
theorem rows105 : run test 334664 8 = true := by decide +kernel
/-- Rows 334672 to 334679. -/
theorem rows106 : run test 334672 8 = true := by decide +kernel
/-- Rows 334680 to 334687. -/
theorem rows107 : run test 334680 8 = true := by decide +kernel
/-- Rows 334688 to 334695. -/
theorem rows108 : run test 334688 8 = true := by decide +kernel
/-- Rows 334696 to 334703. -/
theorem rows109 : run test 334696 8 = true := by decide +kernel
/-- Rows 334704 to 334711. -/
theorem rows110 : run test 334704 8 = true := by decide +kernel
/-- Rows 334712 to 334719. -/
theorem rows111 : run test 334712 8 = true := by decide +kernel
/-- Rows 334720 to 334727. -/
theorem rows112 : run test 334720 8 = true := by decide +kernel
/-- Rows 334728 to 334735. -/
theorem rows113 : run test 334728 8 = true := by decide +kernel
/-- Rows 334736 to 334743. -/
theorem rows114 : run test 334736 8 = true := by decide +kernel
/-- Rows 334744 to 334751. -/
theorem rows115 : run test 334744 8 = true := by decide +kernel
/-- Rows 334752 to 334759. -/
theorem rows116 : run test 334752 8 = true := by decide +kernel
/-- Rows 334760 to 334767. -/
theorem rows117 : run test 334760 8 = true := by decide +kernel
/-- Rows 334768 to 334775. -/
theorem rows118 : run test 334768 8 = true := by decide +kernel
/-- Rows 334776 to 334783. -/
theorem rows119 : run test 334776 8 = true := by decide +kernel
/-- Rows 334784 to 334791. -/
theorem rows120 : run test 334784 8 = true := by decide +kernel
/-- Rows 334792 to 334799. -/
theorem rows121 : run test 334792 8 = true := by decide +kernel
/-- Rows 334800 to 334807. -/
theorem rows122 : run test 334800 8 = true := by decide +kernel
/-- Rows 334808 to 334815. -/
theorem rows123 : run test 334808 8 = true := by decide +kernel
/-- Rows 334816 to 334823. -/
theorem rows124 : run test 334816 8 = true := by decide +kernel
/-- Rows 334824 to 334831. -/
theorem rows125 : run test 334824 8 = true := by decide +kernel
/-- Rows 334832 to 334839. -/
theorem rows126 : run test 334832 8 = true := by decide +kernel
/-- Rows 334840 to 334847. -/
theorem rows127 : run test 334840 8 = true := by decide +kernel

/-- Rows 333824 to 333951 pass. -/
theorem upto0016 : Upto test 333824 128 :=
  Upto.nil (p := test) (a := 333824) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 333824 to 334079 pass. -/
theorem upto0032 : Upto test 333824 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 333824 to 334207 pass. -/
theorem upto0048 : Upto test 333824 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 333824 to 334335 pass. -/
theorem upto0064 : Upto test 333824 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 333824 to 334463 pass. -/
theorem upto0080 : Upto test 333824 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 333824 to 334591 pass. -/
theorem upto0096 : Upto test 333824 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 333824 to 334719 pass. -/
theorem upto0112 : Upto test 333824 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 333824 to 334847 pass. -/
theorem rows : Upto test 333824 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part326
