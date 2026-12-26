import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part098
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part116

/-! Rows 166912 to 167935 of the row test, window 163 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part163` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part163
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[526,527,528,529,530,543,637,638,650,651,652,653,654,655],[163],[65,
    66,67,79,81,82],[7669,7670,7671,7672,7673,7674,7675,7676,7677,7678,7679,7680,7681,7682,7683,7684,7685,7686,7687,
    7688,7689,7690,7691,7692,7693,7694,7695,7696,7697,7698,7699,7700,7701,7702,7703,7704,7705,7706,7707,7708,7709,
    7710,7711,7712,7713,7714,7715,7716,7717,7718,7719,7720,7721,7722,7723,7724,7725,7726,7727,7728,7729,7730,7731,
    7732,7733,7734,7735,7736,7737,7738,7739,7740,7741,7742,7743,7744,7745,7746,7747,7748,7749,7750,7751,7752,7753,
    7754,7755,7756,7757,7758,7759,7760,7761,7762,7763,7764,7765,7766,7767,7768,7769,7770,7771,7772,7773,7774,7775,
    7776,7777,7778,7779,7780,7781,7782,7783,7784,7785,7786,7787,7788,7789,7790,7791,7792,7793,7888,7889,7890,7891,
    8930,8931,8933,8934,8935,8936,8937,8938,8939,8940,8941,8942,8943,8944,8945,8946,8947,8948,9079,9080,9081,9082,
    9083,9084,9085,9086,9087,9088,9089,9090,9091,9092,9093,9094,9095,9096,9097,9098,9099,9100,9101,9102,9103,9104,
    9105,9106,9107,9108,9109,9110,9111,9112,9113,9114,9115,9116],[65,66,67,81,82],[579,580,581],[20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 637 (.fork 529 (.fork 527 (.fork 526 (.one 526 Edges.chunk00526) (.one 527
    Edges.chunk00527)) (.fork 528 (.one 528 Edges.chunk00528) (.one 529 Edges.chunk00529))) (.fork 543 (.fork 530
    (.one 530 Edges.chunk00530) (.one 543 Edges.chunk00543)) (.one 637 Edges.chunk00637))) (.fork 652 (.fork 650
    (.fork 638 (.one 638 Edges.chunk00638) (.one 650 Edges.chunk00650)) (.fork 651 (.one 651 Edges.chunk00651)
    (.one 652 Edges.chunk00652))) (.fork 654 (.fork 653 (.one 653 Edges.chunk00653) (.one 654 Edges.chunk00654))
    (.one 655 Edges.chunk00655))))
  gauge := ChunkTree.get (.one 163 Gauges.chunk00163)
  start := ChunkTree.get (.fork 67 (.fork 66 (.fork 65 (.one 65 OutputStarts.chunk00065) (.one 66
    OutputStarts.chunk00066)) (.one 67 OutputStarts.chunk00067)) (.fork 81 (.fork 79 (.one 79
    OutputStarts.chunk00079) (.one 81 OutputStarts.chunk00081)) (.one 82 OutputStarts.chunk00082)))
  out := ChunkTree.get (.fork 7761 (.fork 7715 (.fork 7692 (.fork 7680 (.fork 7674 (.fork 7671 (.fork 7670
    (.fork 7669 (.one 7669 Outputs.chunk07669) (.one 7670 Outputs.chunk07670)) (.one 7671 Outputs.chunk07671))
    (.fork 7673 (.fork 7672 (.one 7672 Outputs.chunk07672) (.one 7673 Outputs.chunk07673)) (.one 7674
    Outputs.chunk07674))) (.fork 7677 (.fork 7676 (.fork 7675 (.one 7675 Outputs.chunk07675) (.one 7676
    Outputs.chunk07676)) (.one 7677 Outputs.chunk07677)) (.fork 7679 (.fork 7678 (.one 7678 Outputs.chunk07678)
    (.one 7679 Outputs.chunk07679)) (.one 7680 Outputs.chunk07680)))) (.fork 7686 (.fork 7683 (.fork 7682 (.fork 7681
    (.one 7681 Outputs.chunk07681) (.one 7682 Outputs.chunk07682)) (.one 7683 Outputs.chunk07683)) (.fork 7685
    (.fork 7684 (.one 7684 Outputs.chunk07684) (.one 7685 Outputs.chunk07685)) (.one 7686 Outputs.chunk07686)))
    (.fork 7689 (.fork 7688 (.fork 7687 (.one 7687 Outputs.chunk07687) (.one 7688 Outputs.chunk07688)) (.one 7689
    Outputs.chunk07689)) (.fork 7691 (.fork 7690 (.one 7690 Outputs.chunk07690) (.one 7691 Outputs.chunk07691))
    (.one 7692 Outputs.chunk07692))))) (.fork 7704 (.fork 7698 (.fork 7695 (.fork 7694 (.fork 7693 (.one 7693
    Outputs.chunk07693) (.one 7694 Outputs.chunk07694)) (.one 7695 Outputs.chunk07695)) (.fork 7697 (.fork 7696
    (.one 7696 Outputs.chunk07696) (.one 7697 Outputs.chunk07697)) (.one 7698 Outputs.chunk07698))) (.fork 7701
    (.fork 7700 (.fork 7699 (.one 7699 Outputs.chunk07699) (.one 7700 Outputs.chunk07700)) (.one 7701
    Outputs.chunk07701)) (.fork 7703 (.fork 7702 (.one 7702 Outputs.chunk07702) (.one 7703 Outputs.chunk07703))
    (.one 7704 Outputs.chunk07704)))) (.fork 7710 (.fork 7707 (.fork 7706 (.fork 7705 (.one 7705 Outputs.chunk07705)
    (.one 7706 Outputs.chunk07706)) (.one 7707 Outputs.chunk07707)) (.fork 7709 (.fork 7708 (.one 7708
    Outputs.chunk07708) (.one 7709 Outputs.chunk07709)) (.one 7710 Outputs.chunk07710))) (.fork 7713 (.fork 7712
    (.fork 7711 (.one 7711 Outputs.chunk07711) (.one 7712 Outputs.chunk07712)) (.one 7713 Outputs.chunk07713))
    (.fork 7714 (.one 7714 Outputs.chunk07714) (.one 7715 Outputs.chunk07715)))))) (.fork 7738 (.fork 7727
    (.fork 7721 (.fork 7718 (.fork 7717 (.fork 7716 (.one 7716 Outputs.chunk07716) (.one 7717 Outputs.chunk07717))
    (.one 7718 Outputs.chunk07718)) (.fork 7720 (.fork 7719 (.one 7719 Outputs.chunk07719) (.one 7720
    Outputs.chunk07720)) (.one 7721 Outputs.chunk07721))) (.fork 7724 (.fork 7723 (.fork 7722 (.one 7722
    Outputs.chunk07722) (.one 7723 Outputs.chunk07723)) (.one 7724 Outputs.chunk07724)) (.fork 7726 (.fork 7725
    (.one 7725 Outputs.chunk07725) (.one 7726 Outputs.chunk07726)) (.one 7727 Outputs.chunk07727)))) (.fork 7733
    (.fork 7730 (.fork 7729 (.fork 7728 (.one 7728 Outputs.chunk07728) (.one 7729 Outputs.chunk07729)) (.one 7730
    Outputs.chunk07730)) (.fork 7732 (.fork 7731 (.one 7731 Outputs.chunk07731) (.one 7732 Outputs.chunk07732))
    (.one 7733 Outputs.chunk07733))) (.fork 7736 (.fork 7735 (.fork 7734 (.one 7734 Outputs.chunk07734) (.one 7735
    Outputs.chunk07735)) (.one 7736 Outputs.chunk07736)) (.fork 7737 (.one 7737 Outputs.chunk07737) (.one 7738
    Outputs.chunk07738))))) (.fork 7750 (.fork 7744 (.fork 7741 (.fork 7740 (.fork 7739 (.one 7739
    Outputs.chunk07739) (.one 7740 Outputs.chunk07740)) (.one 7741 Outputs.chunk07741)) (.fork 7743 (.fork 7742
    (.one 7742 Outputs.chunk07742) (.one 7743 Outputs.chunk07743)) (.one 7744 Outputs.chunk07744))) (.fork 7747
    (.fork 7746 (.fork 7745 (.one 7745 Outputs.chunk07745) (.one 7746 Outputs.chunk07746)) (.one 7747
    Outputs.chunk07747)) (.fork 7749 (.fork 7748 (.one 7748 Outputs.chunk07748) (.one 7749 Outputs.chunk07749))
    (.one 7750 Outputs.chunk07750)))) (.fork 7756 (.fork 7753 (.fork 7752 (.fork 7751 (.one 7751 Outputs.chunk07751)
    (.one 7752 Outputs.chunk07752)) (.one 7753 Outputs.chunk07753)) (.fork 7755 (.fork 7754 (.one 7754
    Outputs.chunk07754) (.one 7755 Outputs.chunk07755)) (.one 7756 Outputs.chunk07756))) (.fork 7759 (.fork 7758
    (.fork 7757 (.one 7757 Outputs.chunk07757) (.one 7758 Outputs.chunk07758)) (.one 7759 Outputs.chunk07759))
    (.fork 7760 (.one 7760 Outputs.chunk07760) (.one 7761 Outputs.chunk07761))))))) (.fork 8940 (.fork 7784
    (.fork 7773 (.fork 7767 (.fork 7764 (.fork 7763 (.fork 7762 (.one 7762 Outputs.chunk07762) (.one 7763
    Outputs.chunk07763)) (.one 7764 Outputs.chunk07764)) (.fork 7766 (.fork 7765 (.one 7765 Outputs.chunk07765)
    (.one 7766 Outputs.chunk07766)) (.one 7767 Outputs.chunk07767))) (.fork 7770 (.fork 7769 (.fork 7768 (.one 7768
    Outputs.chunk07768) (.one 7769 Outputs.chunk07769)) (.one 7770 Outputs.chunk07770)) (.fork 7772 (.fork 7771
    (.one 7771 Outputs.chunk07771) (.one 7772 Outputs.chunk07772)) (.one 7773 Outputs.chunk07773)))) (.fork 7779
    (.fork 7776 (.fork 7775 (.fork 7774 (.one 7774 Outputs.chunk07774) (.one 7775 Outputs.chunk07775)) (.one 7776
    Outputs.chunk07776)) (.fork 7778 (.fork 7777 (.one 7777 Outputs.chunk07777) (.one 7778 Outputs.chunk07778))
    (.one 7779 Outputs.chunk07779))) (.fork 7782 (.fork 7781 (.fork 7780 (.one 7780 Outputs.chunk07780) (.one 7781
    Outputs.chunk07781)) (.one 7782 Outputs.chunk07782)) (.fork 7783 (.one 7783 Outputs.chunk07783) (.one 7784
    Outputs.chunk07784))))) (.fork 7890 (.fork 7790 (.fork 7787 (.fork 7786 (.fork 7785 (.one 7785
    Outputs.chunk07785) (.one 7786 Outputs.chunk07786)) (.one 7787 Outputs.chunk07787)) (.fork 7789 (.fork 7788
    (.one 7788 Outputs.chunk07788) (.one 7789 Outputs.chunk07789)) (.one 7790 Outputs.chunk07790))) (.fork 7793
    (.fork 7792 (.fork 7791 (.one 7791 Outputs.chunk07791) (.one 7792 Outputs.chunk07792)) (.one 7793
    Outputs.chunk07793)) (.fork 7889 (.fork 7888 (.one 7888 Outputs.chunk07888) (.one 7889 Outputs.chunk07889))
    (.one 7890 Outputs.chunk07890)))) (.fork 8935 (.fork 8931 (.fork 8930 (.fork 7891 (.one 7891 Outputs.chunk07891)
    (.one 8930 Outputs.chunk08930)) (.one 8931 Outputs.chunk08931)) (.fork 8934 (.fork 8933 (.one 8933
    Outputs.chunk08933) (.one 8934 Outputs.chunk08934)) (.one 8935 Outputs.chunk08935))) (.fork 8938 (.fork 8937
    (.fork 8936 (.one 8936 Outputs.chunk08936) (.one 8937 Outputs.chunk08937)) (.one 8938 Outputs.chunk08938))
    (.fork 8939 (.one 8939 Outputs.chunk08939) (.one 8940 Outputs.chunk08940)))))) (.fork 9093 (.fork 9082
    (.fork 8946 (.fork 8943 (.fork 8942 (.fork 8941 (.one 8941 Outputs.chunk08941) (.one 8942 Outputs.chunk08942))
    (.one 8943 Outputs.chunk08943)) (.fork 8945 (.fork 8944 (.one 8944 Outputs.chunk08944) (.one 8945
    Outputs.chunk08945)) (.one 8946 Outputs.chunk08946))) (.fork 9079 (.fork 8948 (.fork 8947 (.one 8947
    Outputs.chunk08947) (.one 8948 Outputs.chunk08948)) (.one 9079 Outputs.chunk09079)) (.fork 9081 (.fork 9080
    (.one 9080 Outputs.chunk09080) (.one 9081 Outputs.chunk09081)) (.one 9082 Outputs.chunk09082)))) (.fork 9088
    (.fork 9085 (.fork 9084 (.fork 9083 (.one 9083 Outputs.chunk09083) (.one 9084 Outputs.chunk09084)) (.one 9085
    Outputs.chunk09085)) (.fork 9087 (.fork 9086 (.one 9086 Outputs.chunk09086) (.one 9087 Outputs.chunk09087))
    (.one 9088 Outputs.chunk09088))) (.fork 9091 (.fork 9090 (.fork 9089 (.one 9089 Outputs.chunk09089) (.one 9090
    Outputs.chunk09090)) (.one 9091 Outputs.chunk09091)) (.fork 9092 (.one 9092 Outputs.chunk09092) (.one 9093
    Outputs.chunk09093))))) (.fork 9105 (.fork 9099 (.fork 9096 (.fork 9095 (.fork 9094 (.one 9094
    Outputs.chunk09094) (.one 9095 Outputs.chunk09095)) (.one 9096 Outputs.chunk09096)) (.fork 9098 (.fork 9097
    (.one 9097 Outputs.chunk09097) (.one 9098 Outputs.chunk09098)) (.one 9099 Outputs.chunk09099))) (.fork 9102
    (.fork 9101 (.fork 9100 (.one 9100 Outputs.chunk09100) (.one 9101 Outputs.chunk09101)) (.one 9102
    Outputs.chunk09102)) (.fork 9104 (.fork 9103 (.one 9103 Outputs.chunk09103) (.one 9104 Outputs.chunk09104))
    (.one 9105 Outputs.chunk09105)))) (.fork 9111 (.fork 9108 (.fork 9107 (.fork 9106 (.one 9106 Outputs.chunk09106)
    (.one 9107 Outputs.chunk09107)) (.one 9108 Outputs.chunk09108)) (.fork 9110 (.fork 9109 (.one 9109
    Outputs.chunk09109) (.one 9110 Outputs.chunk09110)) (.one 9111 Outputs.chunk09111))) (.fork 9114 (.fork 9113
    (.fork 9112 (.one 9112 Outputs.chunk09112) (.one 9113 Outputs.chunk09113)) (.one 9114 Outputs.chunk09114))
    (.fork 9115 (.one 9115 Outputs.chunk09115) (.one 9116 Outputs.chunk09116))))))))
  cstart := ChunkTree.get (.fork 67 (.fork 66 (.fork 65 (.one 65 CopyStarts.chunk00065) (.one 66
    CopyStarts.chunk00066)) (.one 67 CopyStarts.chunk00067)) (.fork 81 (.one 81 CopyStarts.chunk00081) (.one 82
    CopyStarts.chunk00082)))
  copy := ChunkTree.get (.fork 580 (.fork 579 (.one 579 Copies.chunk00579) (.one 580 Copies.chunk00580)) (.one 581
    Copies.chunk00581))
  label := ChunkTree.get (.one 20 Labels.chunk00020)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 166912 to 166919. -/
theorem rows000 : run test 166912 8 = true := by decide +kernel
/-- Rows 166920 to 166927. -/
theorem rows001 : run test 166920 8 = true := by decide +kernel
/-- Rows 166928 to 166935. -/
theorem rows002 : run test 166928 8 = true := by decide +kernel
/-- Rows 166936 to 166943. -/
theorem rows003 : run test 166936 8 = true := by decide +kernel
/-- Rows 166944 to 166951. -/
theorem rows004 : run test 166944 8 = true := by decide +kernel
/-- Rows 166952 to 166959. -/
theorem rows005 : run test 166952 8 = true := by decide +kernel
/-- Rows 166960 to 166967. -/
theorem rows006 : run test 166960 8 = true := by decide +kernel
/-- Rows 166968 to 166975. -/
theorem rows007 : run test 166968 8 = true := by decide +kernel
/-- Rows 166976 to 166983. -/
theorem rows008 : run test 166976 8 = true := by decide +kernel
/-- Rows 166984 to 166991. -/
theorem rows009 : run test 166984 8 = true := by decide +kernel
/-- Rows 166992 to 166999. -/
theorem rows010 : run test 166992 8 = true := by decide +kernel
/-- Rows 167000 to 167007. -/
theorem rows011 : run test 167000 8 = true := by decide +kernel
/-- Rows 167008 to 167015. -/
theorem rows012 : run test 167008 8 = true := by decide +kernel
/-- Rows 167016 to 167023. -/
theorem rows013 : run test 167016 8 = true := by decide +kernel
/-- Rows 167024 to 167031. -/
theorem rows014 : run test 167024 8 = true := by decide +kernel
/-- Rows 167032 to 167039. -/
theorem rows015 : run test 167032 8 = true := by decide +kernel
/-- Rows 167040 to 167047. -/
theorem rows016 : run test 167040 8 = true := by decide +kernel
/-- Rows 167048 to 167055. -/
theorem rows017 : run test 167048 8 = true := by decide +kernel
/-- Rows 167056 to 167063. -/
theorem rows018 : run test 167056 8 = true := by decide +kernel
/-- Rows 167064 to 167071. -/
theorem rows019 : run test 167064 8 = true := by decide +kernel
/-- Rows 167072 to 167079. -/
theorem rows020 : run test 167072 8 = true := by decide +kernel
/-- Rows 167080 to 167087. -/
theorem rows021 : run test 167080 8 = true := by decide +kernel
/-- Rows 167088 to 167095. -/
theorem rows022 : run test 167088 8 = true := by decide +kernel
/-- Rows 167096 to 167103. -/
theorem rows023 : run test 167096 8 = true := by decide +kernel
/-- Rows 167104 to 167111. -/
theorem rows024 : run test 167104 8 = true := by decide +kernel
/-- Rows 167112 to 167119. -/
theorem rows025 : run test 167112 8 = true := by decide +kernel
/-- Rows 167120 to 167127. -/
theorem rows026 : run test 167120 8 = true := by decide +kernel
/-- Rows 167128 to 167135. -/
theorem rows027 : run test 167128 8 = true := by decide +kernel
/-- Rows 167136 to 167143. -/
theorem rows028 : run test 167136 8 = true := by decide +kernel
/-- Rows 167144 to 167151. -/
theorem rows029 : run test 167144 8 = true := by decide +kernel
/-- Rows 167152 to 167159. -/
theorem rows030 : run test 167152 8 = true := by decide +kernel
/-- Rows 167160 to 167167. -/
theorem rows031 : run test 167160 8 = true := by decide +kernel
/-- Rows 167168 to 167175. -/
theorem rows032 : run test 167168 8 = true := by decide +kernel
/-- Rows 167176 to 167183. -/
theorem rows033 : run test 167176 8 = true := by decide +kernel
/-- Rows 167184 to 167191. -/
theorem rows034 : run test 167184 8 = true := by decide +kernel
/-- Rows 167192 to 167199. -/
theorem rows035 : run test 167192 8 = true := by decide +kernel
/-- Rows 167200 to 167207. -/
theorem rows036 : run test 167200 8 = true := by decide +kernel
/-- Rows 167208 to 167215. -/
theorem rows037 : run test 167208 8 = true := by decide +kernel
/-- Rows 167216 to 167223. -/
theorem rows038 : run test 167216 8 = true := by decide +kernel
/-- Rows 167224 to 167231. -/
theorem rows039 : run test 167224 8 = true := by decide +kernel
/-- Rows 167232 to 167239. -/
theorem rows040 : run test 167232 8 = true := by decide +kernel
/-- Rows 167240 to 167247. -/
theorem rows041 : run test 167240 8 = true := by decide +kernel
/-- Rows 167248 to 167255. -/
theorem rows042 : run test 167248 8 = true := by decide +kernel
/-- Rows 167256 to 167263. -/
theorem rows043 : run test 167256 8 = true := by decide +kernel
/-- Rows 167264 to 167271. -/
theorem rows044 : run test 167264 8 = true := by decide +kernel
/-- Rows 167272 to 167279. -/
theorem rows045 : run test 167272 8 = true := by decide +kernel
/-- Rows 167280 to 167287. -/
theorem rows046 : run test 167280 8 = true := by decide +kernel
/-- Rows 167288 to 167295. -/
theorem rows047 : run test 167288 8 = true := by decide +kernel
/-- Rows 167296 to 167303. -/
theorem rows048 : run test 167296 8 = true := by decide +kernel
/-- Rows 167304 to 167311. -/
theorem rows049 : run test 167304 8 = true := by decide +kernel
/-- Rows 167312 to 167319. -/
theorem rows050 : run test 167312 8 = true := by decide +kernel
/-- Rows 167320 to 167327. -/
theorem rows051 : run test 167320 8 = true := by decide +kernel
/-- Rows 167328 to 167335. -/
theorem rows052 : run test 167328 8 = true := by decide +kernel
/-- Rows 167336 to 167343. -/
theorem rows053 : run test 167336 8 = true := by decide +kernel
/-- Rows 167344 to 167351. -/
theorem rows054 : run test 167344 8 = true := by decide +kernel
/-- Rows 167352 to 167359. -/
theorem rows055 : run test 167352 8 = true := by decide +kernel
/-- Rows 167360 to 167367. -/
theorem rows056 : run test 167360 8 = true := by decide +kernel
/-- Rows 167368 to 167375. -/
theorem rows057 : run test 167368 8 = true := by decide +kernel
/-- Rows 167376 to 167383. -/
theorem rows058 : run test 167376 8 = true := by decide +kernel
/-- Rows 167384 to 167391. -/
theorem rows059 : run test 167384 8 = true := by decide +kernel
/-- Rows 167392 to 167399. -/
theorem rows060 : run test 167392 8 = true := by decide +kernel
/-- Rows 167400 to 167407. -/
theorem rows061 : run test 167400 8 = true := by decide +kernel
/-- Rows 167408 to 167415. -/
theorem rows062 : run test 167408 8 = true := by decide +kernel
/-- Rows 167416 to 167423. -/
theorem rows063 : run test 167416 8 = true := by decide +kernel
/-- Rows 167424 to 167431. -/
theorem rows064 : run test 167424 8 = true := by decide +kernel
/-- Rows 167432 to 167439. -/
theorem rows065 : run test 167432 8 = true := by decide +kernel
/-- Rows 167440 to 167447. -/
theorem rows066 : run test 167440 8 = true := by decide +kernel
/-- Rows 167448 to 167455. -/
theorem rows067 : run test 167448 8 = true := by decide +kernel
/-- Rows 167456 to 167463. -/
theorem rows068 : run test 167456 8 = true := by decide +kernel
/-- Rows 167464 to 167471. -/
theorem rows069 : run test 167464 8 = true := by decide +kernel
/-- Rows 167472 to 167479. -/
theorem rows070 : run test 167472 8 = true := by decide +kernel
/-- Rows 167480 to 167487. -/
theorem rows071 : run test 167480 8 = true := by decide +kernel
/-- Rows 167488 to 167495. -/
theorem rows072 : run test 167488 8 = true := by decide +kernel
/-- Rows 167496 to 167503. -/
theorem rows073 : run test 167496 8 = true := by decide +kernel
/-- Rows 167504 to 167511. -/
theorem rows074 : run test 167504 8 = true := by decide +kernel
/-- Rows 167512 to 167519. -/
theorem rows075 : run test 167512 8 = true := by decide +kernel
/-- Rows 167520 to 167527. -/
theorem rows076 : run test 167520 8 = true := by decide +kernel
/-- Rows 167528 to 167535. -/
theorem rows077 : run test 167528 8 = true := by decide +kernel
/-- Rows 167536 to 167543. -/
theorem rows078 : run test 167536 8 = true := by decide +kernel
/-- Rows 167544 to 167551. -/
theorem rows079 : run test 167544 8 = true := by decide +kernel
/-- Rows 167552 to 167559. -/
theorem rows080 : run test 167552 8 = true := by decide +kernel
/-- Rows 167560 to 167567. -/
theorem rows081 : run test 167560 8 = true := by decide +kernel
/-- Rows 167568 to 167575. -/
theorem rows082 : run test 167568 8 = true := by decide +kernel
/-- Rows 167576 to 167583. -/
theorem rows083 : run test 167576 8 = true := by decide +kernel
/-- Rows 167584 to 167591. -/
theorem rows084 : run test 167584 8 = true := by decide +kernel
/-- Rows 167592 to 167599. -/
theorem rows085 : run test 167592 8 = true := by decide +kernel
/-- Rows 167600 to 167607. -/
theorem rows086 : run test 167600 8 = true := by decide +kernel
/-- Rows 167608 to 167615. -/
theorem rows087 : run test 167608 8 = true := by decide +kernel
/-- Rows 167616 to 167623. -/
theorem rows088 : run test 167616 8 = true := by decide +kernel
/-- Rows 167624 to 167631. -/
theorem rows089 : run test 167624 8 = true := by decide +kernel
/-- Rows 167632 to 167639. -/
theorem rows090 : run test 167632 8 = true := by decide +kernel
/-- Rows 167640 to 167647. -/
theorem rows091 : run test 167640 8 = true := by decide +kernel
/-- Rows 167648 to 167655. -/
theorem rows092 : run test 167648 8 = true := by decide +kernel
/-- Rows 167656 to 167663. -/
theorem rows093 : run test 167656 8 = true := by decide +kernel
/-- Rows 167664 to 167671. -/
theorem rows094 : run test 167664 8 = true := by decide +kernel
/-- Rows 167672 to 167679. -/
theorem rows095 : run test 167672 8 = true := by decide +kernel
/-- Rows 167680 to 167687. -/
theorem rows096 : run test 167680 8 = true := by decide +kernel
/-- Rows 167688 to 167695. -/
theorem rows097 : run test 167688 8 = true := by decide +kernel
/-- Rows 167696 to 167703. -/
theorem rows098 : run test 167696 8 = true := by decide +kernel
/-- Rows 167704 to 167711. -/
theorem rows099 : run test 167704 8 = true := by decide +kernel
/-- Rows 167712 to 167719. -/
theorem rows100 : run test 167712 8 = true := by decide +kernel
/-- Rows 167720 to 167727. -/
theorem rows101 : run test 167720 8 = true := by decide +kernel
/-- Rows 167728 to 167735. -/
theorem rows102 : run test 167728 8 = true := by decide +kernel
/-- Rows 167736 to 167743. -/
theorem rows103 : run test 167736 8 = true := by decide +kernel
/-- Rows 167744 to 167751. -/
theorem rows104 : run test 167744 8 = true := by decide +kernel
/-- Rows 167752 to 167759. -/
theorem rows105 : run test 167752 8 = true := by decide +kernel
/-- Rows 167760 to 167767. -/
theorem rows106 : run test 167760 8 = true := by decide +kernel
/-- Rows 167768 to 167775. -/
theorem rows107 : run test 167768 8 = true := by decide +kernel
/-- Rows 167776 to 167783. -/
theorem rows108 : run test 167776 8 = true := by decide +kernel
/-- Rows 167784 to 167791. -/
theorem rows109 : run test 167784 8 = true := by decide +kernel
/-- Rows 167792 to 167799. -/
theorem rows110 : run test 167792 8 = true := by decide +kernel
/-- Rows 167800 to 167807. -/
theorem rows111 : run test 167800 8 = true := by decide +kernel
/-- Rows 167808 to 167815. -/
theorem rows112 : run test 167808 8 = true := by decide +kernel
/-- Rows 167816 to 167823. -/
theorem rows113 : run test 167816 8 = true := by decide +kernel
/-- Rows 167824 to 167831. -/
theorem rows114 : run test 167824 8 = true := by decide +kernel
/-- Rows 167832 to 167839. -/
theorem rows115 : run test 167832 8 = true := by decide +kernel
/-- Rows 167840 to 167847. -/
theorem rows116 : run test 167840 8 = true := by decide +kernel
/-- Rows 167848 to 167855. -/
theorem rows117 : run test 167848 8 = true := by decide +kernel
/-- Rows 167856 to 167863. -/
theorem rows118 : run test 167856 8 = true := by decide +kernel
/-- Rows 167864 to 167871. -/
theorem rows119 : run test 167864 8 = true := by decide +kernel
/-- Rows 167872 to 167879. -/
theorem rows120 : run test 167872 8 = true := by decide +kernel
/-- Rows 167880 to 167887. -/
theorem rows121 : run test 167880 8 = true := by decide +kernel
/-- Rows 167888 to 167895. -/
theorem rows122 : run test 167888 8 = true := by decide +kernel
/-- Rows 167896 to 167903. -/
theorem rows123 : run test 167896 8 = true := by decide +kernel
/-- Rows 167904 to 167911. -/
theorem rows124 : run test 167904 8 = true := by decide +kernel
/-- Rows 167912 to 167919. -/
theorem rows125 : run test 167912 8 = true := by decide +kernel
/-- Rows 167920 to 167927. -/
theorem rows126 : run test 167920 8 = true := by decide +kernel
/-- Rows 167928 to 167935. -/
theorem rows127 : run test 167928 8 = true := by decide +kernel

/-- Rows 166912 to 167039 pass. -/
theorem upto0016 : Upto test 166912 128 :=
  Upto.nil (p := test) (a := 166912) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 166912 to 167167 pass. -/
theorem upto0032 : Upto test 166912 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 166912 to 167295 pass. -/
theorem upto0048 : Upto test 166912 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 166912 to 167423 pass. -/
theorem upto0064 : Upto test 166912 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 166912 to 167551 pass. -/
theorem upto0080 : Upto test 166912 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 166912 to 167679 pass. -/
theorem upto0096 : Upto test 166912 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 166912 to 167807 pass. -/
theorem upto0112 : Upto test 166912 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 166912 to 167935 pass. -/
theorem rows : Upto test 166912 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part163
