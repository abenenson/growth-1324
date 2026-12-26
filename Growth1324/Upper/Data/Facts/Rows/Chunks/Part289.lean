import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part177

/-! Rows 295936 to 296959 of the row test, window 289 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part289` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part289
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[706,707,708,710,711,712,713,714,715,1155,1156,1157,1158,1159],[289],
    [88,89,144,145],[9631,9632,9633,9635,9636,9637,9638,9639,9640,9641,9642,9643,9644,9645,9647,9648,9649,9650,9652,
    9653,9654,9655,9656,9657,9658,9659,9660,9661,9662,9664,9665,9667,9668,9669,9670,9671,9672,9673,9674,9675,9676,
    9677,9678,9679,9680,9681,9682,9683,9684,9685,9686,9687,9688,9689,9690,9697,9698,9699,9700,9701,9702,9703,9704,
    9712,9713,9714,9715,9717,9718,9719,9720,9721,9722,9723,9724,9725,9726,9727,9728,9729,9730,9731,9732,9733,9734,
    9735,9736,9737,9738,9739,9740,9741,9742,9743,9744,9745,9746,9747,9748,9755,9756,9757,9758,9759,9760,9761,9762,
    9763,9764,9765,9766,9767,9768,9769,9770,9771,9772,9773,9774,9775,9776,13806,13807,13808,13809,13810,13811,13812,
    13813,13814,13815,13816,13817,13818,13819,13820,13821,13822,13823,13824,13825,13826,13827,13828,13829,13830,13831,
    13832,13833,13834,13835,13836,13837,13838,13839,13840,13841],[88,89,144,145],[673,674,675,676,677,678,679,680,681,
    682,683,684,685,955,956,957],[59,60],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 713 (.fork 710 (.fork 707 (.fork 706 (.one 706 Edges.chunk00706) (.one 707
    Edges.chunk00707)) (.fork 708 (.one 708 Edges.chunk00708) (.one 710 Edges.chunk00710))) (.fork 712 (.fork 711
    (.one 711 Edges.chunk00711) (.one 712 Edges.chunk00712)) (.one 713 Edges.chunk00713))) (.fork 1156 (.fork 715
    (.fork 714 (.one 714 Edges.chunk00714) (.one 715 Edges.chunk00715)) (.fork 1155 (.one 1155 Edges.chunk01155)
    (.one 1156 Edges.chunk01156))) (.fork 1158 (.fork 1157 (.one 1157 Edges.chunk01157) (.one 1158 Edges.chunk01158))
    (.one 1159 Edges.chunk01159))))
  gauge := ChunkTree.get (.one 289 Gauges.chunk00289)
  start := ChunkTree.get (.fork 89 (.fork 88 (.one 88 OutputStarts.chunk00088) (.one 89 OutputStarts.chunk00089))
    (.fork 144 (.one 144 OutputStarts.chunk00144) (.one 145 OutputStarts.chunk00145)))
  out := ChunkTree.get (.fork 9728 (.fork 9675 (.fork 9653 (.fork 9641 (.fork 9636 (.fork 9633 (.fork 9632
    (.fork 9631 (.one 9631 Outputs.chunk09631) (.one 9632 Outputs.chunk09632)) (.one 9633 Outputs.chunk09633))
    (.fork 9635 (.one 9635 Outputs.chunk09635) (.one 9636 Outputs.chunk09636))) (.fork 9639 (.fork 9638 (.fork 9637
    (.one 9637 Outputs.chunk09637) (.one 9638 Outputs.chunk09638)) (.one 9639 Outputs.chunk09639)) (.fork 9640
    (.one 9640 Outputs.chunk09640) (.one 9641 Outputs.chunk09641)))) (.fork 9647 (.fork 9644 (.fork 9643 (.fork 9642
    (.one 9642 Outputs.chunk09642) (.one 9643 Outputs.chunk09643)) (.one 9644 Outputs.chunk09644)) (.fork 9645
    (.one 9645 Outputs.chunk09645) (.one 9647 Outputs.chunk09647))) (.fork 9650 (.fork 9649 (.fork 9648 (.one 9648
    Outputs.chunk09648) (.one 9649 Outputs.chunk09649)) (.one 9650 Outputs.chunk09650)) (.fork 9652 (.one 9652
    Outputs.chunk09652) (.one 9653 Outputs.chunk09653))))) (.fork 9664 (.fork 9658 (.fork 9656 (.fork 9655
    (.fork 9654 (.one 9654 Outputs.chunk09654) (.one 9655 Outputs.chunk09655)) (.one 9656 Outputs.chunk09656))
    (.fork 9657 (.one 9657 Outputs.chunk09657) (.one 9658 Outputs.chunk09658))) (.fork 9661 (.fork 9660 (.fork 9659
    (.one 9659 Outputs.chunk09659) (.one 9660 Outputs.chunk09660)) (.one 9661 Outputs.chunk09661)) (.fork 9662
    (.one 9662 Outputs.chunk09662) (.one 9664 Outputs.chunk09664)))) (.fork 9670 (.fork 9668 (.fork 9667 (.fork 9665
    (.one 9665 Outputs.chunk09665) (.one 9667 Outputs.chunk09667)) (.one 9668 Outputs.chunk09668)) (.fork 9669
    (.one 9669 Outputs.chunk09669) (.one 9670 Outputs.chunk09670))) (.fork 9673 (.fork 9672 (.fork 9671 (.one 9671
    Outputs.chunk09671) (.one 9672 Outputs.chunk09672)) (.one 9673 Outputs.chunk09673)) (.fork 9674 (.one 9674
    Outputs.chunk09674) (.one 9675 Outputs.chunk09675)))))) (.fork 9701 (.fork 9685 (.fork 9680 (.fork 9678
    (.fork 9677 (.fork 9676 (.one 9676 Outputs.chunk09676) (.one 9677 Outputs.chunk09677)) (.one 9678
    Outputs.chunk09678)) (.fork 9679 (.one 9679 Outputs.chunk09679) (.one 9680 Outputs.chunk09680))) (.fork 9683
    (.fork 9682 (.fork 9681 (.one 9681 Outputs.chunk09681) (.one 9682 Outputs.chunk09682)) (.one 9683
    Outputs.chunk09683)) (.fork 9684 (.one 9684 Outputs.chunk09684) (.one 9685 Outputs.chunk09685)))) (.fork 9690
    (.fork 9688 (.fork 9687 (.fork 9686 (.one 9686 Outputs.chunk09686) (.one 9687 Outputs.chunk09687)) (.one 9688
    Outputs.chunk09688)) (.fork 9689 (.one 9689 Outputs.chunk09689) (.one 9690 Outputs.chunk09690))) (.fork 9699
    (.fork 9698 (.fork 9697 (.one 9697 Outputs.chunk09697) (.one 9698 Outputs.chunk09698)) (.one 9699
    Outputs.chunk09699)) (.fork 9700 (.one 9700 Outputs.chunk09700) (.one 9701 Outputs.chunk09701))))) (.fork 9719
    (.fork 9713 (.fork 9704 (.fork 9703 (.fork 9702 (.one 9702 Outputs.chunk09702) (.one 9703 Outputs.chunk09703))
    (.one 9704 Outputs.chunk09704)) (.fork 9712 (.one 9712 Outputs.chunk09712) (.one 9713 Outputs.chunk09713)))
    (.fork 9717 (.fork 9715 (.fork 9714 (.one 9714 Outputs.chunk09714) (.one 9715 Outputs.chunk09715)) (.one 9717
    Outputs.chunk09717)) (.fork 9718 (.one 9718 Outputs.chunk09718) (.one 9719 Outputs.chunk09719)))) (.fork 9724
    (.fork 9722 (.fork 9721 (.fork 9720 (.one 9720 Outputs.chunk09720) (.one 9721 Outputs.chunk09721)) (.one 9722
    Outputs.chunk09722)) (.fork 9723 (.one 9723 Outputs.chunk09723) (.one 9724 Outputs.chunk09724))) (.fork 9726
    (.fork 9725 (.one 9725 Outputs.chunk09725) (.one 9726 Outputs.chunk09726)) (.fork 9727 (.one 9727
    Outputs.chunk09727) (.one 9728 Outputs.chunk09728))))))) (.fork 9773 (.fork 9748 (.fork 9738 (.fork 9733
    (.fork 9731 (.fork 9730 (.fork 9729 (.one 9729 Outputs.chunk09729) (.one 9730 Outputs.chunk09730)) (.one 9731
    Outputs.chunk09731)) (.fork 9732 (.one 9732 Outputs.chunk09732) (.one 9733 Outputs.chunk09733))) (.fork 9736
    (.fork 9735 (.fork 9734 (.one 9734 Outputs.chunk09734) (.one 9735 Outputs.chunk09735)) (.one 9736
    Outputs.chunk09736)) (.fork 9737 (.one 9737 Outputs.chunk09737) (.one 9738 Outputs.chunk09738)))) (.fork 9743
    (.fork 9741 (.fork 9740 (.fork 9739 (.one 9739 Outputs.chunk09739) (.one 9740 Outputs.chunk09740)) (.one 9741
    Outputs.chunk09741)) (.fork 9742 (.one 9742 Outputs.chunk09742) (.one 9743 Outputs.chunk09743))) (.fork 9746
    (.fork 9745 (.fork 9744 (.one 9744 Outputs.chunk09744) (.one 9745 Outputs.chunk09745)) (.one 9746
    Outputs.chunk09746)) (.fork 9747 (.one 9747 Outputs.chunk09747) (.one 9748 Outputs.chunk09748))))) (.fork 9764
    (.fork 9759 (.fork 9757 (.fork 9756 (.fork 9755 (.one 9755 Outputs.chunk09755) (.one 9756 Outputs.chunk09756))
    (.one 9757 Outputs.chunk09757)) (.fork 9758 (.one 9758 Outputs.chunk09758) (.one 9759 Outputs.chunk09759)))
    (.fork 9762 (.fork 9761 (.fork 9760 (.one 9760 Outputs.chunk09760) (.one 9761 Outputs.chunk09761)) (.one 9762
    Outputs.chunk09762)) (.fork 9763 (.one 9763 Outputs.chunk09763) (.one 9764 Outputs.chunk09764)))) (.fork 9769
    (.fork 9767 (.fork 9766 (.fork 9765 (.one 9765 Outputs.chunk09765) (.one 9766 Outputs.chunk09766)) (.one 9767
    Outputs.chunk09767)) (.fork 9768 (.one 9768 Outputs.chunk09768) (.one 9769 Outputs.chunk09769))) (.fork 9771
    (.fork 9770 (.one 9770 Outputs.chunk09770) (.one 9771 Outputs.chunk09771)) (.fork 9772 (.one 9772
    Outputs.chunk09772) (.one 9773 Outputs.chunk09773)))))) (.fork 13822 (.fork 13812 (.fork 13807 (.fork 9776
    (.fork 9775 (.fork 9774 (.one 9774 Outputs.chunk09774) (.one 9775 Outputs.chunk09775)) (.one 9776
    Outputs.chunk09776)) (.fork 13806 (.one 13806 Outputs.chunk13806) (.one 13807 Outputs.chunk13807))) (.fork 13810
    (.fork 13809 (.fork 13808 (.one 13808 Outputs.chunk13808) (.one 13809 Outputs.chunk13809)) (.one 13810
    Outputs.chunk13810)) (.fork 13811 (.one 13811 Outputs.chunk13811) (.one 13812 Outputs.chunk13812)))) (.fork 13817
    (.fork 13815 (.fork 13814 (.fork 13813 (.one 13813 Outputs.chunk13813) (.one 13814 Outputs.chunk13814))
    (.one 13815 Outputs.chunk13815)) (.fork 13816 (.one 13816 Outputs.chunk13816) (.one 13817 Outputs.chunk13817)))
    (.fork 13820 (.fork 13819 (.fork 13818 (.one 13818 Outputs.chunk13818) (.one 13819 Outputs.chunk13819))
    (.one 13820 Outputs.chunk13820)) (.fork 13821 (.one 13821 Outputs.chunk13821) (.one 13822 Outputs.chunk13822)))))
    (.fork 13832 (.fork 13827 (.fork 13825 (.fork 13824 (.fork 13823 (.one 13823 Outputs.chunk13823) (.one 13824
    Outputs.chunk13824)) (.one 13825 Outputs.chunk13825)) (.fork 13826 (.one 13826 Outputs.chunk13826) (.one 13827
    Outputs.chunk13827))) (.fork 13830 (.fork 13829 (.fork 13828 (.one 13828 Outputs.chunk13828) (.one 13829
    Outputs.chunk13829)) (.one 13830 Outputs.chunk13830)) (.fork 13831 (.one 13831 Outputs.chunk13831) (.one 13832
    Outputs.chunk13832)))) (.fork 13837 (.fork 13835 (.fork 13834 (.fork 13833 (.one 13833 Outputs.chunk13833)
    (.one 13834 Outputs.chunk13834)) (.one 13835 Outputs.chunk13835)) (.fork 13836 (.one 13836 Outputs.chunk13836)
    (.one 13837 Outputs.chunk13837))) (.fork 13839 (.fork 13838 (.one 13838 Outputs.chunk13838) (.one 13839
    Outputs.chunk13839)) (.fork 13840 (.one 13840 Outputs.chunk13840) (.one 13841 Outputs.chunk13841))))))))
  cstart := ChunkTree.get (.fork 89 (.fork 88 (.one 88 CopyStarts.chunk00088) (.one 89 CopyStarts.chunk00089))
    (.fork 144 (.one 144 CopyStarts.chunk00144) (.one 145 CopyStarts.chunk00145)))
  copy := ChunkTree.get (.fork 680 (.fork 676 (.fork 674 (.fork 673 (.one 673 Copies.chunk00673) (.one 674
    Copies.chunk00674)) (.fork 675 (.one 675 Copies.chunk00675) (.one 676 Copies.chunk00676))) (.fork 678 (.fork 677
    (.one 677 Copies.chunk00677) (.one 678 Copies.chunk00678)) (.fork 679 (.one 679 Copies.chunk00679) (.one 680
    Copies.chunk00680)))) (.fork 684 (.fork 682 (.fork 681 (.one 681 Copies.chunk00681) (.one 682 Copies.chunk00682))
    (.fork 683 (.one 683 Copies.chunk00683) (.one 684 Copies.chunk00684))) (.fork 955 (.fork 685 (.one 685
    Copies.chunk00685) (.one 955 Copies.chunk00955)) (.fork 956 (.one 956 Copies.chunk00956) (.one 957
    Copies.chunk00957)))))
  label := ChunkTree.get (.fork 59 (.one 59 Labels.chunk00059) (.one 60 Labels.chunk00060))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 295936 to 295943. -/
theorem rows000 : run test 295936 8 = true := by decide +kernel
/-- Rows 295944 to 295951. -/
theorem rows001 : run test 295944 8 = true := by decide +kernel
/-- Rows 295952 to 295959. -/
theorem rows002 : run test 295952 8 = true := by decide +kernel
/-- Rows 295960 to 295967. -/
theorem rows003 : run test 295960 8 = true := by decide +kernel
/-- Rows 295968 to 295975. -/
theorem rows004 : run test 295968 8 = true := by decide +kernel
/-- Rows 295976 to 295983. -/
theorem rows005 : run test 295976 8 = true := by decide +kernel
/-- Rows 295984 to 295991. -/
theorem rows006 : run test 295984 8 = true := by decide +kernel
/-- Rows 295992 to 295999. -/
theorem rows007 : run test 295992 8 = true := by decide +kernel
/-- Rows 296000 to 296007. -/
theorem rows008 : run test 296000 8 = true := by decide +kernel
/-- Rows 296008 to 296015. -/
theorem rows009 : run test 296008 8 = true := by decide +kernel
/-- Rows 296016 to 296023. -/
theorem rows010 : run test 296016 8 = true := by decide +kernel
/-- Rows 296024 to 296031. -/
theorem rows011 : run test 296024 8 = true := by decide +kernel
/-- Rows 296032 to 296039. -/
theorem rows012 : run test 296032 8 = true := by decide +kernel
/-- Rows 296040 to 296047. -/
theorem rows013 : run test 296040 8 = true := by decide +kernel
/-- Rows 296048 to 296055. -/
theorem rows014 : run test 296048 8 = true := by decide +kernel
/-- Rows 296056 to 296063. -/
theorem rows015 : run test 296056 8 = true := by decide +kernel
/-- Rows 296064 to 296071. -/
theorem rows016 : run test 296064 8 = true := by decide +kernel
/-- Rows 296072 to 296079. -/
theorem rows017 : run test 296072 8 = true := by decide +kernel
/-- Rows 296080 to 296087. -/
theorem rows018 : run test 296080 8 = true := by decide +kernel
/-- Rows 296088 to 296095. -/
theorem rows019 : run test 296088 8 = true := by decide +kernel
/-- Rows 296096 to 296103. -/
theorem rows020 : run test 296096 8 = true := by decide +kernel
/-- Rows 296104 to 296111. -/
theorem rows021 : run test 296104 8 = true := by decide +kernel
/-- Rows 296112 to 296119. -/
theorem rows022 : run test 296112 8 = true := by decide +kernel
/-- Rows 296120 to 296127. -/
theorem rows023 : run test 296120 8 = true := by decide +kernel
/-- Rows 296128 to 296135. -/
theorem rows024 : run test 296128 8 = true := by decide +kernel
/-- Rows 296136 to 296143. -/
theorem rows025 : run test 296136 8 = true := by decide +kernel
/-- Rows 296144 to 296151. -/
theorem rows026 : run test 296144 8 = true := by decide +kernel
/-- Rows 296152 to 296159. -/
theorem rows027 : run test 296152 8 = true := by decide +kernel
/-- Rows 296160 to 296167. -/
theorem rows028 : run test 296160 8 = true := by decide +kernel
/-- Rows 296168 to 296175. -/
theorem rows029 : run test 296168 8 = true := by decide +kernel
/-- Rows 296176 to 296183. -/
theorem rows030 : run test 296176 8 = true := by decide +kernel
/-- Rows 296184 to 296191. -/
theorem rows031 : run test 296184 8 = true := by decide +kernel
/-- Rows 296192 to 296199. -/
theorem rows032 : run test 296192 8 = true := by decide +kernel
/-- Rows 296200 to 296207. -/
theorem rows033 : run test 296200 8 = true := by decide +kernel
/-- Rows 296208 to 296215. -/
theorem rows034 : run test 296208 8 = true := by decide +kernel
/-- Rows 296216 to 296223. -/
theorem rows035 : run test 296216 8 = true := by decide +kernel
/-- Rows 296224 to 296231. -/
theorem rows036 : run test 296224 8 = true := by decide +kernel
/-- Rows 296232 to 296239. -/
theorem rows037 : run test 296232 8 = true := by decide +kernel
/-- Rows 296240 to 296247. -/
theorem rows038 : run test 296240 8 = true := by decide +kernel
/-- Rows 296248 to 296255. -/
theorem rows039 : run test 296248 8 = true := by decide +kernel
/-- Rows 296256 to 296263. -/
theorem rows040 : run test 296256 8 = true := by decide +kernel
/-- Rows 296264 to 296271. -/
theorem rows041 : run test 296264 8 = true := by decide +kernel
/-- Rows 296272 to 296279. -/
theorem rows042 : run test 296272 8 = true := by decide +kernel
/-- Rows 296280 to 296287. -/
theorem rows043 : run test 296280 8 = true := by decide +kernel
/-- Rows 296288 to 296295. -/
theorem rows044 : run test 296288 8 = true := by decide +kernel
/-- Rows 296296 to 296303. -/
theorem rows045 : run test 296296 8 = true := by decide +kernel
/-- Rows 296304 to 296311. -/
theorem rows046 : run test 296304 8 = true := by decide +kernel
/-- Rows 296312 to 296319. -/
theorem rows047 : run test 296312 8 = true := by decide +kernel
/-- Rows 296320 to 296327. -/
theorem rows048 : run test 296320 8 = true := by decide +kernel
/-- Rows 296328 to 296335. -/
theorem rows049 : run test 296328 8 = true := by decide +kernel
/-- Rows 296336 to 296343. -/
theorem rows050 : run test 296336 8 = true := by decide +kernel
/-- Rows 296344 to 296351. -/
theorem rows051 : run test 296344 8 = true := by decide +kernel
/-- Rows 296352 to 296359. -/
theorem rows052 : run test 296352 8 = true := by decide +kernel
/-- Rows 296360 to 296367. -/
theorem rows053 : run test 296360 8 = true := by decide +kernel
/-- Rows 296368 to 296375. -/
theorem rows054 : run test 296368 8 = true := by decide +kernel
/-- Rows 296376 to 296383. -/
theorem rows055 : run test 296376 8 = true := by decide +kernel
/-- Rows 296384 to 296391. -/
theorem rows056 : run test 296384 8 = true := by decide +kernel
/-- Rows 296392 to 296399. -/
theorem rows057 : run test 296392 8 = true := by decide +kernel
/-- Rows 296400 to 296407. -/
theorem rows058 : run test 296400 8 = true := by decide +kernel
/-- Rows 296408 to 296415. -/
theorem rows059 : run test 296408 8 = true := by decide +kernel
/-- Rows 296416 to 296423. -/
theorem rows060 : run test 296416 8 = true := by decide +kernel
/-- Rows 296424 to 296431. -/
theorem rows061 : run test 296424 8 = true := by decide +kernel
/-- Rows 296432 to 296439. -/
theorem rows062 : run test 296432 8 = true := by decide +kernel
/-- Rows 296440 to 296447. -/
theorem rows063 : run test 296440 8 = true := by decide +kernel
/-- Rows 296448 to 296455. -/
theorem rows064 : run test 296448 8 = true := by decide +kernel
/-- Rows 296456 to 296463. -/
theorem rows065 : run test 296456 8 = true := by decide +kernel
/-- Rows 296464 to 296471. -/
theorem rows066 : run test 296464 8 = true := by decide +kernel
/-- Rows 296472 to 296479. -/
theorem rows067 : run test 296472 8 = true := by decide +kernel
/-- Rows 296480 to 296487. -/
theorem rows068 : run test 296480 8 = true := by decide +kernel
/-- Rows 296488 to 296495. -/
theorem rows069 : run test 296488 8 = true := by decide +kernel
/-- Rows 296496 to 296503. -/
theorem rows070 : run test 296496 8 = true := by decide +kernel
/-- Rows 296504 to 296511. -/
theorem rows071 : run test 296504 8 = true := by decide +kernel
/-- Rows 296512 to 296519. -/
theorem rows072 : run test 296512 8 = true := by decide +kernel
/-- Rows 296520 to 296527. -/
theorem rows073 : run test 296520 8 = true := by decide +kernel
/-- Rows 296528 to 296535. -/
theorem rows074 : run test 296528 8 = true := by decide +kernel
/-- Rows 296536 to 296543. -/
theorem rows075 : run test 296536 8 = true := by decide +kernel
/-- Rows 296544 to 296551. -/
theorem rows076 : run test 296544 8 = true := by decide +kernel
/-- Rows 296552 to 296559. -/
theorem rows077 : run test 296552 8 = true := by decide +kernel
/-- Rows 296560 to 296567. -/
theorem rows078 : run test 296560 8 = true := by decide +kernel
/-- Rows 296568 to 296575. -/
theorem rows079 : run test 296568 8 = true := by decide +kernel
/-- Rows 296576 to 296583. -/
theorem rows080 : run test 296576 8 = true := by decide +kernel
/-- Rows 296584 to 296591. -/
theorem rows081 : run test 296584 8 = true := by decide +kernel
/-- Rows 296592 to 296599. -/
theorem rows082 : run test 296592 8 = true := by decide +kernel
/-- Rows 296600 to 296607. -/
theorem rows083 : run test 296600 8 = true := by decide +kernel
/-- Rows 296608 to 296615. -/
theorem rows084 : run test 296608 8 = true := by decide +kernel
/-- Rows 296616 to 296623. -/
theorem rows085 : run test 296616 8 = true := by decide +kernel
/-- Rows 296624 to 296631. -/
theorem rows086 : run test 296624 8 = true := by decide +kernel
/-- Rows 296632 to 296639. -/
theorem rows087 : run test 296632 8 = true := by decide +kernel
/-- Rows 296640 to 296647. -/
theorem rows088 : run test 296640 8 = true := by decide +kernel
/-- Rows 296648 to 296655. -/
theorem rows089 : run test 296648 8 = true := by decide +kernel
/-- Rows 296656 to 296663. -/
theorem rows090 : run test 296656 8 = true := by decide +kernel
/-- Rows 296664 to 296671. -/
theorem rows091 : run test 296664 8 = true := by decide +kernel
/-- Rows 296672 to 296679. -/
theorem rows092 : run test 296672 8 = true := by decide +kernel
/-- Rows 296680 to 296687. -/
theorem rows093 : run test 296680 8 = true := by decide +kernel
/-- Rows 296688 to 296695. -/
theorem rows094 : run test 296688 8 = true := by decide +kernel
/-- Rows 296696 to 296703. -/
theorem rows095 : run test 296696 8 = true := by decide +kernel
/-- Rows 296704 to 296711. -/
theorem rows096 : run test 296704 8 = true := by decide +kernel
/-- Rows 296712 to 296719. -/
theorem rows097 : run test 296712 8 = true := by decide +kernel
/-- Rows 296720 to 296727. -/
theorem rows098 : run test 296720 8 = true := by decide +kernel
/-- Rows 296728 to 296735. -/
theorem rows099 : run test 296728 8 = true := by decide +kernel
/-- Rows 296736 to 296743. -/
theorem rows100 : run test 296736 8 = true := by decide +kernel
/-- Rows 296744 to 296751. -/
theorem rows101 : run test 296744 8 = true := by decide +kernel
/-- Rows 296752 to 296759. -/
theorem rows102 : run test 296752 8 = true := by decide +kernel
/-- Rows 296760 to 296767. -/
theorem rows103 : run test 296760 8 = true := by decide +kernel
/-- Rows 296768 to 296775. -/
theorem rows104 : run test 296768 8 = true := by decide +kernel
/-- Rows 296776 to 296783. -/
theorem rows105 : run test 296776 8 = true := by decide +kernel
/-- Rows 296784 to 296791. -/
theorem rows106 : run test 296784 8 = true := by decide +kernel
/-- Rows 296792 to 296799. -/
theorem rows107 : run test 296792 8 = true := by decide +kernel
/-- Rows 296800 to 296807. -/
theorem rows108 : run test 296800 8 = true := by decide +kernel
/-- Rows 296808 to 296815. -/
theorem rows109 : run test 296808 8 = true := by decide +kernel
/-- Rows 296816 to 296823. -/
theorem rows110 : run test 296816 8 = true := by decide +kernel
/-- Rows 296824 to 296831. -/
theorem rows111 : run test 296824 8 = true := by decide +kernel
/-- Rows 296832 to 296839. -/
theorem rows112 : run test 296832 8 = true := by decide +kernel
/-- Rows 296840 to 296847. -/
theorem rows113 : run test 296840 8 = true := by decide +kernel
/-- Rows 296848 to 296855. -/
theorem rows114 : run test 296848 8 = true := by decide +kernel
/-- Rows 296856 to 296863. -/
theorem rows115 : run test 296856 8 = true := by decide +kernel
/-- Rows 296864 to 296871. -/
theorem rows116 : run test 296864 8 = true := by decide +kernel
/-- Rows 296872 to 296879. -/
theorem rows117 : run test 296872 8 = true := by decide +kernel
/-- Rows 296880 to 296887. -/
theorem rows118 : run test 296880 8 = true := by decide +kernel
/-- Rows 296888 to 296895. -/
theorem rows119 : run test 296888 8 = true := by decide +kernel
/-- Rows 296896 to 296903. -/
theorem rows120 : run test 296896 8 = true := by decide +kernel
/-- Rows 296904 to 296911. -/
theorem rows121 : run test 296904 8 = true := by decide +kernel
/-- Rows 296912 to 296919. -/
theorem rows122 : run test 296912 8 = true := by decide +kernel
/-- Rows 296920 to 296927. -/
theorem rows123 : run test 296920 8 = true := by decide +kernel
/-- Rows 296928 to 296935. -/
theorem rows124 : run test 296928 8 = true := by decide +kernel
/-- Rows 296936 to 296943. -/
theorem rows125 : run test 296936 8 = true := by decide +kernel
/-- Rows 296944 to 296951. -/
theorem rows126 : run test 296944 8 = true := by decide +kernel
/-- Rows 296952 to 296959. -/
theorem rows127 : run test 296952 8 = true := by decide +kernel

/-- Rows 295936 to 296063 pass. -/
theorem upto0016 : Upto test 295936 128 :=
  Upto.nil (p := test) (a := 295936) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 295936 to 296191 pass. -/
theorem upto0032 : Upto test 295936 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 295936 to 296319 pass. -/
theorem upto0048 : Upto test 295936 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 295936 to 296447 pass. -/
theorem upto0064 : Upto test 295936 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 295936 to 296575 pass. -/
theorem upto0080 : Upto test 295936 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 295936 to 296703 pass. -/
theorem upto0096 : Upto test 295936 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 295936 to 296831 pass. -/
theorem upto0112 : Upto test 295936 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 295936 to 296959 pass. -/
theorem rows : Upto test 295936 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part289
