import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125

/-! Rows 182272 to 183295 of the row test, window 178 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part178` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part178
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[358,359,360,361,362,363,706,707,710,711,712,713,714,715],[178],[44,
    45,88,89],[4795,4796,4797,4798,4799,4800,4801,4802,4803,4805,4806,4807,4808,4809,4810,4811,4812,4813,4814,4815,
    4816,4817,4818,4819,4820,4821,4822,4823,4824,4825,4826,4827,4828,4829,4830,4831,4832,4833,4834,4835,4836,4837,
    4838,4839,4840,4841,4842,4843,4844,4845,4846,4847,4848,4849,4850,4851,4852,4853,4854,4855,4856,4857,4858,4859,
    4860,4861,4862,4863,4864,4865,4866,4867,4868,4869,4870,4871,4872,4873,4874,4875,4876,4877,4878,4879,4880,4882,
    4883,4884,4885,4886,4887,4888,4889,4890,4892,4893,4894,4895,4896,4897,4898,4899,4900,4901,4902,4903,4904,4905,
    4906,4907,4908,4909,4911,4912,4913,4914,4915,4916,4917,4918,4919,4920,9630,9631,9632,9633,9635,9637,9638,9639,
    9640,9641,9642,9643,9644,9645,9647,9648,9649,9650,9652,9653,9654,9655,9705,9706,9707,9708,9709,9710,9716,9717,
    9718,9719,9720,9721,9722,9723,9724,9725,9726,9727,9728,9729,9730,9731,9732,9733,9734,9735,9736,9737,9738,9739,
    9740,9741,9742,9743,9744,9745,9746,9747,9748,9749,9750,9751,9752,9753,9754,9755,9756,9757,9758,9759,9760,9761,
    9762,9763,9764,9765,9766,9767,9768,9769,9770,9771,9772,9773,9774,9775,9776,9777,9778,9779,9780,9781,9782,9783,
    9784,9785,9786,9787],[44,45,88,89],[420,421,422,423,424,425,427,672,673,674,675,676,679,680,683],[26],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 706 (.fork 361 (.fork 359 (.fork 358 (.one 358 Edges.chunk00358) (.one 359
    Edges.chunk00359)) (.fork 360 (.one 360 Edges.chunk00360) (.one 361 Edges.chunk00361))) (.fork 363 (.fork 362
    (.one 362 Edges.chunk00362) (.one 363 Edges.chunk00363)) (.one 706 Edges.chunk00706))) (.fork 712 (.fork 710
    (.fork 707 (.one 707 Edges.chunk00707) (.one 710 Edges.chunk00710)) (.fork 711 (.one 711 Edges.chunk00711)
    (.one 712 Edges.chunk00712))) (.fork 714 (.fork 713 (.one 713 Edges.chunk00713) (.one 714 Edges.chunk00714))
    (.one 715 Edges.chunk00715))))
  gauge := ChunkTree.get (.one 178 Gauges.chunk00178)
  start := ChunkTree.get (.fork 45 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 45 OutputStarts.chunk00045))
    (.fork 88 (.one 88 OutputStarts.chunk00088) (.one 89 OutputStarts.chunk00089)))
  out := ChunkTree.get (.fork 4908 (.fork 4851 (.fork 4823 (.fork 4809 (.fork 4801 (.fork 4798 (.fork 4796
    (.fork 4795 (.one 4795 Outputs.chunk04795) (.one 4796 Outputs.chunk04796)) (.fork 4797 (.one 4797
    Outputs.chunk04797) (.one 4798 Outputs.chunk04798))) (.fork 4800 (.fork 4799 (.one 4799 Outputs.chunk04799)
    (.one 4800 Outputs.chunk04800)) (.one 4801 Outputs.chunk04801))) (.fork 4806 (.fork 4803 (.fork 4802 (.one 4802
    Outputs.chunk04802) (.one 4803 Outputs.chunk04803)) (.fork 4805 (.one 4805 Outputs.chunk04805) (.one 4806
    Outputs.chunk04806))) (.fork 4808 (.fork 4807 (.one 4807 Outputs.chunk04807) (.one 4808 Outputs.chunk04808))
    (.one 4809 Outputs.chunk04809)))) (.fork 4816 (.fork 4813 (.fork 4811 (.fork 4810 (.one 4810 Outputs.chunk04810)
    (.one 4811 Outputs.chunk04811)) (.fork 4812 (.one 4812 Outputs.chunk04812) (.one 4813 Outputs.chunk04813)))
    (.fork 4815 (.fork 4814 (.one 4814 Outputs.chunk04814) (.one 4815 Outputs.chunk04815)) (.one 4816
    Outputs.chunk04816))) (.fork 4820 (.fork 4818 (.fork 4817 (.one 4817 Outputs.chunk04817) (.one 4818
    Outputs.chunk04818)) (.fork 4819 (.one 4819 Outputs.chunk04819) (.one 4820 Outputs.chunk04820))) (.fork 4822
    (.fork 4821 (.one 4821 Outputs.chunk04821) (.one 4822 Outputs.chunk04822)) (.one 4823 Outputs.chunk04823)))))
    (.fork 4837 (.fork 4830 (.fork 4827 (.fork 4825 (.fork 4824 (.one 4824 Outputs.chunk04824) (.one 4825
    Outputs.chunk04825)) (.fork 4826 (.one 4826 Outputs.chunk04826) (.one 4827 Outputs.chunk04827))) (.fork 4829
    (.fork 4828 (.one 4828 Outputs.chunk04828) (.one 4829 Outputs.chunk04829)) (.one 4830 Outputs.chunk04830)))
    (.fork 4834 (.fork 4832 (.fork 4831 (.one 4831 Outputs.chunk04831) (.one 4832 Outputs.chunk04832)) (.fork 4833
    (.one 4833 Outputs.chunk04833) (.one 4834 Outputs.chunk04834))) (.fork 4836 (.fork 4835 (.one 4835
    Outputs.chunk04835) (.one 4836 Outputs.chunk04836)) (.one 4837 Outputs.chunk04837)))) (.fork 4844 (.fork 4841
    (.fork 4839 (.fork 4838 (.one 4838 Outputs.chunk04838) (.one 4839 Outputs.chunk04839)) (.fork 4840 (.one 4840
    Outputs.chunk04840) (.one 4841 Outputs.chunk04841))) (.fork 4843 (.fork 4842 (.one 4842 Outputs.chunk04842)
    (.one 4843 Outputs.chunk04843)) (.one 4844 Outputs.chunk04844))) (.fork 4848 (.fork 4846 (.fork 4845 (.one 4845
    Outputs.chunk04845) (.one 4846 Outputs.chunk04846)) (.fork 4847 (.one 4847 Outputs.chunk04847) (.one 4848
    Outputs.chunk04848))) (.fork 4850 (.fork 4849 (.one 4849 Outputs.chunk04849) (.one 4850 Outputs.chunk04850))
    (.one 4851 Outputs.chunk04851)))))) (.fork 4879 (.fork 4865 (.fork 4858 (.fork 4855 (.fork 4853 (.fork 4852
    (.one 4852 Outputs.chunk04852) (.one 4853 Outputs.chunk04853)) (.fork 4854 (.one 4854 Outputs.chunk04854)
    (.one 4855 Outputs.chunk04855))) (.fork 4857 (.fork 4856 (.one 4856 Outputs.chunk04856) (.one 4857
    Outputs.chunk04857)) (.one 4858 Outputs.chunk04858))) (.fork 4862 (.fork 4860 (.fork 4859 (.one 4859
    Outputs.chunk04859) (.one 4860 Outputs.chunk04860)) (.fork 4861 (.one 4861 Outputs.chunk04861) (.one 4862
    Outputs.chunk04862))) (.fork 4864 (.fork 4863 (.one 4863 Outputs.chunk04863) (.one 4864 Outputs.chunk04864))
    (.one 4865 Outputs.chunk04865)))) (.fork 4872 (.fork 4869 (.fork 4867 (.fork 4866 (.one 4866 Outputs.chunk04866)
    (.one 4867 Outputs.chunk04867)) (.fork 4868 (.one 4868 Outputs.chunk04868) (.one 4869 Outputs.chunk04869)))
    (.fork 4871 (.fork 4870 (.one 4870 Outputs.chunk04870) (.one 4871 Outputs.chunk04871)) (.one 4872
    Outputs.chunk04872))) (.fork 4876 (.fork 4874 (.fork 4873 (.one 4873 Outputs.chunk04873) (.one 4874
    Outputs.chunk04874)) (.fork 4875 (.one 4875 Outputs.chunk04875) (.one 4876 Outputs.chunk04876))) (.fork 4878
    (.fork 4877 (.one 4877 Outputs.chunk04877) (.one 4878 Outputs.chunk04878)) (.one 4879 Outputs.chunk04879)))))
    (.fork 4895 (.fork 4887 (.fork 4884 (.fork 4882 (.fork 4880 (.one 4880 Outputs.chunk04880) (.one 4882
    Outputs.chunk04882)) (.fork 4883 (.one 4883 Outputs.chunk04883) (.one 4884 Outputs.chunk04884))) (.fork 4886
    (.fork 4885 (.one 4885 Outputs.chunk04885) (.one 4886 Outputs.chunk04886)) (.one 4887 Outputs.chunk04887)))
    (.fork 4892 (.fork 4889 (.fork 4888 (.one 4888 Outputs.chunk04888) (.one 4889 Outputs.chunk04889)) (.fork 4890
    (.one 4890 Outputs.chunk04890) (.one 4892 Outputs.chunk04892))) (.fork 4894 (.fork 4893 (.one 4893
    Outputs.chunk04893) (.one 4894 Outputs.chunk04894)) (.one 4895 Outputs.chunk04895)))) (.fork 4902 (.fork 4899
    (.fork 4897 (.fork 4896 (.one 4896 Outputs.chunk04896) (.one 4897 Outputs.chunk04897)) (.fork 4898 (.one 4898
    Outputs.chunk04898) (.one 4899 Outputs.chunk04899))) (.fork 4901 (.fork 4900 (.one 4900 Outputs.chunk04900)
    (.one 4901 Outputs.chunk04901)) (.one 4902 Outputs.chunk04902))) (.fork 4905 (.fork 4904 (.fork 4903 (.one 4903
    Outputs.chunk04903) (.one 4904 Outputs.chunk04904)) (.one 4905 Outputs.chunk04905)) (.fork 4907 (.fork 4906
    (.one 4906 Outputs.chunk04906) (.one 4907 Outputs.chunk04907)) (.one 4908 Outputs.chunk04908))))))) (.fork 9732
    (.fork 9649 (.fork 9632 (.fork 4916 (.fork 4913 (.fork 4911 (.fork 4909 (.one 4909 Outputs.chunk04909) (.one 4911
    Outputs.chunk04911)) (.fork 4912 (.one 4912 Outputs.chunk04912) (.one 4913 Outputs.chunk04913))) (.fork 4915
    (.fork 4914 (.one 4914 Outputs.chunk04914) (.one 4915 Outputs.chunk04915)) (.one 4916 Outputs.chunk04916)))
    (.fork 4920 (.fork 4918 (.fork 4917 (.one 4917 Outputs.chunk04917) (.one 4918 Outputs.chunk04918)) (.fork 4919
    (.one 4919 Outputs.chunk04919) (.one 4920 Outputs.chunk04920))) (.fork 9631 (.fork 9630 (.one 9630
    Outputs.chunk09630) (.one 9631 Outputs.chunk09631)) (.one 9632 Outputs.chunk09632)))) (.fork 9641 (.fork 9638
    (.fork 9635 (.fork 9633 (.one 9633 Outputs.chunk09633) (.one 9635 Outputs.chunk09635)) (.fork 9637 (.one 9637
    Outputs.chunk09637) (.one 9638 Outputs.chunk09638))) (.fork 9640 (.fork 9639 (.one 9639 Outputs.chunk09639)
    (.one 9640 Outputs.chunk09640)) (.one 9641 Outputs.chunk09641))) (.fork 9645 (.fork 9643 (.fork 9642 (.one 9642
    Outputs.chunk09642) (.one 9643 Outputs.chunk09643)) (.fork 9644 (.one 9644 Outputs.chunk09644) (.one 9645
    Outputs.chunk09645))) (.fork 9648 (.fork 9647 (.one 9647 Outputs.chunk09647) (.one 9648 Outputs.chunk09648))
    (.one 9649 Outputs.chunk09649))))) (.fork 9718 (.fork 9706 (.fork 9654 (.fork 9652 (.fork 9650 (.one 9650
    Outputs.chunk09650) (.one 9652 Outputs.chunk09652)) (.fork 9653 (.one 9653 Outputs.chunk09653) (.one 9654
    Outputs.chunk09654))) (.fork 9705 (.fork 9655 (.one 9655 Outputs.chunk09655) (.one 9705 Outputs.chunk09705))
    (.one 9706 Outputs.chunk09706))) (.fork 9710 (.fork 9708 (.fork 9707 (.one 9707 Outputs.chunk09707) (.one 9708
    Outputs.chunk09708)) (.fork 9709 (.one 9709 Outputs.chunk09709) (.one 9710 Outputs.chunk09710))) (.fork 9717
    (.fork 9716 (.one 9716 Outputs.chunk09716) (.one 9717 Outputs.chunk09717)) (.one 9718 Outputs.chunk09718))))
    (.fork 9725 (.fork 9722 (.fork 9720 (.fork 9719 (.one 9719 Outputs.chunk09719) (.one 9720 Outputs.chunk09720))
    (.fork 9721 (.one 9721 Outputs.chunk09721) (.one 9722 Outputs.chunk09722))) (.fork 9724 (.fork 9723 (.one 9723
    Outputs.chunk09723) (.one 9724 Outputs.chunk09724)) (.one 9725 Outputs.chunk09725))) (.fork 9729 (.fork 9727
    (.fork 9726 (.one 9726 Outputs.chunk09726) (.one 9727 Outputs.chunk09727)) (.fork 9728 (.one 9728
    Outputs.chunk09728) (.one 9729 Outputs.chunk09729))) (.fork 9731 (.fork 9730 (.one 9730 Outputs.chunk09730)
    (.one 9731 Outputs.chunk09731)) (.one 9732 Outputs.chunk09732)))))) (.fork 9760 (.fork 9746 (.fork 9739
    (.fork 9736 (.fork 9734 (.fork 9733 (.one 9733 Outputs.chunk09733) (.one 9734 Outputs.chunk09734)) (.fork 9735
    (.one 9735 Outputs.chunk09735) (.one 9736 Outputs.chunk09736))) (.fork 9738 (.fork 9737 (.one 9737
    Outputs.chunk09737) (.one 9738 Outputs.chunk09738)) (.one 9739 Outputs.chunk09739))) (.fork 9743 (.fork 9741
    (.fork 9740 (.one 9740 Outputs.chunk09740) (.one 9741 Outputs.chunk09741)) (.fork 9742 (.one 9742
    Outputs.chunk09742) (.one 9743 Outputs.chunk09743))) (.fork 9745 (.fork 9744 (.one 9744 Outputs.chunk09744)
    (.one 9745 Outputs.chunk09745)) (.one 9746 Outputs.chunk09746)))) (.fork 9753 (.fork 9750 (.fork 9748 (.fork 9747
    (.one 9747 Outputs.chunk09747) (.one 9748 Outputs.chunk09748)) (.fork 9749 (.one 9749 Outputs.chunk09749)
    (.one 9750 Outputs.chunk09750))) (.fork 9752 (.fork 9751 (.one 9751 Outputs.chunk09751) (.one 9752
    Outputs.chunk09752)) (.one 9753 Outputs.chunk09753))) (.fork 9757 (.fork 9755 (.fork 9754 (.one 9754
    Outputs.chunk09754) (.one 9755 Outputs.chunk09755)) (.fork 9756 (.one 9756 Outputs.chunk09756) (.one 9757
    Outputs.chunk09757))) (.fork 9759 (.fork 9758 (.one 9758 Outputs.chunk09758) (.one 9759 Outputs.chunk09759))
    (.one 9760 Outputs.chunk09760))))) (.fork 9774 (.fork 9767 (.fork 9764 (.fork 9762 (.fork 9761 (.one 9761
    Outputs.chunk09761) (.one 9762 Outputs.chunk09762)) (.fork 9763 (.one 9763 Outputs.chunk09763) (.one 9764
    Outputs.chunk09764))) (.fork 9766 (.fork 9765 (.one 9765 Outputs.chunk09765) (.one 9766 Outputs.chunk09766))
    (.one 9767 Outputs.chunk09767))) (.fork 9771 (.fork 9769 (.fork 9768 (.one 9768 Outputs.chunk09768) (.one 9769
    Outputs.chunk09769)) (.fork 9770 (.one 9770 Outputs.chunk09770) (.one 9771 Outputs.chunk09771))) (.fork 9773
    (.fork 9772 (.one 9772 Outputs.chunk09772) (.one 9773 Outputs.chunk09773)) (.one 9774 Outputs.chunk09774))))
    (.fork 9781 (.fork 9778 (.fork 9776 (.fork 9775 (.one 9775 Outputs.chunk09775) (.one 9776 Outputs.chunk09776))
    (.fork 9777 (.one 9777 Outputs.chunk09777) (.one 9778 Outputs.chunk09778))) (.fork 9780 (.fork 9779 (.one 9779
    Outputs.chunk09779) (.one 9780 Outputs.chunk09780)) (.one 9781 Outputs.chunk09781))) (.fork 9784 (.fork 9783
    (.fork 9782 (.one 9782 Outputs.chunk09782) (.one 9783 Outputs.chunk09783)) (.one 9784 Outputs.chunk09784))
    (.fork 9786 (.fork 9785 (.one 9785 Outputs.chunk09785) (.one 9786 Outputs.chunk09786)) (.one 9787
    Outputs.chunk09787))))))))
  cstart := ChunkTree.get (.fork 45 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 45 CopyStarts.chunk00045))
    (.fork 88 (.one 88 CopyStarts.chunk00088) (.one 89 CopyStarts.chunk00089)))
  copy := ChunkTree.get (.fork 672 (.fork 423 (.fork 421 (.fork 420 (.one 420 Copies.chunk00420) (.one 421
    Copies.chunk00421)) (.fork 422 (.one 422 Copies.chunk00422) (.one 423 Copies.chunk00423))) (.fork 425 (.fork 424
    (.one 424 Copies.chunk00424) (.one 425 Copies.chunk00425)) (.fork 427 (.one 427 Copies.chunk00427) (.one 672
    Copies.chunk00672)))) (.fork 676 (.fork 674 (.fork 673 (.one 673 Copies.chunk00673) (.one 674 Copies.chunk00674))
    (.fork 675 (.one 675 Copies.chunk00675) (.one 676 Copies.chunk00676))) (.fork 680 (.fork 679 (.one 679
    Copies.chunk00679) (.one 680 Copies.chunk00680)) (.one 683 Copies.chunk00683))))
  label := ChunkTree.get (.one 26 Labels.chunk00026)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 182272 to 182279. -/
theorem rows000 : run test 182272 8 = true := by decide +kernel
/-- Rows 182280 to 182287. -/
theorem rows001 : run test 182280 8 = true := by decide +kernel
/-- Rows 182288 to 182295. -/
theorem rows002 : run test 182288 8 = true := by decide +kernel
/-- Rows 182296 to 182303. -/
theorem rows003 : run test 182296 8 = true := by decide +kernel
/-- Rows 182304 to 182311. -/
theorem rows004 : run test 182304 8 = true := by decide +kernel
/-- Rows 182312 to 182319. -/
theorem rows005 : run test 182312 8 = true := by decide +kernel
/-- Rows 182320 to 182327. -/
theorem rows006 : run test 182320 8 = true := by decide +kernel
/-- Rows 182328 to 182335. -/
theorem rows007 : run test 182328 8 = true := by decide +kernel
/-- Rows 182336 to 182343. -/
theorem rows008 : run test 182336 8 = true := by decide +kernel
/-- Rows 182344 to 182351. -/
theorem rows009 : run test 182344 8 = true := by decide +kernel
/-- Rows 182352 to 182359. -/
theorem rows010 : run test 182352 8 = true := by decide +kernel
/-- Rows 182360 to 182367. -/
theorem rows011 : run test 182360 8 = true := by decide +kernel
/-- Rows 182368 to 182375. -/
theorem rows012 : run test 182368 8 = true := by decide +kernel
/-- Rows 182376 to 182383. -/
theorem rows013 : run test 182376 8 = true := by decide +kernel
/-- Rows 182384 to 182391. -/
theorem rows014 : run test 182384 8 = true := by decide +kernel
/-- Rows 182392 to 182399. -/
theorem rows015 : run test 182392 8 = true := by decide +kernel
/-- Rows 182400 to 182407. -/
theorem rows016 : run test 182400 8 = true := by decide +kernel
/-- Rows 182408 to 182415. -/
theorem rows017 : run test 182408 8 = true := by decide +kernel
/-- Rows 182416 to 182423. -/
theorem rows018 : run test 182416 8 = true := by decide +kernel
/-- Rows 182424 to 182431. -/
theorem rows019 : run test 182424 8 = true := by decide +kernel
/-- Rows 182432 to 182439. -/
theorem rows020 : run test 182432 8 = true := by decide +kernel
/-- Rows 182440 to 182447. -/
theorem rows021 : run test 182440 8 = true := by decide +kernel
/-- Rows 182448 to 182455. -/
theorem rows022 : run test 182448 8 = true := by decide +kernel
/-- Rows 182456 to 182463. -/
theorem rows023 : run test 182456 8 = true := by decide +kernel
/-- Rows 182464 to 182471. -/
theorem rows024 : run test 182464 8 = true := by decide +kernel
/-- Rows 182472 to 182479. -/
theorem rows025 : run test 182472 8 = true := by decide +kernel
/-- Rows 182480 to 182487. -/
theorem rows026 : run test 182480 8 = true := by decide +kernel
/-- Rows 182488 to 182495. -/
theorem rows027 : run test 182488 8 = true := by decide +kernel
/-- Rows 182496 to 182503. -/
theorem rows028 : run test 182496 8 = true := by decide +kernel
/-- Rows 182504 to 182511. -/
theorem rows029 : run test 182504 8 = true := by decide +kernel
/-- Rows 182512 to 182519. -/
theorem rows030 : run test 182512 8 = true := by decide +kernel
/-- Rows 182520 to 182527. -/
theorem rows031 : run test 182520 8 = true := by decide +kernel
/-- Rows 182528 to 182535. -/
theorem rows032 : run test 182528 8 = true := by decide +kernel
/-- Rows 182536 to 182543. -/
theorem rows033 : run test 182536 8 = true := by decide +kernel
/-- Rows 182544 to 182551. -/
theorem rows034 : run test 182544 8 = true := by decide +kernel
/-- Rows 182552 to 182559. -/
theorem rows035 : run test 182552 8 = true := by decide +kernel
/-- Rows 182560 to 182567. -/
theorem rows036 : run test 182560 8 = true := by decide +kernel
/-- Rows 182568 to 182575. -/
theorem rows037 : run test 182568 8 = true := by decide +kernel
/-- Rows 182576 to 182583. -/
theorem rows038 : run test 182576 8 = true := by decide +kernel
/-- Rows 182584 to 182591. -/
theorem rows039 : run test 182584 8 = true := by decide +kernel
/-- Rows 182592 to 182599. -/
theorem rows040 : run test 182592 8 = true := by decide +kernel
/-- Rows 182600 to 182607. -/
theorem rows041 : run test 182600 8 = true := by decide +kernel
/-- Rows 182608 to 182615. -/
theorem rows042 : run test 182608 8 = true := by decide +kernel
/-- Rows 182616 to 182623. -/
theorem rows043 : run test 182616 8 = true := by decide +kernel
/-- Rows 182624 to 182631. -/
theorem rows044 : run test 182624 8 = true := by decide +kernel
/-- Rows 182632 to 182639. -/
theorem rows045 : run test 182632 8 = true := by decide +kernel
/-- Rows 182640 to 182647. -/
theorem rows046 : run test 182640 8 = true := by decide +kernel
/-- Rows 182648 to 182655. -/
theorem rows047 : run test 182648 8 = true := by decide +kernel
/-- Rows 182656 to 182663. -/
theorem rows048 : run test 182656 8 = true := by decide +kernel
/-- Rows 182664 to 182671. -/
theorem rows049 : run test 182664 8 = true := by decide +kernel
/-- Rows 182672 to 182679. -/
theorem rows050 : run test 182672 8 = true := by decide +kernel
/-- Rows 182680 to 182687. -/
theorem rows051 : run test 182680 8 = true := by decide +kernel
/-- Rows 182688 to 182695. -/
theorem rows052 : run test 182688 8 = true := by decide +kernel
/-- Rows 182696 to 182703. -/
theorem rows053 : run test 182696 8 = true := by decide +kernel
/-- Rows 182704 to 182711. -/
theorem rows054 : run test 182704 8 = true := by decide +kernel
/-- Rows 182712 to 182719. -/
theorem rows055 : run test 182712 8 = true := by decide +kernel
/-- Rows 182720 to 182727. -/
theorem rows056 : run test 182720 8 = true := by decide +kernel
/-- Rows 182728 to 182735. -/
theorem rows057 : run test 182728 8 = true := by decide +kernel
/-- Rows 182736 to 182743. -/
theorem rows058 : run test 182736 8 = true := by decide +kernel
/-- Rows 182744 to 182751. -/
theorem rows059 : run test 182744 8 = true := by decide +kernel
/-- Rows 182752 to 182759. -/
theorem rows060 : run test 182752 8 = true := by decide +kernel
/-- Rows 182760 to 182767. -/
theorem rows061 : run test 182760 8 = true := by decide +kernel
/-- Rows 182768 to 182775. -/
theorem rows062 : run test 182768 8 = true := by decide +kernel
/-- Rows 182776 to 182783. -/
theorem rows063 : run test 182776 8 = true := by decide +kernel
/-- Rows 182784 to 182791. -/
theorem rows064 : run test 182784 8 = true := by decide +kernel
/-- Rows 182792 to 182799. -/
theorem rows065 : run test 182792 8 = true := by decide +kernel
/-- Rows 182800 to 182807. -/
theorem rows066 : run test 182800 8 = true := by decide +kernel
/-- Rows 182808 to 182815. -/
theorem rows067 : run test 182808 8 = true := by decide +kernel
/-- Rows 182816 to 182823. -/
theorem rows068 : run test 182816 8 = true := by decide +kernel
/-- Rows 182824 to 182831. -/
theorem rows069 : run test 182824 8 = true := by decide +kernel
/-- Rows 182832 to 182839. -/
theorem rows070 : run test 182832 8 = true := by decide +kernel
/-- Rows 182840 to 182847. -/
theorem rows071 : run test 182840 8 = true := by decide +kernel
/-- Rows 182848 to 182855. -/
theorem rows072 : run test 182848 8 = true := by decide +kernel
/-- Rows 182856 to 182863. -/
theorem rows073 : run test 182856 8 = true := by decide +kernel
/-- Rows 182864 to 182871. -/
theorem rows074 : run test 182864 8 = true := by decide +kernel
/-- Rows 182872 to 182879. -/
theorem rows075 : run test 182872 8 = true := by decide +kernel
/-- Rows 182880 to 182887. -/
theorem rows076 : run test 182880 8 = true := by decide +kernel
/-- Rows 182888 to 182895. -/
theorem rows077 : run test 182888 8 = true := by decide +kernel
/-- Rows 182896 to 182903. -/
theorem rows078 : run test 182896 8 = true := by decide +kernel
/-- Rows 182904 to 182911. -/
theorem rows079 : run test 182904 8 = true := by decide +kernel
/-- Rows 182912 to 182919. -/
theorem rows080 : run test 182912 8 = true := by decide +kernel
/-- Rows 182920 to 182927. -/
theorem rows081 : run test 182920 8 = true := by decide +kernel
/-- Rows 182928 to 182935. -/
theorem rows082 : run test 182928 8 = true := by decide +kernel
/-- Rows 182936 to 182943. -/
theorem rows083 : run test 182936 8 = true := by decide +kernel
/-- Rows 182944 to 182951. -/
theorem rows084 : run test 182944 8 = true := by decide +kernel
/-- Rows 182952 to 182959. -/
theorem rows085 : run test 182952 8 = true := by decide +kernel
/-- Rows 182960 to 182967. -/
theorem rows086 : run test 182960 8 = true := by decide +kernel
/-- Rows 182968 to 182975. -/
theorem rows087 : run test 182968 8 = true := by decide +kernel
/-- Rows 182976 to 182983. -/
theorem rows088 : run test 182976 8 = true := by decide +kernel
/-- Rows 182984 to 182991. -/
theorem rows089 : run test 182984 8 = true := by decide +kernel
/-- Rows 182992 to 182999. -/
theorem rows090 : run test 182992 8 = true := by decide +kernel
/-- Rows 183000 to 183007. -/
theorem rows091 : run test 183000 8 = true := by decide +kernel
/-- Rows 183008 to 183015. -/
theorem rows092 : run test 183008 8 = true := by decide +kernel
/-- Rows 183016 to 183023. -/
theorem rows093 : run test 183016 8 = true := by decide +kernel
/-- Rows 183024 to 183031. -/
theorem rows094 : run test 183024 8 = true := by decide +kernel
/-- Rows 183032 to 183039. -/
theorem rows095 : run test 183032 8 = true := by decide +kernel
/-- Rows 183040 to 183047. -/
theorem rows096 : run test 183040 8 = true := by decide +kernel
/-- Rows 183048 to 183055. -/
theorem rows097 : run test 183048 8 = true := by decide +kernel
/-- Rows 183056 to 183063. -/
theorem rows098 : run test 183056 8 = true := by decide +kernel
/-- Rows 183064 to 183071. -/
theorem rows099 : run test 183064 8 = true := by decide +kernel
/-- Rows 183072 to 183079. -/
theorem rows100 : run test 183072 8 = true := by decide +kernel
/-- Rows 183080 to 183087. -/
theorem rows101 : run test 183080 8 = true := by decide +kernel
/-- Rows 183088 to 183095. -/
theorem rows102 : run test 183088 8 = true := by decide +kernel
/-- Rows 183096 to 183103. -/
theorem rows103 : run test 183096 8 = true := by decide +kernel
/-- Rows 183104 to 183111. -/
theorem rows104 : run test 183104 8 = true := by decide +kernel
/-- Rows 183112 to 183119. -/
theorem rows105 : run test 183112 8 = true := by decide +kernel
/-- Rows 183120 to 183127. -/
theorem rows106 : run test 183120 8 = true := by decide +kernel
/-- Rows 183128 to 183135. -/
theorem rows107 : run test 183128 8 = true := by decide +kernel
/-- Rows 183136 to 183143. -/
theorem rows108 : run test 183136 8 = true := by decide +kernel
/-- Rows 183144 to 183151. -/
theorem rows109 : run test 183144 8 = true := by decide +kernel
/-- Rows 183152 to 183159. -/
theorem rows110 : run test 183152 8 = true := by decide +kernel
/-- Rows 183160 to 183167. -/
theorem rows111 : run test 183160 8 = true := by decide +kernel
/-- Rows 183168 to 183175. -/
theorem rows112 : run test 183168 8 = true := by decide +kernel
/-- Rows 183176 to 183183. -/
theorem rows113 : run test 183176 8 = true := by decide +kernel
/-- Rows 183184 to 183191. -/
theorem rows114 : run test 183184 8 = true := by decide +kernel
/-- Rows 183192 to 183199. -/
theorem rows115 : run test 183192 8 = true := by decide +kernel
/-- Rows 183200 to 183207. -/
theorem rows116 : run test 183200 8 = true := by decide +kernel
/-- Rows 183208 to 183215. -/
theorem rows117 : run test 183208 8 = true := by decide +kernel
/-- Rows 183216 to 183223. -/
theorem rows118 : run test 183216 8 = true := by decide +kernel
/-- Rows 183224 to 183231. -/
theorem rows119 : run test 183224 8 = true := by decide +kernel
/-- Rows 183232 to 183239. -/
theorem rows120 : run test 183232 8 = true := by decide +kernel
/-- Rows 183240 to 183247. -/
theorem rows121 : run test 183240 8 = true := by decide +kernel
/-- Rows 183248 to 183255. -/
theorem rows122 : run test 183248 8 = true := by decide +kernel
/-- Rows 183256 to 183263. -/
theorem rows123 : run test 183256 8 = true := by decide +kernel
/-- Rows 183264 to 183271. -/
theorem rows124 : run test 183264 8 = true := by decide +kernel
/-- Rows 183272 to 183279. -/
theorem rows125 : run test 183272 8 = true := by decide +kernel
/-- Rows 183280 to 183287. -/
theorem rows126 : run test 183280 8 = true := by decide +kernel
/-- Rows 183288 to 183295. -/
theorem rows127 : run test 183288 8 = true := by decide +kernel

/-- Rows 182272 to 182399 pass. -/
theorem upto0016 : Upto test 182272 128 :=
  Upto.nil (p := test) (a := 182272) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 182272 to 182527 pass. -/
theorem upto0032 : Upto test 182272 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 182272 to 182655 pass. -/
theorem upto0048 : Upto test 182272 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 182272 to 182783 pass. -/
theorem upto0064 : Upto test 182272 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 182272 to 182911 pass. -/
theorem upto0080 : Upto test 182272 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 182272 to 183039 pass. -/
theorem upto0096 : Upto test 182272 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 182272 to 183167 pass. -/
theorem upto0112 : Upto test 182272 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 182272 to 183295 pass. -/
theorem rows : Upto test 182272 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part178
