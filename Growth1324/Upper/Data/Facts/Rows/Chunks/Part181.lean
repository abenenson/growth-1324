import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126

/-! Rows 185344 to 186367 of the row test, window 181 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part181` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part181
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[369,370,384,708,711,712,713,714,715,717,718,719,721,723,724,725,726,
    727],[181],[46,48,88,89,90,91],[5120,5121,5122,5123,5124,5125,5126,5127,5128,5129,5130,5131,5132,5133,5134,5135,
    5136,5137,5138,5139,5140,5141,5142,5143,5252,5253,5254,5255,5256,5257,5258,5259,5261,5262,5263,5264,5265,5266,
    5267,5268,5269,9687,9688,9689,9690,9712,9713,9714,9715,9717,9718,9719,9720,9721,9722,9723,9724,9725,9726,9727,
    9728,9729,9730,9731,9732,9733,9734,9735,9736,9737,9738,9739,9740,9741,9742,9743,9744,9745,9746,9747,9748,9755,
    9756,9757,9758,9759,9760,9761,9762,9763,9764,9765,9766,9767,9768,9769,9770,9771,9772,9773,9774,9775,9776,9777,
    9778,9779,9780,9781,9782,9783,9784,9785,9786,9787,9793,9794,9795,9796,9797,9798,9799,9800,9801,9804,9805,9806,
    9807,9808,9809,9818,9819,9820,9821,9822,9830,9831,9832,9833,9834,9835,9843,9844,9845,9846,9847,9848,9849,9850,
    9851,9852,9853,9854,9855,9856,9857,9858,9859,9860,9861,9862,9863,9864,9865,9866,9867,9868,9869,9870,9871,9872,
    9873,9874,9875,9876,9877,9878,9879,9880,9881,9882,9883],[48,88,89,90,91],[433,434,680,681,682,683,684,685,686,687,
    688],[27],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 715 (.fork 711 (.fork 384 (.fork 370 (.fork 369 (.one 369 Edges.chunk00369) (.one 370
    Edges.chunk00370)) (.one 384 Edges.chunk00384)) (.fork 708 (.one 708 Edges.chunk00708) (.one 711
    Edges.chunk00711))) (.fork 713 (.fork 712 (.one 712 Edges.chunk00712) (.one 713 Edges.chunk00713)) (.fork 714
    (.one 714 Edges.chunk00714) (.one 715 Edges.chunk00715)))) (.fork 723 (.fork 719 (.fork 718 (.fork 717 (.one 717
    Edges.chunk00717) (.one 718 Edges.chunk00718)) (.one 719 Edges.chunk00719)) (.fork 721 (.one 721
    Edges.chunk00721) (.one 723 Edges.chunk00723))) (.fork 725 (.fork 724 (.one 724 Edges.chunk00724) (.one 725
    Edges.chunk00725)) (.fork 726 (.one 726 Edges.chunk00726) (.one 727 Edges.chunk00727)))))
  gauge := ChunkTree.get (.one 181 Gauges.chunk00181)
  start := ChunkTree.get (.fork 88 (.fork 48 (.fork 46 (.one 46 OutputStarts.chunk00046) (.one 48
    OutputStarts.chunk00048)) (.one 88 OutputStarts.chunk00088)) (.fork 90 (.fork 89 (.one 89
    OutputStarts.chunk00089) (.one 90 OutputStarts.chunk00090)) (.one 91 OutputStarts.chunk00091)))
  out := ChunkTree.get (.fork 9764 (.fork 9712 (.fork 5142 (.fork 5131 (.fork 5125 (.fork 5122 (.fork 5121
    (.fork 5120 (.one 5120 Outputs.chunk05120) (.one 5121 Outputs.chunk05121)) (.one 5122 Outputs.chunk05122))
    (.fork 5124 (.fork 5123 (.one 5123 Outputs.chunk05123) (.one 5124 Outputs.chunk05124)) (.one 5125
    Outputs.chunk05125))) (.fork 5128 (.fork 5127 (.fork 5126 (.one 5126 Outputs.chunk05126) (.one 5127
    Outputs.chunk05127)) (.one 5128 Outputs.chunk05128)) (.fork 5130 (.fork 5129 (.one 5129 Outputs.chunk05129)
    (.one 5130 Outputs.chunk05130)) (.one 5131 Outputs.chunk05131)))) (.fork 5137 (.fork 5134 (.fork 5133 (.fork 5132
    (.one 5132 Outputs.chunk05132) (.one 5133 Outputs.chunk05133)) (.one 5134 Outputs.chunk05134)) (.fork 5136
    (.fork 5135 (.one 5135 Outputs.chunk05135) (.one 5136 Outputs.chunk05136)) (.one 5137 Outputs.chunk05137)))
    (.fork 5140 (.fork 5139 (.fork 5138 (.one 5138 Outputs.chunk05138) (.one 5139 Outputs.chunk05139)) (.one 5140
    Outputs.chunk05140)) (.fork 5141 (.one 5141 Outputs.chunk05141) (.one 5142 Outputs.chunk05142))))) (.fork 5263
    (.fork 5256 (.fork 5253 (.fork 5252 (.fork 5143 (.one 5143 Outputs.chunk05143) (.one 5252 Outputs.chunk05252))
    (.one 5253 Outputs.chunk05253)) (.fork 5255 (.fork 5254 (.one 5254 Outputs.chunk05254) (.one 5255
    Outputs.chunk05255)) (.one 5256 Outputs.chunk05256))) (.fork 5259 (.fork 5258 (.fork 5257 (.one 5257
    Outputs.chunk05257) (.one 5258 Outputs.chunk05258)) (.one 5259 Outputs.chunk05259)) (.fork 5262 (.fork 5261
    (.one 5261 Outputs.chunk05261) (.one 5262 Outputs.chunk05262)) (.one 5263 Outputs.chunk05263)))) (.fork 5269
    (.fork 5266 (.fork 5265 (.fork 5264 (.one 5264 Outputs.chunk05264) (.one 5265 Outputs.chunk05265)) (.one 5266
    Outputs.chunk05266)) (.fork 5268 (.fork 5267 (.one 5267 Outputs.chunk05267) (.one 5268 Outputs.chunk05268))
    (.one 5269 Outputs.chunk05269))) (.fork 9689 (.fork 9688 (.fork 9687 (.one 9687 Outputs.chunk09687) (.one 9688
    Outputs.chunk09688)) (.one 9689 Outputs.chunk09689)) (.fork 9690 (.one 9690 Outputs.chunk09690) (.one 9712
    Outputs.chunk09712)))))) (.fork 9736 (.fork 9725 (.fork 9719 (.fork 9715 (.fork 9714 (.fork 9713 (.one 9713
    Outputs.chunk09713) (.one 9714 Outputs.chunk09714)) (.one 9715 Outputs.chunk09715)) (.fork 9718 (.fork 9717
    (.one 9717 Outputs.chunk09717) (.one 9718 Outputs.chunk09718)) (.one 9719 Outputs.chunk09719))) (.fork 9722
    (.fork 9721 (.fork 9720 (.one 9720 Outputs.chunk09720) (.one 9721 Outputs.chunk09721)) (.one 9722
    Outputs.chunk09722)) (.fork 9724 (.fork 9723 (.one 9723 Outputs.chunk09723) (.one 9724 Outputs.chunk09724))
    (.one 9725 Outputs.chunk09725)))) (.fork 9731 (.fork 9728 (.fork 9727 (.fork 9726 (.one 9726 Outputs.chunk09726)
    (.one 9727 Outputs.chunk09727)) (.one 9728 Outputs.chunk09728)) (.fork 9730 (.fork 9729 (.one 9729
    Outputs.chunk09729) (.one 9730 Outputs.chunk09730)) (.one 9731 Outputs.chunk09731))) (.fork 9734 (.fork 9733
    (.fork 9732 (.one 9732 Outputs.chunk09732) (.one 9733 Outputs.chunk09733)) (.one 9734 Outputs.chunk09734))
    (.fork 9735 (.one 9735 Outputs.chunk09735) (.one 9736 Outputs.chunk09736))))) (.fork 9747 (.fork 9742 (.fork 9739
    (.fork 9738 (.fork 9737 (.one 9737 Outputs.chunk09737) (.one 9738 Outputs.chunk09738)) (.one 9739
    Outputs.chunk09739)) (.fork 9741 (.fork 9740 (.one 9740 Outputs.chunk09740) (.one 9741 Outputs.chunk09741))
    (.one 9742 Outputs.chunk09742))) (.fork 9745 (.fork 9744 (.fork 9743 (.one 9743 Outputs.chunk09743) (.one 9744
    Outputs.chunk09744)) (.one 9745 Outputs.chunk09745)) (.fork 9746 (.one 9746 Outputs.chunk09746) (.one 9747
    Outputs.chunk09747)))) (.fork 9759 (.fork 9756 (.fork 9755 (.fork 9748 (.one 9748 Outputs.chunk09748) (.one 9755
    Outputs.chunk09755)) (.one 9756 Outputs.chunk09756)) (.fork 9758 (.fork 9757 (.one 9757 Outputs.chunk09757)
    (.one 9758 Outputs.chunk09758)) (.one 9759 Outputs.chunk09759))) (.fork 9762 (.fork 9761 (.fork 9760 (.one 9760
    Outputs.chunk09760) (.one 9761 Outputs.chunk09761)) (.one 9762 Outputs.chunk09762)) (.fork 9763 (.one 9763
    Outputs.chunk09763) (.one 9764 Outputs.chunk09764))))))) (.fork 9831 (.fork 9787 (.fork 9776 (.fork 9770
    (.fork 9767 (.fork 9766 (.fork 9765 (.one 9765 Outputs.chunk09765) (.one 9766 Outputs.chunk09766)) (.one 9767
    Outputs.chunk09767)) (.fork 9769 (.fork 9768 (.one 9768 Outputs.chunk09768) (.one 9769 Outputs.chunk09769))
    (.one 9770 Outputs.chunk09770))) (.fork 9773 (.fork 9772 (.fork 9771 (.one 9771 Outputs.chunk09771) (.one 9772
    Outputs.chunk09772)) (.one 9773 Outputs.chunk09773)) (.fork 9775 (.fork 9774 (.one 9774 Outputs.chunk09774)
    (.one 9775 Outputs.chunk09775)) (.one 9776 Outputs.chunk09776)))) (.fork 9782 (.fork 9779 (.fork 9778 (.fork 9777
    (.one 9777 Outputs.chunk09777) (.one 9778 Outputs.chunk09778)) (.one 9779 Outputs.chunk09779)) (.fork 9781
    (.fork 9780 (.one 9780 Outputs.chunk09780) (.one 9781 Outputs.chunk09781)) (.one 9782 Outputs.chunk09782)))
    (.fork 9785 (.fork 9784 (.fork 9783 (.one 9783 Outputs.chunk09783) (.one 9784 Outputs.chunk09784)) (.one 9785
    Outputs.chunk09785)) (.fork 9786 (.one 9786 Outputs.chunk09786) (.one 9787 Outputs.chunk09787))))) (.fork 9805
    (.fork 9798 (.fork 9795 (.fork 9794 (.fork 9793 (.one 9793 Outputs.chunk09793) (.one 9794 Outputs.chunk09794))
    (.one 9795 Outputs.chunk09795)) (.fork 9797 (.fork 9796 (.one 9796 Outputs.chunk09796) (.one 9797
    Outputs.chunk09797)) (.one 9798 Outputs.chunk09798))) (.fork 9801 (.fork 9800 (.fork 9799 (.one 9799
    Outputs.chunk09799) (.one 9800 Outputs.chunk09800)) (.one 9801 Outputs.chunk09801)) (.fork 9804 (.one 9804
    Outputs.chunk09804) (.one 9805 Outputs.chunk09805)))) (.fork 9819 (.fork 9808 (.fork 9807 (.fork 9806 (.one 9806
    Outputs.chunk09806) (.one 9807 Outputs.chunk09807)) (.one 9808 Outputs.chunk09808)) (.fork 9818 (.fork 9809
    (.one 9809 Outputs.chunk09809) (.one 9818 Outputs.chunk09818)) (.one 9819 Outputs.chunk09819))) (.fork 9822
    (.fork 9821 (.fork 9820 (.one 9820 Outputs.chunk09820) (.one 9821 Outputs.chunk09821)) (.one 9822
    Outputs.chunk09822)) (.fork 9830 (.one 9830 Outputs.chunk09830) (.one 9831 Outputs.chunk09831)))))) (.fork 9861
    (.fork 9850 (.fork 9844 (.fork 9834 (.fork 9833 (.fork 9832 (.one 9832 Outputs.chunk09832) (.one 9833
    Outputs.chunk09833)) (.one 9834 Outputs.chunk09834)) (.fork 9843 (.fork 9835 (.one 9835 Outputs.chunk09835)
    (.one 9843 Outputs.chunk09843)) (.one 9844 Outputs.chunk09844))) (.fork 9847 (.fork 9846 (.fork 9845 (.one 9845
    Outputs.chunk09845) (.one 9846 Outputs.chunk09846)) (.one 9847 Outputs.chunk09847)) (.fork 9849 (.fork 9848
    (.one 9848 Outputs.chunk09848) (.one 9849 Outputs.chunk09849)) (.one 9850 Outputs.chunk09850)))) (.fork 9856
    (.fork 9853 (.fork 9852 (.fork 9851 (.one 9851 Outputs.chunk09851) (.one 9852 Outputs.chunk09852)) (.one 9853
    Outputs.chunk09853)) (.fork 9855 (.fork 9854 (.one 9854 Outputs.chunk09854) (.one 9855 Outputs.chunk09855))
    (.one 9856 Outputs.chunk09856))) (.fork 9859 (.fork 9858 (.fork 9857 (.one 9857 Outputs.chunk09857) (.one 9858
    Outputs.chunk09858)) (.one 9859 Outputs.chunk09859)) (.fork 9860 (.one 9860 Outputs.chunk09860) (.one 9861
    Outputs.chunk09861))))) (.fork 9872 (.fork 9867 (.fork 9864 (.fork 9863 (.fork 9862 (.one 9862
    Outputs.chunk09862) (.one 9863 Outputs.chunk09863)) (.one 9864 Outputs.chunk09864)) (.fork 9866 (.fork 9865
    (.one 9865 Outputs.chunk09865) (.one 9866 Outputs.chunk09866)) (.one 9867 Outputs.chunk09867))) (.fork 9870
    (.fork 9869 (.fork 9868 (.one 9868 Outputs.chunk09868) (.one 9869 Outputs.chunk09869)) (.one 9870
    Outputs.chunk09870)) (.fork 9871 (.one 9871 Outputs.chunk09871) (.one 9872 Outputs.chunk09872)))) (.fork 9878
    (.fork 9875 (.fork 9874 (.fork 9873 (.one 9873 Outputs.chunk09873) (.one 9874 Outputs.chunk09874)) (.one 9875
    Outputs.chunk09875)) (.fork 9877 (.fork 9876 (.one 9876 Outputs.chunk09876) (.one 9877 Outputs.chunk09877))
    (.one 9878 Outputs.chunk09878))) (.fork 9881 (.fork 9880 (.fork 9879 (.one 9879 Outputs.chunk09879) (.one 9880
    Outputs.chunk09880)) (.one 9881 Outputs.chunk09881)) (.fork 9882 (.one 9882 Outputs.chunk09882) (.one 9883
    Outputs.chunk09883))))))))
  cstart := ChunkTree.get (.fork 89 (.fork 88 (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 88
    CopyStarts.chunk00088)) (.one 89 CopyStarts.chunk00089)) (.fork 90 (.one 90 CopyStarts.chunk00090) (.one 91
    CopyStarts.chunk00091)))
  copy := ChunkTree.get (.fork 683 (.fork 680 (.fork 434 (.fork 433 (.one 433 Copies.chunk00433) (.one 434
    Copies.chunk00434)) (.one 680 Copies.chunk00680)) (.fork 682 (.fork 681 (.one 681 Copies.chunk00681) (.one 682
    Copies.chunk00682)) (.one 683 Copies.chunk00683))) (.fork 686 (.fork 685 (.fork 684 (.one 684 Copies.chunk00684)
    (.one 685 Copies.chunk00685)) (.one 686 Copies.chunk00686)) (.fork 687 (.one 687 Copies.chunk00687) (.one 688
    Copies.chunk00688))))
  label := ChunkTree.get (.one 27 Labels.chunk00027)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 185344 to 185351. -/
theorem rows000 : run test 185344 8 = true := by decide +kernel
/-- Rows 185352 to 185359. -/
theorem rows001 : run test 185352 8 = true := by decide +kernel
/-- Rows 185360 to 185367. -/
theorem rows002 : run test 185360 8 = true := by decide +kernel
/-- Rows 185368 to 185375. -/
theorem rows003 : run test 185368 8 = true := by decide +kernel
/-- Rows 185376 to 185383. -/
theorem rows004 : run test 185376 8 = true := by decide +kernel
/-- Rows 185384 to 185391. -/
theorem rows005 : run test 185384 8 = true := by decide +kernel
/-- Rows 185392 to 185399. -/
theorem rows006 : run test 185392 8 = true := by decide +kernel
/-- Rows 185400 to 185407. -/
theorem rows007 : run test 185400 8 = true := by decide +kernel
/-- Rows 185408 to 185415. -/
theorem rows008 : run test 185408 8 = true := by decide +kernel
/-- Rows 185416 to 185423. -/
theorem rows009 : run test 185416 8 = true := by decide +kernel
/-- Rows 185424 to 185431. -/
theorem rows010 : run test 185424 8 = true := by decide +kernel
/-- Rows 185432 to 185439. -/
theorem rows011 : run test 185432 8 = true := by decide +kernel
/-- Rows 185440 to 185447. -/
theorem rows012 : run test 185440 8 = true := by decide +kernel
/-- Rows 185448 to 185455. -/
theorem rows013 : run test 185448 8 = true := by decide +kernel
/-- Rows 185456 to 185463. -/
theorem rows014 : run test 185456 8 = true := by decide +kernel
/-- Rows 185464 to 185471. -/
theorem rows015 : run test 185464 8 = true := by decide +kernel
/-- Rows 185472 to 185479. -/
theorem rows016 : run test 185472 8 = true := by decide +kernel
/-- Rows 185480 to 185487. -/
theorem rows017 : run test 185480 8 = true := by decide +kernel
/-- Rows 185488 to 185495. -/
theorem rows018 : run test 185488 8 = true := by decide +kernel
/-- Rows 185496 to 185503. -/
theorem rows019 : run test 185496 8 = true := by decide +kernel
/-- Rows 185504 to 185511. -/
theorem rows020 : run test 185504 8 = true := by decide +kernel
/-- Rows 185512 to 185519. -/
theorem rows021 : run test 185512 8 = true := by decide +kernel
/-- Rows 185520 to 185527. -/
theorem rows022 : run test 185520 8 = true := by decide +kernel
/-- Rows 185528 to 185535. -/
theorem rows023 : run test 185528 8 = true := by decide +kernel
/-- Rows 185536 to 185543. -/
theorem rows024 : run test 185536 8 = true := by decide +kernel
/-- Rows 185544 to 185551. -/
theorem rows025 : run test 185544 8 = true := by decide +kernel
/-- Rows 185552 to 185559. -/
theorem rows026 : run test 185552 8 = true := by decide +kernel
/-- Rows 185560 to 185567. -/
theorem rows027 : run test 185560 8 = true := by decide +kernel
/-- Rows 185568 to 185575. -/
theorem rows028 : run test 185568 8 = true := by decide +kernel
/-- Rows 185576 to 185583. -/
theorem rows029 : run test 185576 8 = true := by decide +kernel
/-- Rows 185584 to 185591. -/
theorem rows030 : run test 185584 8 = true := by decide +kernel
/-- Rows 185592 to 185599. -/
theorem rows031 : run test 185592 8 = true := by decide +kernel
/-- Rows 185600 to 185607. -/
theorem rows032 : run test 185600 8 = true := by decide +kernel
/-- Rows 185608 to 185615. -/
theorem rows033 : run test 185608 8 = true := by decide +kernel
/-- Rows 185616 to 185623. -/
theorem rows034 : run test 185616 8 = true := by decide +kernel
/-- Rows 185624 to 185631. -/
theorem rows035 : run test 185624 8 = true := by decide +kernel
/-- Rows 185632 to 185639. -/
theorem rows036 : run test 185632 8 = true := by decide +kernel
/-- Rows 185640 to 185647. -/
theorem rows037 : run test 185640 8 = true := by decide +kernel
/-- Rows 185648 to 185655. -/
theorem rows038 : run test 185648 8 = true := by decide +kernel
/-- Rows 185656 to 185663. -/
theorem rows039 : run test 185656 8 = true := by decide +kernel
/-- Rows 185664 to 185671. -/
theorem rows040 : run test 185664 8 = true := by decide +kernel
/-- Rows 185672 to 185679. -/
theorem rows041 : run test 185672 8 = true := by decide +kernel
/-- Rows 185680 to 185687. -/
theorem rows042 : run test 185680 8 = true := by decide +kernel
/-- Rows 185688 to 185695. -/
theorem rows043 : run test 185688 8 = true := by decide +kernel
/-- Rows 185696 to 185703. -/
theorem rows044 : run test 185696 8 = true := by decide +kernel
/-- Rows 185704 to 185711. -/
theorem rows045 : run test 185704 8 = true := by decide +kernel
/-- Rows 185712 to 185719. -/
theorem rows046 : run test 185712 8 = true := by decide +kernel
/-- Rows 185720 to 185727. -/
theorem rows047 : run test 185720 8 = true := by decide +kernel
/-- Rows 185728 to 185735. -/
theorem rows048 : run test 185728 8 = true := by decide +kernel
/-- Rows 185736 to 185743. -/
theorem rows049 : run test 185736 8 = true := by decide +kernel
/-- Rows 185744 to 185751. -/
theorem rows050 : run test 185744 8 = true := by decide +kernel
/-- Rows 185752 to 185759. -/
theorem rows051 : run test 185752 8 = true := by decide +kernel
/-- Rows 185760 to 185767. -/
theorem rows052 : run test 185760 8 = true := by decide +kernel
/-- Rows 185768 to 185775. -/
theorem rows053 : run test 185768 8 = true := by decide +kernel
/-- Rows 185776 to 185783. -/
theorem rows054 : run test 185776 8 = true := by decide +kernel
/-- Rows 185784 to 185791. -/
theorem rows055 : run test 185784 8 = true := by decide +kernel
/-- Rows 185792 to 185799. -/
theorem rows056 : run test 185792 8 = true := by decide +kernel
/-- Rows 185800 to 185807. -/
theorem rows057 : run test 185800 8 = true := by decide +kernel
/-- Rows 185808 to 185815. -/
theorem rows058 : run test 185808 8 = true := by decide +kernel
/-- Rows 185816 to 185823. -/
theorem rows059 : run test 185816 8 = true := by decide +kernel
/-- Rows 185824 to 185831. -/
theorem rows060 : run test 185824 8 = true := by decide +kernel
/-- Rows 185832 to 185839. -/
theorem rows061 : run test 185832 8 = true := by decide +kernel
/-- Rows 185840 to 185847. -/
theorem rows062 : run test 185840 8 = true := by decide +kernel
/-- Rows 185848 to 185855. -/
theorem rows063 : run test 185848 8 = true := by decide +kernel
/-- Rows 185856 to 185863. -/
theorem rows064 : run test 185856 8 = true := by decide +kernel
/-- Rows 185864 to 185871. -/
theorem rows065 : run test 185864 8 = true := by decide +kernel
/-- Rows 185872 to 185879. -/
theorem rows066 : run test 185872 8 = true := by decide +kernel
/-- Rows 185880 to 185887. -/
theorem rows067 : run test 185880 8 = true := by decide +kernel
/-- Rows 185888 to 185895. -/
theorem rows068 : run test 185888 8 = true := by decide +kernel
/-- Rows 185896 to 185903. -/
theorem rows069 : run test 185896 8 = true := by decide +kernel
/-- Rows 185904 to 185911. -/
theorem rows070 : run test 185904 8 = true := by decide +kernel
/-- Rows 185912 to 185919. -/
theorem rows071 : run test 185912 8 = true := by decide +kernel
/-- Rows 185920 to 185927. -/
theorem rows072 : run test 185920 8 = true := by decide +kernel
/-- Rows 185928 to 185935. -/
theorem rows073 : run test 185928 8 = true := by decide +kernel
/-- Rows 185936 to 185943. -/
theorem rows074 : run test 185936 8 = true := by decide +kernel
/-- Rows 185944 to 185951. -/
theorem rows075 : run test 185944 8 = true := by decide +kernel
/-- Rows 185952 to 185959. -/
theorem rows076 : run test 185952 8 = true := by decide +kernel
/-- Rows 185960 to 185967. -/
theorem rows077 : run test 185960 8 = true := by decide +kernel
/-- Rows 185968 to 185975. -/
theorem rows078 : run test 185968 8 = true := by decide +kernel
/-- Rows 185976 to 185983. -/
theorem rows079 : run test 185976 8 = true := by decide +kernel
/-- Rows 185984 to 185991. -/
theorem rows080 : run test 185984 8 = true := by decide +kernel
/-- Rows 185992 to 185999. -/
theorem rows081 : run test 185992 8 = true := by decide +kernel
/-- Rows 186000 to 186007. -/
theorem rows082 : run test 186000 8 = true := by decide +kernel
/-- Rows 186008 to 186015. -/
theorem rows083 : run test 186008 8 = true := by decide +kernel
/-- Rows 186016 to 186023. -/
theorem rows084 : run test 186016 8 = true := by decide +kernel
/-- Rows 186024 to 186031. -/
theorem rows085 : run test 186024 8 = true := by decide +kernel
/-- Rows 186032 to 186039. -/
theorem rows086 : run test 186032 8 = true := by decide +kernel
/-- Rows 186040 to 186047. -/
theorem rows087 : run test 186040 8 = true := by decide +kernel
/-- Rows 186048 to 186055. -/
theorem rows088 : run test 186048 8 = true := by decide +kernel
/-- Rows 186056 to 186063. -/
theorem rows089 : run test 186056 8 = true := by decide +kernel
/-- Rows 186064 to 186071. -/
theorem rows090 : run test 186064 8 = true := by decide +kernel
/-- Rows 186072 to 186079. -/
theorem rows091 : run test 186072 8 = true := by decide +kernel
/-- Rows 186080 to 186087. -/
theorem rows092 : run test 186080 8 = true := by decide +kernel
/-- Rows 186088 to 186095. -/
theorem rows093 : run test 186088 8 = true := by decide +kernel
/-- Rows 186096 to 186103. -/
theorem rows094 : run test 186096 8 = true := by decide +kernel
/-- Rows 186104 to 186111. -/
theorem rows095 : run test 186104 8 = true := by decide +kernel
/-- Rows 186112 to 186119. -/
theorem rows096 : run test 186112 8 = true := by decide +kernel
/-- Rows 186120 to 186127. -/
theorem rows097 : run test 186120 8 = true := by decide +kernel
/-- Rows 186128 to 186135. -/
theorem rows098 : run test 186128 8 = true := by decide +kernel
/-- Rows 186136 to 186143. -/
theorem rows099 : run test 186136 8 = true := by decide +kernel
/-- Rows 186144 to 186151. -/
theorem rows100 : run test 186144 8 = true := by decide +kernel
/-- Rows 186152 to 186159. -/
theorem rows101 : run test 186152 8 = true := by decide +kernel
/-- Rows 186160 to 186167. -/
theorem rows102 : run test 186160 8 = true := by decide +kernel
/-- Rows 186168 to 186175. -/
theorem rows103 : run test 186168 8 = true := by decide +kernel
/-- Rows 186176 to 186183. -/
theorem rows104 : run test 186176 8 = true := by decide +kernel
/-- Rows 186184 to 186191. -/
theorem rows105 : run test 186184 8 = true := by decide +kernel
/-- Rows 186192 to 186199. -/
theorem rows106 : run test 186192 8 = true := by decide +kernel
/-- Rows 186200 to 186207. -/
theorem rows107 : run test 186200 8 = true := by decide +kernel
/-- Rows 186208 to 186215. -/
theorem rows108 : run test 186208 8 = true := by decide +kernel
/-- Rows 186216 to 186223. -/
theorem rows109 : run test 186216 8 = true := by decide +kernel
/-- Rows 186224 to 186231. -/
theorem rows110 : run test 186224 8 = true := by decide +kernel
/-- Rows 186232 to 186239. -/
theorem rows111 : run test 186232 8 = true := by decide +kernel
/-- Rows 186240 to 186247. -/
theorem rows112 : run test 186240 8 = true := by decide +kernel
/-- Rows 186248 to 186255. -/
theorem rows113 : run test 186248 8 = true := by decide +kernel
/-- Rows 186256 to 186263. -/
theorem rows114 : run test 186256 8 = true := by decide +kernel
/-- Rows 186264 to 186271. -/
theorem rows115 : run test 186264 8 = true := by decide +kernel
/-- Rows 186272 to 186279. -/
theorem rows116 : run test 186272 8 = true := by decide +kernel
/-- Rows 186280 to 186287. -/
theorem rows117 : run test 186280 8 = true := by decide +kernel
/-- Rows 186288 to 186295. -/
theorem rows118 : run test 186288 8 = true := by decide +kernel
/-- Rows 186296 to 186303. -/
theorem rows119 : run test 186296 8 = true := by decide +kernel
/-- Rows 186304 to 186311. -/
theorem rows120 : run test 186304 8 = true := by decide +kernel
/-- Rows 186312 to 186319. -/
theorem rows121 : run test 186312 8 = true := by decide +kernel
/-- Rows 186320 to 186327. -/
theorem rows122 : run test 186320 8 = true := by decide +kernel
/-- Rows 186328 to 186335. -/
theorem rows123 : run test 186328 8 = true := by decide +kernel
/-- Rows 186336 to 186343. -/
theorem rows124 : run test 186336 8 = true := by decide +kernel
/-- Rows 186344 to 186351. -/
theorem rows125 : run test 186344 8 = true := by decide +kernel
/-- Rows 186352 to 186359. -/
theorem rows126 : run test 186352 8 = true := by decide +kernel
/-- Rows 186360 to 186367. -/
theorem rows127 : run test 186360 8 = true := by decide +kernel

/-- Rows 185344 to 185471 pass. -/
theorem upto0016 : Upto test 185344 128 :=
  Upto.nil (p := test) (a := 185344) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 185344 to 185599 pass. -/
theorem upto0032 : Upto test 185344 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 185344 to 185727 pass. -/
theorem upto0048 : Upto test 185344 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 185344 to 185855 pass. -/
theorem upto0064 : Upto test 185344 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 185344 to 185983 pass. -/
theorem upto0080 : Upto test 185344 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 185344 to 186111 pass. -/
theorem upto0096 : Upto test 185344 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 185344 to 186239 pass. -/
theorem upto0112 : Upto test 185344 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 185344 to 186367 pass. -/
theorem rows : Upto test 185344 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part181
