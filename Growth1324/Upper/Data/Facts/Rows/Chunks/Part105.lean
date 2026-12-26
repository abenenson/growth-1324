import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075

/-! Rows 107520 to 108543 of the row test, window 105 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part105` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part105
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[320,321,416,417,418,419,420,421,422,423],[105],[40,52,53],[3778,3779,
    3791,3792,3793,3794,3795,3796,3797,3798,3799,5749,5761,5764,5765,5766,5767,5768,5769,5770,5771,5772,5773,5774,
    5775,5776,5777,5778,5779,5780,5781,5783,5784,5785,5786,5787,5788,5789,5790,5791,5792,5793,5794,5795,5796,5797,
    5798,5799,5800,5801,5802,5803,5804,5805,5806,5807,5808,5809,5810,5811,5812,5813,5814,5815,5816,5817,5818,5819,
    5820,5821,5822,5823,5824,5825,5826,5827,5828,5829,5830,5831,5832,5833,5834,5835,5836,5837,5838,5839,5840,5841,
    5842,5843,5844,5845,5846,5847,5848,5849,5850,5851,5852,5853,5854,5855,5856,5857,5858,5859,5860,5861,5862,5863,
    5864,5865,5866,5867,5868,5869,5870,5871,5872,5873,5874,5875,5876,5877,5878,5879,5880,5881,5882,5883,5884,5885,
    5886,5887,5888,5889,5890,5891,5892,5893,5894,5895],[40,52,53],[367,368,369,494,495,496,497,498,499,500,501,502],
    [12],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 418 (.fork 416 (.fork 321 (.fork 320 (.one 320 Edges.chunk00320) (.one 321
    Edges.chunk00321)) (.one 416 Edges.chunk00416)) (.fork 417 (.one 417 Edges.chunk00417) (.one 418
    Edges.chunk00418))) (.fork 421 (.fork 420 (.fork 419 (.one 419 Edges.chunk00419) (.one 420 Edges.chunk00420))
    (.one 421 Edges.chunk00421)) (.fork 422 (.one 422 Edges.chunk00422) (.one 423 Edges.chunk00423))))
  gauge := ChunkTree.get (.one 105 Gauges.chunk00105)
  start := ChunkTree.get (.fork 52 (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 52 OutputStarts.chunk00052))
    (.one 53 OutputStarts.chunk00053))
  out := ChunkTree.get (.fork 5823 (.fork 5787 (.fork 5768 (.fork 3797 (.fork 3793 (.fork 3791 (.fork 3779
    (.fork 3778 (.one 3778 Outputs.chunk03778) (.one 3779 Outputs.chunk03779)) (.one 3791 Outputs.chunk03791))
    (.fork 3792 (.one 3792 Outputs.chunk03792) (.one 3793 Outputs.chunk03793))) (.fork 3795 (.fork 3794 (.one 3794
    Outputs.chunk03794) (.one 3795 Outputs.chunk03795)) (.fork 3796 (.one 3796 Outputs.chunk03796) (.one 3797
    Outputs.chunk03797)))) (.fork 5764 (.fork 5749 (.fork 3799 (.fork 3798 (.one 3798 Outputs.chunk03798) (.one 3799
    Outputs.chunk03799)) (.one 5749 Outputs.chunk05749)) (.fork 5761 (.one 5761 Outputs.chunk05761) (.one 5764
    Outputs.chunk05764))) (.fork 5766 (.fork 5765 (.one 5765 Outputs.chunk05765) (.one 5766 Outputs.chunk05766))
    (.fork 5767 (.one 5767 Outputs.chunk05767) (.one 5768 Outputs.chunk05768))))) (.fork 5777 (.fork 5773 (.fork 5771
    (.fork 5770 (.fork 5769 (.one 5769 Outputs.chunk05769) (.one 5770 Outputs.chunk05770)) (.one 5771
    Outputs.chunk05771)) (.fork 5772 (.one 5772 Outputs.chunk05772) (.one 5773 Outputs.chunk05773))) (.fork 5775
    (.fork 5774 (.one 5774 Outputs.chunk05774) (.one 5775 Outputs.chunk05775)) (.fork 5776 (.one 5776
    Outputs.chunk05776) (.one 5777 Outputs.chunk05777)))) (.fork 5783 (.fork 5780 (.fork 5779 (.fork 5778 (.one 5778
    Outputs.chunk05778) (.one 5779 Outputs.chunk05779)) (.one 5780 Outputs.chunk05780)) (.fork 5781 (.one 5781
    Outputs.chunk05781) (.one 5783 Outputs.chunk05783))) (.fork 5785 (.fork 5784 (.one 5784 Outputs.chunk05784)
    (.one 5785 Outputs.chunk05785)) (.fork 5786 (.one 5786 Outputs.chunk05786) (.one 5787 Outputs.chunk05787))))))
    (.fork 5805 (.fork 5796 (.fork 5792 (.fork 5790 (.fork 5789 (.fork 5788 (.one 5788 Outputs.chunk05788) (.one 5789
    Outputs.chunk05789)) (.one 5790 Outputs.chunk05790)) (.fork 5791 (.one 5791 Outputs.chunk05791) (.one 5792
    Outputs.chunk05792))) (.fork 5794 (.fork 5793 (.one 5793 Outputs.chunk05793) (.one 5794 Outputs.chunk05794))
    (.fork 5795 (.one 5795 Outputs.chunk05795) (.one 5796 Outputs.chunk05796)))) (.fork 5801 (.fork 5799 (.fork 5798
    (.fork 5797 (.one 5797 Outputs.chunk05797) (.one 5798 Outputs.chunk05798)) (.one 5799 Outputs.chunk05799))
    (.fork 5800 (.one 5800 Outputs.chunk05800) (.one 5801 Outputs.chunk05801))) (.fork 5803 (.fork 5802 (.one 5802
    Outputs.chunk05802) (.one 5803 Outputs.chunk05803)) (.fork 5804 (.one 5804 Outputs.chunk05804) (.one 5805
    Outputs.chunk05805))))) (.fork 5814 (.fork 5810 (.fork 5808 (.fork 5807 (.fork 5806 (.one 5806
    Outputs.chunk05806) (.one 5807 Outputs.chunk05807)) (.one 5808 Outputs.chunk05808)) (.fork 5809 (.one 5809
    Outputs.chunk05809) (.one 5810 Outputs.chunk05810))) (.fork 5812 (.fork 5811 (.one 5811 Outputs.chunk05811)
    (.one 5812 Outputs.chunk05812)) (.fork 5813 (.one 5813 Outputs.chunk05813) (.one 5814 Outputs.chunk05814))))
    (.fork 5819 (.fork 5817 (.fork 5816 (.fork 5815 (.one 5815 Outputs.chunk05815) (.one 5816 Outputs.chunk05816))
    (.one 5817 Outputs.chunk05817)) (.fork 5818 (.one 5818 Outputs.chunk05818) (.one 5819 Outputs.chunk05819)))
    (.fork 5821 (.fork 5820 (.one 5820 Outputs.chunk05820) (.one 5821 Outputs.chunk05821)) (.fork 5822 (.one 5822
    Outputs.chunk05822) (.one 5823 Outputs.chunk05823))))))) (.fork 5859 (.fork 5841 (.fork 5832 (.fork 5828
    (.fork 5826 (.fork 5825 (.fork 5824 (.one 5824 Outputs.chunk05824) (.one 5825 Outputs.chunk05825)) (.one 5826
    Outputs.chunk05826)) (.fork 5827 (.one 5827 Outputs.chunk05827) (.one 5828 Outputs.chunk05828))) (.fork 5830
    (.fork 5829 (.one 5829 Outputs.chunk05829) (.one 5830 Outputs.chunk05830)) (.fork 5831 (.one 5831
    Outputs.chunk05831) (.one 5832 Outputs.chunk05832)))) (.fork 5837 (.fork 5835 (.fork 5834 (.fork 5833 (.one 5833
    Outputs.chunk05833) (.one 5834 Outputs.chunk05834)) (.one 5835 Outputs.chunk05835)) (.fork 5836 (.one 5836
    Outputs.chunk05836) (.one 5837 Outputs.chunk05837))) (.fork 5839 (.fork 5838 (.one 5838 Outputs.chunk05838)
    (.one 5839 Outputs.chunk05839)) (.fork 5840 (.one 5840 Outputs.chunk05840) (.one 5841 Outputs.chunk05841)))))
    (.fork 5850 (.fork 5846 (.fork 5844 (.fork 5843 (.fork 5842 (.one 5842 Outputs.chunk05842) (.one 5843
    Outputs.chunk05843)) (.one 5844 Outputs.chunk05844)) (.fork 5845 (.one 5845 Outputs.chunk05845) (.one 5846
    Outputs.chunk05846))) (.fork 5848 (.fork 5847 (.one 5847 Outputs.chunk05847) (.one 5848 Outputs.chunk05848))
    (.fork 5849 (.one 5849 Outputs.chunk05849) (.one 5850 Outputs.chunk05850)))) (.fork 5855 (.fork 5853 (.fork 5852
    (.fork 5851 (.one 5851 Outputs.chunk05851) (.one 5852 Outputs.chunk05852)) (.one 5853 Outputs.chunk05853))
    (.fork 5854 (.one 5854 Outputs.chunk05854) (.one 5855 Outputs.chunk05855))) (.fork 5857 (.fork 5856 (.one 5856
    Outputs.chunk05856) (.one 5857 Outputs.chunk05857)) (.fork 5858 (.one 5858 Outputs.chunk05858) (.one 5859
    Outputs.chunk05859)))))) (.fork 5877 (.fork 5868 (.fork 5864 (.fork 5862 (.fork 5861 (.fork 5860 (.one 5860
    Outputs.chunk05860) (.one 5861 Outputs.chunk05861)) (.one 5862 Outputs.chunk05862)) (.fork 5863 (.one 5863
    Outputs.chunk05863) (.one 5864 Outputs.chunk05864))) (.fork 5866 (.fork 5865 (.one 5865 Outputs.chunk05865)
    (.one 5866 Outputs.chunk05866)) (.fork 5867 (.one 5867 Outputs.chunk05867) (.one 5868 Outputs.chunk05868))))
    (.fork 5873 (.fork 5871 (.fork 5870 (.fork 5869 (.one 5869 Outputs.chunk05869) (.one 5870 Outputs.chunk05870))
    (.one 5871 Outputs.chunk05871)) (.fork 5872 (.one 5872 Outputs.chunk05872) (.one 5873 Outputs.chunk05873)))
    (.fork 5875 (.fork 5874 (.one 5874 Outputs.chunk05874) (.one 5875 Outputs.chunk05875)) (.fork 5876 (.one 5876
    Outputs.chunk05876) (.one 5877 Outputs.chunk05877))))) (.fork 5886 (.fork 5882 (.fork 5880 (.fork 5879
    (.fork 5878 (.one 5878 Outputs.chunk05878) (.one 5879 Outputs.chunk05879)) (.one 5880 Outputs.chunk05880))
    (.fork 5881 (.one 5881 Outputs.chunk05881) (.one 5882 Outputs.chunk05882))) (.fork 5884 (.fork 5883 (.one 5883
    Outputs.chunk05883) (.one 5884 Outputs.chunk05884)) (.fork 5885 (.one 5885 Outputs.chunk05885) (.one 5886
    Outputs.chunk05886)))) (.fork 5891 (.fork 5889 (.fork 5888 (.fork 5887 (.one 5887 Outputs.chunk05887) (.one 5888
    Outputs.chunk05888)) (.one 5889 Outputs.chunk05889)) (.fork 5890 (.one 5890 Outputs.chunk05890) (.one 5891
    Outputs.chunk05891))) (.fork 5893 (.fork 5892 (.one 5892 Outputs.chunk05892) (.one 5893 Outputs.chunk05893))
    (.fork 5894 (.one 5894 Outputs.chunk05894) (.one 5895 Outputs.chunk05895))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 52 CopyStarts.chunk00052))
    (.one 53 CopyStarts.chunk00053))
  copy := ChunkTree.get (.fork 496 (.fork 369 (.fork 368 (.fork 367 (.one 367 Copies.chunk00367) (.one 368
    Copies.chunk00368)) (.one 369 Copies.chunk00369)) (.fork 495 (.fork 494 (.one 494 Copies.chunk00494) (.one 495
    Copies.chunk00495)) (.one 496 Copies.chunk00496))) (.fork 499 (.fork 498 (.fork 497 (.one 497 Copies.chunk00497)
    (.one 498 Copies.chunk00498)) (.one 499 Copies.chunk00499)) (.fork 501 (.fork 500 (.one 500 Copies.chunk00500)
    (.one 501 Copies.chunk00501)) (.one 502 Copies.chunk00502))))
  label := ChunkTree.get (.one 12 Labels.chunk00012)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 107520 to 107527. -/
theorem rows000 : run test 107520 8 = true := by decide +kernel
/-- Rows 107528 to 107535. -/
theorem rows001 : run test 107528 8 = true := by decide +kernel
/-- Rows 107536 to 107543. -/
theorem rows002 : run test 107536 8 = true := by decide +kernel
/-- Rows 107544 to 107551. -/
theorem rows003 : run test 107544 8 = true := by decide +kernel
/-- Rows 107552 to 107559. -/
theorem rows004 : run test 107552 8 = true := by decide +kernel
/-- Rows 107560 to 107567. -/
theorem rows005 : run test 107560 8 = true := by decide +kernel
/-- Rows 107568 to 107575. -/
theorem rows006 : run test 107568 8 = true := by decide +kernel
/-- Rows 107576 to 107583. -/
theorem rows007 : run test 107576 8 = true := by decide +kernel
/-- Rows 107584 to 107591. -/
theorem rows008 : run test 107584 8 = true := by decide +kernel
/-- Rows 107592 to 107599. -/
theorem rows009 : run test 107592 8 = true := by decide +kernel
/-- Rows 107600 to 107607. -/
theorem rows010 : run test 107600 8 = true := by decide +kernel
/-- Rows 107608 to 107615. -/
theorem rows011 : run test 107608 8 = true := by decide +kernel
/-- Rows 107616 to 107623. -/
theorem rows012 : run test 107616 8 = true := by decide +kernel
/-- Rows 107624 to 107631. -/
theorem rows013 : run test 107624 8 = true := by decide +kernel
/-- Rows 107632 to 107639. -/
theorem rows014 : run test 107632 8 = true := by decide +kernel
/-- Rows 107640 to 107647. -/
theorem rows015 : run test 107640 8 = true := by decide +kernel
/-- Rows 107648 to 107655. -/
theorem rows016 : run test 107648 8 = true := by decide +kernel
/-- Rows 107656 to 107663. -/
theorem rows017 : run test 107656 8 = true := by decide +kernel
/-- Rows 107664 to 107671. -/
theorem rows018 : run test 107664 8 = true := by decide +kernel
/-- Rows 107672 to 107679. -/
theorem rows019 : run test 107672 8 = true := by decide +kernel
/-- Rows 107680 to 107687. -/
theorem rows020 : run test 107680 8 = true := by decide +kernel
/-- Rows 107688 to 107695. -/
theorem rows021 : run test 107688 8 = true := by decide +kernel
/-- Rows 107696 to 107703. -/
theorem rows022 : run test 107696 8 = true := by decide +kernel
/-- Rows 107704 to 107711. -/
theorem rows023 : run test 107704 8 = true := by decide +kernel
/-- Rows 107712 to 107719. -/
theorem rows024 : run test 107712 8 = true := by decide +kernel
/-- Rows 107720 to 107727. -/
theorem rows025 : run test 107720 8 = true := by decide +kernel
/-- Rows 107728 to 107735. -/
theorem rows026 : run test 107728 8 = true := by decide +kernel
/-- Rows 107736 to 107743. -/
theorem rows027 : run test 107736 8 = true := by decide +kernel
/-- Rows 107744 to 107751. -/
theorem rows028 : run test 107744 8 = true := by decide +kernel
/-- Rows 107752 to 107759. -/
theorem rows029 : run test 107752 8 = true := by decide +kernel
/-- Rows 107760 to 107767. -/
theorem rows030 : run test 107760 8 = true := by decide +kernel
/-- Rows 107768 to 107775. -/
theorem rows031 : run test 107768 8 = true := by decide +kernel
/-- Rows 107776 to 107783. -/
theorem rows032 : run test 107776 8 = true := by decide +kernel
/-- Rows 107784 to 107791. -/
theorem rows033 : run test 107784 8 = true := by decide +kernel
/-- Rows 107792 to 107799. -/
theorem rows034 : run test 107792 8 = true := by decide +kernel
/-- Rows 107800 to 107807. -/
theorem rows035 : run test 107800 8 = true := by decide +kernel
/-- Rows 107808 to 107815. -/
theorem rows036 : run test 107808 8 = true := by decide +kernel
/-- Rows 107816 to 107823. -/
theorem rows037 : run test 107816 8 = true := by decide +kernel
/-- Rows 107824 to 107831. -/
theorem rows038 : run test 107824 8 = true := by decide +kernel
/-- Rows 107832 to 107839. -/
theorem rows039 : run test 107832 8 = true := by decide +kernel
/-- Rows 107840 to 107847. -/
theorem rows040 : run test 107840 8 = true := by decide +kernel
/-- Rows 107848 to 107855. -/
theorem rows041 : run test 107848 8 = true := by decide +kernel
/-- Rows 107856 to 107863. -/
theorem rows042 : run test 107856 8 = true := by decide +kernel
/-- Rows 107864 to 107871. -/
theorem rows043 : run test 107864 8 = true := by decide +kernel
/-- Rows 107872 to 107879. -/
theorem rows044 : run test 107872 8 = true := by decide +kernel
/-- Rows 107880 to 107887. -/
theorem rows045 : run test 107880 8 = true := by decide +kernel
/-- Rows 107888 to 107895. -/
theorem rows046 : run test 107888 8 = true := by decide +kernel
/-- Rows 107896 to 107903. -/
theorem rows047 : run test 107896 8 = true := by decide +kernel
/-- Rows 107904 to 107911. -/
theorem rows048 : run test 107904 8 = true := by decide +kernel
/-- Rows 107912 to 107919. -/
theorem rows049 : run test 107912 8 = true := by decide +kernel
/-- Rows 107920 to 107927. -/
theorem rows050 : run test 107920 8 = true := by decide +kernel
/-- Rows 107928 to 107935. -/
theorem rows051 : run test 107928 8 = true := by decide +kernel
/-- Rows 107936 to 107943. -/
theorem rows052 : run test 107936 8 = true := by decide +kernel
/-- Rows 107944 to 107951. -/
theorem rows053 : run test 107944 8 = true := by decide +kernel
/-- Rows 107952 to 107959. -/
theorem rows054 : run test 107952 8 = true := by decide +kernel
/-- Rows 107960 to 107967. -/
theorem rows055 : run test 107960 8 = true := by decide +kernel
/-- Rows 107968 to 107975. -/
theorem rows056 : run test 107968 8 = true := by decide +kernel
/-- Rows 107976 to 107983. -/
theorem rows057 : run test 107976 8 = true := by decide +kernel
/-- Rows 107984 to 107991. -/
theorem rows058 : run test 107984 8 = true := by decide +kernel
/-- Rows 107992 to 107999. -/
theorem rows059 : run test 107992 8 = true := by decide +kernel
/-- Rows 108000 to 108007. -/
theorem rows060 : run test 108000 8 = true := by decide +kernel
/-- Rows 108008 to 108015. -/
theorem rows061 : run test 108008 8 = true := by decide +kernel
/-- Rows 108016 to 108023. -/
theorem rows062 : run test 108016 8 = true := by decide +kernel
/-- Rows 108024 to 108031. -/
theorem rows063 : run test 108024 8 = true := by decide +kernel
/-- Rows 108032 to 108039. -/
theorem rows064 : run test 108032 8 = true := by decide +kernel
/-- Rows 108040 to 108047. -/
theorem rows065 : run test 108040 8 = true := by decide +kernel
/-- Rows 108048 to 108055. -/
theorem rows066 : run test 108048 8 = true := by decide +kernel
/-- Rows 108056 to 108063. -/
theorem rows067 : run test 108056 8 = true := by decide +kernel
/-- Rows 108064 to 108071. -/
theorem rows068 : run test 108064 8 = true := by decide +kernel
/-- Rows 108072 to 108079. -/
theorem rows069 : run test 108072 8 = true := by decide +kernel
/-- Rows 108080 to 108087. -/
theorem rows070 : run test 108080 8 = true := by decide +kernel
/-- Rows 108088 to 108095. -/
theorem rows071 : run test 108088 8 = true := by decide +kernel
/-- Rows 108096 to 108103. -/
theorem rows072 : run test 108096 8 = true := by decide +kernel
/-- Rows 108104 to 108111. -/
theorem rows073 : run test 108104 8 = true := by decide +kernel
/-- Rows 108112 to 108119. -/
theorem rows074 : run test 108112 8 = true := by decide +kernel
/-- Rows 108120 to 108127. -/
theorem rows075 : run test 108120 8 = true := by decide +kernel
/-- Rows 108128 to 108135. -/
theorem rows076 : run test 108128 8 = true := by decide +kernel
/-- Rows 108136 to 108143. -/
theorem rows077 : run test 108136 8 = true := by decide +kernel
/-- Rows 108144 to 108151. -/
theorem rows078 : run test 108144 8 = true := by decide +kernel
/-- Rows 108152 to 108159. -/
theorem rows079 : run test 108152 8 = true := by decide +kernel
/-- Rows 108160 to 108167. -/
theorem rows080 : run test 108160 8 = true := by decide +kernel
/-- Rows 108168 to 108175. -/
theorem rows081 : run test 108168 8 = true := by decide +kernel
/-- Rows 108176 to 108183. -/
theorem rows082 : run test 108176 8 = true := by decide +kernel
/-- Rows 108184 to 108191. -/
theorem rows083 : run test 108184 8 = true := by decide +kernel
/-- Rows 108192 to 108199. -/
theorem rows084 : run test 108192 8 = true := by decide +kernel
/-- Rows 108200 to 108207. -/
theorem rows085 : run test 108200 8 = true := by decide +kernel
/-- Rows 108208 to 108215. -/
theorem rows086 : run test 108208 8 = true := by decide +kernel
/-- Rows 108216 to 108223. -/
theorem rows087 : run test 108216 8 = true := by decide +kernel
/-- Rows 108224 to 108231. -/
theorem rows088 : run test 108224 8 = true := by decide +kernel
/-- Rows 108232 to 108239. -/
theorem rows089 : run test 108232 8 = true := by decide +kernel
/-- Rows 108240 to 108247. -/
theorem rows090 : run test 108240 8 = true := by decide +kernel
/-- Rows 108248 to 108255. -/
theorem rows091 : run test 108248 8 = true := by decide +kernel
/-- Rows 108256 to 108263. -/
theorem rows092 : run test 108256 8 = true := by decide +kernel
/-- Rows 108264 to 108271. -/
theorem rows093 : run test 108264 8 = true := by decide +kernel
/-- Rows 108272 to 108279. -/
theorem rows094 : run test 108272 8 = true := by decide +kernel
/-- Rows 108280 to 108287. -/
theorem rows095 : run test 108280 8 = true := by decide +kernel
/-- Rows 108288 to 108295. -/
theorem rows096 : run test 108288 8 = true := by decide +kernel
/-- Rows 108296 to 108303. -/
theorem rows097 : run test 108296 8 = true := by decide +kernel
/-- Rows 108304 to 108311. -/
theorem rows098 : run test 108304 8 = true := by decide +kernel
/-- Rows 108312 to 108319. -/
theorem rows099 : run test 108312 8 = true := by decide +kernel
/-- Rows 108320 to 108327. -/
theorem rows100 : run test 108320 8 = true := by decide +kernel
/-- Rows 108328 to 108335. -/
theorem rows101 : run test 108328 8 = true := by decide +kernel
/-- Rows 108336 to 108343. -/
theorem rows102 : run test 108336 8 = true := by decide +kernel
/-- Rows 108344 to 108351. -/
theorem rows103 : run test 108344 8 = true := by decide +kernel
/-- Rows 108352 to 108359. -/
theorem rows104 : run test 108352 8 = true := by decide +kernel
/-- Rows 108360 to 108367. -/
theorem rows105 : run test 108360 8 = true := by decide +kernel
/-- Rows 108368 to 108375. -/
theorem rows106 : run test 108368 8 = true := by decide +kernel
/-- Rows 108376 to 108383. -/
theorem rows107 : run test 108376 8 = true := by decide +kernel
/-- Rows 108384 to 108391. -/
theorem rows108 : run test 108384 8 = true := by decide +kernel
/-- Rows 108392 to 108399. -/
theorem rows109 : run test 108392 8 = true := by decide +kernel
/-- Rows 108400 to 108407. -/
theorem rows110 : run test 108400 8 = true := by decide +kernel
/-- Rows 108408 to 108415. -/
theorem rows111 : run test 108408 8 = true := by decide +kernel
/-- Rows 108416 to 108423. -/
theorem rows112 : run test 108416 8 = true := by decide +kernel
/-- Rows 108424 to 108431. -/
theorem rows113 : run test 108424 8 = true := by decide +kernel
/-- Rows 108432 to 108439. -/
theorem rows114 : run test 108432 8 = true := by decide +kernel
/-- Rows 108440 to 108447. -/
theorem rows115 : run test 108440 8 = true := by decide +kernel
/-- Rows 108448 to 108455. -/
theorem rows116 : run test 108448 8 = true := by decide +kernel
/-- Rows 108456 to 108463. -/
theorem rows117 : run test 108456 8 = true := by decide +kernel
/-- Rows 108464 to 108471. -/
theorem rows118 : run test 108464 8 = true := by decide +kernel
/-- Rows 108472 to 108479. -/
theorem rows119 : run test 108472 8 = true := by decide +kernel
/-- Rows 108480 to 108487. -/
theorem rows120 : run test 108480 8 = true := by decide +kernel
/-- Rows 108488 to 108495. -/
theorem rows121 : run test 108488 8 = true := by decide +kernel
/-- Rows 108496 to 108503. -/
theorem rows122 : run test 108496 8 = true := by decide +kernel
/-- Rows 108504 to 108511. -/
theorem rows123 : run test 108504 8 = true := by decide +kernel
/-- Rows 108512 to 108519. -/
theorem rows124 : run test 108512 8 = true := by decide +kernel
/-- Rows 108520 to 108527. -/
theorem rows125 : run test 108520 8 = true := by decide +kernel
/-- Rows 108528 to 108535. -/
theorem rows126 : run test 108528 8 = true := by decide +kernel
/-- Rows 108536 to 108543. -/
theorem rows127 : run test 108536 8 = true := by decide +kernel

/-- Rows 107520 to 107647 pass. -/
theorem upto0016 : Upto test 107520 128 :=
  Upto.nil (p := test) (a := 107520) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 107520 to 107775 pass. -/
theorem upto0032 : Upto test 107520 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 107520 to 107903 pass. -/
theorem upto0048 : Upto test 107520 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 107520 to 108031 pass. -/
theorem upto0064 : Upto test 107520 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 107520 to 108159 pass. -/
theorem upto0080 : Upto test 107520 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 107520 to 108287 pass. -/
theorem upto0096 : Upto test 107520 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 107520 to 108415 pass. -/
theorem upto0112 : Upto test 107520 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 107520 to 108543 pass. -/
theorem rows : Upto test 107520 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part105
