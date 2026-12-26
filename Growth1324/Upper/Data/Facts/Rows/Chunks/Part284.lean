import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part112
import Growth1324.Upper.Data.Rows.Outputs.Part113
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175

/-! Rows 290816 to 291839 of the row test, window 284 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part284` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part284
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[621,623,624,626,627,629,636,637,1126,1127,1128,1135,1136,1137,1138,
    1139],[284],[77,78,79,140,141,142],[8734,8735,8736,8737,8738,8739,8740,8741,8742,8743,8744,8745,8746,8747,8748,
    8749,8750,8751,8752,8753,8754,8755,8756,8757,8758,8759,8760,8767,8768,8769,8770,8771,8772,8773,8774,8775,8776,
    8777,8778,8779,8780,8781,8782,8783,8784,8785,8786,8787,8788,8789,8790,8791,8792,8793,8794,8795,8796,8797,8798,
    8799,8800,8801,8802,8803,8804,8805,8806,8807,8813,8814,8815,8816,8817,8818,8819,8820,8821,8822,8823,8824,8825,
    8826,8827,8828,8829,8830,8831,8832,8833,8834,8835,8836,8837,8838,8839,8840,8841,8842,8843,8844,8845,8852,8853,
    8854,8855,8856,8857,8858,8859,8860,8861,8862,8863,8864,8906,8907,8908,8909,8910,8911,8912,8913,8914,8915,8916,
    8917,8918,8919,8920,8921,8922,8923,13561,13562,13563,13564,13565,13566,13567,13568,13569,13570,13571,13572,13573,
    13574,13575,13576,13577,13578,13579,13580,13581,13587,13588,13589,13645,13646,13647,13648,13649,13650,13651,13652,
    13653,13654,13655,13656,13657,13658,13659,13660,13661,13662,13663,13664,13665,13666,13667,13668,13669,13670,13671,
    13672],[77,78,79,140,141,142],[598,599,600,601,602,603,604,605,606,929,930,931,938],[55,56],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 637 (.fork 626 (.fork 623 (.fork 621 (.one 621 Edges.chunk00621) (.one 623
    Edges.chunk00623)) (.fork 624 (.one 624 Edges.chunk00624) (.one 626 Edges.chunk00626))) (.fork 629 (.fork 627
    (.one 627 Edges.chunk00627) (.one 629 Edges.chunk00629)) (.fork 636 (.one 636 Edges.chunk00636) (.one 637
    Edges.chunk00637)))) (.fork 1135 (.fork 1127 (.fork 1126 (.one 1126 Edges.chunk01126) (.one 1127
    Edges.chunk01127)) (.fork 1128 (.one 1128 Edges.chunk01128) (.one 1135 Edges.chunk01135))) (.fork 1137
    (.fork 1136 (.one 1136 Edges.chunk01136) (.one 1137 Edges.chunk01137)) (.fork 1138 (.one 1138 Edges.chunk01138)
    (.one 1139 Edges.chunk01139)))))
  gauge := ChunkTree.get (.one 284 Gauges.chunk00284)
  start := ChunkTree.get (.fork 79 (.fork 78 (.fork 77 (.one 77 OutputStarts.chunk00077) (.one 78
    OutputStarts.chunk00078)) (.one 79 OutputStarts.chunk00079)) (.fork 141 (.fork 140 (.one 140
    OutputStarts.chunk00140) (.one 141 OutputStarts.chunk00141)) (.one 142 OutputStarts.chunk00142)))
  out := ChunkTree.get (.fork 8836 (.fork 8785 (.fork 8756 (.fork 8745 (.fork 8739 (.fork 8736 (.fork 8735
    (.fork 8734 (.one 8734 Outputs.chunk08734) (.one 8735 Outputs.chunk08735)) (.one 8736 Outputs.chunk08736))
    (.fork 8738 (.fork 8737 (.one 8737 Outputs.chunk08737) (.one 8738 Outputs.chunk08738)) (.one 8739
    Outputs.chunk08739))) (.fork 8742 (.fork 8741 (.fork 8740 (.one 8740 Outputs.chunk08740) (.one 8741
    Outputs.chunk08741)) (.one 8742 Outputs.chunk08742)) (.fork 8744 (.fork 8743 (.one 8743 Outputs.chunk08743)
    (.one 8744 Outputs.chunk08744)) (.one 8745 Outputs.chunk08745)))) (.fork 8751 (.fork 8748 (.fork 8747 (.fork 8746
    (.one 8746 Outputs.chunk08746) (.one 8747 Outputs.chunk08747)) (.one 8748 Outputs.chunk08748)) (.fork 8750
    (.fork 8749 (.one 8749 Outputs.chunk08749) (.one 8750 Outputs.chunk08750)) (.one 8751 Outputs.chunk08751)))
    (.fork 8754 (.fork 8753 (.fork 8752 (.one 8752 Outputs.chunk08752) (.one 8753 Outputs.chunk08753)) (.one 8754
    Outputs.chunk08754)) (.fork 8755 (.one 8755 Outputs.chunk08755) (.one 8756 Outputs.chunk08756))))) (.fork 8774
    (.fork 8768 (.fork 8759 (.fork 8758 (.fork 8757 (.one 8757 Outputs.chunk08757) (.one 8758 Outputs.chunk08758))
    (.one 8759 Outputs.chunk08759)) (.fork 8767 (.fork 8760 (.one 8760 Outputs.chunk08760) (.one 8767
    Outputs.chunk08767)) (.one 8768 Outputs.chunk08768))) (.fork 8771 (.fork 8770 (.fork 8769 (.one 8769
    Outputs.chunk08769) (.one 8770 Outputs.chunk08770)) (.one 8771 Outputs.chunk08771)) (.fork 8773 (.fork 8772
    (.one 8772 Outputs.chunk08772) (.one 8773 Outputs.chunk08773)) (.one 8774 Outputs.chunk08774)))) (.fork 8780
    (.fork 8777 (.fork 8776 (.fork 8775 (.one 8775 Outputs.chunk08775) (.one 8776 Outputs.chunk08776)) (.one 8777
    Outputs.chunk08777)) (.fork 8779 (.fork 8778 (.one 8778 Outputs.chunk08778) (.one 8779 Outputs.chunk08779))
    (.one 8780 Outputs.chunk08780))) (.fork 8783 (.fork 8782 (.fork 8781 (.one 8781 Outputs.chunk08781) (.one 8782
    Outputs.chunk08782)) (.one 8783 Outputs.chunk08783)) (.fork 8784 (.one 8784 Outputs.chunk08784) (.one 8785
    Outputs.chunk08785)))))) (.fork 8813 (.fork 8797 (.fork 8791 (.fork 8788 (.fork 8787 (.fork 8786 (.one 8786
    Outputs.chunk08786) (.one 8787 Outputs.chunk08787)) (.one 8788 Outputs.chunk08788)) (.fork 8790 (.fork 8789
    (.one 8789 Outputs.chunk08789) (.one 8790 Outputs.chunk08790)) (.one 8791 Outputs.chunk08791))) (.fork 8794
    (.fork 8793 (.fork 8792 (.one 8792 Outputs.chunk08792) (.one 8793 Outputs.chunk08793)) (.one 8794
    Outputs.chunk08794)) (.fork 8796 (.fork 8795 (.one 8795 Outputs.chunk08795) (.one 8796 Outputs.chunk08796))
    (.one 8797 Outputs.chunk08797)))) (.fork 8803 (.fork 8800 (.fork 8799 (.fork 8798 (.one 8798 Outputs.chunk08798)
    (.one 8799 Outputs.chunk08799)) (.one 8800 Outputs.chunk08800)) (.fork 8802 (.fork 8801 (.one 8801
    Outputs.chunk08801) (.one 8802 Outputs.chunk08802)) (.one 8803 Outputs.chunk08803))) (.fork 8806 (.fork 8805
    (.fork 8804 (.one 8804 Outputs.chunk08804) (.one 8805 Outputs.chunk08805)) (.one 8806 Outputs.chunk08806))
    (.fork 8807 (.one 8807 Outputs.chunk08807) (.one 8813 Outputs.chunk08813))))) (.fork 8825 (.fork 8819 (.fork 8816
    (.fork 8815 (.fork 8814 (.one 8814 Outputs.chunk08814) (.one 8815 Outputs.chunk08815)) (.one 8816
    Outputs.chunk08816)) (.fork 8818 (.fork 8817 (.one 8817 Outputs.chunk08817) (.one 8818 Outputs.chunk08818))
    (.one 8819 Outputs.chunk08819))) (.fork 8822 (.fork 8821 (.fork 8820 (.one 8820 Outputs.chunk08820) (.one 8821
    Outputs.chunk08821)) (.one 8822 Outputs.chunk08822)) (.fork 8824 (.fork 8823 (.one 8823 Outputs.chunk08823)
    (.one 8824 Outputs.chunk08824)) (.one 8825 Outputs.chunk08825)))) (.fork 8831 (.fork 8828 (.fork 8827 (.fork 8826
    (.one 8826 Outputs.chunk08826) (.one 8827 Outputs.chunk08827)) (.one 8828 Outputs.chunk08828)) (.fork 8830
    (.fork 8829 (.one 8829 Outputs.chunk08829) (.one 8830 Outputs.chunk08830)) (.one 8831 Outputs.chunk08831)))
    (.fork 8834 (.fork 8833 (.fork 8832 (.one 8832 Outputs.chunk08832) (.one 8833 Outputs.chunk08833)) (.one 8834
    Outputs.chunk08834)) (.fork 8835 (.one 8835 Outputs.chunk08835) (.one 8836 Outputs.chunk08836))))))) (.fork 13566
    (.fork 8906 (.fork 8854 (.fork 8842 (.fork 8839 (.fork 8838 (.fork 8837 (.one 8837 Outputs.chunk08837) (.one 8838
    Outputs.chunk08838)) (.one 8839 Outputs.chunk08839)) (.fork 8841 (.fork 8840 (.one 8840 Outputs.chunk08840)
    (.one 8841 Outputs.chunk08841)) (.one 8842 Outputs.chunk08842))) (.fork 8845 (.fork 8844 (.fork 8843 (.one 8843
    Outputs.chunk08843) (.one 8844 Outputs.chunk08844)) (.one 8845 Outputs.chunk08845)) (.fork 8853 (.fork 8852
    (.one 8852 Outputs.chunk08852) (.one 8853 Outputs.chunk08853)) (.one 8854 Outputs.chunk08854)))) (.fork 8860
    (.fork 8857 (.fork 8856 (.fork 8855 (.one 8855 Outputs.chunk08855) (.one 8856 Outputs.chunk08856)) (.one 8857
    Outputs.chunk08857)) (.fork 8859 (.fork 8858 (.one 8858 Outputs.chunk08858) (.one 8859 Outputs.chunk08859))
    (.one 8860 Outputs.chunk08860))) (.fork 8863 (.fork 8862 (.fork 8861 (.one 8861 Outputs.chunk08861) (.one 8862
    Outputs.chunk08862)) (.one 8863 Outputs.chunk08863)) (.fork 8864 (.one 8864 Outputs.chunk08864) (.one 8906
    Outputs.chunk08906))))) (.fork 8918 (.fork 8912 (.fork 8909 (.fork 8908 (.fork 8907 (.one 8907
    Outputs.chunk08907) (.one 8908 Outputs.chunk08908)) (.one 8909 Outputs.chunk08909)) (.fork 8911 (.fork 8910
    (.one 8910 Outputs.chunk08910) (.one 8911 Outputs.chunk08911)) (.one 8912 Outputs.chunk08912))) (.fork 8915
    (.fork 8914 (.fork 8913 (.one 8913 Outputs.chunk08913) (.one 8914 Outputs.chunk08914)) (.one 8915
    Outputs.chunk08915)) (.fork 8917 (.fork 8916 (.one 8916 Outputs.chunk08916) (.one 8917 Outputs.chunk08917))
    (.one 8918 Outputs.chunk08918)))) (.fork 13561 (.fork 8921 (.fork 8920 (.fork 8919 (.one 8919 Outputs.chunk08919)
    (.one 8920 Outputs.chunk08920)) (.one 8921 Outputs.chunk08921)) (.fork 8923 (.fork 8922 (.one 8922
    Outputs.chunk08922) (.one 8923 Outputs.chunk08923)) (.one 13561 Outputs.chunk13561))) (.fork 13564 (.fork 13563
    (.fork 13562 (.one 13562 Outputs.chunk13562) (.one 13563 Outputs.chunk13563)) (.one 13564 Outputs.chunk13564))
    (.fork 13565 (.one 13565 Outputs.chunk13565) (.one 13566 Outputs.chunk13566)))))) (.fork 13649 (.fork 13578
    (.fork 13572 (.fork 13569 (.fork 13568 (.fork 13567 (.one 13567 Outputs.chunk13567) (.one 13568
    Outputs.chunk13568)) (.one 13569 Outputs.chunk13569)) (.fork 13571 (.fork 13570 (.one 13570 Outputs.chunk13570)
    (.one 13571 Outputs.chunk13571)) (.one 13572 Outputs.chunk13572))) (.fork 13575 (.fork 13574 (.fork 13573
    (.one 13573 Outputs.chunk13573) (.one 13574 Outputs.chunk13574)) (.one 13575 Outputs.chunk13575)) (.fork 13577
    (.fork 13576 (.one 13576 Outputs.chunk13576) (.one 13577 Outputs.chunk13577)) (.one 13578 Outputs.chunk13578))))
    (.fork 13589 (.fork 13581 (.fork 13580 (.fork 13579 (.one 13579 Outputs.chunk13579) (.one 13580
    Outputs.chunk13580)) (.one 13581 Outputs.chunk13581)) (.fork 13588 (.fork 13587 (.one 13587 Outputs.chunk13587)
    (.one 13588 Outputs.chunk13588)) (.one 13589 Outputs.chunk13589))) (.fork 13647 (.fork 13646 (.fork 13645
    (.one 13645 Outputs.chunk13645) (.one 13646 Outputs.chunk13646)) (.one 13647 Outputs.chunk13647)) (.fork 13648
    (.one 13648 Outputs.chunk13648) (.one 13649 Outputs.chunk13649))))) (.fork 13661 (.fork 13655 (.fork 13652
    (.fork 13651 (.fork 13650 (.one 13650 Outputs.chunk13650) (.one 13651 Outputs.chunk13651)) (.one 13652
    Outputs.chunk13652)) (.fork 13654 (.fork 13653 (.one 13653 Outputs.chunk13653) (.one 13654 Outputs.chunk13654))
    (.one 13655 Outputs.chunk13655))) (.fork 13658 (.fork 13657 (.fork 13656 (.one 13656 Outputs.chunk13656)
    (.one 13657 Outputs.chunk13657)) (.one 13658 Outputs.chunk13658)) (.fork 13660 (.fork 13659 (.one 13659
    Outputs.chunk13659) (.one 13660 Outputs.chunk13660)) (.one 13661 Outputs.chunk13661)))) (.fork 13667 (.fork 13664
    (.fork 13663 (.fork 13662 (.one 13662 Outputs.chunk13662) (.one 13663 Outputs.chunk13663)) (.one 13664
    Outputs.chunk13664)) (.fork 13666 (.fork 13665 (.one 13665 Outputs.chunk13665) (.one 13666 Outputs.chunk13666))
    (.one 13667 Outputs.chunk13667))) (.fork 13670 (.fork 13669 (.fork 13668 (.one 13668 Outputs.chunk13668)
    (.one 13669 Outputs.chunk13669)) (.one 13670 Outputs.chunk13670)) (.fork 13671 (.one 13671 Outputs.chunk13671)
    (.one 13672 Outputs.chunk13672))))))))
  cstart := ChunkTree.get (.fork 79 (.fork 78 (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 78
    CopyStarts.chunk00078)) (.one 79 CopyStarts.chunk00079)) (.fork 141 (.fork 140 (.one 140 CopyStarts.chunk00140)
    (.one 141 CopyStarts.chunk00141)) (.one 142 CopyStarts.chunk00142)))
  copy := ChunkTree.get (.fork 604 (.fork 601 (.fork 599 (.fork 598 (.one 598 Copies.chunk00598) (.one 599
    Copies.chunk00599)) (.fork 600 (.one 600 Copies.chunk00600) (.one 601 Copies.chunk00601))) (.fork 603 (.fork 602
    (.one 602 Copies.chunk00602) (.one 603 Copies.chunk00603)) (.one 604 Copies.chunk00604))) (.fork 929 (.fork 606
    (.fork 605 (.one 605 Copies.chunk00605) (.one 606 Copies.chunk00606)) (.one 929 Copies.chunk00929)) (.fork 931
    (.fork 930 (.one 930 Copies.chunk00930) (.one 931 Copies.chunk00931)) (.one 938 Copies.chunk00938))))
  label := ChunkTree.get (.fork 55 (.one 55 Labels.chunk00055) (.one 56 Labels.chunk00056))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 290816 to 290823. -/
theorem rows000 : run test 290816 8 = true := by decide +kernel
/-- Rows 290824 to 290831. -/
theorem rows001 : run test 290824 8 = true := by decide +kernel
/-- Rows 290832 to 290839. -/
theorem rows002 : run test 290832 8 = true := by decide +kernel
/-- Rows 290840 to 290847. -/
theorem rows003 : run test 290840 8 = true := by decide +kernel
/-- Rows 290848 to 290855. -/
theorem rows004 : run test 290848 8 = true := by decide +kernel
/-- Rows 290856 to 290863. -/
theorem rows005 : run test 290856 8 = true := by decide +kernel
/-- Rows 290864 to 290871. -/
theorem rows006 : run test 290864 8 = true := by decide +kernel
/-- Rows 290872 to 290879. -/
theorem rows007 : run test 290872 8 = true := by decide +kernel
/-- Rows 290880 to 290887. -/
theorem rows008 : run test 290880 8 = true := by decide +kernel
/-- Rows 290888 to 290895. -/
theorem rows009 : run test 290888 8 = true := by decide +kernel
/-- Rows 290896 to 290903. -/
theorem rows010 : run test 290896 8 = true := by decide +kernel
/-- Rows 290904 to 290911. -/
theorem rows011 : run test 290904 8 = true := by decide +kernel
/-- Rows 290912 to 290919. -/
theorem rows012 : run test 290912 8 = true := by decide +kernel
/-- Rows 290920 to 290927. -/
theorem rows013 : run test 290920 8 = true := by decide +kernel
/-- Rows 290928 to 290935. -/
theorem rows014 : run test 290928 8 = true := by decide +kernel
/-- Rows 290936 to 290943. -/
theorem rows015 : run test 290936 8 = true := by decide +kernel
/-- Rows 290944 to 290951. -/
theorem rows016 : run test 290944 8 = true := by decide +kernel
/-- Rows 290952 to 290959. -/
theorem rows017 : run test 290952 8 = true := by decide +kernel
/-- Rows 290960 to 290967. -/
theorem rows018 : run test 290960 8 = true := by decide +kernel
/-- Rows 290968 to 290975. -/
theorem rows019 : run test 290968 8 = true := by decide +kernel
/-- Rows 290976 to 290983. -/
theorem rows020 : run test 290976 8 = true := by decide +kernel
/-- Rows 290984 to 290991. -/
theorem rows021 : run test 290984 8 = true := by decide +kernel
/-- Rows 290992 to 290999. -/
theorem rows022 : run test 290992 8 = true := by decide +kernel
/-- Rows 291000 to 291007. -/
theorem rows023 : run test 291000 8 = true := by decide +kernel
/-- Rows 291008 to 291015. -/
theorem rows024 : run test 291008 8 = true := by decide +kernel
/-- Rows 291016 to 291023. -/
theorem rows025 : run test 291016 8 = true := by decide +kernel
/-- Rows 291024 to 291031. -/
theorem rows026 : run test 291024 8 = true := by decide +kernel
/-- Rows 291032 to 291039. -/
theorem rows027 : run test 291032 8 = true := by decide +kernel
/-- Rows 291040 to 291047. -/
theorem rows028 : run test 291040 8 = true := by decide +kernel
/-- Rows 291048 to 291055. -/
theorem rows029 : run test 291048 8 = true := by decide +kernel
/-- Rows 291056 to 291063. -/
theorem rows030 : run test 291056 8 = true := by decide +kernel
/-- Rows 291064 to 291071. -/
theorem rows031 : run test 291064 8 = true := by decide +kernel
/-- Rows 291072 to 291079. -/
theorem rows032 : run test 291072 8 = true := by decide +kernel
/-- Rows 291080 to 291087. -/
theorem rows033 : run test 291080 8 = true := by decide +kernel
/-- Rows 291088 to 291095. -/
theorem rows034 : run test 291088 8 = true := by decide +kernel
/-- Rows 291096 to 291103. -/
theorem rows035 : run test 291096 8 = true := by decide +kernel
/-- Rows 291104 to 291111. -/
theorem rows036 : run test 291104 8 = true := by decide +kernel
/-- Rows 291112 to 291119. -/
theorem rows037 : run test 291112 8 = true := by decide +kernel
/-- Rows 291120 to 291127. -/
theorem rows038 : run test 291120 8 = true := by decide +kernel
/-- Rows 291128 to 291135. -/
theorem rows039 : run test 291128 8 = true := by decide +kernel
/-- Rows 291136 to 291143. -/
theorem rows040 : run test 291136 8 = true := by decide +kernel
/-- Rows 291144 to 291151. -/
theorem rows041 : run test 291144 8 = true := by decide +kernel
/-- Rows 291152 to 291159. -/
theorem rows042 : run test 291152 8 = true := by decide +kernel
/-- Rows 291160 to 291167. -/
theorem rows043 : run test 291160 8 = true := by decide +kernel
/-- Rows 291168 to 291175. -/
theorem rows044 : run test 291168 8 = true := by decide +kernel
/-- Rows 291176 to 291183. -/
theorem rows045 : run test 291176 8 = true := by decide +kernel
/-- Rows 291184 to 291191. -/
theorem rows046 : run test 291184 8 = true := by decide +kernel
/-- Rows 291192 to 291199. -/
theorem rows047 : run test 291192 8 = true := by decide +kernel
/-- Rows 291200 to 291207. -/
theorem rows048 : run test 291200 8 = true := by decide +kernel
/-- Rows 291208 to 291215. -/
theorem rows049 : run test 291208 8 = true := by decide +kernel
/-- Rows 291216 to 291223. -/
theorem rows050 : run test 291216 8 = true := by decide +kernel
/-- Rows 291224 to 291231. -/
theorem rows051 : run test 291224 8 = true := by decide +kernel
/-- Rows 291232 to 291239. -/
theorem rows052 : run test 291232 8 = true := by decide +kernel
/-- Rows 291240 to 291247. -/
theorem rows053 : run test 291240 8 = true := by decide +kernel
/-- Rows 291248 to 291255. -/
theorem rows054 : run test 291248 8 = true := by decide +kernel
/-- Rows 291256 to 291263. -/
theorem rows055 : run test 291256 8 = true := by decide +kernel
/-- Rows 291264 to 291271. -/
theorem rows056 : run test 291264 8 = true := by decide +kernel
/-- Rows 291272 to 291279. -/
theorem rows057 : run test 291272 8 = true := by decide +kernel
/-- Rows 291280 to 291287. -/
theorem rows058 : run test 291280 8 = true := by decide +kernel
/-- Rows 291288 to 291295. -/
theorem rows059 : run test 291288 8 = true := by decide +kernel
/-- Rows 291296 to 291303. -/
theorem rows060 : run test 291296 8 = true := by decide +kernel
/-- Rows 291304 to 291311. -/
theorem rows061 : run test 291304 8 = true := by decide +kernel
/-- Rows 291312 to 291319. -/
theorem rows062 : run test 291312 8 = true := by decide +kernel
/-- Rows 291320 to 291327. -/
theorem rows063 : run test 291320 8 = true := by decide +kernel
/-- Rows 291328 to 291335. -/
theorem rows064 : run test 291328 8 = true := by decide +kernel
/-- Rows 291336 to 291343. -/
theorem rows065 : run test 291336 8 = true := by decide +kernel
/-- Rows 291344 to 291351. -/
theorem rows066 : run test 291344 8 = true := by decide +kernel
/-- Rows 291352 to 291359. -/
theorem rows067 : run test 291352 8 = true := by decide +kernel
/-- Rows 291360 to 291367. -/
theorem rows068 : run test 291360 8 = true := by decide +kernel
/-- Rows 291368 to 291375. -/
theorem rows069 : run test 291368 8 = true := by decide +kernel
/-- Rows 291376 to 291383. -/
theorem rows070 : run test 291376 8 = true := by decide +kernel
/-- Rows 291384 to 291391. -/
theorem rows071 : run test 291384 8 = true := by decide +kernel
/-- Rows 291392 to 291399. -/
theorem rows072 : run test 291392 8 = true := by decide +kernel
/-- Rows 291400 to 291407. -/
theorem rows073 : run test 291400 8 = true := by decide +kernel
/-- Rows 291408 to 291415. -/
theorem rows074 : run test 291408 8 = true := by decide +kernel
/-- Rows 291416 to 291423. -/
theorem rows075 : run test 291416 8 = true := by decide +kernel
/-- Rows 291424 to 291431. -/
theorem rows076 : run test 291424 8 = true := by decide +kernel
/-- Rows 291432 to 291439. -/
theorem rows077 : run test 291432 8 = true := by decide +kernel
/-- Rows 291440 to 291447. -/
theorem rows078 : run test 291440 8 = true := by decide +kernel
/-- Rows 291448 to 291455. -/
theorem rows079 : run test 291448 8 = true := by decide +kernel
/-- Rows 291456 to 291463. -/
theorem rows080 : run test 291456 8 = true := by decide +kernel
/-- Rows 291464 to 291471. -/
theorem rows081 : run test 291464 8 = true := by decide +kernel
/-- Rows 291472 to 291479. -/
theorem rows082 : run test 291472 8 = true := by decide +kernel
/-- Rows 291480 to 291487. -/
theorem rows083 : run test 291480 8 = true := by decide +kernel
/-- Rows 291488 to 291495. -/
theorem rows084 : run test 291488 8 = true := by decide +kernel
/-- Rows 291496 to 291503. -/
theorem rows085 : run test 291496 8 = true := by decide +kernel
/-- Rows 291504 to 291511. -/
theorem rows086 : run test 291504 8 = true := by decide +kernel
/-- Rows 291512 to 291519. -/
theorem rows087 : run test 291512 8 = true := by decide +kernel
/-- Rows 291520 to 291527. -/
theorem rows088 : run test 291520 8 = true := by decide +kernel
/-- Rows 291528 to 291535. -/
theorem rows089 : run test 291528 8 = true := by decide +kernel
/-- Rows 291536 to 291543. -/
theorem rows090 : run test 291536 8 = true := by decide +kernel
/-- Rows 291544 to 291551. -/
theorem rows091 : run test 291544 8 = true := by decide +kernel
/-- Rows 291552 to 291559. -/
theorem rows092 : run test 291552 8 = true := by decide +kernel
/-- Rows 291560 to 291567. -/
theorem rows093 : run test 291560 8 = true := by decide +kernel
/-- Rows 291568 to 291575. -/
theorem rows094 : run test 291568 8 = true := by decide +kernel
/-- Rows 291576 to 291583. -/
theorem rows095 : run test 291576 8 = true := by decide +kernel
/-- Rows 291584 to 291591. -/
theorem rows096 : run test 291584 8 = true := by decide +kernel
/-- Rows 291592 to 291599. -/
theorem rows097 : run test 291592 8 = true := by decide +kernel
/-- Rows 291600 to 291607. -/
theorem rows098 : run test 291600 8 = true := by decide +kernel
/-- Rows 291608 to 291615. -/
theorem rows099 : run test 291608 8 = true := by decide +kernel
/-- Rows 291616 to 291623. -/
theorem rows100 : run test 291616 8 = true := by decide +kernel
/-- Rows 291624 to 291631. -/
theorem rows101 : run test 291624 8 = true := by decide +kernel
/-- Rows 291632 to 291639. -/
theorem rows102 : run test 291632 8 = true := by decide +kernel
/-- Rows 291640 to 291647. -/
theorem rows103 : run test 291640 8 = true := by decide +kernel
/-- Rows 291648 to 291655. -/
theorem rows104 : run test 291648 8 = true := by decide +kernel
/-- Rows 291656 to 291663. -/
theorem rows105 : run test 291656 8 = true := by decide +kernel
/-- Rows 291664 to 291671. -/
theorem rows106 : run test 291664 8 = true := by decide +kernel
/-- Rows 291672 to 291679. -/
theorem rows107 : run test 291672 8 = true := by decide +kernel
/-- Rows 291680 to 291687. -/
theorem rows108 : run test 291680 8 = true := by decide +kernel
/-- Rows 291688 to 291695. -/
theorem rows109 : run test 291688 8 = true := by decide +kernel
/-- Rows 291696 to 291703. -/
theorem rows110 : run test 291696 8 = true := by decide +kernel
/-- Rows 291704 to 291711. -/
theorem rows111 : run test 291704 8 = true := by decide +kernel
/-- Rows 291712 to 291719. -/
theorem rows112 : run test 291712 8 = true := by decide +kernel
/-- Rows 291720 to 291727. -/
theorem rows113 : run test 291720 8 = true := by decide +kernel
/-- Rows 291728 to 291735. -/
theorem rows114 : run test 291728 8 = true := by decide +kernel
/-- Rows 291736 to 291743. -/
theorem rows115 : run test 291736 8 = true := by decide +kernel
/-- Rows 291744 to 291751. -/
theorem rows116 : run test 291744 8 = true := by decide +kernel
/-- Rows 291752 to 291759. -/
theorem rows117 : run test 291752 8 = true := by decide +kernel
/-- Rows 291760 to 291767. -/
theorem rows118 : run test 291760 8 = true := by decide +kernel
/-- Rows 291768 to 291775. -/
theorem rows119 : run test 291768 8 = true := by decide +kernel
/-- Rows 291776 to 291783. -/
theorem rows120 : run test 291776 8 = true := by decide +kernel
/-- Rows 291784 to 291791. -/
theorem rows121 : run test 291784 8 = true := by decide +kernel
/-- Rows 291792 to 291799. -/
theorem rows122 : run test 291792 8 = true := by decide +kernel
/-- Rows 291800 to 291807. -/
theorem rows123 : run test 291800 8 = true := by decide +kernel
/-- Rows 291808 to 291815. -/
theorem rows124 : run test 291808 8 = true := by decide +kernel
/-- Rows 291816 to 291823. -/
theorem rows125 : run test 291816 8 = true := by decide +kernel
/-- Rows 291824 to 291831. -/
theorem rows126 : run test 291824 8 = true := by decide +kernel
/-- Rows 291832 to 291839. -/
theorem rows127 : run test 291832 8 = true := by decide +kernel

/-- Rows 290816 to 290943 pass. -/
theorem upto0016 : Upto test 290816 128 :=
  Upto.nil (p := test) (a := 290816) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 290816 to 291071 pass. -/
theorem upto0032 : Upto test 290816 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 290816 to 291199 pass. -/
theorem upto0048 : Upto test 290816 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 290816 to 291327 pass. -/
theorem upto0064 : Upto test 290816 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 290816 to 291455 pass. -/
theorem upto0080 : Upto test 290816 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 290816 to 291583 pass. -/
theorem upto0096 : Upto test 290816 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 290816 to 291711 pass. -/
theorem upto0112 : Upto test 290816 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 290816 to 291839 pass. -/
theorem rows : Upto test 290816 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part284
