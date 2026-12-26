import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part112
import Growth1324.Upper.Data.Rows.Outputs.Part113

/-! Rows 159744 to 160767 of the row test, window 156 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part156` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part156
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[472,473,474,475,476,477,623,624,625,626,627],[156],[59,77,78],[6676,
    6677,6678,6679,6680,6681,6682,6683,6684,6685,6686,6687,6688,6689,6690,6691,6692,6693,6694,6695,6696,6697,6698,
    6700,6701,6702,6703,6704,6705,6706,6707,6708,6709,6710,6711,6712,6713,6714,6715,6716,6717,6718,6719,6720,6721,
    6722,6723,6724,6725,6726,6727,6728,6729,6730,6731,6732,6733,6734,6735,6736,6737,6738,6739,6740,6741,6742,6743,
    6744,6745,6746,6747,6748,6749,6750,6751,6752,6753,6754,6755,6756,6759,6760,6761,6762,6763,6764,6765,6766,6767,
    6768,6769,6770,6771,6772,6773,6774,6775,6776,6778,6779,6780,6781,6782,6783,6784,6785,6786,6787,6788,6789,6790,
    6791,6792,6793,6794,6795,6796,6797,6798,6799,6800,6801,6802,6803,6804,8776,8777,8778,8779,8780,8781,8782,8783,
    8784,8785,8786,8787,8788,8789,8790,8791,8792,8793,8794,8795,8796,8797,8798,8799,8800,8801,8802,8803,8804,8805,
    8806,8807,8808,8809,8810,8811,8812,8813,8814,8815,8816,8817,8818,8819,8820,8821,8822,8823,8824,8825,8826,8827,
    8828,8829,8830,8831,8832,8833,8834,8835,8836,8837,8838,8839,8840,8841,8842,8843,8844,8845,8846,8847],[59,78],[545,
    546,547,548,549,550,551,552,602],[19],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 477 (.fork 474 (.fork 473 (.fork 472 (.one 472 Edges.chunk00472) (.one 473
    Edges.chunk00473)) (.one 474 Edges.chunk00474)) (.fork 476 (.fork 475 (.one 475 Edges.chunk00475) (.one 476
    Edges.chunk00476)) (.one 477 Edges.chunk00477))) (.fork 625 (.fork 624 (.fork 623 (.one 623 Edges.chunk00623)
    (.one 624 Edges.chunk00624)) (.one 625 Edges.chunk00625)) (.fork 626 (.one 626 Edges.chunk00626) (.one 627
    Edges.chunk00627))))
  gauge := ChunkTree.get (.one 156 Gauges.chunk00156)
  start := ChunkTree.get (.fork 77 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 77 OutputStarts.chunk00077))
    (.one 78 OutputStarts.chunk00078))
  out := ChunkTree.get (.fork 6778 (.fork 6726 (.fork 6701 (.fork 6688 (.fork 6682 (.fork 6679 (.fork 6677
    (.fork 6676 (.one 6676 Outputs.chunk06676) (.one 6677 Outputs.chunk06677)) (.fork 6678 (.one 6678
    Outputs.chunk06678) (.one 6679 Outputs.chunk06679))) (.fork 6681 (.fork 6680 (.one 6680 Outputs.chunk06680)
    (.one 6681 Outputs.chunk06681)) (.one 6682 Outputs.chunk06682))) (.fork 6685 (.fork 6684 (.fork 6683 (.one 6683
    Outputs.chunk06683) (.one 6684 Outputs.chunk06684)) (.one 6685 Outputs.chunk06685)) (.fork 6687 (.fork 6686
    (.one 6686 Outputs.chunk06686) (.one 6687 Outputs.chunk06687)) (.one 6688 Outputs.chunk06688)))) (.fork 6694
    (.fork 6691 (.fork 6690 (.fork 6689 (.one 6689 Outputs.chunk06689) (.one 6690 Outputs.chunk06690)) (.one 6691
    Outputs.chunk06691)) (.fork 6693 (.fork 6692 (.one 6692 Outputs.chunk06692) (.one 6693 Outputs.chunk06693))
    (.one 6694 Outputs.chunk06694))) (.fork 6697 (.fork 6696 (.fork 6695 (.one 6695 Outputs.chunk06695) (.one 6696
    Outputs.chunk06696)) (.one 6697 Outputs.chunk06697)) (.fork 6700 (.fork 6698 (.one 6698 Outputs.chunk06698)
    (.one 6700 Outputs.chunk06700)) (.one 6701 Outputs.chunk06701))))) (.fork 6714 (.fork 6708 (.fork 6705
    (.fork 6703 (.fork 6702 (.one 6702 Outputs.chunk06702) (.one 6703 Outputs.chunk06703)) (.fork 6704 (.one 6704
    Outputs.chunk06704) (.one 6705 Outputs.chunk06705))) (.fork 6707 (.fork 6706 (.one 6706 Outputs.chunk06706)
    (.one 6707 Outputs.chunk06707)) (.one 6708 Outputs.chunk06708))) (.fork 6711 (.fork 6710 (.fork 6709 (.one 6709
    Outputs.chunk06709) (.one 6710 Outputs.chunk06710)) (.one 6711 Outputs.chunk06711)) (.fork 6713 (.fork 6712
    (.one 6712 Outputs.chunk06712) (.one 6713 Outputs.chunk06713)) (.one 6714 Outputs.chunk06714)))) (.fork 6720
    (.fork 6717 (.fork 6716 (.fork 6715 (.one 6715 Outputs.chunk06715) (.one 6716 Outputs.chunk06716)) (.one 6717
    Outputs.chunk06717)) (.fork 6719 (.fork 6718 (.one 6718 Outputs.chunk06718) (.one 6719 Outputs.chunk06719))
    (.one 6720 Outputs.chunk06720))) (.fork 6723 (.fork 6722 (.fork 6721 (.one 6721 Outputs.chunk06721) (.one 6722
    Outputs.chunk06722)) (.one 6723 Outputs.chunk06723)) (.fork 6725 (.fork 6724 (.one 6724 Outputs.chunk06724)
    (.one 6725 Outputs.chunk06725)) (.one 6726 Outputs.chunk06726)))))) (.fork 6751 (.fork 6739 (.fork 6733
    (.fork 6730 (.fork 6728 (.fork 6727 (.one 6727 Outputs.chunk06727) (.one 6728 Outputs.chunk06728)) (.fork 6729
    (.one 6729 Outputs.chunk06729) (.one 6730 Outputs.chunk06730))) (.fork 6732 (.fork 6731 (.one 6731
    Outputs.chunk06731) (.one 6732 Outputs.chunk06732)) (.one 6733 Outputs.chunk06733))) (.fork 6736 (.fork 6735
    (.fork 6734 (.one 6734 Outputs.chunk06734) (.one 6735 Outputs.chunk06735)) (.one 6736 Outputs.chunk06736))
    (.fork 6738 (.fork 6737 (.one 6737 Outputs.chunk06737) (.one 6738 Outputs.chunk06738)) (.one 6739
    Outputs.chunk06739)))) (.fork 6745 (.fork 6742 (.fork 6741 (.fork 6740 (.one 6740 Outputs.chunk06740) (.one 6741
    Outputs.chunk06741)) (.one 6742 Outputs.chunk06742)) (.fork 6744 (.fork 6743 (.one 6743 Outputs.chunk06743)
    (.one 6744 Outputs.chunk06744)) (.one 6745 Outputs.chunk06745))) (.fork 6748 (.fork 6747 (.fork 6746 (.one 6746
    Outputs.chunk06746) (.one 6747 Outputs.chunk06747)) (.one 6748 Outputs.chunk06748)) (.fork 6750 (.fork 6749
    (.one 6749 Outputs.chunk06749) (.one 6750 Outputs.chunk06750)) (.one 6751 Outputs.chunk06751))))) (.fork 6765
    (.fork 6759 (.fork 6754 (.fork 6753 (.fork 6752 (.one 6752 Outputs.chunk06752) (.one 6753 Outputs.chunk06753))
    (.one 6754 Outputs.chunk06754)) (.fork 6756 (.fork 6755 (.one 6755 Outputs.chunk06755) (.one 6756
    Outputs.chunk06756)) (.one 6759 Outputs.chunk06759))) (.fork 6762 (.fork 6761 (.fork 6760 (.one 6760
    Outputs.chunk06760) (.one 6761 Outputs.chunk06761)) (.one 6762 Outputs.chunk06762)) (.fork 6764 (.fork 6763
    (.one 6763 Outputs.chunk06763) (.one 6764 Outputs.chunk06764)) (.one 6765 Outputs.chunk06765)))) (.fork 6771
    (.fork 6768 (.fork 6767 (.fork 6766 (.one 6766 Outputs.chunk06766) (.one 6767 Outputs.chunk06767)) (.one 6768
    Outputs.chunk06768)) (.fork 6770 (.fork 6769 (.one 6769 Outputs.chunk06769) (.one 6770 Outputs.chunk06770))
    (.one 6771 Outputs.chunk06771))) (.fork 6774 (.fork 6773 (.fork 6772 (.one 6772 Outputs.chunk06772) (.one 6773
    Outputs.chunk06773)) (.one 6774 Outputs.chunk06774)) (.fork 6776 (.fork 6775 (.one 6775 Outputs.chunk06775)
    (.one 6776 Outputs.chunk06776)) (.one 6778 Outputs.chunk06778))))))) (.fork 8798 (.fork 6803 (.fork 6791
    (.fork 6785 (.fork 6782 (.fork 6780 (.fork 6779 (.one 6779 Outputs.chunk06779) (.one 6780 Outputs.chunk06780))
    (.fork 6781 (.one 6781 Outputs.chunk06781) (.one 6782 Outputs.chunk06782))) (.fork 6784 (.fork 6783 (.one 6783
    Outputs.chunk06783) (.one 6784 Outputs.chunk06784)) (.one 6785 Outputs.chunk06785))) (.fork 6788 (.fork 6787
    (.fork 6786 (.one 6786 Outputs.chunk06786) (.one 6787 Outputs.chunk06787)) (.one 6788 Outputs.chunk06788))
    (.fork 6790 (.fork 6789 (.one 6789 Outputs.chunk06789) (.one 6790 Outputs.chunk06790)) (.one 6791
    Outputs.chunk06791)))) (.fork 6797 (.fork 6794 (.fork 6793 (.fork 6792 (.one 6792 Outputs.chunk06792) (.one 6793
    Outputs.chunk06793)) (.one 6794 Outputs.chunk06794)) (.fork 6796 (.fork 6795 (.one 6795 Outputs.chunk06795)
    (.one 6796 Outputs.chunk06796)) (.one 6797 Outputs.chunk06797))) (.fork 6800 (.fork 6799 (.fork 6798 (.one 6798
    Outputs.chunk06798) (.one 6799 Outputs.chunk06799)) (.one 6800 Outputs.chunk06800)) (.fork 6802 (.fork 6801
    (.one 6801 Outputs.chunk06801) (.one 6802 Outputs.chunk06802)) (.one 6803 Outputs.chunk06803))))) (.fork 8786
    (.fork 8780 (.fork 8777 (.fork 8776 (.fork 6804 (.one 6804 Outputs.chunk06804) (.one 8776 Outputs.chunk08776))
    (.one 8777 Outputs.chunk08777)) (.fork 8779 (.fork 8778 (.one 8778 Outputs.chunk08778) (.one 8779
    Outputs.chunk08779)) (.one 8780 Outputs.chunk08780))) (.fork 8783 (.fork 8782 (.fork 8781 (.one 8781
    Outputs.chunk08781) (.one 8782 Outputs.chunk08782)) (.one 8783 Outputs.chunk08783)) (.fork 8785 (.fork 8784
    (.one 8784 Outputs.chunk08784) (.one 8785 Outputs.chunk08785)) (.one 8786 Outputs.chunk08786)))) (.fork 8792
    (.fork 8789 (.fork 8788 (.fork 8787 (.one 8787 Outputs.chunk08787) (.one 8788 Outputs.chunk08788)) (.one 8789
    Outputs.chunk08789)) (.fork 8791 (.fork 8790 (.one 8790 Outputs.chunk08790) (.one 8791 Outputs.chunk08791))
    (.one 8792 Outputs.chunk08792))) (.fork 8795 (.fork 8794 (.fork 8793 (.one 8793 Outputs.chunk08793) (.one 8794
    Outputs.chunk08794)) (.one 8795 Outputs.chunk08795)) (.fork 8797 (.fork 8796 (.one 8796 Outputs.chunk08796)
    (.one 8797 Outputs.chunk08797)) (.one 8798 Outputs.chunk08798)))))) (.fork 8823 (.fork 8811 (.fork 8805
    (.fork 8802 (.fork 8800 (.fork 8799 (.one 8799 Outputs.chunk08799) (.one 8800 Outputs.chunk08800)) (.fork 8801
    (.one 8801 Outputs.chunk08801) (.one 8802 Outputs.chunk08802))) (.fork 8804 (.fork 8803 (.one 8803
    Outputs.chunk08803) (.one 8804 Outputs.chunk08804)) (.one 8805 Outputs.chunk08805))) (.fork 8808 (.fork 8807
    (.fork 8806 (.one 8806 Outputs.chunk08806) (.one 8807 Outputs.chunk08807)) (.one 8808 Outputs.chunk08808))
    (.fork 8810 (.fork 8809 (.one 8809 Outputs.chunk08809) (.one 8810 Outputs.chunk08810)) (.one 8811
    Outputs.chunk08811)))) (.fork 8817 (.fork 8814 (.fork 8813 (.fork 8812 (.one 8812 Outputs.chunk08812) (.one 8813
    Outputs.chunk08813)) (.one 8814 Outputs.chunk08814)) (.fork 8816 (.fork 8815 (.one 8815 Outputs.chunk08815)
    (.one 8816 Outputs.chunk08816)) (.one 8817 Outputs.chunk08817))) (.fork 8820 (.fork 8819 (.fork 8818 (.one 8818
    Outputs.chunk08818) (.one 8819 Outputs.chunk08819)) (.one 8820 Outputs.chunk08820)) (.fork 8822 (.fork 8821
    (.one 8821 Outputs.chunk08821) (.one 8822 Outputs.chunk08822)) (.one 8823 Outputs.chunk08823))))) (.fork 8835
    (.fork 8829 (.fork 8826 (.fork 8825 (.fork 8824 (.one 8824 Outputs.chunk08824) (.one 8825 Outputs.chunk08825))
    (.one 8826 Outputs.chunk08826)) (.fork 8828 (.fork 8827 (.one 8827 Outputs.chunk08827) (.one 8828
    Outputs.chunk08828)) (.one 8829 Outputs.chunk08829))) (.fork 8832 (.fork 8831 (.fork 8830 (.one 8830
    Outputs.chunk08830) (.one 8831 Outputs.chunk08831)) (.one 8832 Outputs.chunk08832)) (.fork 8834 (.fork 8833
    (.one 8833 Outputs.chunk08833) (.one 8834 Outputs.chunk08834)) (.one 8835 Outputs.chunk08835)))) (.fork 8841
    (.fork 8838 (.fork 8837 (.fork 8836 (.one 8836 Outputs.chunk08836) (.one 8837 Outputs.chunk08837)) (.one 8838
    Outputs.chunk08838)) (.fork 8840 (.fork 8839 (.one 8839 Outputs.chunk08839) (.one 8840 Outputs.chunk08840))
    (.one 8841 Outputs.chunk08841))) (.fork 8844 (.fork 8843 (.fork 8842 (.one 8842 Outputs.chunk08842) (.one 8843
    Outputs.chunk08843)) (.one 8844 Outputs.chunk08844)) (.fork 8846 (.fork 8845 (.one 8845 Outputs.chunk08845)
    (.one 8846 Outputs.chunk08846)) (.one 8847 Outputs.chunk08847))))))))
  cstart := ChunkTree.get (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 78 CopyStarts.chunk00078))
  copy := ChunkTree.get (.fork 549 (.fork 547 (.fork 546 (.fork 545 (.one 545 Copies.chunk00545) (.one 546
    Copies.chunk00546)) (.one 547 Copies.chunk00547)) (.fork 548 (.one 548 Copies.chunk00548) (.one 549
    Copies.chunk00549))) (.fork 551 (.fork 550 (.one 550 Copies.chunk00550) (.one 551 Copies.chunk00551)) (.fork 552
    (.one 552 Copies.chunk00552) (.one 602 Copies.chunk00602))))
  label := ChunkTree.get (.one 19 Labels.chunk00019)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 159744 to 159751. -/
theorem rows000 : run test 159744 8 = true := by decide +kernel
/-- Rows 159752 to 159759. -/
theorem rows001 : run test 159752 8 = true := by decide +kernel
/-- Rows 159760 to 159767. -/
theorem rows002 : run test 159760 8 = true := by decide +kernel
/-- Rows 159768 to 159775. -/
theorem rows003 : run test 159768 8 = true := by decide +kernel
/-- Rows 159776 to 159783. -/
theorem rows004 : run test 159776 8 = true := by decide +kernel
/-- Rows 159784 to 159791. -/
theorem rows005 : run test 159784 8 = true := by decide +kernel
/-- Rows 159792 to 159799. -/
theorem rows006 : run test 159792 8 = true := by decide +kernel
/-- Rows 159800 to 159807. -/
theorem rows007 : run test 159800 8 = true := by decide +kernel
/-- Rows 159808 to 159815. -/
theorem rows008 : run test 159808 8 = true := by decide +kernel
/-- Rows 159816 to 159823. -/
theorem rows009 : run test 159816 8 = true := by decide +kernel
/-- Rows 159824 to 159831. -/
theorem rows010 : run test 159824 8 = true := by decide +kernel
/-- Rows 159832 to 159839. -/
theorem rows011 : run test 159832 8 = true := by decide +kernel
/-- Rows 159840 to 159847. -/
theorem rows012 : run test 159840 8 = true := by decide +kernel
/-- Rows 159848 to 159855. -/
theorem rows013 : run test 159848 8 = true := by decide +kernel
/-- Rows 159856 to 159863. -/
theorem rows014 : run test 159856 8 = true := by decide +kernel
/-- Rows 159864 to 159871. -/
theorem rows015 : run test 159864 8 = true := by decide +kernel
/-- Rows 159872 to 159879. -/
theorem rows016 : run test 159872 8 = true := by decide +kernel
/-- Rows 159880 to 159887. -/
theorem rows017 : run test 159880 8 = true := by decide +kernel
/-- Rows 159888 to 159895. -/
theorem rows018 : run test 159888 8 = true := by decide +kernel
/-- Rows 159896 to 159903. -/
theorem rows019 : run test 159896 8 = true := by decide +kernel
/-- Rows 159904 to 159911. -/
theorem rows020 : run test 159904 8 = true := by decide +kernel
/-- Rows 159912 to 159919. -/
theorem rows021 : run test 159912 8 = true := by decide +kernel
/-- Rows 159920 to 159927. -/
theorem rows022 : run test 159920 8 = true := by decide +kernel
/-- Rows 159928 to 159935. -/
theorem rows023 : run test 159928 8 = true := by decide +kernel
/-- Rows 159936 to 159943. -/
theorem rows024 : run test 159936 8 = true := by decide +kernel
/-- Rows 159944 to 159951. -/
theorem rows025 : run test 159944 8 = true := by decide +kernel
/-- Rows 159952 to 159959. -/
theorem rows026 : run test 159952 8 = true := by decide +kernel
/-- Rows 159960 to 159967. -/
theorem rows027 : run test 159960 8 = true := by decide +kernel
/-- Rows 159968 to 159975. -/
theorem rows028 : run test 159968 8 = true := by decide +kernel
/-- Rows 159976 to 159983. -/
theorem rows029 : run test 159976 8 = true := by decide +kernel
/-- Rows 159984 to 159991. -/
theorem rows030 : run test 159984 8 = true := by decide +kernel
/-- Rows 159992 to 159999. -/
theorem rows031 : run test 159992 8 = true := by decide +kernel
/-- Rows 160000 to 160007. -/
theorem rows032 : run test 160000 8 = true := by decide +kernel
/-- Rows 160008 to 160015. -/
theorem rows033 : run test 160008 8 = true := by decide +kernel
/-- Rows 160016 to 160023. -/
theorem rows034 : run test 160016 8 = true := by decide +kernel
/-- Rows 160024 to 160031. -/
theorem rows035 : run test 160024 8 = true := by decide +kernel
/-- Rows 160032 to 160039. -/
theorem rows036 : run test 160032 8 = true := by decide +kernel
/-- Rows 160040 to 160047. -/
theorem rows037 : run test 160040 8 = true := by decide +kernel
/-- Rows 160048 to 160055. -/
theorem rows038 : run test 160048 8 = true := by decide +kernel
/-- Rows 160056 to 160063. -/
theorem rows039 : run test 160056 8 = true := by decide +kernel
/-- Rows 160064 to 160071. -/
theorem rows040 : run test 160064 8 = true := by decide +kernel
/-- Rows 160072 to 160079. -/
theorem rows041 : run test 160072 8 = true := by decide +kernel
/-- Rows 160080 to 160087. -/
theorem rows042 : run test 160080 8 = true := by decide +kernel
/-- Rows 160088 to 160095. -/
theorem rows043 : run test 160088 8 = true := by decide +kernel
/-- Rows 160096 to 160103. -/
theorem rows044 : run test 160096 8 = true := by decide +kernel
/-- Rows 160104 to 160111. -/
theorem rows045 : run test 160104 8 = true := by decide +kernel
/-- Rows 160112 to 160119. -/
theorem rows046 : run test 160112 8 = true := by decide +kernel
/-- Rows 160120 to 160127. -/
theorem rows047 : run test 160120 8 = true := by decide +kernel
/-- Rows 160128 to 160135. -/
theorem rows048 : run test 160128 8 = true := by decide +kernel
/-- Rows 160136 to 160143. -/
theorem rows049 : run test 160136 8 = true := by decide +kernel
/-- Rows 160144 to 160151. -/
theorem rows050 : run test 160144 8 = true := by decide +kernel
/-- Rows 160152 to 160159. -/
theorem rows051 : run test 160152 8 = true := by decide +kernel
/-- Rows 160160 to 160167. -/
theorem rows052 : run test 160160 8 = true := by decide +kernel
/-- Rows 160168 to 160175. -/
theorem rows053 : run test 160168 8 = true := by decide +kernel
/-- Rows 160176 to 160183. -/
theorem rows054 : run test 160176 8 = true := by decide +kernel
/-- Rows 160184 to 160191. -/
theorem rows055 : run test 160184 8 = true := by decide +kernel
/-- Rows 160192 to 160199. -/
theorem rows056 : run test 160192 8 = true := by decide +kernel
/-- Rows 160200 to 160207. -/
theorem rows057 : run test 160200 8 = true := by decide +kernel
/-- Rows 160208 to 160215. -/
theorem rows058 : run test 160208 8 = true := by decide +kernel
/-- Rows 160216 to 160223. -/
theorem rows059 : run test 160216 8 = true := by decide +kernel
/-- Rows 160224 to 160231. -/
theorem rows060 : run test 160224 8 = true := by decide +kernel
/-- Rows 160232 to 160239. -/
theorem rows061 : run test 160232 8 = true := by decide +kernel
/-- Rows 160240 to 160247. -/
theorem rows062 : run test 160240 8 = true := by decide +kernel
/-- Rows 160248 to 160255. -/
theorem rows063 : run test 160248 8 = true := by decide +kernel
/-- Rows 160256 to 160263. -/
theorem rows064 : run test 160256 8 = true := by decide +kernel
/-- Rows 160264 to 160271. -/
theorem rows065 : run test 160264 8 = true := by decide +kernel
/-- Rows 160272 to 160279. -/
theorem rows066 : run test 160272 8 = true := by decide +kernel
/-- Rows 160280 to 160287. -/
theorem rows067 : run test 160280 8 = true := by decide +kernel
/-- Rows 160288 to 160295. -/
theorem rows068 : run test 160288 8 = true := by decide +kernel
/-- Rows 160296 to 160303. -/
theorem rows069 : run test 160296 8 = true := by decide +kernel
/-- Rows 160304 to 160311. -/
theorem rows070 : run test 160304 8 = true := by decide +kernel
/-- Rows 160312 to 160319. -/
theorem rows071 : run test 160312 8 = true := by decide +kernel
/-- Rows 160320 to 160327. -/
theorem rows072 : run test 160320 8 = true := by decide +kernel
/-- Rows 160328 to 160335. -/
theorem rows073 : run test 160328 8 = true := by decide +kernel
/-- Rows 160336 to 160343. -/
theorem rows074 : run test 160336 8 = true := by decide +kernel
/-- Rows 160344 to 160351. -/
theorem rows075 : run test 160344 8 = true := by decide +kernel
/-- Rows 160352 to 160359. -/
theorem rows076 : run test 160352 8 = true := by decide +kernel
/-- Rows 160360 to 160367. -/
theorem rows077 : run test 160360 8 = true := by decide +kernel
/-- Rows 160368 to 160375. -/
theorem rows078 : run test 160368 8 = true := by decide +kernel
/-- Rows 160376 to 160383. -/
theorem rows079 : run test 160376 8 = true := by decide +kernel
/-- Rows 160384 to 160391. -/
theorem rows080 : run test 160384 8 = true := by decide +kernel
/-- Rows 160392 to 160399. -/
theorem rows081 : run test 160392 8 = true := by decide +kernel
/-- Rows 160400 to 160407. -/
theorem rows082 : run test 160400 8 = true := by decide +kernel
/-- Rows 160408 to 160415. -/
theorem rows083 : run test 160408 8 = true := by decide +kernel
/-- Rows 160416 to 160423. -/
theorem rows084 : run test 160416 8 = true := by decide +kernel
/-- Rows 160424 to 160431. -/
theorem rows085 : run test 160424 8 = true := by decide +kernel
/-- Rows 160432 to 160439. -/
theorem rows086 : run test 160432 8 = true := by decide +kernel
/-- Rows 160440 to 160447. -/
theorem rows087 : run test 160440 8 = true := by decide +kernel
/-- Rows 160448 to 160455. -/
theorem rows088 : run test 160448 8 = true := by decide +kernel
/-- Rows 160456 to 160463. -/
theorem rows089 : run test 160456 8 = true := by decide +kernel
/-- Rows 160464 to 160471. -/
theorem rows090 : run test 160464 8 = true := by decide +kernel
/-- Rows 160472 to 160479. -/
theorem rows091 : run test 160472 8 = true := by decide +kernel
/-- Rows 160480 to 160487. -/
theorem rows092 : run test 160480 8 = true := by decide +kernel
/-- Rows 160488 to 160495. -/
theorem rows093 : run test 160488 8 = true := by decide +kernel
/-- Rows 160496 to 160503. -/
theorem rows094 : run test 160496 8 = true := by decide +kernel
/-- Rows 160504 to 160511. -/
theorem rows095 : run test 160504 8 = true := by decide +kernel
/-- Rows 160512 to 160519. -/
theorem rows096 : run test 160512 8 = true := by decide +kernel
/-- Rows 160520 to 160527. -/
theorem rows097 : run test 160520 8 = true := by decide +kernel
/-- Rows 160528 to 160535. -/
theorem rows098 : run test 160528 8 = true := by decide +kernel
/-- Rows 160536 to 160543. -/
theorem rows099 : run test 160536 8 = true := by decide +kernel
/-- Rows 160544 to 160551. -/
theorem rows100 : run test 160544 8 = true := by decide +kernel
/-- Rows 160552 to 160559. -/
theorem rows101 : run test 160552 8 = true := by decide +kernel
/-- Rows 160560 to 160567. -/
theorem rows102 : run test 160560 8 = true := by decide +kernel
/-- Rows 160568 to 160575. -/
theorem rows103 : run test 160568 8 = true := by decide +kernel
/-- Rows 160576 to 160583. -/
theorem rows104 : run test 160576 8 = true := by decide +kernel
/-- Rows 160584 to 160591. -/
theorem rows105 : run test 160584 8 = true := by decide +kernel
/-- Rows 160592 to 160599. -/
theorem rows106 : run test 160592 8 = true := by decide +kernel
/-- Rows 160600 to 160607. -/
theorem rows107 : run test 160600 8 = true := by decide +kernel
/-- Rows 160608 to 160615. -/
theorem rows108 : run test 160608 8 = true := by decide +kernel
/-- Rows 160616 to 160623. -/
theorem rows109 : run test 160616 8 = true := by decide +kernel
/-- Rows 160624 to 160631. -/
theorem rows110 : run test 160624 8 = true := by decide +kernel
/-- Rows 160632 to 160639. -/
theorem rows111 : run test 160632 8 = true := by decide +kernel
/-- Rows 160640 to 160647. -/
theorem rows112 : run test 160640 8 = true := by decide +kernel
/-- Rows 160648 to 160655. -/
theorem rows113 : run test 160648 8 = true := by decide +kernel
/-- Rows 160656 to 160663. -/
theorem rows114 : run test 160656 8 = true := by decide +kernel
/-- Rows 160664 to 160671. -/
theorem rows115 : run test 160664 8 = true := by decide +kernel
/-- Rows 160672 to 160679. -/
theorem rows116 : run test 160672 8 = true := by decide +kernel
/-- Rows 160680 to 160687. -/
theorem rows117 : run test 160680 8 = true := by decide +kernel
/-- Rows 160688 to 160695. -/
theorem rows118 : run test 160688 8 = true := by decide +kernel
/-- Rows 160696 to 160703. -/
theorem rows119 : run test 160696 8 = true := by decide +kernel
/-- Rows 160704 to 160711. -/
theorem rows120 : run test 160704 8 = true := by decide +kernel
/-- Rows 160712 to 160719. -/
theorem rows121 : run test 160712 8 = true := by decide +kernel
/-- Rows 160720 to 160727. -/
theorem rows122 : run test 160720 8 = true := by decide +kernel
/-- Rows 160728 to 160735. -/
theorem rows123 : run test 160728 8 = true := by decide +kernel
/-- Rows 160736 to 160743. -/
theorem rows124 : run test 160736 8 = true := by decide +kernel
/-- Rows 160744 to 160751. -/
theorem rows125 : run test 160744 8 = true := by decide +kernel
/-- Rows 160752 to 160759. -/
theorem rows126 : run test 160752 8 = true := by decide +kernel
/-- Rows 160760 to 160767. -/
theorem rows127 : run test 160760 8 = true := by decide +kernel

/-- Rows 159744 to 159871 pass. -/
theorem upto0016 : Upto test 159744 128 :=
  Upto.nil (p := test) (a := 159744) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 159744 to 159999 pass. -/
theorem upto0032 : Upto test 159744 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 159744 to 160127 pass. -/
theorem upto0048 : Upto test 159744 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 159744 to 160255 pass. -/
theorem upto0064 : Upto test 159744 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 159744 to 160383 pass. -/
theorem upto0080 : Upto test 159744 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 159744 to 160511 pass. -/
theorem upto0096 : Upto test 159744 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 159744 to 160639 pass. -/
theorem upto0112 : Upto test 159744 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 159744 to 160767 pass. -/
theorem rows : Upto test 159744 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part156
