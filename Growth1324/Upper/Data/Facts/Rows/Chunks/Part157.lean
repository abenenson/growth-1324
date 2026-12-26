import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part113

/-! Rows 160768 to 161791 of the row test, window 157 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part157` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part157
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[477,478,479,480,481,626,627,628,629,630,631],[157],[59,60,78,79],
    [6804,6805,6806,6807,6808,6809,6810,6811,6812,6813,6814,6815,6816,6817,6818,6819,6820,6821,6822,6823,6824,6825,
    6826,6827,6828,6829,6830,6831,6832,6833,6834,6835,6836,6837,6838,6839,6840,6841,6842,6843,6844,6846,6847,6848,
    6849,6850,6851,6852,6853,6854,6856,6857,6858,6859,6860,6861,6862,6863,6864,6865,6866,6867,6868,6869,6870,6871,
    6872,6873,6874,6875,6876,6877,6878,6879,6880,6881,6882,6883,6884,6885,6886,6887,6888,6889,6890,6891,6892,6893,
    6894,6895,6896,6897,6898,6899,6900,6901,6902,6903,6904,6905,6906,6907,6908,6909,6910,6911,6912,6913,6914,6915,
    6916,6917,6918,6919,6920,6921,6922,6923,6924,6925,6926,6927,6928,6929,6930,6931,6932,6933,8823,8824,8825,8826,
    8827,8828,8829,8830,8831,8832,8833,8834,8835,8836,8837,8838,8840,8841,8842,8843,8844,8845,8846,8847,8848,8849,
    8850,8851,8852,8853,8854,8855,8856,8857,8858,8859,8860,8861,8862,8863,8864,8865,8866,8867,8868,8869,8870,8871,
    8872,8873,8874,8875,8876,8877,8878,8879,8880,8881,8882],[59,60,78,79],[553,554,555,604,605],[19],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 626 (.fork 479 (.fork 478 (.fork 477 (.one 477 Edges.chunk00477) (.one 478
    Edges.chunk00478)) (.one 479 Edges.chunk00479)) (.fork 481 (.fork 480 (.one 480 Edges.chunk00480) (.one 481
    Edges.chunk00481)) (.one 626 Edges.chunk00626))) (.fork 629 (.fork 628 (.fork 627 (.one 627 Edges.chunk00627)
    (.one 628 Edges.chunk00628)) (.one 629 Edges.chunk00629)) (.fork 630 (.one 630 Edges.chunk00630) (.one 631
    Edges.chunk00631))))
  gauge := ChunkTree.get (.one 157 Gauges.chunk00157)
  start := ChunkTree.get (.fork 60 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60 OutputStarts.chunk00060))
    (.fork 78 (.one 78 OutputStarts.chunk00078) (.one 79 OutputStarts.chunk00079)))
  out := ChunkTree.get (.fork 6899 (.fork 6851 (.fork 6827 (.fork 6815 (.fork 6809 (.fork 6806 (.fork 6805
    (.fork 6804 (.one 6804 Outputs.chunk06804) (.one 6805 Outputs.chunk06805)) (.one 6806 Outputs.chunk06806))
    (.fork 6808 (.fork 6807 (.one 6807 Outputs.chunk06807) (.one 6808 Outputs.chunk06808)) (.one 6809
    Outputs.chunk06809))) (.fork 6812 (.fork 6811 (.fork 6810 (.one 6810 Outputs.chunk06810) (.one 6811
    Outputs.chunk06811)) (.one 6812 Outputs.chunk06812)) (.fork 6814 (.fork 6813 (.one 6813 Outputs.chunk06813)
    (.one 6814 Outputs.chunk06814)) (.one 6815 Outputs.chunk06815)))) (.fork 6821 (.fork 6818 (.fork 6817 (.fork 6816
    (.one 6816 Outputs.chunk06816) (.one 6817 Outputs.chunk06817)) (.one 6818 Outputs.chunk06818)) (.fork 6820
    (.fork 6819 (.one 6819 Outputs.chunk06819) (.one 6820 Outputs.chunk06820)) (.one 6821 Outputs.chunk06821)))
    (.fork 6824 (.fork 6823 (.fork 6822 (.one 6822 Outputs.chunk06822) (.one 6823 Outputs.chunk06823)) (.one 6824
    Outputs.chunk06824)) (.fork 6826 (.fork 6825 (.one 6825 Outputs.chunk06825) (.one 6826 Outputs.chunk06826))
    (.one 6827 Outputs.chunk06827))))) (.fork 6839 (.fork 6833 (.fork 6830 (.fork 6829 (.fork 6828 (.one 6828
    Outputs.chunk06828) (.one 6829 Outputs.chunk06829)) (.one 6830 Outputs.chunk06830)) (.fork 6832 (.fork 6831
    (.one 6831 Outputs.chunk06831) (.one 6832 Outputs.chunk06832)) (.one 6833 Outputs.chunk06833))) (.fork 6836
    (.fork 6835 (.fork 6834 (.one 6834 Outputs.chunk06834) (.one 6835 Outputs.chunk06835)) (.one 6836
    Outputs.chunk06836)) (.fork 6838 (.fork 6837 (.one 6837 Outputs.chunk06837) (.one 6838 Outputs.chunk06838))
    (.one 6839 Outputs.chunk06839)))) (.fork 6846 (.fork 6842 (.fork 6841 (.fork 6840 (.one 6840 Outputs.chunk06840)
    (.one 6841 Outputs.chunk06841)) (.one 6842 Outputs.chunk06842)) (.fork 6844 (.fork 6843 (.one 6843
    Outputs.chunk06843) (.one 6844 Outputs.chunk06844)) (.one 6846 Outputs.chunk06846))) (.fork 6849 (.fork 6848
    (.fork 6847 (.one 6847 Outputs.chunk06847) (.one 6848 Outputs.chunk06848)) (.one 6849 Outputs.chunk06849))
    (.fork 6850 (.one 6850 Outputs.chunk06850) (.one 6851 Outputs.chunk06851)))))) (.fork 6876 (.fork 6864
    (.fork 6858 (.fork 6854 (.fork 6853 (.fork 6852 (.one 6852 Outputs.chunk06852) (.one 6853 Outputs.chunk06853))
    (.one 6854 Outputs.chunk06854)) (.fork 6857 (.fork 6856 (.one 6856 Outputs.chunk06856) (.one 6857
    Outputs.chunk06857)) (.one 6858 Outputs.chunk06858))) (.fork 6861 (.fork 6860 (.fork 6859 (.one 6859
    Outputs.chunk06859) (.one 6860 Outputs.chunk06860)) (.one 6861 Outputs.chunk06861)) (.fork 6863 (.fork 6862
    (.one 6862 Outputs.chunk06862) (.one 6863 Outputs.chunk06863)) (.one 6864 Outputs.chunk06864)))) (.fork 6870
    (.fork 6867 (.fork 6866 (.fork 6865 (.one 6865 Outputs.chunk06865) (.one 6866 Outputs.chunk06866)) (.one 6867
    Outputs.chunk06867)) (.fork 6869 (.fork 6868 (.one 6868 Outputs.chunk06868) (.one 6869 Outputs.chunk06869))
    (.one 6870 Outputs.chunk06870))) (.fork 6873 (.fork 6872 (.fork 6871 (.one 6871 Outputs.chunk06871) (.one 6872
    Outputs.chunk06872)) (.one 6873 Outputs.chunk06873)) (.fork 6875 (.fork 6874 (.one 6874 Outputs.chunk06874)
    (.one 6875 Outputs.chunk06875)) (.one 6876 Outputs.chunk06876))))) (.fork 6888 (.fork 6882 (.fork 6879
    (.fork 6878 (.fork 6877 (.one 6877 Outputs.chunk06877) (.one 6878 Outputs.chunk06878)) (.one 6879
    Outputs.chunk06879)) (.fork 6881 (.fork 6880 (.one 6880 Outputs.chunk06880) (.one 6881 Outputs.chunk06881))
    (.one 6882 Outputs.chunk06882))) (.fork 6885 (.fork 6884 (.fork 6883 (.one 6883 Outputs.chunk06883) (.one 6884
    Outputs.chunk06884)) (.one 6885 Outputs.chunk06885)) (.fork 6887 (.fork 6886 (.one 6886 Outputs.chunk06886)
    (.one 6887 Outputs.chunk06887)) (.one 6888 Outputs.chunk06888)))) (.fork 6894 (.fork 6891 (.fork 6890 (.fork 6889
    (.one 6889 Outputs.chunk06889) (.one 6890 Outputs.chunk06890)) (.one 6891 Outputs.chunk06891)) (.fork 6893
    (.fork 6892 (.one 6892 Outputs.chunk06892) (.one 6893 Outputs.chunk06893)) (.one 6894 Outputs.chunk06894)))
    (.fork 6897 (.fork 6896 (.fork 6895 (.one 6895 Outputs.chunk06895) (.one 6896 Outputs.chunk06896)) (.one 6897
    Outputs.chunk06897)) (.fork 6898 (.one 6898 Outputs.chunk06898) (.one 6899 Outputs.chunk06899))))))) (.fork 8835
    (.fork 6923 (.fork 6911 (.fork 6905 (.fork 6902 (.fork 6901 (.fork 6900 (.one 6900 Outputs.chunk06900) (.one 6901
    Outputs.chunk06901)) (.one 6902 Outputs.chunk06902)) (.fork 6904 (.fork 6903 (.one 6903 Outputs.chunk06903)
    (.one 6904 Outputs.chunk06904)) (.one 6905 Outputs.chunk06905))) (.fork 6908 (.fork 6907 (.fork 6906 (.one 6906
    Outputs.chunk06906) (.one 6907 Outputs.chunk06907)) (.one 6908 Outputs.chunk06908)) (.fork 6910 (.fork 6909
    (.one 6909 Outputs.chunk06909) (.one 6910 Outputs.chunk06910)) (.one 6911 Outputs.chunk06911)))) (.fork 6917
    (.fork 6914 (.fork 6913 (.fork 6912 (.one 6912 Outputs.chunk06912) (.one 6913 Outputs.chunk06913)) (.one 6914
    Outputs.chunk06914)) (.fork 6916 (.fork 6915 (.one 6915 Outputs.chunk06915) (.one 6916 Outputs.chunk06916))
    (.one 6917 Outputs.chunk06917))) (.fork 6920 (.fork 6919 (.fork 6918 (.one 6918 Outputs.chunk06918) (.one 6919
    Outputs.chunk06919)) (.one 6920 Outputs.chunk06920)) (.fork 6922 (.fork 6921 (.one 6921 Outputs.chunk06921)
    (.one 6922 Outputs.chunk06922)) (.one 6923 Outputs.chunk06923))))) (.fork 8824 (.fork 6929 (.fork 6926
    (.fork 6925 (.fork 6924 (.one 6924 Outputs.chunk06924) (.one 6925 Outputs.chunk06925)) (.one 6926
    Outputs.chunk06926)) (.fork 6928 (.fork 6927 (.one 6927 Outputs.chunk06927) (.one 6928 Outputs.chunk06928))
    (.one 6929 Outputs.chunk06929))) (.fork 6932 (.fork 6931 (.fork 6930 (.one 6930 Outputs.chunk06930) (.one 6931
    Outputs.chunk06931)) (.one 6932 Outputs.chunk06932)) (.fork 8823 (.fork 6933 (.one 6933 Outputs.chunk06933)
    (.one 8823 Outputs.chunk08823)) (.one 8824 Outputs.chunk08824)))) (.fork 8830 (.fork 8827 (.fork 8826 (.fork 8825
    (.one 8825 Outputs.chunk08825) (.one 8826 Outputs.chunk08826)) (.one 8827 Outputs.chunk08827)) (.fork 8829
    (.fork 8828 (.one 8828 Outputs.chunk08828) (.one 8829 Outputs.chunk08829)) (.one 8830 Outputs.chunk08830)))
    (.fork 8833 (.fork 8832 (.fork 8831 (.one 8831 Outputs.chunk08831) (.one 8832 Outputs.chunk08832)) (.one 8833
    Outputs.chunk08833)) (.fork 8834 (.one 8834 Outputs.chunk08834) (.one 8835 Outputs.chunk08835)))))) (.fork 8859
    (.fork 8848 (.fork 8842 (.fork 8838 (.fork 8837 (.fork 8836 (.one 8836 Outputs.chunk08836) (.one 8837
    Outputs.chunk08837)) (.one 8838 Outputs.chunk08838)) (.fork 8841 (.fork 8840 (.one 8840 Outputs.chunk08840)
    (.one 8841 Outputs.chunk08841)) (.one 8842 Outputs.chunk08842))) (.fork 8845 (.fork 8844 (.fork 8843 (.one 8843
    Outputs.chunk08843) (.one 8844 Outputs.chunk08844)) (.one 8845 Outputs.chunk08845)) (.fork 8847 (.fork 8846
    (.one 8846 Outputs.chunk08846) (.one 8847 Outputs.chunk08847)) (.one 8848 Outputs.chunk08848)))) (.fork 8854
    (.fork 8851 (.fork 8850 (.fork 8849 (.one 8849 Outputs.chunk08849) (.one 8850 Outputs.chunk08850)) (.one 8851
    Outputs.chunk08851)) (.fork 8853 (.fork 8852 (.one 8852 Outputs.chunk08852) (.one 8853 Outputs.chunk08853))
    (.one 8854 Outputs.chunk08854))) (.fork 8857 (.fork 8856 (.fork 8855 (.one 8855 Outputs.chunk08855) (.one 8856
    Outputs.chunk08856)) (.one 8857 Outputs.chunk08857)) (.fork 8858 (.one 8858 Outputs.chunk08858) (.one 8859
    Outputs.chunk08859))))) (.fork 8871 (.fork 8865 (.fork 8862 (.fork 8861 (.fork 8860 (.one 8860
    Outputs.chunk08860) (.one 8861 Outputs.chunk08861)) (.one 8862 Outputs.chunk08862)) (.fork 8864 (.fork 8863
    (.one 8863 Outputs.chunk08863) (.one 8864 Outputs.chunk08864)) (.one 8865 Outputs.chunk08865))) (.fork 8868
    (.fork 8867 (.fork 8866 (.one 8866 Outputs.chunk08866) (.one 8867 Outputs.chunk08867)) (.one 8868
    Outputs.chunk08868)) (.fork 8870 (.fork 8869 (.one 8869 Outputs.chunk08869) (.one 8870 Outputs.chunk08870))
    (.one 8871 Outputs.chunk08871)))) (.fork 8877 (.fork 8874 (.fork 8873 (.fork 8872 (.one 8872 Outputs.chunk08872)
    (.one 8873 Outputs.chunk08873)) (.one 8874 Outputs.chunk08874)) (.fork 8876 (.fork 8875 (.one 8875
    Outputs.chunk08875) (.one 8876 Outputs.chunk08876)) (.one 8877 Outputs.chunk08877))) (.fork 8880 (.fork 8879
    (.fork 8878 (.one 8878 Outputs.chunk08878) (.one 8879 Outputs.chunk08879)) (.one 8880 Outputs.chunk08880))
    (.fork 8881 (.one 8881 Outputs.chunk08881) (.one 8882 Outputs.chunk08882))))))))
  cstart := ChunkTree.get (.fork 60 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 60 CopyStarts.chunk00060))
    (.fork 78 (.one 78 CopyStarts.chunk00078) (.one 79 CopyStarts.chunk00079)))
  copy := ChunkTree.get (.fork 555 (.fork 554 (.fork 553 (.one 553 Copies.chunk00553) (.one 554 Copies.chunk00554))
    (.one 555 Copies.chunk00555)) (.fork 604 (.one 604 Copies.chunk00604) (.one 605 Copies.chunk00605)))
  label := ChunkTree.get (.one 19 Labels.chunk00019)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 160768 to 160775. -/
theorem rows000 : run test 160768 8 = true := by decide +kernel
/-- Rows 160776 to 160783. -/
theorem rows001 : run test 160776 8 = true := by decide +kernel
/-- Rows 160784 to 160791. -/
theorem rows002 : run test 160784 8 = true := by decide +kernel
/-- Rows 160792 to 160799. -/
theorem rows003 : run test 160792 8 = true := by decide +kernel
/-- Rows 160800 to 160807. -/
theorem rows004 : run test 160800 8 = true := by decide +kernel
/-- Rows 160808 to 160815. -/
theorem rows005 : run test 160808 8 = true := by decide +kernel
/-- Rows 160816 to 160823. -/
theorem rows006 : run test 160816 8 = true := by decide +kernel
/-- Rows 160824 to 160831. -/
theorem rows007 : run test 160824 8 = true := by decide +kernel
/-- Rows 160832 to 160839. -/
theorem rows008 : run test 160832 8 = true := by decide +kernel
/-- Rows 160840 to 160847. -/
theorem rows009 : run test 160840 8 = true := by decide +kernel
/-- Rows 160848 to 160855. -/
theorem rows010 : run test 160848 8 = true := by decide +kernel
/-- Rows 160856 to 160863. -/
theorem rows011 : run test 160856 8 = true := by decide +kernel
/-- Rows 160864 to 160871. -/
theorem rows012 : run test 160864 8 = true := by decide +kernel
/-- Rows 160872 to 160879. -/
theorem rows013 : run test 160872 8 = true := by decide +kernel
/-- Rows 160880 to 160887. -/
theorem rows014 : run test 160880 8 = true := by decide +kernel
/-- Rows 160888 to 160895. -/
theorem rows015 : run test 160888 8 = true := by decide +kernel
/-- Rows 160896 to 160903. -/
theorem rows016 : run test 160896 8 = true := by decide +kernel
/-- Rows 160904 to 160911. -/
theorem rows017 : run test 160904 8 = true := by decide +kernel
/-- Rows 160912 to 160919. -/
theorem rows018 : run test 160912 8 = true := by decide +kernel
/-- Rows 160920 to 160927. -/
theorem rows019 : run test 160920 8 = true := by decide +kernel
/-- Rows 160928 to 160935. -/
theorem rows020 : run test 160928 8 = true := by decide +kernel
/-- Rows 160936 to 160943. -/
theorem rows021 : run test 160936 8 = true := by decide +kernel
/-- Rows 160944 to 160951. -/
theorem rows022 : run test 160944 8 = true := by decide +kernel
/-- Rows 160952 to 160959. -/
theorem rows023 : run test 160952 8 = true := by decide +kernel
/-- Rows 160960 to 160967. -/
theorem rows024 : run test 160960 8 = true := by decide +kernel
/-- Rows 160968 to 160975. -/
theorem rows025 : run test 160968 8 = true := by decide +kernel
/-- Rows 160976 to 160983. -/
theorem rows026 : run test 160976 8 = true := by decide +kernel
/-- Rows 160984 to 160991. -/
theorem rows027 : run test 160984 8 = true := by decide +kernel
/-- Rows 160992 to 160999. -/
theorem rows028 : run test 160992 8 = true := by decide +kernel
/-- Rows 161000 to 161007. -/
theorem rows029 : run test 161000 8 = true := by decide +kernel
/-- Rows 161008 to 161015. -/
theorem rows030 : run test 161008 8 = true := by decide +kernel
/-- Rows 161016 to 161023. -/
theorem rows031 : run test 161016 8 = true := by decide +kernel
/-- Rows 161024 to 161031. -/
theorem rows032 : run test 161024 8 = true := by decide +kernel
/-- Rows 161032 to 161039. -/
theorem rows033 : run test 161032 8 = true := by decide +kernel
/-- Rows 161040 to 161047. -/
theorem rows034 : run test 161040 8 = true := by decide +kernel
/-- Rows 161048 to 161055. -/
theorem rows035 : run test 161048 8 = true := by decide +kernel
/-- Rows 161056 to 161063. -/
theorem rows036 : run test 161056 8 = true := by decide +kernel
/-- Rows 161064 to 161071. -/
theorem rows037 : run test 161064 8 = true := by decide +kernel
/-- Rows 161072 to 161079. -/
theorem rows038 : run test 161072 8 = true := by decide +kernel
/-- Rows 161080 to 161087. -/
theorem rows039 : run test 161080 8 = true := by decide +kernel
/-- Rows 161088 to 161095. -/
theorem rows040 : run test 161088 8 = true := by decide +kernel
/-- Rows 161096 to 161103. -/
theorem rows041 : run test 161096 8 = true := by decide +kernel
/-- Rows 161104 to 161111. -/
theorem rows042 : run test 161104 8 = true := by decide +kernel
/-- Rows 161112 to 161119. -/
theorem rows043 : run test 161112 8 = true := by decide +kernel
/-- Rows 161120 to 161127. -/
theorem rows044 : run test 161120 8 = true := by decide +kernel
/-- Rows 161128 to 161135. -/
theorem rows045 : run test 161128 8 = true := by decide +kernel
/-- Rows 161136 to 161143. -/
theorem rows046 : run test 161136 8 = true := by decide +kernel
/-- Rows 161144 to 161151. -/
theorem rows047 : run test 161144 8 = true := by decide +kernel
/-- Rows 161152 to 161159. -/
theorem rows048 : run test 161152 8 = true := by decide +kernel
/-- Rows 161160 to 161167. -/
theorem rows049 : run test 161160 8 = true := by decide +kernel
/-- Rows 161168 to 161175. -/
theorem rows050 : run test 161168 8 = true := by decide +kernel
/-- Rows 161176 to 161183. -/
theorem rows051 : run test 161176 8 = true := by decide +kernel
/-- Rows 161184 to 161191. -/
theorem rows052 : run test 161184 8 = true := by decide +kernel
/-- Rows 161192 to 161199. -/
theorem rows053 : run test 161192 8 = true := by decide +kernel
/-- Rows 161200 to 161207. -/
theorem rows054 : run test 161200 8 = true := by decide +kernel
/-- Rows 161208 to 161215. -/
theorem rows055 : run test 161208 8 = true := by decide +kernel
/-- Rows 161216 to 161223. -/
theorem rows056 : run test 161216 8 = true := by decide +kernel
/-- Rows 161224 to 161231. -/
theorem rows057 : run test 161224 8 = true := by decide +kernel
/-- Rows 161232 to 161239. -/
theorem rows058 : run test 161232 8 = true := by decide +kernel
/-- Rows 161240 to 161247. -/
theorem rows059 : run test 161240 8 = true := by decide +kernel
/-- Rows 161248 to 161255. -/
theorem rows060 : run test 161248 8 = true := by decide +kernel
/-- Rows 161256 to 161263. -/
theorem rows061 : run test 161256 8 = true := by decide +kernel
/-- Rows 161264 to 161271. -/
theorem rows062 : run test 161264 8 = true := by decide +kernel
/-- Rows 161272 to 161279. -/
theorem rows063 : run test 161272 8 = true := by decide +kernel
/-- Rows 161280 to 161287. -/
theorem rows064 : run test 161280 8 = true := by decide +kernel
/-- Rows 161288 to 161295. -/
theorem rows065 : run test 161288 8 = true := by decide +kernel
/-- Rows 161296 to 161303. -/
theorem rows066 : run test 161296 8 = true := by decide +kernel
/-- Rows 161304 to 161311. -/
theorem rows067 : run test 161304 8 = true := by decide +kernel
/-- Rows 161312 to 161319. -/
theorem rows068 : run test 161312 8 = true := by decide +kernel
/-- Rows 161320 to 161327. -/
theorem rows069 : run test 161320 8 = true := by decide +kernel
/-- Rows 161328 to 161335. -/
theorem rows070 : run test 161328 8 = true := by decide +kernel
/-- Rows 161336 to 161343. -/
theorem rows071 : run test 161336 8 = true := by decide +kernel
/-- Rows 161344 to 161351. -/
theorem rows072 : run test 161344 8 = true := by decide +kernel
/-- Rows 161352 to 161359. -/
theorem rows073 : run test 161352 8 = true := by decide +kernel
/-- Rows 161360 to 161367. -/
theorem rows074 : run test 161360 8 = true := by decide +kernel
/-- Rows 161368 to 161375. -/
theorem rows075 : run test 161368 8 = true := by decide +kernel
/-- Rows 161376 to 161383. -/
theorem rows076 : run test 161376 8 = true := by decide +kernel
/-- Rows 161384 to 161391. -/
theorem rows077 : run test 161384 8 = true := by decide +kernel
/-- Rows 161392 to 161399. -/
theorem rows078 : run test 161392 8 = true := by decide +kernel
/-- Rows 161400 to 161407. -/
theorem rows079 : run test 161400 8 = true := by decide +kernel
/-- Rows 161408 to 161415. -/
theorem rows080 : run test 161408 8 = true := by decide +kernel
/-- Rows 161416 to 161423. -/
theorem rows081 : run test 161416 8 = true := by decide +kernel
/-- Rows 161424 to 161431. -/
theorem rows082 : run test 161424 8 = true := by decide +kernel
/-- Rows 161432 to 161439. -/
theorem rows083 : run test 161432 8 = true := by decide +kernel
/-- Rows 161440 to 161447. -/
theorem rows084 : run test 161440 8 = true := by decide +kernel
/-- Rows 161448 to 161455. -/
theorem rows085 : run test 161448 8 = true := by decide +kernel
/-- Rows 161456 to 161463. -/
theorem rows086 : run test 161456 8 = true := by decide +kernel
/-- Rows 161464 to 161471. -/
theorem rows087 : run test 161464 8 = true := by decide +kernel
/-- Rows 161472 to 161479. -/
theorem rows088 : run test 161472 8 = true := by decide +kernel
/-- Rows 161480 to 161487. -/
theorem rows089 : run test 161480 8 = true := by decide +kernel
/-- Rows 161488 to 161495. -/
theorem rows090 : run test 161488 8 = true := by decide +kernel
/-- Rows 161496 to 161503. -/
theorem rows091 : run test 161496 8 = true := by decide +kernel
/-- Rows 161504 to 161511. -/
theorem rows092 : run test 161504 8 = true := by decide +kernel
/-- Rows 161512 to 161519. -/
theorem rows093 : run test 161512 8 = true := by decide +kernel
/-- Rows 161520 to 161527. -/
theorem rows094 : run test 161520 8 = true := by decide +kernel
/-- Rows 161528 to 161535. -/
theorem rows095 : run test 161528 8 = true := by decide +kernel
/-- Rows 161536 to 161543. -/
theorem rows096 : run test 161536 8 = true := by decide +kernel
/-- Rows 161544 to 161551. -/
theorem rows097 : run test 161544 8 = true := by decide +kernel
/-- Rows 161552 to 161559. -/
theorem rows098 : run test 161552 8 = true := by decide +kernel
/-- Rows 161560 to 161567. -/
theorem rows099 : run test 161560 8 = true := by decide +kernel
/-- Rows 161568 to 161575. -/
theorem rows100 : run test 161568 8 = true := by decide +kernel
/-- Rows 161576 to 161583. -/
theorem rows101 : run test 161576 8 = true := by decide +kernel
/-- Rows 161584 to 161591. -/
theorem rows102 : run test 161584 8 = true := by decide +kernel
/-- Rows 161592 to 161599. -/
theorem rows103 : run test 161592 8 = true := by decide +kernel
/-- Rows 161600 to 161607. -/
theorem rows104 : run test 161600 8 = true := by decide +kernel
/-- Rows 161608 to 161615. -/
theorem rows105 : run test 161608 8 = true := by decide +kernel
/-- Rows 161616 to 161623. -/
theorem rows106 : run test 161616 8 = true := by decide +kernel
/-- Rows 161624 to 161631. -/
theorem rows107 : run test 161624 8 = true := by decide +kernel
/-- Rows 161632 to 161639. -/
theorem rows108 : run test 161632 8 = true := by decide +kernel
/-- Rows 161640 to 161647. -/
theorem rows109 : run test 161640 8 = true := by decide +kernel
/-- Rows 161648 to 161655. -/
theorem rows110 : run test 161648 8 = true := by decide +kernel
/-- Rows 161656 to 161663. -/
theorem rows111 : run test 161656 8 = true := by decide +kernel
/-- Rows 161664 to 161671. -/
theorem rows112 : run test 161664 8 = true := by decide +kernel
/-- Rows 161672 to 161679. -/
theorem rows113 : run test 161672 8 = true := by decide +kernel
/-- Rows 161680 to 161687. -/
theorem rows114 : run test 161680 8 = true := by decide +kernel
/-- Rows 161688 to 161695. -/
theorem rows115 : run test 161688 8 = true := by decide +kernel
/-- Rows 161696 to 161703. -/
theorem rows116 : run test 161696 8 = true := by decide +kernel
/-- Rows 161704 to 161711. -/
theorem rows117 : run test 161704 8 = true := by decide +kernel
/-- Rows 161712 to 161719. -/
theorem rows118 : run test 161712 8 = true := by decide +kernel
/-- Rows 161720 to 161727. -/
theorem rows119 : run test 161720 8 = true := by decide +kernel
/-- Rows 161728 to 161735. -/
theorem rows120 : run test 161728 8 = true := by decide +kernel
/-- Rows 161736 to 161743. -/
theorem rows121 : run test 161736 8 = true := by decide +kernel
/-- Rows 161744 to 161751. -/
theorem rows122 : run test 161744 8 = true := by decide +kernel
/-- Rows 161752 to 161759. -/
theorem rows123 : run test 161752 8 = true := by decide +kernel
/-- Rows 161760 to 161767. -/
theorem rows124 : run test 161760 8 = true := by decide +kernel
/-- Rows 161768 to 161775. -/
theorem rows125 : run test 161768 8 = true := by decide +kernel
/-- Rows 161776 to 161783. -/
theorem rows126 : run test 161776 8 = true := by decide +kernel
/-- Rows 161784 to 161791. -/
theorem rows127 : run test 161784 8 = true := by decide +kernel

/-- Rows 160768 to 160895 pass. -/
theorem upto0016 : Upto test 160768 128 :=
  Upto.nil (p := test) (a := 160768) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 160768 to 161023 pass. -/
theorem upto0032 : Upto test 160768 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 160768 to 161151 pass. -/
theorem upto0048 : Upto test 160768 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 160768 to 161279 pass. -/
theorem upto0064 : Upto test 160768 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 160768 to 161407 pass. -/
theorem upto0080 : Upto test 160768 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 160768 to 161535 pass. -/
theorem upto0096 : Upto test 160768 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 160768 to 161663 pass. -/
theorem upto0112 : Upto test 160768 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 160768 to 161791 pass. -/
theorem rows : Upto test 160768 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part157
