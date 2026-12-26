import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part133

/-! Rows 196608 to 197631 of the row test, window 192 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part192` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part192
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[477,478,479,480,481,732,733,766,767,768,769,770,771],[192],[59,60,91,
    95,96],[6813,6814,6815,6816,6817,6818,6819,6820,6821,6822,6823,6824,6825,6826,6827,6828,6829,6830,6831,6832,6833,
    6834,6835,6836,6837,6838,6839,6840,6841,6842,6843,6844,6846,6847,6848,6849,6850,6851,6852,6853,6854,6856,6857,
    6858,6859,6860,6861,6862,6863,6864,6865,6866,6867,6868,6869,6870,6871,6872,6873,6874,6875,6876,6877,6878,6879,
    6880,6881,6882,6883,6884,6885,6886,6887,6888,6889,6890,6891,6892,6893,6894,6895,6896,6897,6898,6899,6900,6901,
    6902,6903,6904,6905,6906,6907,6908,6909,6910,6911,6912,6913,6914,6915,6916,6917,6918,6919,6920,6921,6922,6923,
    6924,6925,6926,6927,6928,6929,6930,6931,6932,6933,6934,6935,6936,6937,6938,6939,6940,6941,6942,9949,9950,9951,
    9952,9953,9955,9956,9958,9959,9960,9961,9962,9963,9964,9965,9966,9967,9968,9969,9970,10380,10381,10382,10383,
    10384,10385,10386,10387,10388,10389,10390,10391,10392,10393,10394,10395,10397,10398,10399,10400,10401,10402,10403,
    10404,10405,10406,10407,10408,10409,10410,10411,10412,10413,10414,10415,10416,10417,10418,10419,10420,10421,10422,
    10423,10424,10425,10426,10427,10428,10429,10430,10431,10432,10433,10434,10435,10436,10437,10438,10439,10440],[59,
    60,91,95,96],[553,554,555,701,702,737,738],[32],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 733 (.fork 480 (.fork 478 (.fork 477 (.one 477 Edges.chunk00477) (.one 478
    Edges.chunk00478)) (.fork 479 (.one 479 Edges.chunk00479) (.one 480 Edges.chunk00480))) (.fork 732 (.fork 481
    (.one 481 Edges.chunk00481) (.one 732 Edges.chunk00732)) (.one 733 Edges.chunk00733))) (.fork 768 (.fork 767
    (.fork 766 (.one 766 Edges.chunk00766) (.one 767 Edges.chunk00767)) (.one 768 Edges.chunk00768)) (.fork 770
    (.fork 769 (.one 769 Edges.chunk00769) (.one 770 Edges.chunk00770)) (.one 771 Edges.chunk00771))))
  gauge := ChunkTree.get (.one 192 Gauges.chunk00192)
  start := ChunkTree.get (.fork 91 (.fork 60 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60
    OutputStarts.chunk00060)) (.one 91 OutputStarts.chunk00091)) (.fork 95 (.one 95 OutputStarts.chunk00095) (.one 96
    OutputStarts.chunk00096)))
  out := ChunkTree.get (.fork 6918 (.fork 6866 (.fork 6838 (.fork 6825 (.fork 6819 (.fork 6816 (.fork 6814
    (.fork 6813 (.one 6813 Outputs.chunk06813) (.one 6814 Outputs.chunk06814)) (.fork 6815 (.one 6815
    Outputs.chunk06815) (.one 6816 Outputs.chunk06816))) (.fork 6818 (.fork 6817 (.one 6817 Outputs.chunk06817)
    (.one 6818 Outputs.chunk06818)) (.one 6819 Outputs.chunk06819))) (.fork 6822 (.fork 6821 (.fork 6820 (.one 6820
    Outputs.chunk06820) (.one 6821 Outputs.chunk06821)) (.one 6822 Outputs.chunk06822)) (.fork 6824 (.fork 6823
    (.one 6823 Outputs.chunk06823) (.one 6824 Outputs.chunk06824)) (.one 6825 Outputs.chunk06825)))) (.fork 6832
    (.fork 6829 (.fork 6827 (.fork 6826 (.one 6826 Outputs.chunk06826) (.one 6827 Outputs.chunk06827)) (.fork 6828
    (.one 6828 Outputs.chunk06828) (.one 6829 Outputs.chunk06829))) (.fork 6831 (.fork 6830 (.one 6830
    Outputs.chunk06830) (.one 6831 Outputs.chunk06831)) (.one 6832 Outputs.chunk06832))) (.fork 6835 (.fork 6834
    (.fork 6833 (.one 6833 Outputs.chunk06833) (.one 6834 Outputs.chunk06834)) (.one 6835 Outputs.chunk06835))
    (.fork 6837 (.fork 6836 (.one 6836 Outputs.chunk06836) (.one 6837 Outputs.chunk06837)) (.one 6838
    Outputs.chunk06838))))) (.fork 6852 (.fork 6846 (.fork 6842 (.fork 6840 (.fork 6839 (.one 6839
    Outputs.chunk06839) (.one 6840 Outputs.chunk06840)) (.fork 6841 (.one 6841 Outputs.chunk06841) (.one 6842
    Outputs.chunk06842))) (.fork 6844 (.fork 6843 (.one 6843 Outputs.chunk06843) (.one 6844 Outputs.chunk06844))
    (.one 6846 Outputs.chunk06846))) (.fork 6849 (.fork 6848 (.fork 6847 (.one 6847 Outputs.chunk06847) (.one 6848
    Outputs.chunk06848)) (.one 6849 Outputs.chunk06849)) (.fork 6851 (.fork 6850 (.one 6850 Outputs.chunk06850)
    (.one 6851 Outputs.chunk06851)) (.one 6852 Outputs.chunk06852)))) (.fork 6860 (.fork 6857 (.fork 6854 (.fork 6853
    (.one 6853 Outputs.chunk06853) (.one 6854 Outputs.chunk06854)) (.fork 6856 (.one 6856 Outputs.chunk06856)
    (.one 6857 Outputs.chunk06857))) (.fork 6859 (.fork 6858 (.one 6858 Outputs.chunk06858) (.one 6859
    Outputs.chunk06859)) (.one 6860 Outputs.chunk06860))) (.fork 6863 (.fork 6862 (.fork 6861 (.one 6861
    Outputs.chunk06861) (.one 6862 Outputs.chunk06862)) (.one 6863 Outputs.chunk06863)) (.fork 6865 (.fork 6864
    (.one 6864 Outputs.chunk06864) (.one 6865 Outputs.chunk06865)) (.one 6866 Outputs.chunk06866)))))) (.fork 6892
    (.fork 6879 (.fork 6873 (.fork 6870 (.fork 6868 (.fork 6867 (.one 6867 Outputs.chunk06867) (.one 6868
    Outputs.chunk06868)) (.fork 6869 (.one 6869 Outputs.chunk06869) (.one 6870 Outputs.chunk06870))) (.fork 6872
    (.fork 6871 (.one 6871 Outputs.chunk06871) (.one 6872 Outputs.chunk06872)) (.one 6873 Outputs.chunk06873)))
    (.fork 6876 (.fork 6875 (.fork 6874 (.one 6874 Outputs.chunk06874) (.one 6875 Outputs.chunk06875)) (.one 6876
    Outputs.chunk06876)) (.fork 6878 (.fork 6877 (.one 6877 Outputs.chunk06877) (.one 6878 Outputs.chunk06878))
    (.one 6879 Outputs.chunk06879)))) (.fork 6886 (.fork 6883 (.fork 6881 (.fork 6880 (.one 6880 Outputs.chunk06880)
    (.one 6881 Outputs.chunk06881)) (.fork 6882 (.one 6882 Outputs.chunk06882) (.one 6883 Outputs.chunk06883)))
    (.fork 6885 (.fork 6884 (.one 6884 Outputs.chunk06884) (.one 6885 Outputs.chunk06885)) (.one 6886
    Outputs.chunk06886))) (.fork 6889 (.fork 6888 (.fork 6887 (.one 6887 Outputs.chunk06887) (.one 6888
    Outputs.chunk06888)) (.one 6889 Outputs.chunk06889)) (.fork 6891 (.fork 6890 (.one 6890 Outputs.chunk06890)
    (.one 6891 Outputs.chunk06891)) (.one 6892 Outputs.chunk06892))))) (.fork 6905 (.fork 6899 (.fork 6896
    (.fork 6894 (.fork 6893 (.one 6893 Outputs.chunk06893) (.one 6894 Outputs.chunk06894)) (.fork 6895 (.one 6895
    Outputs.chunk06895) (.one 6896 Outputs.chunk06896))) (.fork 6898 (.fork 6897 (.one 6897 Outputs.chunk06897)
    (.one 6898 Outputs.chunk06898)) (.one 6899 Outputs.chunk06899))) (.fork 6902 (.fork 6901 (.fork 6900 (.one 6900
    Outputs.chunk06900) (.one 6901 Outputs.chunk06901)) (.one 6902 Outputs.chunk06902)) (.fork 6904 (.fork 6903
    (.one 6903 Outputs.chunk06903) (.one 6904 Outputs.chunk06904)) (.one 6905 Outputs.chunk06905)))) (.fork 6912
    (.fork 6909 (.fork 6907 (.fork 6906 (.one 6906 Outputs.chunk06906) (.one 6907 Outputs.chunk06907)) (.fork 6908
    (.one 6908 Outputs.chunk06908) (.one 6909 Outputs.chunk06909))) (.fork 6911 (.fork 6910 (.one 6910
    Outputs.chunk06910) (.one 6911 Outputs.chunk06911)) (.one 6912 Outputs.chunk06912))) (.fork 6915 (.fork 6914
    (.fork 6913 (.one 6913 Outputs.chunk06913) (.one 6914 Outputs.chunk06914)) (.one 6915 Outputs.chunk06915))
    (.fork 6917 (.fork 6916 (.one 6916 Outputs.chunk06916) (.one 6917 Outputs.chunk06917)) (.one 6918
    Outputs.chunk06918))))))) (.fork 10387 (.fork 9950 (.fork 6931 (.fork 6925 (.fork 6922 (.fork 6920 (.fork 6919
    (.one 6919 Outputs.chunk06919) (.one 6920 Outputs.chunk06920)) (.fork 6921 (.one 6921 Outputs.chunk06921)
    (.one 6922 Outputs.chunk06922))) (.fork 6924 (.fork 6923 (.one 6923 Outputs.chunk06923) (.one 6924
    Outputs.chunk06924)) (.one 6925 Outputs.chunk06925))) (.fork 6928 (.fork 6927 (.fork 6926 (.one 6926
    Outputs.chunk06926) (.one 6927 Outputs.chunk06927)) (.one 6928 Outputs.chunk06928)) (.fork 6930 (.fork 6929
    (.one 6929 Outputs.chunk06929) (.one 6930 Outputs.chunk06930)) (.one 6931 Outputs.chunk06931)))) (.fork 6938
    (.fork 6935 (.fork 6933 (.fork 6932 (.one 6932 Outputs.chunk06932) (.one 6933 Outputs.chunk06933)) (.fork 6934
    (.one 6934 Outputs.chunk06934) (.one 6935 Outputs.chunk06935))) (.fork 6937 (.fork 6936 (.one 6936
    Outputs.chunk06936) (.one 6937 Outputs.chunk06937)) (.one 6938 Outputs.chunk06938))) (.fork 6941 (.fork 6940
    (.fork 6939 (.one 6939 Outputs.chunk06939) (.one 6940 Outputs.chunk06940)) (.one 6941 Outputs.chunk06941))
    (.fork 9949 (.fork 6942 (.one 6942 Outputs.chunk06942) (.one 9949 Outputs.chunk09949)) (.one 9950
    Outputs.chunk09950))))) (.fork 9965 (.fork 9959 (.fork 9955 (.fork 9952 (.fork 9951 (.one 9951
    Outputs.chunk09951) (.one 9952 Outputs.chunk09952)) (.fork 9953 (.one 9953 Outputs.chunk09953) (.one 9955
    Outputs.chunk09955))) (.fork 9958 (.fork 9956 (.one 9956 Outputs.chunk09956) (.one 9958 Outputs.chunk09958))
    (.one 9959 Outputs.chunk09959))) (.fork 9962 (.fork 9961 (.fork 9960 (.one 9960 Outputs.chunk09960) (.one 9961
    Outputs.chunk09961)) (.one 9962 Outputs.chunk09962)) (.fork 9964 (.fork 9963 (.one 9963 Outputs.chunk09963)
    (.one 9964 Outputs.chunk09964)) (.one 9965 Outputs.chunk09965)))) (.fork 10381 (.fork 9969 (.fork 9967
    (.fork 9966 (.one 9966 Outputs.chunk09966) (.one 9967 Outputs.chunk09967)) (.fork 9968 (.one 9968
    Outputs.chunk09968) (.one 9969 Outputs.chunk09969))) (.fork 10380 (.fork 9970 (.one 9970 Outputs.chunk09970)
    (.one 10380 Outputs.chunk10380)) (.one 10381 Outputs.chunk10381))) (.fork 10384 (.fork 10383 (.fork 10382
    (.one 10382 Outputs.chunk10382) (.one 10383 Outputs.chunk10383)) (.one 10384 Outputs.chunk10384)) (.fork 10386
    (.fork 10385 (.one 10385 Outputs.chunk10385) (.one 10386 Outputs.chunk10386)) (.one 10387
    Outputs.chunk10387)))))) (.fork 10414 (.fork 10401 (.fork 10394 (.fork 10391 (.fork 10389 (.fork 10388
    (.one 10388 Outputs.chunk10388) (.one 10389 Outputs.chunk10389)) (.fork 10390 (.one 10390 Outputs.chunk10390)
    (.one 10391 Outputs.chunk10391))) (.fork 10393 (.fork 10392 (.one 10392 Outputs.chunk10392) (.one 10393
    Outputs.chunk10393)) (.one 10394 Outputs.chunk10394))) (.fork 10398 (.fork 10397 (.fork 10395 (.one 10395
    Outputs.chunk10395) (.one 10397 Outputs.chunk10397)) (.one 10398 Outputs.chunk10398)) (.fork 10400 (.fork 10399
    (.one 10399 Outputs.chunk10399) (.one 10400 Outputs.chunk10400)) (.one 10401 Outputs.chunk10401)))) (.fork 10408
    (.fork 10405 (.fork 10403 (.fork 10402 (.one 10402 Outputs.chunk10402) (.one 10403 Outputs.chunk10403))
    (.fork 10404 (.one 10404 Outputs.chunk10404) (.one 10405 Outputs.chunk10405))) (.fork 10407 (.fork 10406
    (.one 10406 Outputs.chunk10406) (.one 10407 Outputs.chunk10407)) (.one 10408 Outputs.chunk10408))) (.fork 10411
    (.fork 10410 (.fork 10409 (.one 10409 Outputs.chunk10409) (.one 10410 Outputs.chunk10410)) (.one 10411
    Outputs.chunk10411)) (.fork 10413 (.fork 10412 (.one 10412 Outputs.chunk10412) (.one 10413 Outputs.chunk10413))
    (.one 10414 Outputs.chunk10414))))) (.fork 10427 (.fork 10421 (.fork 10418 (.fork 10416 (.fork 10415 (.one 10415
    Outputs.chunk10415) (.one 10416 Outputs.chunk10416)) (.fork 10417 (.one 10417 Outputs.chunk10417) (.one 10418
    Outputs.chunk10418))) (.fork 10420 (.fork 10419 (.one 10419 Outputs.chunk10419) (.one 10420 Outputs.chunk10420))
    (.one 10421 Outputs.chunk10421))) (.fork 10424 (.fork 10423 (.fork 10422 (.one 10422 Outputs.chunk10422)
    (.one 10423 Outputs.chunk10423)) (.one 10424 Outputs.chunk10424)) (.fork 10426 (.fork 10425 (.one 10425
    Outputs.chunk10425) (.one 10426 Outputs.chunk10426)) (.one 10427 Outputs.chunk10427)))) (.fork 10434 (.fork 10431
    (.fork 10429 (.fork 10428 (.one 10428 Outputs.chunk10428) (.one 10429 Outputs.chunk10429)) (.fork 10430
    (.one 10430 Outputs.chunk10430) (.one 10431 Outputs.chunk10431))) (.fork 10433 (.fork 10432 (.one 10432
    Outputs.chunk10432) (.one 10433 Outputs.chunk10433)) (.one 10434 Outputs.chunk10434))) (.fork 10437 (.fork 10436
    (.fork 10435 (.one 10435 Outputs.chunk10435) (.one 10436 Outputs.chunk10436)) (.one 10437 Outputs.chunk10437))
    (.fork 10439 (.fork 10438 (.one 10438 Outputs.chunk10438) (.one 10439 Outputs.chunk10439)) (.one 10440
    Outputs.chunk10440))))))))
  cstart := ChunkTree.get (.fork 91 (.fork 60 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 60
    CopyStarts.chunk00060)) (.one 91 CopyStarts.chunk00091)) (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 96
    CopyStarts.chunk00096)))
  copy := ChunkTree.get (.fork 701 (.fork 554 (.fork 553 (.one 553 Copies.chunk00553) (.one 554 Copies.chunk00554))
    (.fork 555 (.one 555 Copies.chunk00555) (.one 701 Copies.chunk00701))) (.fork 737 (.fork 702 (.one 702
    Copies.chunk00702) (.one 737 Copies.chunk00737)) (.one 738 Copies.chunk00738)))
  label := ChunkTree.get (.one 32 Labels.chunk00032)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 196608 to 196615. -/
theorem rows000 : run test 196608 8 = true := by decide +kernel
/-- Rows 196616 to 196623. -/
theorem rows001 : run test 196616 8 = true := by decide +kernel
/-- Rows 196624 to 196631. -/
theorem rows002 : run test 196624 8 = true := by decide +kernel
/-- Rows 196632 to 196639. -/
theorem rows003 : run test 196632 8 = true := by decide +kernel
/-- Rows 196640 to 196647. -/
theorem rows004 : run test 196640 8 = true := by decide +kernel
/-- Rows 196648 to 196655. -/
theorem rows005 : run test 196648 8 = true := by decide +kernel
/-- Rows 196656 to 196663. -/
theorem rows006 : run test 196656 8 = true := by decide +kernel
/-- Rows 196664 to 196671. -/
theorem rows007 : run test 196664 8 = true := by decide +kernel
/-- Rows 196672 to 196679. -/
theorem rows008 : run test 196672 8 = true := by decide +kernel
/-- Rows 196680 to 196687. -/
theorem rows009 : run test 196680 8 = true := by decide +kernel
/-- Rows 196688 to 196695. -/
theorem rows010 : run test 196688 8 = true := by decide +kernel
/-- Rows 196696 to 196703. -/
theorem rows011 : run test 196696 8 = true := by decide +kernel
/-- Rows 196704 to 196711. -/
theorem rows012 : run test 196704 8 = true := by decide +kernel
/-- Rows 196712 to 196719. -/
theorem rows013 : run test 196712 8 = true := by decide +kernel
/-- Rows 196720 to 196727. -/
theorem rows014 : run test 196720 8 = true := by decide +kernel
/-- Rows 196728 to 196735. -/
theorem rows015 : run test 196728 8 = true := by decide +kernel
/-- Rows 196736 to 196743. -/
theorem rows016 : run test 196736 8 = true := by decide +kernel
/-- Rows 196744 to 196751. -/
theorem rows017 : run test 196744 8 = true := by decide +kernel
/-- Rows 196752 to 196759. -/
theorem rows018 : run test 196752 8 = true := by decide +kernel
/-- Rows 196760 to 196767. -/
theorem rows019 : run test 196760 8 = true := by decide +kernel
/-- Rows 196768 to 196775. -/
theorem rows020 : run test 196768 8 = true := by decide +kernel
/-- Rows 196776 to 196783. -/
theorem rows021 : run test 196776 8 = true := by decide +kernel
/-- Rows 196784 to 196791. -/
theorem rows022 : run test 196784 8 = true := by decide +kernel
/-- Rows 196792 to 196799. -/
theorem rows023 : run test 196792 8 = true := by decide +kernel
/-- Rows 196800 to 196807. -/
theorem rows024 : run test 196800 8 = true := by decide +kernel
/-- Rows 196808 to 196815. -/
theorem rows025 : run test 196808 8 = true := by decide +kernel
/-- Rows 196816 to 196823. -/
theorem rows026 : run test 196816 8 = true := by decide +kernel
/-- Rows 196824 to 196831. -/
theorem rows027 : run test 196824 8 = true := by decide +kernel
/-- Rows 196832 to 196839. -/
theorem rows028 : run test 196832 8 = true := by decide +kernel
/-- Rows 196840 to 196847. -/
theorem rows029 : run test 196840 8 = true := by decide +kernel
/-- Rows 196848 to 196855. -/
theorem rows030 : run test 196848 8 = true := by decide +kernel
/-- Rows 196856 to 196863. -/
theorem rows031 : run test 196856 8 = true := by decide +kernel
/-- Rows 196864 to 196871. -/
theorem rows032 : run test 196864 8 = true := by decide +kernel
/-- Rows 196872 to 196879. -/
theorem rows033 : run test 196872 8 = true := by decide +kernel
/-- Rows 196880 to 196887. -/
theorem rows034 : run test 196880 8 = true := by decide +kernel
/-- Rows 196888 to 196895. -/
theorem rows035 : run test 196888 8 = true := by decide +kernel
/-- Rows 196896 to 196903. -/
theorem rows036 : run test 196896 8 = true := by decide +kernel
/-- Rows 196904 to 196911. -/
theorem rows037 : run test 196904 8 = true := by decide +kernel
/-- Rows 196912 to 196919. -/
theorem rows038 : run test 196912 8 = true := by decide +kernel
/-- Rows 196920 to 196927. -/
theorem rows039 : run test 196920 8 = true := by decide +kernel
/-- Rows 196928 to 196935. -/
theorem rows040 : run test 196928 8 = true := by decide +kernel
/-- Rows 196936 to 196943. -/
theorem rows041 : run test 196936 8 = true := by decide +kernel
/-- Rows 196944 to 196951. -/
theorem rows042 : run test 196944 8 = true := by decide +kernel
/-- Rows 196952 to 196959. -/
theorem rows043 : run test 196952 8 = true := by decide +kernel
/-- Rows 196960 to 196967. -/
theorem rows044 : run test 196960 8 = true := by decide +kernel
/-- Rows 196968 to 196975. -/
theorem rows045 : run test 196968 8 = true := by decide +kernel
/-- Rows 196976 to 196983. -/
theorem rows046 : run test 196976 8 = true := by decide +kernel
/-- Rows 196984 to 196991. -/
theorem rows047 : run test 196984 8 = true := by decide +kernel
/-- Rows 196992 to 196999. -/
theorem rows048 : run test 196992 8 = true := by decide +kernel
/-- Rows 197000 to 197007. -/
theorem rows049 : run test 197000 8 = true := by decide +kernel
/-- Rows 197008 to 197015. -/
theorem rows050 : run test 197008 8 = true := by decide +kernel
/-- Rows 197016 to 197023. -/
theorem rows051 : run test 197016 8 = true := by decide +kernel
/-- Rows 197024 to 197031. -/
theorem rows052 : run test 197024 8 = true := by decide +kernel
/-- Rows 197032 to 197039. -/
theorem rows053 : run test 197032 8 = true := by decide +kernel
/-- Rows 197040 to 197047. -/
theorem rows054 : run test 197040 8 = true := by decide +kernel
/-- Rows 197048 to 197055. -/
theorem rows055 : run test 197048 8 = true := by decide +kernel
/-- Rows 197056 to 197063. -/
theorem rows056 : run test 197056 8 = true := by decide +kernel
/-- Rows 197064 to 197071. -/
theorem rows057 : run test 197064 8 = true := by decide +kernel
/-- Rows 197072 to 197079. -/
theorem rows058 : run test 197072 8 = true := by decide +kernel
/-- Rows 197080 to 197087. -/
theorem rows059 : run test 197080 8 = true := by decide +kernel
/-- Rows 197088 to 197095. -/
theorem rows060 : run test 197088 8 = true := by decide +kernel
/-- Rows 197096 to 197103. -/
theorem rows061 : run test 197096 8 = true := by decide +kernel
/-- Rows 197104 to 197111. -/
theorem rows062 : run test 197104 8 = true := by decide +kernel
/-- Rows 197112 to 197119. -/
theorem rows063 : run test 197112 8 = true := by decide +kernel
/-- Rows 197120 to 197127. -/
theorem rows064 : run test 197120 8 = true := by decide +kernel
/-- Rows 197128 to 197135. -/
theorem rows065 : run test 197128 8 = true := by decide +kernel
/-- Rows 197136 to 197143. -/
theorem rows066 : run test 197136 8 = true := by decide +kernel
/-- Rows 197144 to 197151. -/
theorem rows067 : run test 197144 8 = true := by decide +kernel
/-- Rows 197152 to 197159. -/
theorem rows068 : run test 197152 8 = true := by decide +kernel
/-- Rows 197160 to 197167. -/
theorem rows069 : run test 197160 8 = true := by decide +kernel
/-- Rows 197168 to 197175. -/
theorem rows070 : run test 197168 8 = true := by decide +kernel
/-- Rows 197176 to 197183. -/
theorem rows071 : run test 197176 8 = true := by decide +kernel
/-- Rows 197184 to 197191. -/
theorem rows072 : run test 197184 8 = true := by decide +kernel
/-- Rows 197192 to 197199. -/
theorem rows073 : run test 197192 8 = true := by decide +kernel
/-- Rows 197200 to 197207. -/
theorem rows074 : run test 197200 8 = true := by decide +kernel
/-- Rows 197208 to 197215. -/
theorem rows075 : run test 197208 8 = true := by decide +kernel
/-- Rows 197216 to 197223. -/
theorem rows076 : run test 197216 8 = true := by decide +kernel
/-- Rows 197224 to 197231. -/
theorem rows077 : run test 197224 8 = true := by decide +kernel
/-- Rows 197232 to 197239. -/
theorem rows078 : run test 197232 8 = true := by decide +kernel
/-- Rows 197240 to 197247. -/
theorem rows079 : run test 197240 8 = true := by decide +kernel
/-- Rows 197248 to 197255. -/
theorem rows080 : run test 197248 8 = true := by decide +kernel
/-- Rows 197256 to 197263. -/
theorem rows081 : run test 197256 8 = true := by decide +kernel
/-- Rows 197264 to 197271. -/
theorem rows082 : run test 197264 8 = true := by decide +kernel
/-- Rows 197272 to 197279. -/
theorem rows083 : run test 197272 8 = true := by decide +kernel
/-- Rows 197280 to 197287. -/
theorem rows084 : run test 197280 8 = true := by decide +kernel
/-- Rows 197288 to 197295. -/
theorem rows085 : run test 197288 8 = true := by decide +kernel
/-- Rows 197296 to 197303. -/
theorem rows086 : run test 197296 8 = true := by decide +kernel
/-- Rows 197304 to 197311. -/
theorem rows087 : run test 197304 8 = true := by decide +kernel
/-- Rows 197312 to 197319. -/
theorem rows088 : run test 197312 8 = true := by decide +kernel
/-- Rows 197320 to 197327. -/
theorem rows089 : run test 197320 8 = true := by decide +kernel
/-- Rows 197328 to 197335. -/
theorem rows090 : run test 197328 8 = true := by decide +kernel
/-- Rows 197336 to 197343. -/
theorem rows091 : run test 197336 8 = true := by decide +kernel
/-- Rows 197344 to 197351. -/
theorem rows092 : run test 197344 8 = true := by decide +kernel
/-- Rows 197352 to 197359. -/
theorem rows093 : run test 197352 8 = true := by decide +kernel
/-- Rows 197360 to 197367. -/
theorem rows094 : run test 197360 8 = true := by decide +kernel
/-- Rows 197368 to 197375. -/
theorem rows095 : run test 197368 8 = true := by decide +kernel
/-- Rows 197376 to 197383. -/
theorem rows096 : run test 197376 8 = true := by decide +kernel
/-- Rows 197384 to 197391. -/
theorem rows097 : run test 197384 8 = true := by decide +kernel
/-- Rows 197392 to 197399. -/
theorem rows098 : run test 197392 8 = true := by decide +kernel
/-- Rows 197400 to 197407. -/
theorem rows099 : run test 197400 8 = true := by decide +kernel
/-- Rows 197408 to 197415. -/
theorem rows100 : run test 197408 8 = true := by decide +kernel
/-- Rows 197416 to 197423. -/
theorem rows101 : run test 197416 8 = true := by decide +kernel
/-- Rows 197424 to 197431. -/
theorem rows102 : run test 197424 8 = true := by decide +kernel
/-- Rows 197432 to 197439. -/
theorem rows103 : run test 197432 8 = true := by decide +kernel
/-- Rows 197440 to 197447. -/
theorem rows104 : run test 197440 8 = true := by decide +kernel
/-- Rows 197448 to 197455. -/
theorem rows105 : run test 197448 8 = true := by decide +kernel
/-- Rows 197456 to 197463. -/
theorem rows106 : run test 197456 8 = true := by decide +kernel
/-- Rows 197464 to 197471. -/
theorem rows107 : run test 197464 8 = true := by decide +kernel
/-- Rows 197472 to 197479. -/
theorem rows108 : run test 197472 8 = true := by decide +kernel
/-- Rows 197480 to 197487. -/
theorem rows109 : run test 197480 8 = true := by decide +kernel
/-- Rows 197488 to 197495. -/
theorem rows110 : run test 197488 8 = true := by decide +kernel
/-- Rows 197496 to 197503. -/
theorem rows111 : run test 197496 8 = true := by decide +kernel
/-- Rows 197504 to 197511. -/
theorem rows112 : run test 197504 8 = true := by decide +kernel
/-- Rows 197512 to 197519. -/
theorem rows113 : run test 197512 8 = true := by decide +kernel
/-- Rows 197520 to 197527. -/
theorem rows114 : run test 197520 8 = true := by decide +kernel
/-- Rows 197528 to 197535. -/
theorem rows115 : run test 197528 8 = true := by decide +kernel
/-- Rows 197536 to 197543. -/
theorem rows116 : run test 197536 8 = true := by decide +kernel
/-- Rows 197544 to 197551. -/
theorem rows117 : run test 197544 8 = true := by decide +kernel
/-- Rows 197552 to 197559. -/
theorem rows118 : run test 197552 8 = true := by decide +kernel
/-- Rows 197560 to 197567. -/
theorem rows119 : run test 197560 8 = true := by decide +kernel
/-- Rows 197568 to 197575. -/
theorem rows120 : run test 197568 8 = true := by decide +kernel
/-- Rows 197576 to 197583. -/
theorem rows121 : run test 197576 8 = true := by decide +kernel
/-- Rows 197584 to 197591. -/
theorem rows122 : run test 197584 8 = true := by decide +kernel
/-- Rows 197592 to 197599. -/
theorem rows123 : run test 197592 8 = true := by decide +kernel
/-- Rows 197600 to 197607. -/
theorem rows124 : run test 197600 8 = true := by decide +kernel
/-- Rows 197608 to 197615. -/
theorem rows125 : run test 197608 8 = true := by decide +kernel
/-- Rows 197616 to 197623. -/
theorem rows126 : run test 197616 8 = true := by decide +kernel
/-- Rows 197624 to 197631. -/
theorem rows127 : run test 197624 8 = true := by decide +kernel

/-- Rows 196608 to 196735 pass. -/
theorem upto0016 : Upto test 196608 128 :=
  Upto.nil (p := test) (a := 196608) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 196608 to 196863 pass. -/
theorem upto0032 : Upto test 196608 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 196608 to 196991 pass. -/
theorem upto0048 : Upto test 196608 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 196608 to 197119 pass. -/
theorem upto0064 : Upto test 196608 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 196608 to 197247 pass. -/
theorem upto0080 : Upto test 196608 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 196608 to 197375 pass. -/
theorem upto0096 : Upto test 196608 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 196608 to 197503 pass. -/
theorem upto0112 : Upto test 196608 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 196608 to 197631 pass. -/
theorem rows : Upto test 196608 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part192
