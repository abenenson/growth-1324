import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part100
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part117

/-! Rows 167936 to 168959 of the row test, window 164 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part164` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part164
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[530,531,532,543,544,545,638,639,640,654,655,656,657,658,659],[164],
    [66,67,68,79,80,81,82],[7794,7795,7796,7797,7798,7799,7800,7801,7802,7803,7804,7805,7806,7807,7808,7809,7810,7811,
    7812,7813,7814,7815,7816,7817,7818,7819,7820,7821,7822,7823,7824,7825,7826,7827,7828,7829,7830,7831,7832,7833,
    7834,7835,7836,7837,7838,7839,7840,7841,7842,7843,7891,7892,7893,7894,7895,7896,7897,7898,7899,7900,7901,7902,
    7903,7904,7905,7906,7907,7908,7909,7910,7911,7912,7913,7914,7915,7916,7917,7918,7919,7920,7921,7922,7923,7924,
    7925,7926,7927,7928,7929,7930,7931,7932,7933,7934,7935,7936,7937,7938,7939,7940,7941,7942,7943,7944,7945,7946,
    7947,7948,7949,7950,7951,7952,7953,7954,7955,7956,7957,7958,7959,7960,7961,7962,7963,7964,7965,7966,7967,7968,
    7969,8950,8951,8952,8953,8954,8955,8963,8965,8966,8967,8968,8969,8970,8971,8972,8973,9106,9113,9114,9115,9116,
    9117,9118,9119,9120,9121,9122,9123,9124,9125,9126,9127,9128,9129,9130,9131,9132,9133,9134,9135,9136,9137,9138,
    9139,9140,9141],[68,79,82],[581,582,609,610],[20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 639 (.fork 543 (.fork 531 (.fork 530 (.one 530 Edges.chunk00530) (.one 531
    Edges.chunk00531)) (.fork 532 (.one 532 Edges.chunk00532) (.one 543 Edges.chunk00543))) (.fork 545 (.fork 544
    (.one 544 Edges.chunk00544) (.one 545 Edges.chunk00545)) (.fork 638 (.one 638 Edges.chunk00638) (.one 639
    Edges.chunk00639)))) (.fork 656 (.fork 654 (.fork 640 (.one 640 Edges.chunk00640) (.one 654 Edges.chunk00654))
    (.fork 655 (.one 655 Edges.chunk00655) (.one 656 Edges.chunk00656))) (.fork 658 (.fork 657 (.one 657
    Edges.chunk00657) (.one 658 Edges.chunk00658)) (.one 659 Edges.chunk00659))))
  gauge := ChunkTree.get (.one 164 Gauges.chunk00164)
  start := ChunkTree.get (.fork 79 (.fork 67 (.fork 66 (.one 66 OutputStarts.chunk00066) (.one 67
    OutputStarts.chunk00067)) (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 79 OutputStarts.chunk00079)))
    (.fork 81 (.fork 80 (.one 80 OutputStarts.chunk00080) (.one 81 OutputStarts.chunk00081)) (.one 82
    OutputStarts.chunk00082)))
  out := ChunkTree.get (.fork 7928 (.fork 7837 (.fork 7815 (.fork 7804 (.fork 7799 (.fork 7796 (.fork 7795
    (.fork 7794 (.one 7794 Outputs.chunk07794) (.one 7795 Outputs.chunk07795)) (.one 7796 Outputs.chunk07796))
    (.fork 7798 (.fork 7797 (.one 7797 Outputs.chunk07797) (.one 7798 Outputs.chunk07798)) (.one 7799
    Outputs.chunk07799))) (.fork 7802 (.fork 7801 (.fork 7800 (.one 7800 Outputs.chunk07800) (.one 7801
    Outputs.chunk07801)) (.one 7802 Outputs.chunk07802)) (.fork 7803 (.one 7803 Outputs.chunk07803) (.one 7804
    Outputs.chunk07804)))) (.fork 7810 (.fork 7807 (.fork 7806 (.fork 7805 (.one 7805 Outputs.chunk07805) (.one 7806
    Outputs.chunk07806)) (.one 7807 Outputs.chunk07807)) (.fork 7809 (.fork 7808 (.one 7808 Outputs.chunk07808)
    (.one 7809 Outputs.chunk07809)) (.one 7810 Outputs.chunk07810))) (.fork 7813 (.fork 7812 (.fork 7811 (.one 7811
    Outputs.chunk07811) (.one 7812 Outputs.chunk07812)) (.one 7813 Outputs.chunk07813)) (.fork 7814 (.one 7814
    Outputs.chunk07814) (.one 7815 Outputs.chunk07815))))) (.fork 7826 (.fork 7821 (.fork 7818 (.fork 7817
    (.fork 7816 (.one 7816 Outputs.chunk07816) (.one 7817 Outputs.chunk07817)) (.one 7818 Outputs.chunk07818))
    (.fork 7820 (.fork 7819 (.one 7819 Outputs.chunk07819) (.one 7820 Outputs.chunk07820)) (.one 7821
    Outputs.chunk07821))) (.fork 7824 (.fork 7823 (.fork 7822 (.one 7822 Outputs.chunk07822) (.one 7823
    Outputs.chunk07823)) (.one 7824 Outputs.chunk07824)) (.fork 7825 (.one 7825 Outputs.chunk07825) (.one 7826
    Outputs.chunk07826)))) (.fork 7832 (.fork 7829 (.fork 7828 (.fork 7827 (.one 7827 Outputs.chunk07827) (.one 7828
    Outputs.chunk07828)) (.one 7829 Outputs.chunk07829)) (.fork 7831 (.fork 7830 (.one 7830 Outputs.chunk07830)
    (.one 7831 Outputs.chunk07831)) (.one 7832 Outputs.chunk07832))) (.fork 7835 (.fork 7834 (.fork 7833 (.one 7833
    Outputs.chunk07833) (.one 7834 Outputs.chunk07834)) (.one 7835 Outputs.chunk07835)) (.fork 7836 (.one 7836
    Outputs.chunk07836) (.one 7837 Outputs.chunk07837)))))) (.fork 7906 (.fork 7895 (.fork 7843 (.fork 7840
    (.fork 7839 (.fork 7838 (.one 7838 Outputs.chunk07838) (.one 7839 Outputs.chunk07839)) (.one 7840
    Outputs.chunk07840)) (.fork 7842 (.fork 7841 (.one 7841 Outputs.chunk07841) (.one 7842 Outputs.chunk07842))
    (.one 7843 Outputs.chunk07843))) (.fork 7893 (.fork 7892 (.fork 7891 (.one 7891 Outputs.chunk07891) (.one 7892
    Outputs.chunk07892)) (.one 7893 Outputs.chunk07893)) (.fork 7894 (.one 7894 Outputs.chunk07894) (.one 7895
    Outputs.chunk07895)))) (.fork 7901 (.fork 7898 (.fork 7897 (.fork 7896 (.one 7896 Outputs.chunk07896) (.one 7897
    Outputs.chunk07897)) (.one 7898 Outputs.chunk07898)) (.fork 7900 (.fork 7899 (.one 7899 Outputs.chunk07899)
    (.one 7900 Outputs.chunk07900)) (.one 7901 Outputs.chunk07901))) (.fork 7904 (.fork 7903 (.fork 7902 (.one 7902
    Outputs.chunk07902) (.one 7903 Outputs.chunk07903)) (.one 7904 Outputs.chunk07904)) (.fork 7905 (.one 7905
    Outputs.chunk07905) (.one 7906 Outputs.chunk07906))))) (.fork 7917 (.fork 7912 (.fork 7909 (.fork 7908
    (.fork 7907 (.one 7907 Outputs.chunk07907) (.one 7908 Outputs.chunk07908)) (.one 7909 Outputs.chunk07909))
    (.fork 7911 (.fork 7910 (.one 7910 Outputs.chunk07910) (.one 7911 Outputs.chunk07911)) (.one 7912
    Outputs.chunk07912))) (.fork 7915 (.fork 7914 (.fork 7913 (.one 7913 Outputs.chunk07913) (.one 7914
    Outputs.chunk07914)) (.one 7915 Outputs.chunk07915)) (.fork 7916 (.one 7916 Outputs.chunk07916) (.one 7917
    Outputs.chunk07917)))) (.fork 7923 (.fork 7920 (.fork 7919 (.fork 7918 (.one 7918 Outputs.chunk07918) (.one 7919
    Outputs.chunk07919)) (.one 7920 Outputs.chunk07920)) (.fork 7922 (.fork 7921 (.one 7921 Outputs.chunk07921)
    (.one 7922 Outputs.chunk07922)) (.one 7923 Outputs.chunk07923))) (.fork 7926 (.fork 7925 (.fork 7924 (.one 7924
    Outputs.chunk07924) (.one 7925 Outputs.chunk07925)) (.one 7926 Outputs.chunk07926)) (.fork 7927 (.one 7927
    Outputs.chunk07927) (.one 7928 Outputs.chunk07928))))))) (.fork 8952 (.fork 7950 (.fork 7939 (.fork 7934
    (.fork 7931 (.fork 7930 (.fork 7929 (.one 7929 Outputs.chunk07929) (.one 7930 Outputs.chunk07930)) (.one 7931
    Outputs.chunk07931)) (.fork 7933 (.fork 7932 (.one 7932 Outputs.chunk07932) (.one 7933 Outputs.chunk07933))
    (.one 7934 Outputs.chunk07934))) (.fork 7937 (.fork 7936 (.fork 7935 (.one 7935 Outputs.chunk07935) (.one 7936
    Outputs.chunk07936)) (.one 7937 Outputs.chunk07937)) (.fork 7938 (.one 7938 Outputs.chunk07938) (.one 7939
    Outputs.chunk07939)))) (.fork 7945 (.fork 7942 (.fork 7941 (.fork 7940 (.one 7940 Outputs.chunk07940) (.one 7941
    Outputs.chunk07941)) (.one 7942 Outputs.chunk07942)) (.fork 7944 (.fork 7943 (.one 7943 Outputs.chunk07943)
    (.one 7944 Outputs.chunk07944)) (.one 7945 Outputs.chunk07945))) (.fork 7948 (.fork 7947 (.fork 7946 (.one 7946
    Outputs.chunk07946) (.one 7947 Outputs.chunk07947)) (.one 7948 Outputs.chunk07948)) (.fork 7949 (.one 7949
    Outputs.chunk07949) (.one 7950 Outputs.chunk07950))))) (.fork 7961 (.fork 7956 (.fork 7953 (.fork 7952
    (.fork 7951 (.one 7951 Outputs.chunk07951) (.one 7952 Outputs.chunk07952)) (.one 7953 Outputs.chunk07953))
    (.fork 7955 (.fork 7954 (.one 7954 Outputs.chunk07954) (.one 7955 Outputs.chunk07955)) (.one 7956
    Outputs.chunk07956))) (.fork 7959 (.fork 7958 (.fork 7957 (.one 7957 Outputs.chunk07957) (.one 7958
    Outputs.chunk07958)) (.one 7959 Outputs.chunk07959)) (.fork 7960 (.one 7960 Outputs.chunk07960) (.one 7961
    Outputs.chunk07961)))) (.fork 7967 (.fork 7964 (.fork 7963 (.fork 7962 (.one 7962 Outputs.chunk07962) (.one 7963
    Outputs.chunk07963)) (.one 7964 Outputs.chunk07964)) (.fork 7966 (.fork 7965 (.one 7965 Outputs.chunk07965)
    (.one 7966 Outputs.chunk07966)) (.one 7967 Outputs.chunk07967))) (.fork 8950 (.fork 7969 (.fork 7968 (.one 7968
    Outputs.chunk07968) (.one 7969 Outputs.chunk07969)) (.one 8950 Outputs.chunk08950)) (.fork 8951 (.one 8951
    Outputs.chunk08951) (.one 8952 Outputs.chunk08952)))))) (.fork 9120 (.fork 8971 (.fork 8966 (.fork 8955
    (.fork 8954 (.fork 8953 (.one 8953 Outputs.chunk08953) (.one 8954 Outputs.chunk08954)) (.one 8955
    Outputs.chunk08955)) (.fork 8965 (.fork 8963 (.one 8963 Outputs.chunk08963) (.one 8965 Outputs.chunk08965))
    (.one 8966 Outputs.chunk08966))) (.fork 8969 (.fork 8968 (.fork 8967 (.one 8967 Outputs.chunk08967) (.one 8968
    Outputs.chunk08968)) (.one 8969 Outputs.chunk08969)) (.fork 8970 (.one 8970 Outputs.chunk08970) (.one 8971
    Outputs.chunk08971)))) (.fork 9115 (.fork 9106 (.fork 8973 (.fork 8972 (.one 8972 Outputs.chunk08972) (.one 8973
    Outputs.chunk08973)) (.one 9106 Outputs.chunk09106)) (.fork 9114 (.fork 9113 (.one 9113 Outputs.chunk09113)
    (.one 9114 Outputs.chunk09114)) (.one 9115 Outputs.chunk09115))) (.fork 9118 (.fork 9117 (.fork 9116 (.one 9116
    Outputs.chunk09116) (.one 9117 Outputs.chunk09117)) (.one 9118 Outputs.chunk09118)) (.fork 9119 (.one 9119
    Outputs.chunk09119) (.one 9120 Outputs.chunk09120))))) (.fork 9131 (.fork 9126 (.fork 9123 (.fork 9122
    (.fork 9121 (.one 9121 Outputs.chunk09121) (.one 9122 Outputs.chunk09122)) (.one 9123 Outputs.chunk09123))
    (.fork 9125 (.fork 9124 (.one 9124 Outputs.chunk09124) (.one 9125 Outputs.chunk09125)) (.one 9126
    Outputs.chunk09126))) (.fork 9129 (.fork 9128 (.fork 9127 (.one 9127 Outputs.chunk09127) (.one 9128
    Outputs.chunk09128)) (.one 9129 Outputs.chunk09129)) (.fork 9130 (.one 9130 Outputs.chunk09130) (.one 9131
    Outputs.chunk09131)))) (.fork 9136 (.fork 9134 (.fork 9133 (.fork 9132 (.one 9132 Outputs.chunk09132) (.one 9133
    Outputs.chunk09133)) (.one 9134 Outputs.chunk09134)) (.fork 9135 (.one 9135 Outputs.chunk09135) (.one 9136
    Outputs.chunk09136))) (.fork 9139 (.fork 9138 (.fork 9137 (.one 9137 Outputs.chunk09137) (.one 9138
    Outputs.chunk09138)) (.one 9139 Outputs.chunk09139)) (.fork 9140 (.one 9140 Outputs.chunk09140) (.one 9141
    Outputs.chunk09141))))))))
  cstart := ChunkTree.get (.fork 79 (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 79 CopyStarts.chunk00079))
    (.one 82 CopyStarts.chunk00082))
  copy := ChunkTree.get (.fork 582 (.fork 581 (.one 581 Copies.chunk00581) (.one 582 Copies.chunk00582)) (.fork 609
    (.one 609 Copies.chunk00609) (.one 610 Copies.chunk00610)))
  label := ChunkTree.get (.one 20 Labels.chunk00020)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 167936 to 167943. -/
theorem rows000 : run test 167936 8 = true := by decide +kernel
/-- Rows 167944 to 167951. -/
theorem rows001 : run test 167944 8 = true := by decide +kernel
/-- Rows 167952 to 167959. -/
theorem rows002 : run test 167952 8 = true := by decide +kernel
/-- Rows 167960 to 167967. -/
theorem rows003 : run test 167960 8 = true := by decide +kernel
/-- Rows 167968 to 167975. -/
theorem rows004 : run test 167968 8 = true := by decide +kernel
/-- Rows 167976 to 167983. -/
theorem rows005 : run test 167976 8 = true := by decide +kernel
/-- Rows 167984 to 167991. -/
theorem rows006 : run test 167984 8 = true := by decide +kernel
/-- Rows 167992 to 167999. -/
theorem rows007 : run test 167992 8 = true := by decide +kernel
/-- Rows 168000 to 168007. -/
theorem rows008 : run test 168000 8 = true := by decide +kernel
/-- Rows 168008 to 168015. -/
theorem rows009 : run test 168008 8 = true := by decide +kernel
/-- Rows 168016 to 168023. -/
theorem rows010 : run test 168016 8 = true := by decide +kernel
/-- Rows 168024 to 168031. -/
theorem rows011 : run test 168024 8 = true := by decide +kernel
/-- Rows 168032 to 168039. -/
theorem rows012 : run test 168032 8 = true := by decide +kernel
/-- Rows 168040 to 168047. -/
theorem rows013 : run test 168040 8 = true := by decide +kernel
/-- Rows 168048 to 168055. -/
theorem rows014 : run test 168048 8 = true := by decide +kernel
/-- Rows 168056 to 168063. -/
theorem rows015 : run test 168056 8 = true := by decide +kernel
/-- Rows 168064 to 168071. -/
theorem rows016 : run test 168064 8 = true := by decide +kernel
/-- Rows 168072 to 168079. -/
theorem rows017 : run test 168072 8 = true := by decide +kernel
/-- Rows 168080 to 168087. -/
theorem rows018 : run test 168080 8 = true := by decide +kernel
/-- Rows 168088 to 168095. -/
theorem rows019 : run test 168088 8 = true := by decide +kernel
/-- Rows 168096 to 168103. -/
theorem rows020 : run test 168096 8 = true := by decide +kernel
/-- Rows 168104 to 168111. -/
theorem rows021 : run test 168104 8 = true := by decide +kernel
/-- Rows 168112 to 168119. -/
theorem rows022 : run test 168112 8 = true := by decide +kernel
/-- Rows 168120 to 168127. -/
theorem rows023 : run test 168120 8 = true := by decide +kernel
/-- Rows 168128 to 168135. -/
theorem rows024 : run test 168128 8 = true := by decide +kernel
/-- Rows 168136 to 168143. -/
theorem rows025 : run test 168136 8 = true := by decide +kernel
/-- Rows 168144 to 168151. -/
theorem rows026 : run test 168144 8 = true := by decide +kernel
/-- Rows 168152 to 168159. -/
theorem rows027 : run test 168152 8 = true := by decide +kernel
/-- Rows 168160 to 168167. -/
theorem rows028 : run test 168160 8 = true := by decide +kernel
/-- Rows 168168 to 168175. -/
theorem rows029 : run test 168168 8 = true := by decide +kernel
/-- Rows 168176 to 168183. -/
theorem rows030 : run test 168176 8 = true := by decide +kernel
/-- Rows 168184 to 168191. -/
theorem rows031 : run test 168184 8 = true := by decide +kernel
/-- Rows 168192 to 168199. -/
theorem rows032 : run test 168192 8 = true := by decide +kernel
/-- Rows 168200 to 168207. -/
theorem rows033 : run test 168200 8 = true := by decide +kernel
/-- Rows 168208 to 168215. -/
theorem rows034 : run test 168208 8 = true := by decide +kernel
/-- Rows 168216 to 168223. -/
theorem rows035 : run test 168216 8 = true := by decide +kernel
/-- Rows 168224 to 168231. -/
theorem rows036 : run test 168224 8 = true := by decide +kernel
/-- Rows 168232 to 168239. -/
theorem rows037 : run test 168232 8 = true := by decide +kernel
/-- Rows 168240 to 168247. -/
theorem rows038 : run test 168240 8 = true := by decide +kernel
/-- Rows 168248 to 168255. -/
theorem rows039 : run test 168248 8 = true := by decide +kernel
/-- Rows 168256 to 168263. -/
theorem rows040 : run test 168256 8 = true := by decide +kernel
/-- Rows 168264 to 168271. -/
theorem rows041 : run test 168264 8 = true := by decide +kernel
/-- Rows 168272 to 168279. -/
theorem rows042 : run test 168272 8 = true := by decide +kernel
/-- Rows 168280 to 168287. -/
theorem rows043 : run test 168280 8 = true := by decide +kernel
/-- Rows 168288 to 168295. -/
theorem rows044 : run test 168288 8 = true := by decide +kernel
/-- Rows 168296 to 168303. -/
theorem rows045 : run test 168296 8 = true := by decide +kernel
/-- Rows 168304 to 168311. -/
theorem rows046 : run test 168304 8 = true := by decide +kernel
/-- Rows 168312 to 168319. -/
theorem rows047 : run test 168312 8 = true := by decide +kernel
/-- Rows 168320 to 168327. -/
theorem rows048 : run test 168320 8 = true := by decide +kernel
/-- Rows 168328 to 168335. -/
theorem rows049 : run test 168328 8 = true := by decide +kernel
/-- Rows 168336 to 168343. -/
theorem rows050 : run test 168336 8 = true := by decide +kernel
/-- Rows 168344 to 168351. -/
theorem rows051 : run test 168344 8 = true := by decide +kernel
/-- Rows 168352 to 168359. -/
theorem rows052 : run test 168352 8 = true := by decide +kernel
/-- Rows 168360 to 168367. -/
theorem rows053 : run test 168360 8 = true := by decide +kernel
/-- Rows 168368 to 168375. -/
theorem rows054 : run test 168368 8 = true := by decide +kernel
/-- Rows 168376 to 168383. -/
theorem rows055 : run test 168376 8 = true := by decide +kernel
/-- Rows 168384 to 168391. -/
theorem rows056 : run test 168384 8 = true := by decide +kernel
/-- Rows 168392 to 168399. -/
theorem rows057 : run test 168392 8 = true := by decide +kernel
/-- Rows 168400 to 168407. -/
theorem rows058 : run test 168400 8 = true := by decide +kernel
/-- Rows 168408 to 168415. -/
theorem rows059 : run test 168408 8 = true := by decide +kernel
/-- Rows 168416 to 168423. -/
theorem rows060 : run test 168416 8 = true := by decide +kernel
/-- Rows 168424 to 168431. -/
theorem rows061 : run test 168424 8 = true := by decide +kernel
/-- Rows 168432 to 168439. -/
theorem rows062 : run test 168432 8 = true := by decide +kernel
/-- Rows 168440 to 168447. -/
theorem rows063 : run test 168440 8 = true := by decide +kernel
/-- Rows 168448 to 168455. -/
theorem rows064 : run test 168448 8 = true := by decide +kernel
/-- Rows 168456 to 168463. -/
theorem rows065 : run test 168456 8 = true := by decide +kernel
/-- Rows 168464 to 168471. -/
theorem rows066 : run test 168464 8 = true := by decide +kernel
/-- Rows 168472 to 168479. -/
theorem rows067 : run test 168472 8 = true := by decide +kernel
/-- Rows 168480 to 168487. -/
theorem rows068 : run test 168480 8 = true := by decide +kernel
/-- Rows 168488 to 168495. -/
theorem rows069 : run test 168488 8 = true := by decide +kernel
/-- Rows 168496 to 168503. -/
theorem rows070 : run test 168496 8 = true := by decide +kernel
/-- Rows 168504 to 168511. -/
theorem rows071 : run test 168504 8 = true := by decide +kernel
/-- Rows 168512 to 168519. -/
theorem rows072 : run test 168512 8 = true := by decide +kernel
/-- Rows 168520 to 168527. -/
theorem rows073 : run test 168520 8 = true := by decide +kernel
/-- Rows 168528 to 168535. -/
theorem rows074 : run test 168528 8 = true := by decide +kernel
/-- Rows 168536 to 168543. -/
theorem rows075 : run test 168536 8 = true := by decide +kernel
/-- Rows 168544 to 168551. -/
theorem rows076 : run test 168544 8 = true := by decide +kernel
/-- Rows 168552 to 168559. -/
theorem rows077 : run test 168552 8 = true := by decide +kernel
/-- Rows 168560 to 168567. -/
theorem rows078 : run test 168560 8 = true := by decide +kernel
/-- Rows 168568 to 168575. -/
theorem rows079 : run test 168568 8 = true := by decide +kernel
/-- Rows 168576 to 168583. -/
theorem rows080 : run test 168576 8 = true := by decide +kernel
/-- Rows 168584 to 168591. -/
theorem rows081 : run test 168584 8 = true := by decide +kernel
/-- Rows 168592 to 168599. -/
theorem rows082 : run test 168592 8 = true := by decide +kernel
/-- Rows 168600 to 168607. -/
theorem rows083 : run test 168600 8 = true := by decide +kernel
/-- Rows 168608 to 168615. -/
theorem rows084 : run test 168608 8 = true := by decide +kernel
/-- Rows 168616 to 168623. -/
theorem rows085 : run test 168616 8 = true := by decide +kernel
/-- Rows 168624 to 168631. -/
theorem rows086 : run test 168624 8 = true := by decide +kernel
/-- Rows 168632 to 168639. -/
theorem rows087 : run test 168632 8 = true := by decide +kernel
/-- Rows 168640 to 168647. -/
theorem rows088 : run test 168640 8 = true := by decide +kernel
/-- Rows 168648 to 168655. -/
theorem rows089 : run test 168648 8 = true := by decide +kernel
/-- Rows 168656 to 168663. -/
theorem rows090 : run test 168656 8 = true := by decide +kernel
/-- Rows 168664 to 168671. -/
theorem rows091 : run test 168664 8 = true := by decide +kernel
/-- Rows 168672 to 168679. -/
theorem rows092 : run test 168672 8 = true := by decide +kernel
/-- Rows 168680 to 168687. -/
theorem rows093 : run test 168680 8 = true := by decide +kernel
/-- Rows 168688 to 168695. -/
theorem rows094 : run test 168688 8 = true := by decide +kernel
/-- Rows 168696 to 168703. -/
theorem rows095 : run test 168696 8 = true := by decide +kernel
/-- Rows 168704 to 168711. -/
theorem rows096 : run test 168704 8 = true := by decide +kernel
/-- Rows 168712 to 168719. -/
theorem rows097 : run test 168712 8 = true := by decide +kernel
/-- Rows 168720 to 168727. -/
theorem rows098 : run test 168720 8 = true := by decide +kernel
/-- Rows 168728 to 168735. -/
theorem rows099 : run test 168728 8 = true := by decide +kernel
/-- Rows 168736 to 168743. -/
theorem rows100 : run test 168736 8 = true := by decide +kernel
/-- Rows 168744 to 168751. -/
theorem rows101 : run test 168744 8 = true := by decide +kernel
/-- Rows 168752 to 168759. -/
theorem rows102 : run test 168752 8 = true := by decide +kernel
/-- Rows 168760 to 168767. -/
theorem rows103 : run test 168760 8 = true := by decide +kernel
/-- Rows 168768 to 168775. -/
theorem rows104 : run test 168768 8 = true := by decide +kernel
/-- Rows 168776 to 168783. -/
theorem rows105 : run test 168776 8 = true := by decide +kernel
/-- Rows 168784 to 168791. -/
theorem rows106 : run test 168784 8 = true := by decide +kernel
/-- Rows 168792 to 168799. -/
theorem rows107 : run test 168792 8 = true := by decide +kernel
/-- Rows 168800 to 168807. -/
theorem rows108 : run test 168800 8 = true := by decide +kernel
/-- Rows 168808 to 168815. -/
theorem rows109 : run test 168808 8 = true := by decide +kernel
/-- Rows 168816 to 168823. -/
theorem rows110 : run test 168816 8 = true := by decide +kernel
/-- Rows 168824 to 168831. -/
theorem rows111 : run test 168824 8 = true := by decide +kernel
/-- Rows 168832 to 168839. -/
theorem rows112 : run test 168832 8 = true := by decide +kernel
/-- Rows 168840 to 168847. -/
theorem rows113 : run test 168840 8 = true := by decide +kernel
/-- Rows 168848 to 168855. -/
theorem rows114 : run test 168848 8 = true := by decide +kernel
/-- Rows 168856 to 168863. -/
theorem rows115 : run test 168856 8 = true := by decide +kernel
/-- Rows 168864 to 168871. -/
theorem rows116 : run test 168864 8 = true := by decide +kernel
/-- Rows 168872 to 168879. -/
theorem rows117 : run test 168872 8 = true := by decide +kernel
/-- Rows 168880 to 168887. -/
theorem rows118 : run test 168880 8 = true := by decide +kernel
/-- Rows 168888 to 168895. -/
theorem rows119 : run test 168888 8 = true := by decide +kernel
/-- Rows 168896 to 168903. -/
theorem rows120 : run test 168896 8 = true := by decide +kernel
/-- Rows 168904 to 168911. -/
theorem rows121 : run test 168904 8 = true := by decide +kernel
/-- Rows 168912 to 168919. -/
theorem rows122 : run test 168912 8 = true := by decide +kernel
/-- Rows 168920 to 168927. -/
theorem rows123 : run test 168920 8 = true := by decide +kernel
/-- Rows 168928 to 168935. -/
theorem rows124 : run test 168928 8 = true := by decide +kernel
/-- Rows 168936 to 168943. -/
theorem rows125 : run test 168936 8 = true := by decide +kernel
/-- Rows 168944 to 168951. -/
theorem rows126 : run test 168944 8 = true := by decide +kernel
/-- Rows 168952 to 168959. -/
theorem rows127 : run test 168952 8 = true := by decide +kernel

/-- Rows 167936 to 168063 pass. -/
theorem upto0016 : Upto test 167936 128 :=
  Upto.nil (p := test) (a := 167936) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 167936 to 168191 pass. -/
theorem upto0032 : Upto test 167936 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 167936 to 168319 pass. -/
theorem upto0048 : Upto test 167936 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 167936 to 168447 pass. -/
theorem upto0064 : Upto test 167936 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 167936 to 168575 pass. -/
theorem upto0080 : Upto test 167936 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 167936 to 168703 pass. -/
theorem upto0096 : Upto test 167936 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 167936 to 168831 pass. -/
theorem upto0112 : Upto test 167936 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 167936 to 168959 pass. -/
theorem rows : Upto test 167936 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part164
