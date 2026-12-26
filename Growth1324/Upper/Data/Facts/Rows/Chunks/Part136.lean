import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part100
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part103

/-! Rows 139264 to 140287 of the row test, window 136 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part136` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part136
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[332,427,428,502,530,531,532,543,544,545,546,547],[136],[41,53,62,66,
    67,68],[4046,4047,4048,4049,4050,4053,4054,4055,4056,4057,4058,4059,4060,4061,4063,4064,4065,4066,4067,4068,5994,
    5995,5996,5997,5998,6000,6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,6011,6012,6013,6014,7239,7240,7241,
    7242,7244,7247,7248,7249,7250,7251,7254,7255,7258,7808,7815,7822,7829,7836,7844,7895,7902,7909,7910,7911,7912,
    7913,7914,7915,7916,7917,7918,7919,7920,7921,7922,7923,7924,7925,7926,7927,7928,7929,7930,7931,7932,7933,7934,
    7935,7936,7937,7938,7939,7940,7941,7942,7943,7944,7945,7946,7947,7948,7949,7950,7951,7952,7953,7954,7955,7956,
    7957,7958,7959,7960,7961,7962,7963,7964,7965,7966,7967,7968,7969,7970,7971,7972,7973,7974,7975,7976,7977,7978,
    7979,7980,7981,7982,7983,7984,7985,7986,7987,7988,7989,7990,7991,7992,7993,7994,7995,7996,7997,7998,7999,8000,
    8001,8002,8003,8004,8005,8006,8007,8008,8009,8010,8011,8012,8013,8014,8015,8016,8017,8018,8019,8020,8021,8022,
    8023,8024,8025,8026,8027,8028,8029,8030,8031,8032,8033,8034,8035,8036,8037,8038,8039],[41,53,62,66,68],[393,394,
    395,396,511,512,565,566,567,580],[17,18],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 531 (.fork 428 (.fork 427 (.fork 332 (.one 332 Edges.chunk00332) (.one 427
    Edges.chunk00427)) (.one 428 Edges.chunk00428)) (.fork 530 (.fork 502 (.one 502 Edges.chunk00502) (.one 530
    Edges.chunk00530)) (.one 531 Edges.chunk00531))) (.fork 544 (.fork 543 (.fork 532 (.one 532 Edges.chunk00532)
    (.one 543 Edges.chunk00543)) (.one 544 Edges.chunk00544)) (.fork 546 (.fork 545 (.one 545 Edges.chunk00545)
    (.one 546 Edges.chunk00546)) (.one 547 Edges.chunk00547))))
  gauge := ChunkTree.get (.one 136 Gauges.chunk00136)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 67 (.fork 66 (.one 66
    OutputStarts.chunk00066) (.one 67 OutputStarts.chunk00067)) (.one 68 OutputStarts.chunk00068)))
  out := ChunkTree.get (.fork 7943 (.fork 7249 (.fork 5997 (.fork 4059 (.fork 4053 (.fork 4048 (.fork 4047
    (.fork 4046 (.one 4046 Outputs.chunk04046) (.one 4047 Outputs.chunk04047)) (.one 4048 Outputs.chunk04048))
    (.fork 4050 (.fork 4049 (.one 4049 Outputs.chunk04049) (.one 4050 Outputs.chunk04050)) (.one 4053
    Outputs.chunk04053))) (.fork 4056 (.fork 4055 (.fork 4054 (.one 4054 Outputs.chunk04054) (.one 4055
    Outputs.chunk04055)) (.one 4056 Outputs.chunk04056)) (.fork 4058 (.fork 4057 (.one 4057 Outputs.chunk04057)
    (.one 4058 Outputs.chunk04058)) (.one 4059 Outputs.chunk04059)))) (.fork 4066 (.fork 4063 (.fork 4061 (.fork 4060
    (.one 4060 Outputs.chunk04060) (.one 4061 Outputs.chunk04061)) (.one 4063 Outputs.chunk04063)) (.fork 4065
    (.fork 4064 (.one 4064 Outputs.chunk04064) (.one 4065 Outputs.chunk04065)) (.one 4066 Outputs.chunk04066)))
    (.fork 5994 (.fork 4068 (.fork 4067 (.one 4067 Outputs.chunk04067) (.one 4068 Outputs.chunk04068)) (.one 5994
    Outputs.chunk05994)) (.fork 5996 (.fork 5995 (.one 5995 Outputs.chunk05995) (.one 5996 Outputs.chunk05996))
    (.one 5997 Outputs.chunk05997))))) (.fork 6010 (.fork 6004 (.fork 6001 (.fork 6000 (.fork 5998 (.one 5998
    Outputs.chunk05998) (.one 6000 Outputs.chunk06000)) (.one 6001 Outputs.chunk06001)) (.fork 6003 (.fork 6002
    (.one 6002 Outputs.chunk06002) (.one 6003 Outputs.chunk06003)) (.one 6004 Outputs.chunk06004))) (.fork 6007
    (.fork 6006 (.fork 6005 (.one 6005 Outputs.chunk06005) (.one 6006 Outputs.chunk06006)) (.one 6007
    Outputs.chunk06007)) (.fork 6009 (.fork 6008 (.one 6008 Outputs.chunk06008) (.one 6009 Outputs.chunk06009))
    (.one 6010 Outputs.chunk06010)))) (.fork 7240 (.fork 6013 (.fork 6012 (.fork 6011 (.one 6011 Outputs.chunk06011)
    (.one 6012 Outputs.chunk06012)) (.one 6013 Outputs.chunk06013)) (.fork 7239 (.fork 6014 (.one 6014
    Outputs.chunk06014) (.one 7239 Outputs.chunk07239)) (.one 7240 Outputs.chunk07240))) (.fork 7244 (.fork 7242
    (.fork 7241 (.one 7241 Outputs.chunk07241) (.one 7242 Outputs.chunk07242)) (.one 7244 Outputs.chunk07244))
    (.fork 7248 (.fork 7247 (.one 7247 Outputs.chunk07247) (.one 7248 Outputs.chunk07248)) (.one 7249
    Outputs.chunk07249)))))) (.fork 7919 (.fork 7895 (.fork 7808 (.fork 7254 (.fork 7251 (.fork 7250 (.one 7250
    Outputs.chunk07250) (.one 7251 Outputs.chunk07251)) (.one 7254 Outputs.chunk07254)) (.fork 7258 (.fork 7255
    (.one 7255 Outputs.chunk07255) (.one 7258 Outputs.chunk07258)) (.one 7808 Outputs.chunk07808))) (.fork 7829
    (.fork 7822 (.fork 7815 (.one 7815 Outputs.chunk07815) (.one 7822 Outputs.chunk07822)) (.one 7829
    Outputs.chunk07829)) (.fork 7844 (.fork 7836 (.one 7836 Outputs.chunk07836) (.one 7844 Outputs.chunk07844))
    (.one 7895 Outputs.chunk07895)))) (.fork 7913 (.fork 7910 (.fork 7909 (.fork 7902 (.one 7902 Outputs.chunk07902)
    (.one 7909 Outputs.chunk07909)) (.one 7910 Outputs.chunk07910)) (.fork 7912 (.fork 7911 (.one 7911
    Outputs.chunk07911) (.one 7912 Outputs.chunk07912)) (.one 7913 Outputs.chunk07913))) (.fork 7916 (.fork 7915
    (.fork 7914 (.one 7914 Outputs.chunk07914) (.one 7915 Outputs.chunk07915)) (.one 7916 Outputs.chunk07916))
    (.fork 7918 (.fork 7917 (.one 7917 Outputs.chunk07917) (.one 7918 Outputs.chunk07918)) (.one 7919
    Outputs.chunk07919))))) (.fork 7931 (.fork 7925 (.fork 7922 (.fork 7921 (.fork 7920 (.one 7920
    Outputs.chunk07920) (.one 7921 Outputs.chunk07921)) (.one 7922 Outputs.chunk07922)) (.fork 7924 (.fork 7923
    (.one 7923 Outputs.chunk07923) (.one 7924 Outputs.chunk07924)) (.one 7925 Outputs.chunk07925))) (.fork 7928
    (.fork 7927 (.fork 7926 (.one 7926 Outputs.chunk07926) (.one 7927 Outputs.chunk07927)) (.one 7928
    Outputs.chunk07928)) (.fork 7930 (.fork 7929 (.one 7929 Outputs.chunk07929) (.one 7930 Outputs.chunk07930))
    (.one 7931 Outputs.chunk07931)))) (.fork 7937 (.fork 7934 (.fork 7933 (.fork 7932 (.one 7932 Outputs.chunk07932)
    (.one 7933 Outputs.chunk07933)) (.one 7934 Outputs.chunk07934)) (.fork 7936 (.fork 7935 (.one 7935
    Outputs.chunk07935) (.one 7936 Outputs.chunk07936)) (.one 7937 Outputs.chunk07937))) (.fork 7940 (.fork 7939
    (.fork 7938 (.one 7938 Outputs.chunk07938) (.one 7939 Outputs.chunk07939)) (.one 7940 Outputs.chunk07940))
    (.fork 7942 (.fork 7941 (.one 7941 Outputs.chunk07941) (.one 7942 Outputs.chunk07942)) (.one 7943
    Outputs.chunk07943))))))) (.fork 7991 (.fork 7967 (.fork 7955 (.fork 7949 (.fork 7946 (.fork 7945 (.fork 7944
    (.one 7944 Outputs.chunk07944) (.one 7945 Outputs.chunk07945)) (.one 7946 Outputs.chunk07946)) (.fork 7948
    (.fork 7947 (.one 7947 Outputs.chunk07947) (.one 7948 Outputs.chunk07948)) (.one 7949 Outputs.chunk07949)))
    (.fork 7952 (.fork 7951 (.fork 7950 (.one 7950 Outputs.chunk07950) (.one 7951 Outputs.chunk07951)) (.one 7952
    Outputs.chunk07952)) (.fork 7954 (.fork 7953 (.one 7953 Outputs.chunk07953) (.one 7954 Outputs.chunk07954))
    (.one 7955 Outputs.chunk07955)))) (.fork 7961 (.fork 7958 (.fork 7957 (.fork 7956 (.one 7956 Outputs.chunk07956)
    (.one 7957 Outputs.chunk07957)) (.one 7958 Outputs.chunk07958)) (.fork 7960 (.fork 7959 (.one 7959
    Outputs.chunk07959) (.one 7960 Outputs.chunk07960)) (.one 7961 Outputs.chunk07961))) (.fork 7964 (.fork 7963
    (.fork 7962 (.one 7962 Outputs.chunk07962) (.one 7963 Outputs.chunk07963)) (.one 7964 Outputs.chunk07964))
    (.fork 7966 (.fork 7965 (.one 7965 Outputs.chunk07965) (.one 7966 Outputs.chunk07966)) (.one 7967
    Outputs.chunk07967))))) (.fork 7979 (.fork 7973 (.fork 7970 (.fork 7969 (.fork 7968 (.one 7968
    Outputs.chunk07968) (.one 7969 Outputs.chunk07969)) (.one 7970 Outputs.chunk07970)) (.fork 7972 (.fork 7971
    (.one 7971 Outputs.chunk07971) (.one 7972 Outputs.chunk07972)) (.one 7973 Outputs.chunk07973))) (.fork 7976
    (.fork 7975 (.fork 7974 (.one 7974 Outputs.chunk07974) (.one 7975 Outputs.chunk07975)) (.one 7976
    Outputs.chunk07976)) (.fork 7978 (.fork 7977 (.one 7977 Outputs.chunk07977) (.one 7978 Outputs.chunk07978))
    (.one 7979 Outputs.chunk07979)))) (.fork 7985 (.fork 7982 (.fork 7981 (.fork 7980 (.one 7980 Outputs.chunk07980)
    (.one 7981 Outputs.chunk07981)) (.one 7982 Outputs.chunk07982)) (.fork 7984 (.fork 7983 (.one 7983
    Outputs.chunk07983) (.one 7984 Outputs.chunk07984)) (.one 7985 Outputs.chunk07985))) (.fork 7988 (.fork 7987
    (.fork 7986 (.one 7986 Outputs.chunk07986) (.one 7987 Outputs.chunk07987)) (.one 7988 Outputs.chunk07988))
    (.fork 7990 (.fork 7989 (.one 7989 Outputs.chunk07989) (.one 7990 Outputs.chunk07990)) (.one 7991
    Outputs.chunk07991)))))) (.fork 8015 (.fork 8003 (.fork 7997 (.fork 7994 (.fork 7993 (.fork 7992 (.one 7992
    Outputs.chunk07992) (.one 7993 Outputs.chunk07993)) (.one 7994 Outputs.chunk07994)) (.fork 7996 (.fork 7995
    (.one 7995 Outputs.chunk07995) (.one 7996 Outputs.chunk07996)) (.one 7997 Outputs.chunk07997))) (.fork 8000
    (.fork 7999 (.fork 7998 (.one 7998 Outputs.chunk07998) (.one 7999 Outputs.chunk07999)) (.one 8000
    Outputs.chunk08000)) (.fork 8002 (.fork 8001 (.one 8001 Outputs.chunk08001) (.one 8002 Outputs.chunk08002))
    (.one 8003 Outputs.chunk08003)))) (.fork 8009 (.fork 8006 (.fork 8005 (.fork 8004 (.one 8004 Outputs.chunk08004)
    (.one 8005 Outputs.chunk08005)) (.one 8006 Outputs.chunk08006)) (.fork 8008 (.fork 8007 (.one 8007
    Outputs.chunk08007) (.one 8008 Outputs.chunk08008)) (.one 8009 Outputs.chunk08009))) (.fork 8012 (.fork 8011
    (.fork 8010 (.one 8010 Outputs.chunk08010) (.one 8011 Outputs.chunk08011)) (.one 8012 Outputs.chunk08012))
    (.fork 8014 (.fork 8013 (.one 8013 Outputs.chunk08013) (.one 8014 Outputs.chunk08014)) (.one 8015
    Outputs.chunk08015))))) (.fork 8027 (.fork 8021 (.fork 8018 (.fork 8017 (.fork 8016 (.one 8016
    Outputs.chunk08016) (.one 8017 Outputs.chunk08017)) (.one 8018 Outputs.chunk08018)) (.fork 8020 (.fork 8019
    (.one 8019 Outputs.chunk08019) (.one 8020 Outputs.chunk08020)) (.one 8021 Outputs.chunk08021))) (.fork 8024
    (.fork 8023 (.fork 8022 (.one 8022 Outputs.chunk08022) (.one 8023 Outputs.chunk08023)) (.one 8024
    Outputs.chunk08024)) (.fork 8026 (.fork 8025 (.one 8025 Outputs.chunk08025) (.one 8026 Outputs.chunk08026))
    (.one 8027 Outputs.chunk08027)))) (.fork 8033 (.fork 8030 (.fork 8029 (.fork 8028 (.one 8028 Outputs.chunk08028)
    (.one 8029 Outputs.chunk08029)) (.one 8030 Outputs.chunk08030)) (.fork 8032 (.fork 8031 (.one 8031
    Outputs.chunk08031) (.one 8032 Outputs.chunk08032)) (.one 8033 Outputs.chunk08033))) (.fork 8036 (.fork 8035
    (.fork 8034 (.one 8034 Outputs.chunk08034) (.one 8035 Outputs.chunk08035)) (.one 8036 Outputs.chunk08036))
    (.fork 8038 (.fork 8037 (.one 8037 Outputs.chunk08037) (.one 8038 Outputs.chunk08038)) (.one 8039
    Outputs.chunk08039))))))))
  cstart := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 53
    CopyStarts.chunk00053)) (.one 62 CopyStarts.chunk00062)) (.fork 66 (.one 66 CopyStarts.chunk00066) (.one 68
    CopyStarts.chunk00068)))
  copy := ChunkTree.get (.fork 511 (.fork 395 (.fork 394 (.fork 393 (.one 393 Copies.chunk00393) (.one 394
    Copies.chunk00394)) (.one 395 Copies.chunk00395)) (.fork 396 (.one 396 Copies.chunk00396) (.one 511
    Copies.chunk00511))) (.fork 566 (.fork 565 (.fork 512 (.one 512 Copies.chunk00512) (.one 565 Copies.chunk00565))
    (.one 566 Copies.chunk00566)) (.fork 567 (.one 567 Copies.chunk00567) (.one 580 Copies.chunk00580))))
  label := ChunkTree.get (.fork 17 (.one 17 Labels.chunk00017) (.one 18 Labels.chunk00018))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 139264 to 139271. -/
theorem rows000 : run test 139264 8 = true := by decide +kernel
/-- Rows 139272 to 139279. -/
theorem rows001 : run test 139272 8 = true := by decide +kernel
/-- Rows 139280 to 139287. -/
theorem rows002 : run test 139280 8 = true := by decide +kernel
/-- Rows 139288 to 139295. -/
theorem rows003 : run test 139288 8 = true := by decide +kernel
/-- Rows 139296 to 139303. -/
theorem rows004 : run test 139296 8 = true := by decide +kernel
/-- Rows 139304 to 139311. -/
theorem rows005 : run test 139304 8 = true := by decide +kernel
/-- Rows 139312 to 139319. -/
theorem rows006 : run test 139312 8 = true := by decide +kernel
/-- Rows 139320 to 139327. -/
theorem rows007 : run test 139320 8 = true := by decide +kernel
/-- Rows 139328 to 139335. -/
theorem rows008 : run test 139328 8 = true := by decide +kernel
/-- Rows 139336 to 139343. -/
theorem rows009 : run test 139336 8 = true := by decide +kernel
/-- Rows 139344 to 139351. -/
theorem rows010 : run test 139344 8 = true := by decide +kernel
/-- Rows 139352 to 139359. -/
theorem rows011 : run test 139352 8 = true := by decide +kernel
/-- Rows 139360 to 139367. -/
theorem rows012 : run test 139360 8 = true := by decide +kernel
/-- Rows 139368 to 139375. -/
theorem rows013 : run test 139368 8 = true := by decide +kernel
/-- Rows 139376 to 139383. -/
theorem rows014 : run test 139376 8 = true := by decide +kernel
/-- Rows 139384 to 139391. -/
theorem rows015 : run test 139384 8 = true := by decide +kernel
/-- Rows 139392 to 139399. -/
theorem rows016 : run test 139392 8 = true := by decide +kernel
/-- Rows 139400 to 139407. -/
theorem rows017 : run test 139400 8 = true := by decide +kernel
/-- Rows 139408 to 139415. -/
theorem rows018 : run test 139408 8 = true := by decide +kernel
/-- Rows 139416 to 139423. -/
theorem rows019 : run test 139416 8 = true := by decide +kernel
/-- Rows 139424 to 139431. -/
theorem rows020 : run test 139424 8 = true := by decide +kernel
/-- Rows 139432 to 139439. -/
theorem rows021 : run test 139432 8 = true := by decide +kernel
/-- Rows 139440 to 139447. -/
theorem rows022 : run test 139440 8 = true := by decide +kernel
/-- Rows 139448 to 139455. -/
theorem rows023 : run test 139448 8 = true := by decide +kernel
/-- Rows 139456 to 139463. -/
theorem rows024 : run test 139456 8 = true := by decide +kernel
/-- Rows 139464 to 139471. -/
theorem rows025 : run test 139464 8 = true := by decide +kernel
/-- Rows 139472 to 139479. -/
theorem rows026 : run test 139472 8 = true := by decide +kernel
/-- Rows 139480 to 139487. -/
theorem rows027 : run test 139480 8 = true := by decide +kernel
/-- Rows 139488 to 139495. -/
theorem rows028 : run test 139488 8 = true := by decide +kernel
/-- Rows 139496 to 139503. -/
theorem rows029 : run test 139496 8 = true := by decide +kernel
/-- Rows 139504 to 139511. -/
theorem rows030 : run test 139504 8 = true := by decide +kernel
/-- Rows 139512 to 139519. -/
theorem rows031 : run test 139512 8 = true := by decide +kernel
/-- Rows 139520 to 139527. -/
theorem rows032 : run test 139520 8 = true := by decide +kernel
/-- Rows 139528 to 139535. -/
theorem rows033 : run test 139528 8 = true := by decide +kernel
/-- Rows 139536 to 139543. -/
theorem rows034 : run test 139536 8 = true := by decide +kernel
/-- Rows 139544 to 139551. -/
theorem rows035 : run test 139544 8 = true := by decide +kernel
/-- Rows 139552 to 139559. -/
theorem rows036 : run test 139552 8 = true := by decide +kernel
/-- Rows 139560 to 139567. -/
theorem rows037 : run test 139560 8 = true := by decide +kernel
/-- Rows 139568 to 139575. -/
theorem rows038 : run test 139568 8 = true := by decide +kernel
/-- Rows 139576 to 139583. -/
theorem rows039 : run test 139576 8 = true := by decide +kernel
/-- Rows 139584 to 139591. -/
theorem rows040 : run test 139584 8 = true := by decide +kernel
/-- Rows 139592 to 139599. -/
theorem rows041 : run test 139592 8 = true := by decide +kernel
/-- Rows 139600 to 139607. -/
theorem rows042 : run test 139600 8 = true := by decide +kernel
/-- Rows 139608 to 139615. -/
theorem rows043 : run test 139608 8 = true := by decide +kernel
/-- Rows 139616 to 139623. -/
theorem rows044 : run test 139616 8 = true := by decide +kernel
/-- Rows 139624 to 139631. -/
theorem rows045 : run test 139624 8 = true := by decide +kernel
/-- Rows 139632 to 139639. -/
theorem rows046 : run test 139632 8 = true := by decide +kernel
/-- Rows 139640 to 139647. -/
theorem rows047 : run test 139640 8 = true := by decide +kernel
/-- Rows 139648 to 139655. -/
theorem rows048 : run test 139648 8 = true := by decide +kernel
/-- Rows 139656 to 139663. -/
theorem rows049 : run test 139656 8 = true := by decide +kernel
/-- Rows 139664 to 139671. -/
theorem rows050 : run test 139664 8 = true := by decide +kernel
/-- Rows 139672 to 139679. -/
theorem rows051 : run test 139672 8 = true := by decide +kernel
/-- Rows 139680 to 139687. -/
theorem rows052 : run test 139680 8 = true := by decide +kernel
/-- Rows 139688 to 139695. -/
theorem rows053 : run test 139688 8 = true := by decide +kernel
/-- Rows 139696 to 139703. -/
theorem rows054 : run test 139696 8 = true := by decide +kernel
/-- Rows 139704 to 139711. -/
theorem rows055 : run test 139704 8 = true := by decide +kernel
/-- Rows 139712 to 139719. -/
theorem rows056 : run test 139712 8 = true := by decide +kernel
/-- Rows 139720 to 139727. -/
theorem rows057 : run test 139720 8 = true := by decide +kernel
/-- Rows 139728 to 139735. -/
theorem rows058 : run test 139728 8 = true := by decide +kernel
/-- Rows 139736 to 139743. -/
theorem rows059 : run test 139736 8 = true := by decide +kernel
/-- Rows 139744 to 139751. -/
theorem rows060 : run test 139744 8 = true := by decide +kernel
/-- Rows 139752 to 139759. -/
theorem rows061 : run test 139752 8 = true := by decide +kernel
/-- Rows 139760 to 139767. -/
theorem rows062 : run test 139760 8 = true := by decide +kernel
/-- Rows 139768 to 139775. -/
theorem rows063 : run test 139768 8 = true := by decide +kernel
/-- Rows 139776 to 139783. -/
theorem rows064 : run test 139776 8 = true := by decide +kernel
/-- Rows 139784 to 139791. -/
theorem rows065 : run test 139784 8 = true := by decide +kernel
/-- Rows 139792 to 139799. -/
theorem rows066 : run test 139792 8 = true := by decide +kernel
/-- Rows 139800 to 139807. -/
theorem rows067 : run test 139800 8 = true := by decide +kernel
/-- Rows 139808 to 139815. -/
theorem rows068 : run test 139808 8 = true := by decide +kernel
/-- Rows 139816 to 139823. -/
theorem rows069 : run test 139816 8 = true := by decide +kernel
/-- Rows 139824 to 139831. -/
theorem rows070 : run test 139824 8 = true := by decide +kernel
/-- Rows 139832 to 139839. -/
theorem rows071 : run test 139832 8 = true := by decide +kernel
/-- Rows 139840 to 139847. -/
theorem rows072 : run test 139840 8 = true := by decide +kernel
/-- Rows 139848 to 139855. -/
theorem rows073 : run test 139848 8 = true := by decide +kernel
/-- Rows 139856 to 139863. -/
theorem rows074 : run test 139856 8 = true := by decide +kernel
/-- Rows 139864 to 139871. -/
theorem rows075 : run test 139864 8 = true := by decide +kernel
/-- Rows 139872 to 139879. -/
theorem rows076 : run test 139872 8 = true := by decide +kernel
/-- Rows 139880 to 139887. -/
theorem rows077 : run test 139880 8 = true := by decide +kernel
/-- Rows 139888 to 139895. -/
theorem rows078 : run test 139888 8 = true := by decide +kernel
/-- Rows 139896 to 139903. -/
theorem rows079 : run test 139896 8 = true := by decide +kernel
/-- Rows 139904 to 139911. -/
theorem rows080 : run test 139904 8 = true := by decide +kernel
/-- Rows 139912 to 139919. -/
theorem rows081 : run test 139912 8 = true := by decide +kernel
/-- Rows 139920 to 139927. -/
theorem rows082 : run test 139920 8 = true := by decide +kernel
/-- Rows 139928 to 139935. -/
theorem rows083 : run test 139928 8 = true := by decide +kernel
/-- Rows 139936 to 139943. -/
theorem rows084 : run test 139936 8 = true := by decide +kernel
/-- Rows 139944 to 139951. -/
theorem rows085 : run test 139944 8 = true := by decide +kernel
/-- Rows 139952 to 139959. -/
theorem rows086 : run test 139952 8 = true := by decide +kernel
/-- Rows 139960 to 139967. -/
theorem rows087 : run test 139960 8 = true := by decide +kernel
/-- Rows 139968 to 139975. -/
theorem rows088 : run test 139968 8 = true := by decide +kernel
/-- Rows 139976 to 139983. -/
theorem rows089 : run test 139976 8 = true := by decide +kernel
/-- Rows 139984 to 139991. -/
theorem rows090 : run test 139984 8 = true := by decide +kernel
/-- Rows 139992 to 139999. -/
theorem rows091 : run test 139992 8 = true := by decide +kernel
/-- Rows 140000 to 140007. -/
theorem rows092 : run test 140000 8 = true := by decide +kernel
/-- Rows 140008 to 140015. -/
theorem rows093 : run test 140008 8 = true := by decide +kernel
/-- Rows 140016 to 140023. -/
theorem rows094 : run test 140016 8 = true := by decide +kernel
/-- Rows 140024 to 140031. -/
theorem rows095 : run test 140024 8 = true := by decide +kernel
/-- Rows 140032 to 140039. -/
theorem rows096 : run test 140032 8 = true := by decide +kernel
/-- Rows 140040 to 140047. -/
theorem rows097 : run test 140040 8 = true := by decide +kernel
/-- Rows 140048 to 140055. -/
theorem rows098 : run test 140048 8 = true := by decide +kernel
/-- Rows 140056 to 140063. -/
theorem rows099 : run test 140056 8 = true := by decide +kernel
/-- Rows 140064 to 140071. -/
theorem rows100 : run test 140064 8 = true := by decide +kernel
/-- Rows 140072 to 140079. -/
theorem rows101 : run test 140072 8 = true := by decide +kernel
/-- Rows 140080 to 140087. -/
theorem rows102 : run test 140080 8 = true := by decide +kernel
/-- Rows 140088 to 140095. -/
theorem rows103 : run test 140088 8 = true := by decide +kernel
/-- Rows 140096 to 140103. -/
theorem rows104 : run test 140096 8 = true := by decide +kernel
/-- Rows 140104 to 140111. -/
theorem rows105 : run test 140104 8 = true := by decide +kernel
/-- Rows 140112 to 140119. -/
theorem rows106 : run test 140112 8 = true := by decide +kernel
/-- Rows 140120 to 140127. -/
theorem rows107 : run test 140120 8 = true := by decide +kernel
/-- Rows 140128 to 140135. -/
theorem rows108 : run test 140128 8 = true := by decide +kernel
/-- Rows 140136 to 140143. -/
theorem rows109 : run test 140136 8 = true := by decide +kernel
/-- Rows 140144 to 140151. -/
theorem rows110 : run test 140144 8 = true := by decide +kernel
/-- Rows 140152 to 140159. -/
theorem rows111 : run test 140152 8 = true := by decide +kernel
/-- Rows 140160 to 140167. -/
theorem rows112 : run test 140160 8 = true := by decide +kernel
/-- Rows 140168 to 140175. -/
theorem rows113 : run test 140168 8 = true := by decide +kernel
/-- Rows 140176 to 140183. -/
theorem rows114 : run test 140176 8 = true := by decide +kernel
/-- Rows 140184 to 140191. -/
theorem rows115 : run test 140184 8 = true := by decide +kernel
/-- Rows 140192 to 140199. -/
theorem rows116 : run test 140192 8 = true := by decide +kernel
/-- Rows 140200 to 140207. -/
theorem rows117 : run test 140200 8 = true := by decide +kernel
/-- Rows 140208 to 140215. -/
theorem rows118 : run test 140208 8 = true := by decide +kernel
/-- Rows 140216 to 140223. -/
theorem rows119 : run test 140216 8 = true := by decide +kernel
/-- Rows 140224 to 140231. -/
theorem rows120 : run test 140224 8 = true := by decide +kernel
/-- Rows 140232 to 140239. -/
theorem rows121 : run test 140232 8 = true := by decide +kernel
/-- Rows 140240 to 140247. -/
theorem rows122 : run test 140240 8 = true := by decide +kernel
/-- Rows 140248 to 140255. -/
theorem rows123 : run test 140248 8 = true := by decide +kernel
/-- Rows 140256 to 140263. -/
theorem rows124 : run test 140256 8 = true := by decide +kernel
/-- Rows 140264 to 140271. -/
theorem rows125 : run test 140264 8 = true := by decide +kernel
/-- Rows 140272 to 140279. -/
theorem rows126 : run test 140272 8 = true := by decide +kernel
/-- Rows 140280 to 140287. -/
theorem rows127 : run test 140280 8 = true := by decide +kernel

/-- Rows 139264 to 139391 pass. -/
theorem upto0016 : Upto test 139264 128 :=
  Upto.nil (p := test) (a := 139264) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 139264 to 139519 pass. -/
theorem upto0032 : Upto test 139264 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 139264 to 139647 pass. -/
theorem upto0048 : Upto test 139264 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 139264 to 139775 pass. -/
theorem upto0064 : Upto test 139264 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 139264 to 139903 pass. -/
theorem upto0080 : Upto test 139264 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 139264 to 140031 pass. -/
theorem upto0096 : Upto test 139264 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 139264 to 140159 pass. -/
theorem upto0112 : Upto test 139264 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 139264 to 140287 pass. -/
theorem rows : Upto test 139264 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part136
