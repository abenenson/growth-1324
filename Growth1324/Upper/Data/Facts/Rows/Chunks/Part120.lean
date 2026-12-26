import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part089

/-! Rows 122880 to 123903 of the row test, window 120 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part120` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part120
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[303,407,408,476,479,480,481,482,483],[120],[37,50,51,59,60],[3373,
    3374,3375,3376,3377,3379,3380,3381,3382,3383,3384,3385,3386,3387,3390,3391,3392,3393,3394,3395,5566,5567,5568,
    5569,5570,5572,5573,5574,5575,5576,5577,5578,5579,5581,5582,5583,5584,5585,5586,6772,6773,6774,6775,6776,6779,
    6783,6784,6785,6786,6788,6791,6792,6863,6870,6877,6878,6879,6880,6881,6882,6883,6884,6885,6886,6887,6888,6889,
    6890,6891,6892,6893,6894,6895,6896,6897,6898,6899,6900,6901,6902,6903,6904,6905,6906,6907,6908,6909,6910,6911,
    6912,6913,6914,6915,6916,6917,6918,6919,6920,6921,6922,6923,6924,6925,6926,6927,6928,6929,6930,6931,6932,6933,
    6934,6935,6936,6937,6938,6939,6940,6941,6942,6943,6944,6945,6946,6947,6948,6949,6950,6951,6952,6953,6954,6955,
    6956,6957,6958,6959,6960,6961,6962,6963,6964,6965,6966,6967,6968,6969,6970,6971,6972,6973,6974,6975,6976,6977,
    6978,6979,6980,6981,6982,6983,6984,6985,6986,6987,6988,6989,6990,6991,6992,6993,6994,6995,6996,6997,6998,6999,
    7000,7001,7002,7003,7004,7005,7006,7007,7008,7009,7010],[37,50,51,59,60],[316,317,318,319,320,475,476,551,552],
    [16],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 479 (.fork 408 (.fork 407 (.fork 303 (.one 303 Edges.chunk00303) (.one 407
    Edges.chunk00407)) (.one 408 Edges.chunk00408)) (.fork 476 (.one 476 Edges.chunk00476) (.one 479
    Edges.chunk00479))) (.fork 481 (.fork 480 (.one 480 Edges.chunk00480) (.one 481 Edges.chunk00481)) (.fork 482
    (.one 482 Edges.chunk00482) (.one 483 Edges.chunk00483))))
  gauge := ChunkTree.get (.one 120 Gauges.chunk00120)
  start := ChunkTree.get (.fork 51 (.fork 50 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 50
    OutputStarts.chunk00050)) (.one 51 OutputStarts.chunk00051)) (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60
    OutputStarts.chunk00060)))
  out := ChunkTree.get (.fork 6916 (.fork 6784 (.fork 5569 (.fork 3385 (.fork 3379 (.fork 3375 (.fork 3374
    (.fork 3373 (.one 3373 Outputs.chunk03373) (.one 3374 Outputs.chunk03374)) (.one 3375 Outputs.chunk03375))
    (.fork 3377 (.fork 3376 (.one 3376 Outputs.chunk03376) (.one 3377 Outputs.chunk03377)) (.one 3379
    Outputs.chunk03379))) (.fork 3382 (.fork 3381 (.fork 3380 (.one 3380 Outputs.chunk03380) (.one 3381
    Outputs.chunk03381)) (.one 3382 Outputs.chunk03382)) (.fork 3384 (.fork 3383 (.one 3383 Outputs.chunk03383)
    (.one 3384 Outputs.chunk03384)) (.one 3385 Outputs.chunk03385)))) (.fork 3393 (.fork 3390 (.fork 3387 (.fork 3386
    (.one 3386 Outputs.chunk03386) (.one 3387 Outputs.chunk03387)) (.one 3390 Outputs.chunk03390)) (.fork 3392
    (.fork 3391 (.one 3391 Outputs.chunk03391) (.one 3392 Outputs.chunk03392)) (.one 3393 Outputs.chunk03393)))
    (.fork 5566 (.fork 3395 (.fork 3394 (.one 3394 Outputs.chunk03394) (.one 3395 Outputs.chunk03395)) (.one 5566
    Outputs.chunk05566)) (.fork 5568 (.fork 5567 (.one 5567 Outputs.chunk05567) (.one 5568 Outputs.chunk05568))
    (.one 5569 Outputs.chunk05569))))) (.fork 5583 (.fork 5576 (.fork 5573 (.fork 5572 (.fork 5570 (.one 5570
    Outputs.chunk05570) (.one 5572 Outputs.chunk05572)) (.one 5573 Outputs.chunk05573)) (.fork 5575 (.fork 5574
    (.one 5574 Outputs.chunk05574) (.one 5575 Outputs.chunk05575)) (.one 5576 Outputs.chunk05576))) (.fork 5579
    (.fork 5578 (.fork 5577 (.one 5577 Outputs.chunk05577) (.one 5578 Outputs.chunk05578)) (.one 5579
    Outputs.chunk05579)) (.fork 5582 (.fork 5581 (.one 5581 Outputs.chunk05581) (.one 5582 Outputs.chunk05582))
    (.one 5583 Outputs.chunk05583)))) (.fork 6774 (.fork 5586 (.fork 5585 (.fork 5584 (.one 5584 Outputs.chunk05584)
    (.one 5585 Outputs.chunk05585)) (.one 5586 Outputs.chunk05586)) (.fork 6773 (.fork 6772 (.one 6772
    Outputs.chunk06772) (.one 6773 Outputs.chunk06773)) (.one 6774 Outputs.chunk06774))) (.fork 6779 (.fork 6776
    (.fork 6775 (.one 6775 Outputs.chunk06775) (.one 6776 Outputs.chunk06776)) (.one 6779 Outputs.chunk06779))
    (.fork 6783 (.one 6783 Outputs.chunk06783) (.one 6784 Outputs.chunk06784)))))) (.fork 6893 (.fork 6881
    (.fork 6863 (.fork 6788 (.fork 6786 (.fork 6785 (.one 6785 Outputs.chunk06785) (.one 6786 Outputs.chunk06786))
    (.one 6788 Outputs.chunk06788)) (.fork 6792 (.fork 6791 (.one 6791 Outputs.chunk06791) (.one 6792
    Outputs.chunk06792)) (.one 6863 Outputs.chunk06863))) (.fork 6878 (.fork 6877 (.fork 6870 (.one 6870
    Outputs.chunk06870) (.one 6877 Outputs.chunk06877)) (.one 6878 Outputs.chunk06878)) (.fork 6880 (.fork 6879
    (.one 6879 Outputs.chunk06879) (.one 6880 Outputs.chunk06880)) (.one 6881 Outputs.chunk06881)))) (.fork 6887
    (.fork 6884 (.fork 6883 (.fork 6882 (.one 6882 Outputs.chunk06882) (.one 6883 Outputs.chunk06883)) (.one 6884
    Outputs.chunk06884)) (.fork 6886 (.fork 6885 (.one 6885 Outputs.chunk06885) (.one 6886 Outputs.chunk06886))
    (.one 6887 Outputs.chunk06887))) (.fork 6890 (.fork 6889 (.fork 6888 (.one 6888 Outputs.chunk06888) (.one 6889
    Outputs.chunk06889)) (.one 6890 Outputs.chunk06890)) (.fork 6892 (.fork 6891 (.one 6891 Outputs.chunk06891)
    (.one 6892 Outputs.chunk06892)) (.one 6893 Outputs.chunk06893))))) (.fork 6905 (.fork 6899 (.fork 6896
    (.fork 6895 (.fork 6894 (.one 6894 Outputs.chunk06894) (.one 6895 Outputs.chunk06895)) (.one 6896
    Outputs.chunk06896)) (.fork 6898 (.fork 6897 (.one 6897 Outputs.chunk06897) (.one 6898 Outputs.chunk06898))
    (.one 6899 Outputs.chunk06899))) (.fork 6902 (.fork 6901 (.fork 6900 (.one 6900 Outputs.chunk06900) (.one 6901
    Outputs.chunk06901)) (.one 6902 Outputs.chunk06902)) (.fork 6904 (.fork 6903 (.one 6903 Outputs.chunk06903)
    (.one 6904 Outputs.chunk06904)) (.one 6905 Outputs.chunk06905)))) (.fork 6911 (.fork 6908 (.fork 6907 (.fork 6906
    (.one 6906 Outputs.chunk06906) (.one 6907 Outputs.chunk06907)) (.one 6908 Outputs.chunk06908)) (.fork 6910
    (.fork 6909 (.one 6909 Outputs.chunk06909) (.one 6910 Outputs.chunk06910)) (.one 6911 Outputs.chunk06911)))
    (.fork 6914 (.fork 6913 (.fork 6912 (.one 6912 Outputs.chunk06912) (.one 6913 Outputs.chunk06913)) (.one 6914
    Outputs.chunk06914)) (.fork 6915 (.one 6915 Outputs.chunk06915) (.one 6916 Outputs.chunk06916))))))) (.fork 6963
    (.fork 6940 (.fork 6928 (.fork 6922 (.fork 6919 (.fork 6918 (.fork 6917 (.one 6917 Outputs.chunk06917) (.one 6918
    Outputs.chunk06918)) (.one 6919 Outputs.chunk06919)) (.fork 6921 (.fork 6920 (.one 6920 Outputs.chunk06920)
    (.one 6921 Outputs.chunk06921)) (.one 6922 Outputs.chunk06922))) (.fork 6925 (.fork 6924 (.fork 6923 (.one 6923
    Outputs.chunk06923) (.one 6924 Outputs.chunk06924)) (.one 6925 Outputs.chunk06925)) (.fork 6927 (.fork 6926
    (.one 6926 Outputs.chunk06926) (.one 6927 Outputs.chunk06927)) (.one 6928 Outputs.chunk06928)))) (.fork 6934
    (.fork 6931 (.fork 6930 (.fork 6929 (.one 6929 Outputs.chunk06929) (.one 6930 Outputs.chunk06930)) (.one 6931
    Outputs.chunk06931)) (.fork 6933 (.fork 6932 (.one 6932 Outputs.chunk06932) (.one 6933 Outputs.chunk06933))
    (.one 6934 Outputs.chunk06934))) (.fork 6937 (.fork 6936 (.fork 6935 (.one 6935 Outputs.chunk06935) (.one 6936
    Outputs.chunk06936)) (.one 6937 Outputs.chunk06937)) (.fork 6939 (.fork 6938 (.one 6938 Outputs.chunk06938)
    (.one 6939 Outputs.chunk06939)) (.one 6940 Outputs.chunk06940))))) (.fork 6952 (.fork 6946 (.fork 6943
    (.fork 6942 (.fork 6941 (.one 6941 Outputs.chunk06941) (.one 6942 Outputs.chunk06942)) (.one 6943
    Outputs.chunk06943)) (.fork 6945 (.fork 6944 (.one 6944 Outputs.chunk06944) (.one 6945 Outputs.chunk06945))
    (.one 6946 Outputs.chunk06946))) (.fork 6949 (.fork 6948 (.fork 6947 (.one 6947 Outputs.chunk06947) (.one 6948
    Outputs.chunk06948)) (.one 6949 Outputs.chunk06949)) (.fork 6951 (.fork 6950 (.one 6950 Outputs.chunk06950)
    (.one 6951 Outputs.chunk06951)) (.one 6952 Outputs.chunk06952)))) (.fork 6958 (.fork 6955 (.fork 6954 (.fork 6953
    (.one 6953 Outputs.chunk06953) (.one 6954 Outputs.chunk06954)) (.one 6955 Outputs.chunk06955)) (.fork 6957
    (.fork 6956 (.one 6956 Outputs.chunk06956) (.one 6957 Outputs.chunk06957)) (.one 6958 Outputs.chunk06958)))
    (.fork 6961 (.fork 6960 (.fork 6959 (.one 6959 Outputs.chunk06959) (.one 6960 Outputs.chunk06960)) (.one 6961
    Outputs.chunk06961)) (.fork 6962 (.one 6962 Outputs.chunk06962) (.one 6963 Outputs.chunk06963)))))) (.fork 6987
    (.fork 6975 (.fork 6969 (.fork 6966 (.fork 6965 (.fork 6964 (.one 6964 Outputs.chunk06964) (.one 6965
    Outputs.chunk06965)) (.one 6966 Outputs.chunk06966)) (.fork 6968 (.fork 6967 (.one 6967 Outputs.chunk06967)
    (.one 6968 Outputs.chunk06968)) (.one 6969 Outputs.chunk06969))) (.fork 6972 (.fork 6971 (.fork 6970 (.one 6970
    Outputs.chunk06970) (.one 6971 Outputs.chunk06971)) (.one 6972 Outputs.chunk06972)) (.fork 6974 (.fork 6973
    (.one 6973 Outputs.chunk06973) (.one 6974 Outputs.chunk06974)) (.one 6975 Outputs.chunk06975)))) (.fork 6981
    (.fork 6978 (.fork 6977 (.fork 6976 (.one 6976 Outputs.chunk06976) (.one 6977 Outputs.chunk06977)) (.one 6978
    Outputs.chunk06978)) (.fork 6980 (.fork 6979 (.one 6979 Outputs.chunk06979) (.one 6980 Outputs.chunk06980))
    (.one 6981 Outputs.chunk06981))) (.fork 6984 (.fork 6983 (.fork 6982 (.one 6982 Outputs.chunk06982) (.one 6983
    Outputs.chunk06983)) (.one 6984 Outputs.chunk06984)) (.fork 6986 (.fork 6985 (.one 6985 Outputs.chunk06985)
    (.one 6986 Outputs.chunk06986)) (.one 6987 Outputs.chunk06987))))) (.fork 6999 (.fork 6993 (.fork 6990
    (.fork 6989 (.fork 6988 (.one 6988 Outputs.chunk06988) (.one 6989 Outputs.chunk06989)) (.one 6990
    Outputs.chunk06990)) (.fork 6992 (.fork 6991 (.one 6991 Outputs.chunk06991) (.one 6992 Outputs.chunk06992))
    (.one 6993 Outputs.chunk06993))) (.fork 6996 (.fork 6995 (.fork 6994 (.one 6994 Outputs.chunk06994) (.one 6995
    Outputs.chunk06995)) (.one 6996 Outputs.chunk06996)) (.fork 6998 (.fork 6997 (.one 6997 Outputs.chunk06997)
    (.one 6998 Outputs.chunk06998)) (.one 6999 Outputs.chunk06999)))) (.fork 7005 (.fork 7002 (.fork 7001 (.fork 7000
    (.one 7000 Outputs.chunk07000) (.one 7001 Outputs.chunk07001)) (.one 7002 Outputs.chunk07002)) (.fork 7004
    (.fork 7003 (.one 7003 Outputs.chunk07003) (.one 7004 Outputs.chunk07004)) (.one 7005 Outputs.chunk07005)))
    (.fork 7008 (.fork 7007 (.fork 7006 (.one 7006 Outputs.chunk07006) (.one 7007 Outputs.chunk07007)) (.one 7008
    Outputs.chunk07008)) (.fork 7009 (.one 7009 Outputs.chunk07009) (.one 7010 Outputs.chunk07010))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 50 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 50
    CopyStarts.chunk00050)) (.one 51 CopyStarts.chunk00051)) (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 60
    CopyStarts.chunk00060)))
  copy := ChunkTree.get (.fork 320 (.fork 318 (.fork 317 (.fork 316 (.one 316 Copies.chunk00316) (.one 317
    Copies.chunk00317)) (.one 318 Copies.chunk00318)) (.fork 319 (.one 319 Copies.chunk00319) (.one 320
    Copies.chunk00320))) (.fork 476 (.fork 475 (.one 475 Copies.chunk00475) (.one 476 Copies.chunk00476)) (.fork 551
    (.one 551 Copies.chunk00551) (.one 552 Copies.chunk00552))))
  label := ChunkTree.get (.one 16 Labels.chunk00016)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 122880 to 122887. -/
theorem rows000 : run test 122880 8 = true := by decide +kernel
/-- Rows 122888 to 122895. -/
theorem rows001 : run test 122888 8 = true := by decide +kernel
/-- Rows 122896 to 122903. -/
theorem rows002 : run test 122896 8 = true := by decide +kernel
/-- Rows 122904 to 122911. -/
theorem rows003 : run test 122904 8 = true := by decide +kernel
/-- Rows 122912 to 122919. -/
theorem rows004 : run test 122912 8 = true := by decide +kernel
/-- Rows 122920 to 122927. -/
theorem rows005 : run test 122920 8 = true := by decide +kernel
/-- Rows 122928 to 122935. -/
theorem rows006 : run test 122928 8 = true := by decide +kernel
/-- Rows 122936 to 122943. -/
theorem rows007 : run test 122936 8 = true := by decide +kernel
/-- Rows 122944 to 122951. -/
theorem rows008 : run test 122944 8 = true := by decide +kernel
/-- Rows 122952 to 122959. -/
theorem rows009 : run test 122952 8 = true := by decide +kernel
/-- Rows 122960 to 122967. -/
theorem rows010 : run test 122960 8 = true := by decide +kernel
/-- Rows 122968 to 122975. -/
theorem rows011 : run test 122968 8 = true := by decide +kernel
/-- Rows 122976 to 122983. -/
theorem rows012 : run test 122976 8 = true := by decide +kernel
/-- Rows 122984 to 122991. -/
theorem rows013 : run test 122984 8 = true := by decide +kernel
/-- Rows 122992 to 122999. -/
theorem rows014 : run test 122992 8 = true := by decide +kernel
/-- Rows 123000 to 123007. -/
theorem rows015 : run test 123000 8 = true := by decide +kernel
/-- Rows 123008 to 123015. -/
theorem rows016 : run test 123008 8 = true := by decide +kernel
/-- Rows 123016 to 123023. -/
theorem rows017 : run test 123016 8 = true := by decide +kernel
/-- Rows 123024 to 123031. -/
theorem rows018 : run test 123024 8 = true := by decide +kernel
/-- Rows 123032 to 123039. -/
theorem rows019 : run test 123032 8 = true := by decide +kernel
/-- Rows 123040 to 123047. -/
theorem rows020 : run test 123040 8 = true := by decide +kernel
/-- Rows 123048 to 123055. -/
theorem rows021 : run test 123048 8 = true := by decide +kernel
/-- Rows 123056 to 123063. -/
theorem rows022 : run test 123056 8 = true := by decide +kernel
/-- Rows 123064 to 123071. -/
theorem rows023 : run test 123064 8 = true := by decide +kernel
/-- Rows 123072 to 123079. -/
theorem rows024 : run test 123072 8 = true := by decide +kernel
/-- Rows 123080 to 123087. -/
theorem rows025 : run test 123080 8 = true := by decide +kernel
/-- Rows 123088 to 123095. -/
theorem rows026 : run test 123088 8 = true := by decide +kernel
/-- Rows 123096 to 123103. -/
theorem rows027 : run test 123096 8 = true := by decide +kernel
/-- Rows 123104 to 123111. -/
theorem rows028 : run test 123104 8 = true := by decide +kernel
/-- Rows 123112 to 123119. -/
theorem rows029 : run test 123112 8 = true := by decide +kernel
/-- Rows 123120 to 123127. -/
theorem rows030 : run test 123120 8 = true := by decide +kernel
/-- Rows 123128 to 123135. -/
theorem rows031 : run test 123128 8 = true := by decide +kernel
/-- Rows 123136 to 123143. -/
theorem rows032 : run test 123136 8 = true := by decide +kernel
/-- Rows 123144 to 123151. -/
theorem rows033 : run test 123144 8 = true := by decide +kernel
/-- Rows 123152 to 123159. -/
theorem rows034 : run test 123152 8 = true := by decide +kernel
/-- Rows 123160 to 123167. -/
theorem rows035 : run test 123160 8 = true := by decide +kernel
/-- Rows 123168 to 123175. -/
theorem rows036 : run test 123168 8 = true := by decide +kernel
/-- Rows 123176 to 123183. -/
theorem rows037 : run test 123176 8 = true := by decide +kernel
/-- Rows 123184 to 123191. -/
theorem rows038 : run test 123184 8 = true := by decide +kernel
/-- Rows 123192 to 123199. -/
theorem rows039 : run test 123192 8 = true := by decide +kernel
/-- Rows 123200 to 123207. -/
theorem rows040 : run test 123200 8 = true := by decide +kernel
/-- Rows 123208 to 123215. -/
theorem rows041 : run test 123208 8 = true := by decide +kernel
/-- Rows 123216 to 123223. -/
theorem rows042 : run test 123216 8 = true := by decide +kernel
/-- Rows 123224 to 123231. -/
theorem rows043 : run test 123224 8 = true := by decide +kernel
/-- Rows 123232 to 123239. -/
theorem rows044 : run test 123232 8 = true := by decide +kernel
/-- Rows 123240 to 123247. -/
theorem rows045 : run test 123240 8 = true := by decide +kernel
/-- Rows 123248 to 123255. -/
theorem rows046 : run test 123248 8 = true := by decide +kernel
/-- Rows 123256 to 123263. -/
theorem rows047 : run test 123256 8 = true := by decide +kernel
/-- Rows 123264 to 123271. -/
theorem rows048 : run test 123264 8 = true := by decide +kernel
/-- Rows 123272 to 123279. -/
theorem rows049 : run test 123272 8 = true := by decide +kernel
/-- Rows 123280 to 123287. -/
theorem rows050 : run test 123280 8 = true := by decide +kernel
/-- Rows 123288 to 123295. -/
theorem rows051 : run test 123288 8 = true := by decide +kernel
/-- Rows 123296 to 123303. -/
theorem rows052 : run test 123296 8 = true := by decide +kernel
/-- Rows 123304 to 123311. -/
theorem rows053 : run test 123304 8 = true := by decide +kernel
/-- Rows 123312 to 123319. -/
theorem rows054 : run test 123312 8 = true := by decide +kernel
/-- Rows 123320 to 123327. -/
theorem rows055 : run test 123320 8 = true := by decide +kernel
/-- Rows 123328 to 123335. -/
theorem rows056 : run test 123328 8 = true := by decide +kernel
/-- Rows 123336 to 123343. -/
theorem rows057 : run test 123336 8 = true := by decide +kernel
/-- Rows 123344 to 123351. -/
theorem rows058 : run test 123344 8 = true := by decide +kernel
/-- Rows 123352 to 123359. -/
theorem rows059 : run test 123352 8 = true := by decide +kernel
/-- Rows 123360 to 123367. -/
theorem rows060 : run test 123360 8 = true := by decide +kernel
/-- Rows 123368 to 123375. -/
theorem rows061 : run test 123368 8 = true := by decide +kernel
/-- Rows 123376 to 123383. -/
theorem rows062 : run test 123376 8 = true := by decide +kernel
/-- Rows 123384 to 123391. -/
theorem rows063 : run test 123384 8 = true := by decide +kernel
/-- Rows 123392 to 123399. -/
theorem rows064 : run test 123392 8 = true := by decide +kernel
/-- Rows 123400 to 123407. -/
theorem rows065 : run test 123400 8 = true := by decide +kernel
/-- Rows 123408 to 123415. -/
theorem rows066 : run test 123408 8 = true := by decide +kernel
/-- Rows 123416 to 123423. -/
theorem rows067 : run test 123416 8 = true := by decide +kernel
/-- Rows 123424 to 123431. -/
theorem rows068 : run test 123424 8 = true := by decide +kernel
/-- Rows 123432 to 123439. -/
theorem rows069 : run test 123432 8 = true := by decide +kernel
/-- Rows 123440 to 123447. -/
theorem rows070 : run test 123440 8 = true := by decide +kernel
/-- Rows 123448 to 123455. -/
theorem rows071 : run test 123448 8 = true := by decide +kernel
/-- Rows 123456 to 123463. -/
theorem rows072 : run test 123456 8 = true := by decide +kernel
/-- Rows 123464 to 123471. -/
theorem rows073 : run test 123464 8 = true := by decide +kernel
/-- Rows 123472 to 123479. -/
theorem rows074 : run test 123472 8 = true := by decide +kernel
/-- Rows 123480 to 123487. -/
theorem rows075 : run test 123480 8 = true := by decide +kernel
/-- Rows 123488 to 123495. -/
theorem rows076 : run test 123488 8 = true := by decide +kernel
/-- Rows 123496 to 123503. -/
theorem rows077 : run test 123496 8 = true := by decide +kernel
/-- Rows 123504 to 123511. -/
theorem rows078 : run test 123504 8 = true := by decide +kernel
/-- Rows 123512 to 123519. -/
theorem rows079 : run test 123512 8 = true := by decide +kernel
/-- Rows 123520 to 123527. -/
theorem rows080 : run test 123520 8 = true := by decide +kernel
/-- Rows 123528 to 123535. -/
theorem rows081 : run test 123528 8 = true := by decide +kernel
/-- Rows 123536 to 123543. -/
theorem rows082 : run test 123536 8 = true := by decide +kernel
/-- Rows 123544 to 123551. -/
theorem rows083 : run test 123544 8 = true := by decide +kernel
/-- Rows 123552 to 123559. -/
theorem rows084 : run test 123552 8 = true := by decide +kernel
/-- Rows 123560 to 123567. -/
theorem rows085 : run test 123560 8 = true := by decide +kernel
/-- Rows 123568 to 123575. -/
theorem rows086 : run test 123568 8 = true := by decide +kernel
/-- Rows 123576 to 123583. -/
theorem rows087 : run test 123576 8 = true := by decide +kernel
/-- Rows 123584 to 123591. -/
theorem rows088 : run test 123584 8 = true := by decide +kernel
/-- Rows 123592 to 123599. -/
theorem rows089 : run test 123592 8 = true := by decide +kernel
/-- Rows 123600 to 123607. -/
theorem rows090 : run test 123600 8 = true := by decide +kernel
/-- Rows 123608 to 123615. -/
theorem rows091 : run test 123608 8 = true := by decide +kernel
/-- Rows 123616 to 123623. -/
theorem rows092 : run test 123616 8 = true := by decide +kernel
/-- Rows 123624 to 123631. -/
theorem rows093 : run test 123624 8 = true := by decide +kernel
/-- Rows 123632 to 123639. -/
theorem rows094 : run test 123632 8 = true := by decide +kernel
/-- Rows 123640 to 123647. -/
theorem rows095 : run test 123640 8 = true := by decide +kernel
/-- Rows 123648 to 123655. -/
theorem rows096 : run test 123648 8 = true := by decide +kernel
/-- Rows 123656 to 123663. -/
theorem rows097 : run test 123656 8 = true := by decide +kernel
/-- Rows 123664 to 123671. -/
theorem rows098 : run test 123664 8 = true := by decide +kernel
/-- Rows 123672 to 123679. -/
theorem rows099 : run test 123672 8 = true := by decide +kernel
/-- Rows 123680 to 123687. -/
theorem rows100 : run test 123680 8 = true := by decide +kernel
/-- Rows 123688 to 123695. -/
theorem rows101 : run test 123688 8 = true := by decide +kernel
/-- Rows 123696 to 123703. -/
theorem rows102 : run test 123696 8 = true := by decide +kernel
/-- Rows 123704 to 123711. -/
theorem rows103 : run test 123704 8 = true := by decide +kernel
/-- Rows 123712 to 123719. -/
theorem rows104 : run test 123712 8 = true := by decide +kernel
/-- Rows 123720 to 123727. -/
theorem rows105 : run test 123720 8 = true := by decide +kernel
/-- Rows 123728 to 123735. -/
theorem rows106 : run test 123728 8 = true := by decide +kernel
/-- Rows 123736 to 123743. -/
theorem rows107 : run test 123736 8 = true := by decide +kernel
/-- Rows 123744 to 123751. -/
theorem rows108 : run test 123744 8 = true := by decide +kernel
/-- Rows 123752 to 123759. -/
theorem rows109 : run test 123752 8 = true := by decide +kernel
/-- Rows 123760 to 123767. -/
theorem rows110 : run test 123760 8 = true := by decide +kernel
/-- Rows 123768 to 123775. -/
theorem rows111 : run test 123768 8 = true := by decide +kernel
/-- Rows 123776 to 123783. -/
theorem rows112 : run test 123776 8 = true := by decide +kernel
/-- Rows 123784 to 123791. -/
theorem rows113 : run test 123784 8 = true := by decide +kernel
/-- Rows 123792 to 123799. -/
theorem rows114 : run test 123792 8 = true := by decide +kernel
/-- Rows 123800 to 123807. -/
theorem rows115 : run test 123800 8 = true := by decide +kernel
/-- Rows 123808 to 123815. -/
theorem rows116 : run test 123808 8 = true := by decide +kernel
/-- Rows 123816 to 123823. -/
theorem rows117 : run test 123816 8 = true := by decide +kernel
/-- Rows 123824 to 123831. -/
theorem rows118 : run test 123824 8 = true := by decide +kernel
/-- Rows 123832 to 123839. -/
theorem rows119 : run test 123832 8 = true := by decide +kernel
/-- Rows 123840 to 123847. -/
theorem rows120 : run test 123840 8 = true := by decide +kernel
/-- Rows 123848 to 123855. -/
theorem rows121 : run test 123848 8 = true := by decide +kernel
/-- Rows 123856 to 123863. -/
theorem rows122 : run test 123856 8 = true := by decide +kernel
/-- Rows 123864 to 123871. -/
theorem rows123 : run test 123864 8 = true := by decide +kernel
/-- Rows 123872 to 123879. -/
theorem rows124 : run test 123872 8 = true := by decide +kernel
/-- Rows 123880 to 123887. -/
theorem rows125 : run test 123880 8 = true := by decide +kernel
/-- Rows 123888 to 123895. -/
theorem rows126 : run test 123888 8 = true := by decide +kernel
/-- Rows 123896 to 123903. -/
theorem rows127 : run test 123896 8 = true := by decide +kernel

/-- Rows 122880 to 123007 pass. -/
theorem upto0016 : Upto test 122880 128 :=
  Upto.nil (p := test) (a := 122880) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 122880 to 123135 pass. -/
theorem upto0032 : Upto test 122880 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 122880 to 123263 pass. -/
theorem upto0048 : Upto test 122880 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 122880 to 123391 pass. -/
theorem upto0064 : Upto test 122880 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 122880 to 123519 pass. -/
theorem upto0080 : Upto test 122880 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 122880 to 123647 pass. -/
theorem upto0096 : Upto test 122880 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 122880 to 123775 pass. -/
theorem upto0112 : Upto test 122880 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 122880 to 123903 pass. -/
theorem rows : Upto test 122880 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part120
