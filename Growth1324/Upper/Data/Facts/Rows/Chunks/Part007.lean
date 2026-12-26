import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013

/-! Rows 7168 to 8191 of the row test, window 7 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part007` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part007
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1,2,8,9,10,11,12,26,27,28,29,30,31],[7],[0,1,3,4],[54,57,58,59,60,61,
    62,63,64,65,66,67,68,69,70,71,72,73,74,75,268,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,
    288,345,346,347,348,349,352,353,354,355,356,360,361,362,363,366,367,368,369,370,377,385,392,399,406,854,861,868,
    875,882,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,
    915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,
    943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,
    971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,
    999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,
    1022,1023],[0,1,3,4],[29,30,31,32,97,98,99],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 12 (.fork 9 (.fork 2 (.fork 1 (.one 1 Edges.chunk00001) (.one 2 Edges.chunk00002))
    (.fork 8 (.one 8 Edges.chunk00008) (.one 9 Edges.chunk00009))) (.fork 11 (.fork 10 (.one 10 Edges.chunk00010)
    (.one 11 Edges.chunk00011)) (.one 12 Edges.chunk00012))) (.fork 28 (.fork 27 (.fork 26 (.one 26 Edges.chunk00026)
    (.one 27 Edges.chunk00027)) (.one 28 Edges.chunk00028)) (.fork 30 (.fork 29 (.one 29 Edges.chunk00029) (.one 30
    Edges.chunk00030)) (.one 31 Edges.chunk00031))))
  gauge := ChunkTree.get (.one 7 Gauges.chunk00007)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 4 OutputStarts.chunk00004)))
  out := ChunkTree.get (.fork 922 (.fork 361 (.fork 275 (.fork 68 (.fork 62 (.fork 59 (.fork 57 (.fork 54 (.one 54
    Outputs.chunk00054) (.one 57 Outputs.chunk00057)) (.fork 58 (.one 58 Outputs.chunk00058) (.one 59
    Outputs.chunk00059))) (.fork 61 (.fork 60 (.one 60 Outputs.chunk00060) (.one 61 Outputs.chunk00061)) (.one 62
    Outputs.chunk00062))) (.fork 65 (.fork 64 (.fork 63 (.one 63 Outputs.chunk00063) (.one 64 Outputs.chunk00064))
    (.one 65 Outputs.chunk00065)) (.fork 67 (.fork 66 (.one 66 Outputs.chunk00066) (.one 67 Outputs.chunk00067))
    (.one 68 Outputs.chunk00068)))) (.fork 75 (.fork 72 (.fork 70 (.fork 69 (.one 69 Outputs.chunk00069) (.one 70
    Outputs.chunk00070)) (.fork 71 (.one 71 Outputs.chunk00071) (.one 72 Outputs.chunk00072))) (.fork 74 (.fork 73
    (.one 73 Outputs.chunk00073) (.one 74 Outputs.chunk00074)) (.one 75 Outputs.chunk00075))) (.fork 272 (.fork 271
    (.fork 268 (.one 268 Outputs.chunk00268) (.one 271 Outputs.chunk00271)) (.one 272 Outputs.chunk00272)) (.fork 274
    (.fork 273 (.one 273 Outputs.chunk00273) (.one 274 Outputs.chunk00274)) (.one 275 Outputs.chunk00275)))))
    (.fork 288 (.fork 282 (.fork 279 (.fork 277 (.fork 276 (.one 276 Outputs.chunk00276) (.one 277
    Outputs.chunk00277)) (.fork 278 (.one 278 Outputs.chunk00278) (.one 279 Outputs.chunk00279))) (.fork 281
    (.fork 280 (.one 280 Outputs.chunk00280) (.one 281 Outputs.chunk00281)) (.one 282 Outputs.chunk00282)))
    (.fork 285 (.fork 284 (.fork 283 (.one 283 Outputs.chunk00283) (.one 284 Outputs.chunk00284)) (.one 285
    Outputs.chunk00285)) (.fork 287 (.fork 286 (.one 286 Outputs.chunk00286) (.one 287 Outputs.chunk00287)) (.one 288
    Outputs.chunk00288)))) (.fork 352 (.fork 347 (.fork 346 (.fork 345 (.one 345 Outputs.chunk00345) (.one 346
    Outputs.chunk00346)) (.one 347 Outputs.chunk00347)) (.fork 349 (.fork 348 (.one 348 Outputs.chunk00348) (.one 349
    Outputs.chunk00349)) (.one 352 Outputs.chunk00352))) (.fork 355 (.fork 354 (.fork 353 (.one 353
    Outputs.chunk00353) (.one 354 Outputs.chunk00354)) (.one 355 Outputs.chunk00355)) (.fork 360 (.fork 356 (.one 356
    Outputs.chunk00356) (.one 360 Outputs.chunk00360)) (.one 361 Outputs.chunk00361)))))) (.fork 897 (.fork 854
    (.fork 370 (.fork 367 (.fork 363 (.fork 362 (.one 362 Outputs.chunk00362) (.one 363 Outputs.chunk00363))
    (.fork 366 (.one 366 Outputs.chunk00366) (.one 367 Outputs.chunk00367))) (.fork 369 (.fork 368 (.one 368
    Outputs.chunk00368) (.one 369 Outputs.chunk00369)) (.one 370 Outputs.chunk00370))) (.fork 392 (.fork 385
    (.fork 377 (.one 377 Outputs.chunk00377) (.one 385 Outputs.chunk00385)) (.one 392 Outputs.chunk00392)) (.fork 406
    (.fork 399 (.one 399 Outputs.chunk00399) (.one 406 Outputs.chunk00406)) (.one 854 Outputs.chunk00854))))
    (.fork 891 (.fork 882 (.fork 868 (.fork 861 (.one 861 Outputs.chunk00861) (.one 868 Outputs.chunk00868))
    (.fork 875 (.one 875 Outputs.chunk00875) (.one 882 Outputs.chunk00882))) (.fork 890 (.fork 889 (.one 889
    Outputs.chunk00889) (.one 890 Outputs.chunk00890)) (.one 891 Outputs.chunk00891))) (.fork 894 (.fork 893
    (.fork 892 (.one 892 Outputs.chunk00892) (.one 893 Outputs.chunk00893)) (.one 894 Outputs.chunk00894)) (.fork 896
    (.fork 895 (.one 895 Outputs.chunk00895) (.one 896 Outputs.chunk00896)) (.one 897 Outputs.chunk00897)))))
    (.fork 910 (.fork 904 (.fork 901 (.fork 899 (.fork 898 (.one 898 Outputs.chunk00898) (.one 899
    Outputs.chunk00899)) (.fork 900 (.one 900 Outputs.chunk00900) (.one 901 Outputs.chunk00901))) (.fork 903
    (.fork 902 (.one 902 Outputs.chunk00902) (.one 903 Outputs.chunk00903)) (.one 904 Outputs.chunk00904)))
    (.fork 907 (.fork 906 (.fork 905 (.one 905 Outputs.chunk00905) (.one 906 Outputs.chunk00906)) (.one 907
    Outputs.chunk00907)) (.fork 909 (.fork 908 (.one 908 Outputs.chunk00908) (.one 909 Outputs.chunk00909)) (.one 910
    Outputs.chunk00910)))) (.fork 916 (.fork 913 (.fork 912 (.fork 911 (.one 911 Outputs.chunk00911) (.one 912
    Outputs.chunk00912)) (.one 913 Outputs.chunk00913)) (.fork 915 (.fork 914 (.one 914 Outputs.chunk00914) (.one 915
    Outputs.chunk00915)) (.one 916 Outputs.chunk00916))) (.fork 919 (.fork 918 (.fork 917 (.one 917
    Outputs.chunk00917) (.one 918 Outputs.chunk00918)) (.one 919 Outputs.chunk00919)) (.fork 921 (.fork 920 (.one 920
    Outputs.chunk00920) (.one 921 Outputs.chunk00921)) (.one 922 Outputs.chunk00922))))))) (.fork 973 (.fork 948
    (.fork 935 (.fork 929 (.fork 926 (.fork 924 (.fork 923 (.one 923 Outputs.chunk00923) (.one 924
    Outputs.chunk00924)) (.fork 925 (.one 925 Outputs.chunk00925) (.one 926 Outputs.chunk00926))) (.fork 928
    (.fork 927 (.one 927 Outputs.chunk00927) (.one 928 Outputs.chunk00928)) (.one 929 Outputs.chunk00929)))
    (.fork 932 (.fork 931 (.fork 930 (.one 930 Outputs.chunk00930) (.one 931 Outputs.chunk00931)) (.one 932
    Outputs.chunk00932)) (.fork 934 (.fork 933 (.one 933 Outputs.chunk00933) (.one 934 Outputs.chunk00934)) (.one 935
    Outputs.chunk00935)))) (.fork 942 (.fork 939 (.fork 937 (.fork 936 (.one 936 Outputs.chunk00936) (.one 937
    Outputs.chunk00937)) (.fork 938 (.one 938 Outputs.chunk00938) (.one 939 Outputs.chunk00939))) (.fork 941
    (.fork 940 (.one 940 Outputs.chunk00940) (.one 941 Outputs.chunk00941)) (.one 942 Outputs.chunk00942)))
    (.fork 945 (.fork 944 (.fork 943 (.one 943 Outputs.chunk00943) (.one 944 Outputs.chunk00944)) (.one 945
    Outputs.chunk00945)) (.fork 947 (.fork 946 (.one 946 Outputs.chunk00946) (.one 947 Outputs.chunk00947)) (.one 948
    Outputs.chunk00948))))) (.fork 961 (.fork 955 (.fork 952 (.fork 950 (.fork 949 (.one 949 Outputs.chunk00949)
    (.one 950 Outputs.chunk00950)) (.fork 951 (.one 951 Outputs.chunk00951) (.one 952 Outputs.chunk00952)))
    (.fork 954 (.fork 953 (.one 953 Outputs.chunk00953) (.one 954 Outputs.chunk00954)) (.one 955
    Outputs.chunk00955))) (.fork 958 (.fork 957 (.fork 956 (.one 956 Outputs.chunk00956) (.one 957
    Outputs.chunk00957)) (.one 958 Outputs.chunk00958)) (.fork 960 (.fork 959 (.one 959 Outputs.chunk00959) (.one 960
    Outputs.chunk00960)) (.one 961 Outputs.chunk00961)))) (.fork 967 (.fork 964 (.fork 963 (.fork 962 (.one 962
    Outputs.chunk00962) (.one 963 Outputs.chunk00963)) (.one 964 Outputs.chunk00964)) (.fork 966 (.fork 965 (.one 965
    Outputs.chunk00965) (.one 966 Outputs.chunk00966)) (.one 967 Outputs.chunk00967))) (.fork 970 (.fork 969
    (.fork 968 (.one 968 Outputs.chunk00968) (.one 969 Outputs.chunk00969)) (.one 970 Outputs.chunk00970)) (.fork 972
    (.fork 971 (.one 971 Outputs.chunk00971) (.one 972 Outputs.chunk00972)) (.one 973 Outputs.chunk00973))))))
    (.fork 998 (.fork 986 (.fork 980 (.fork 977 (.fork 975 (.fork 974 (.one 974 Outputs.chunk00974) (.one 975
    Outputs.chunk00975)) (.fork 976 (.one 976 Outputs.chunk00976) (.one 977 Outputs.chunk00977))) (.fork 979
    (.fork 978 (.one 978 Outputs.chunk00978) (.one 979 Outputs.chunk00979)) (.one 980 Outputs.chunk00980)))
    (.fork 983 (.fork 982 (.fork 981 (.one 981 Outputs.chunk00981) (.one 982 Outputs.chunk00982)) (.one 983
    Outputs.chunk00983)) (.fork 985 (.fork 984 (.one 984 Outputs.chunk00984) (.one 985 Outputs.chunk00985)) (.one 986
    Outputs.chunk00986)))) (.fork 992 (.fork 989 (.fork 988 (.fork 987 (.one 987 Outputs.chunk00987) (.one 988
    Outputs.chunk00988)) (.one 989 Outputs.chunk00989)) (.fork 991 (.fork 990 (.one 990 Outputs.chunk00990) (.one 991
    Outputs.chunk00991)) (.one 992 Outputs.chunk00992))) (.fork 995 (.fork 994 (.fork 993 (.one 993
    Outputs.chunk00993) (.one 994 Outputs.chunk00994)) (.one 995 Outputs.chunk00995)) (.fork 997 (.fork 996 (.one 996
    Outputs.chunk00996) (.one 997 Outputs.chunk00997)) (.one 998 Outputs.chunk00998))))) (.fork 1011 (.fork 1005
    (.fork 1002 (.fork 1000 (.fork 999 (.one 999 Outputs.chunk00999) (.one 1000 Outputs.chunk01000)) (.fork 1001
    (.one 1001 Outputs.chunk01001) (.one 1002 Outputs.chunk01002))) (.fork 1004 (.fork 1003 (.one 1003
    Outputs.chunk01003) (.one 1004 Outputs.chunk01004)) (.one 1005 Outputs.chunk01005))) (.fork 1008 (.fork 1007
    (.fork 1006 (.one 1006 Outputs.chunk01006) (.one 1007 Outputs.chunk01007)) (.one 1008 Outputs.chunk01008))
    (.fork 1010 (.fork 1009 (.one 1009 Outputs.chunk01009) (.one 1010 Outputs.chunk01010)) (.one 1011
    Outputs.chunk01011)))) (.fork 1017 (.fork 1014 (.fork 1013 (.fork 1012 (.one 1012 Outputs.chunk01012) (.one 1013
    Outputs.chunk01013)) (.one 1014 Outputs.chunk01014)) (.fork 1016 (.fork 1015 (.one 1015 Outputs.chunk01015)
    (.one 1016 Outputs.chunk01016)) (.one 1017 Outputs.chunk01017))) (.fork 1020 (.fork 1019 (.fork 1018 (.one 1018
    Outputs.chunk01018) (.one 1019 Outputs.chunk01019)) (.one 1020 Outputs.chunk01020)) (.fork 1022 (.fork 1021
    (.one 1021 Outputs.chunk01021) (.one 1022 Outputs.chunk01022)) (.one 1023 Outputs.chunk01023))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.fork 3
    (.one 3 CopyStarts.chunk00003) (.one 4 CopyStarts.chunk00004)))
  copy := ChunkTree.get (.fork 32 (.fork 30 (.fork 29 (.one 29 Copies.chunk00029) (.one 30 Copies.chunk00030))
    (.fork 31 (.one 31 Copies.chunk00031) (.one 32 Copies.chunk00032))) (.fork 98 (.fork 97 (.one 97
    Copies.chunk00097) (.one 98 Copies.chunk00098)) (.one 99 Copies.chunk00099)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 7168 to 7175. -/
theorem rows000 : run test 7168 8 = true := by decide +kernel
/-- Rows 7176 to 7183. -/
theorem rows001 : run test 7176 8 = true := by decide +kernel
/-- Rows 7184 to 7191. -/
theorem rows002 : run test 7184 8 = true := by decide +kernel
/-- Rows 7192 to 7199. -/
theorem rows003 : run test 7192 8 = true := by decide +kernel
/-- Rows 7200 to 7207. -/
theorem rows004 : run test 7200 8 = true := by decide +kernel
/-- Rows 7208 to 7215. -/
theorem rows005 : run test 7208 8 = true := by decide +kernel
/-- Rows 7216 to 7223. -/
theorem rows006 : run test 7216 8 = true := by decide +kernel
/-- Rows 7224 to 7231. -/
theorem rows007 : run test 7224 8 = true := by decide +kernel
/-- Rows 7232 to 7239. -/
theorem rows008 : run test 7232 8 = true := by decide +kernel
/-- Rows 7240 to 7247. -/
theorem rows009 : run test 7240 8 = true := by decide +kernel
/-- Rows 7248 to 7255. -/
theorem rows010 : run test 7248 8 = true := by decide +kernel
/-- Rows 7256 to 7263. -/
theorem rows011 : run test 7256 8 = true := by decide +kernel
/-- Rows 7264 to 7271. -/
theorem rows012 : run test 7264 8 = true := by decide +kernel
/-- Rows 7272 to 7279. -/
theorem rows013 : run test 7272 8 = true := by decide +kernel
/-- Rows 7280 to 7287. -/
theorem rows014 : run test 7280 8 = true := by decide +kernel
/-- Rows 7288 to 7295. -/
theorem rows015 : run test 7288 8 = true := by decide +kernel
/-- Rows 7296 to 7303. -/
theorem rows016 : run test 7296 8 = true := by decide +kernel
/-- Rows 7304 to 7311. -/
theorem rows017 : run test 7304 8 = true := by decide +kernel
/-- Rows 7312 to 7319. -/
theorem rows018 : run test 7312 8 = true := by decide +kernel
/-- Rows 7320 to 7327. -/
theorem rows019 : run test 7320 8 = true := by decide +kernel
/-- Rows 7328 to 7335. -/
theorem rows020 : run test 7328 8 = true := by decide +kernel
/-- Rows 7336 to 7343. -/
theorem rows021 : run test 7336 8 = true := by decide +kernel
/-- Rows 7344 to 7351. -/
theorem rows022 : run test 7344 8 = true := by decide +kernel
/-- Rows 7352 to 7359. -/
theorem rows023 : run test 7352 8 = true := by decide +kernel
/-- Rows 7360 to 7367. -/
theorem rows024 : run test 7360 8 = true := by decide +kernel
/-- Rows 7368 to 7375. -/
theorem rows025 : run test 7368 8 = true := by decide +kernel
/-- Rows 7376 to 7383. -/
theorem rows026 : run test 7376 8 = true := by decide +kernel
/-- Rows 7384 to 7391. -/
theorem rows027 : run test 7384 8 = true := by decide +kernel
/-- Rows 7392 to 7399. -/
theorem rows028 : run test 7392 8 = true := by decide +kernel
/-- Rows 7400 to 7407. -/
theorem rows029 : run test 7400 8 = true := by decide +kernel
/-- Rows 7408 to 7415. -/
theorem rows030 : run test 7408 8 = true := by decide +kernel
/-- Rows 7416 to 7423. -/
theorem rows031 : run test 7416 8 = true := by decide +kernel
/-- Rows 7424 to 7431. -/
theorem rows032 : run test 7424 8 = true := by decide +kernel
/-- Rows 7432 to 7439. -/
theorem rows033 : run test 7432 8 = true := by decide +kernel
/-- Rows 7440 to 7447. -/
theorem rows034 : run test 7440 8 = true := by decide +kernel
/-- Rows 7448 to 7455. -/
theorem rows035 : run test 7448 8 = true := by decide +kernel
/-- Rows 7456 to 7463. -/
theorem rows036 : run test 7456 8 = true := by decide +kernel
/-- Rows 7464 to 7471. -/
theorem rows037 : run test 7464 8 = true := by decide +kernel
/-- Rows 7472 to 7479. -/
theorem rows038 : run test 7472 8 = true := by decide +kernel
/-- Rows 7480 to 7487. -/
theorem rows039 : run test 7480 8 = true := by decide +kernel
/-- Rows 7488 to 7495. -/
theorem rows040 : run test 7488 8 = true := by decide +kernel
/-- Rows 7496 to 7503. -/
theorem rows041 : run test 7496 8 = true := by decide +kernel
/-- Rows 7504 to 7511. -/
theorem rows042 : run test 7504 8 = true := by decide +kernel
/-- Rows 7512 to 7519. -/
theorem rows043 : run test 7512 8 = true := by decide +kernel
/-- Rows 7520 to 7527. -/
theorem rows044 : run test 7520 8 = true := by decide +kernel
/-- Rows 7528 to 7535. -/
theorem rows045 : run test 7528 8 = true := by decide +kernel
/-- Rows 7536 to 7543. -/
theorem rows046 : run test 7536 8 = true := by decide +kernel
/-- Rows 7544 to 7551. -/
theorem rows047 : run test 7544 8 = true := by decide +kernel
/-- Rows 7552 to 7559. -/
theorem rows048 : run test 7552 8 = true := by decide +kernel
/-- Rows 7560 to 7567. -/
theorem rows049 : run test 7560 8 = true := by decide +kernel
/-- Rows 7568 to 7575. -/
theorem rows050 : run test 7568 8 = true := by decide +kernel
/-- Rows 7576 to 7583. -/
theorem rows051 : run test 7576 8 = true := by decide +kernel
/-- Rows 7584 to 7591. -/
theorem rows052 : run test 7584 8 = true := by decide +kernel
/-- Rows 7592 to 7599. -/
theorem rows053 : run test 7592 8 = true := by decide +kernel
/-- Rows 7600 to 7607. -/
theorem rows054 : run test 7600 8 = true := by decide +kernel
/-- Rows 7608 to 7615. -/
theorem rows055 : run test 7608 8 = true := by decide +kernel
/-- Rows 7616 to 7623. -/
theorem rows056 : run test 7616 8 = true := by decide +kernel
/-- Rows 7624 to 7631. -/
theorem rows057 : run test 7624 8 = true := by decide +kernel
/-- Rows 7632 to 7639. -/
theorem rows058 : run test 7632 8 = true := by decide +kernel
/-- Rows 7640 to 7647. -/
theorem rows059 : run test 7640 8 = true := by decide +kernel
/-- Rows 7648 to 7655. -/
theorem rows060 : run test 7648 8 = true := by decide +kernel
/-- Rows 7656 to 7663. -/
theorem rows061 : run test 7656 8 = true := by decide +kernel
/-- Rows 7664 to 7671. -/
theorem rows062 : run test 7664 8 = true := by decide +kernel
/-- Rows 7672 to 7679. -/
theorem rows063 : run test 7672 8 = true := by decide +kernel
/-- Rows 7680 to 7687. -/
theorem rows064 : run test 7680 8 = true := by decide +kernel
/-- Rows 7688 to 7695. -/
theorem rows065 : run test 7688 8 = true := by decide +kernel
/-- Rows 7696 to 7703. -/
theorem rows066 : run test 7696 8 = true := by decide +kernel
/-- Rows 7704 to 7711. -/
theorem rows067 : run test 7704 8 = true := by decide +kernel
/-- Rows 7712 to 7719. -/
theorem rows068 : run test 7712 8 = true := by decide +kernel
/-- Rows 7720 to 7727. -/
theorem rows069 : run test 7720 8 = true := by decide +kernel
/-- Rows 7728 to 7735. -/
theorem rows070 : run test 7728 8 = true := by decide +kernel
/-- Rows 7736 to 7743. -/
theorem rows071 : run test 7736 8 = true := by decide +kernel
/-- Rows 7744 to 7751. -/
theorem rows072 : run test 7744 8 = true := by decide +kernel
/-- Rows 7752 to 7759. -/
theorem rows073 : run test 7752 8 = true := by decide +kernel
/-- Rows 7760 to 7767. -/
theorem rows074 : run test 7760 8 = true := by decide +kernel
/-- Rows 7768 to 7775. -/
theorem rows075 : run test 7768 8 = true := by decide +kernel
/-- Rows 7776 to 7783. -/
theorem rows076 : run test 7776 8 = true := by decide +kernel
/-- Rows 7784 to 7791. -/
theorem rows077 : run test 7784 8 = true := by decide +kernel
/-- Rows 7792 to 7799. -/
theorem rows078 : run test 7792 8 = true := by decide +kernel
/-- Rows 7800 to 7807. -/
theorem rows079 : run test 7800 8 = true := by decide +kernel
/-- Rows 7808 to 7815. -/
theorem rows080 : run test 7808 8 = true := by decide +kernel
/-- Rows 7816 to 7823. -/
theorem rows081 : run test 7816 8 = true := by decide +kernel
/-- Rows 7824 to 7831. -/
theorem rows082 : run test 7824 8 = true := by decide +kernel
/-- Rows 7832 to 7839. -/
theorem rows083 : run test 7832 8 = true := by decide +kernel
/-- Rows 7840 to 7847. -/
theorem rows084 : run test 7840 8 = true := by decide +kernel
/-- Rows 7848 to 7855. -/
theorem rows085 : run test 7848 8 = true := by decide +kernel
/-- Rows 7856 to 7863. -/
theorem rows086 : run test 7856 8 = true := by decide +kernel
/-- Rows 7864 to 7871. -/
theorem rows087 : run test 7864 8 = true := by decide +kernel
/-- Rows 7872 to 7879. -/
theorem rows088 : run test 7872 8 = true := by decide +kernel
/-- Rows 7880 to 7887. -/
theorem rows089 : run test 7880 8 = true := by decide +kernel
/-- Rows 7888 to 7895. -/
theorem rows090 : run test 7888 8 = true := by decide +kernel
/-- Rows 7896 to 7903. -/
theorem rows091 : run test 7896 8 = true := by decide +kernel
/-- Rows 7904 to 7911. -/
theorem rows092 : run test 7904 8 = true := by decide +kernel
/-- Rows 7912 to 7919. -/
theorem rows093 : run test 7912 8 = true := by decide +kernel
/-- Rows 7920 to 7927. -/
theorem rows094 : run test 7920 8 = true := by decide +kernel
/-- Rows 7928 to 7935. -/
theorem rows095 : run test 7928 8 = true := by decide +kernel
/-- Rows 7936 to 7943. -/
theorem rows096 : run test 7936 8 = true := by decide +kernel
/-- Rows 7944 to 7951. -/
theorem rows097 : run test 7944 8 = true := by decide +kernel
/-- Rows 7952 to 7959. -/
theorem rows098 : run test 7952 8 = true := by decide +kernel
/-- Rows 7960 to 7967. -/
theorem rows099 : run test 7960 8 = true := by decide +kernel
/-- Rows 7968 to 7975. -/
theorem rows100 : run test 7968 8 = true := by decide +kernel
/-- Rows 7976 to 7983. -/
theorem rows101 : run test 7976 8 = true := by decide +kernel
/-- Rows 7984 to 7991. -/
theorem rows102 : run test 7984 8 = true := by decide +kernel
/-- Rows 7992 to 7999. -/
theorem rows103 : run test 7992 8 = true := by decide +kernel
/-- Rows 8000 to 8007. -/
theorem rows104 : run test 8000 8 = true := by decide +kernel
/-- Rows 8008 to 8015. -/
theorem rows105 : run test 8008 8 = true := by decide +kernel
/-- Rows 8016 to 8023. -/
theorem rows106 : run test 8016 8 = true := by decide +kernel
/-- Rows 8024 to 8031. -/
theorem rows107 : run test 8024 8 = true := by decide +kernel
/-- Rows 8032 to 8039. -/
theorem rows108 : run test 8032 8 = true := by decide +kernel
/-- Rows 8040 to 8047. -/
theorem rows109 : run test 8040 8 = true := by decide +kernel
/-- Rows 8048 to 8055. -/
theorem rows110 : run test 8048 8 = true := by decide +kernel
/-- Rows 8056 to 8063. -/
theorem rows111 : run test 8056 8 = true := by decide +kernel
/-- Rows 8064 to 8071. -/
theorem rows112 : run test 8064 8 = true := by decide +kernel
/-- Rows 8072 to 8079. -/
theorem rows113 : run test 8072 8 = true := by decide +kernel
/-- Rows 8080 to 8087. -/
theorem rows114 : run test 8080 8 = true := by decide +kernel
/-- Rows 8088 to 8095. -/
theorem rows115 : run test 8088 8 = true := by decide +kernel
/-- Rows 8096 to 8103. -/
theorem rows116 : run test 8096 8 = true := by decide +kernel
/-- Rows 8104 to 8111. -/
theorem rows117 : run test 8104 8 = true := by decide +kernel
/-- Rows 8112 to 8119. -/
theorem rows118 : run test 8112 8 = true := by decide +kernel
/-- Rows 8120 to 8127. -/
theorem rows119 : run test 8120 8 = true := by decide +kernel
/-- Rows 8128 to 8135. -/
theorem rows120 : run test 8128 8 = true := by decide +kernel
/-- Rows 8136 to 8143. -/
theorem rows121 : run test 8136 8 = true := by decide +kernel
/-- Rows 8144 to 8151. -/
theorem rows122 : run test 8144 8 = true := by decide +kernel
/-- Rows 8152 to 8159. -/
theorem rows123 : run test 8152 8 = true := by decide +kernel
/-- Rows 8160 to 8167. -/
theorem rows124 : run test 8160 8 = true := by decide +kernel
/-- Rows 8168 to 8175. -/
theorem rows125 : run test 8168 8 = true := by decide +kernel
/-- Rows 8176 to 8183. -/
theorem rows126 : run test 8176 8 = true := by decide +kernel
/-- Rows 8184 to 8191. -/
theorem rows127 : run test 8184 8 = true := by decide +kernel

/-- Rows 7168 to 7295 pass. -/
theorem upto0016 : Upto test 7168 128 :=
  Upto.nil (p := test) (a := 7168) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 7168 to 7423 pass. -/
theorem upto0032 : Upto test 7168 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 7168 to 7551 pass. -/
theorem upto0048 : Upto test 7168 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 7168 to 7679 pass. -/
theorem upto0064 : Upto test 7168 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 7168 to 7807 pass. -/
theorem upto0080 : Upto test 7168 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 7168 to 7935 pass. -/
theorem upto0096 : Upto test 7168 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 7168 to 8063 pass. -/
theorem upto0112 : Upto test 7168 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 7168 to 8191 pass. -/
theorem rows : Upto test 7168 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part007
