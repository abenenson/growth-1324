import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018
import Growth1324.Upper.Data.Rows.Outputs.Part030
import Growth1324.Upper.Data.Rows.Outputs.Part031

/-! Rows 29696 to 30719 of the row test, window 29 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part029` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part029
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[27,28,29,30,31,41,43,44,45,115,116,117,118,119],[29],[3,5,14,15],
    [872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,899,900,901,
    902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,
    930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,
    958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,
    986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1316,1317,1318,1319,1322,1323,1324,1325,1326,1327,
    1328,1329,1330,1331,1332,1333,1334,1335,1336,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,
    1407,1409,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1429,1436,1443,1450,2411,2412,2413,
    2414,2415,2416,2417,2418,2419,2420,2421,2422,2423,2424,2425,2426,2427,2428,2429],[5,14,15],[187,188],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 43 (.fork 30 (.fork 28 (.fork 27 (.one 27 Edges.chunk00027) (.one 28
    Edges.chunk00028)) (.fork 29 (.one 29 Edges.chunk00029) (.one 30 Edges.chunk00030))) (.fork 41 (.fork 31 (.one 31
    Edges.chunk00031) (.one 41 Edges.chunk00041)) (.one 43 Edges.chunk00043))) (.fork 116 (.fork 45 (.fork 44
    (.one 44 Edges.chunk00044) (.one 45 Edges.chunk00045)) (.fork 115 (.one 115 Edges.chunk00115) (.one 116
    Edges.chunk00116))) (.fork 118 (.fork 117 (.one 117 Edges.chunk00117) (.one 118 Edges.chunk00118)) (.one 119
    Edges.chunk00119))))
  gauge := ChunkTree.get (.one 29 Gauges.chunk00029)
  start := ChunkTree.get (.fork 5 (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 5 OutputStarts.chunk00005))
    (.fork 14 (.one 14 OutputStarts.chunk00014) (.one 15 OutputStarts.chunk00015)))
  out := ChunkTree.get (.fork 972 (.fork 923 (.fork 896 (.fork 884 (.fork 878 (.fork 875 (.fork 873 (.fork 872
    (.one 872 Outputs.chunk00872) (.one 873 Outputs.chunk00873)) (.fork 874 (.one 874 Outputs.chunk00874) (.one 875
    Outputs.chunk00875))) (.fork 877 (.fork 876 (.one 876 Outputs.chunk00876) (.one 877 Outputs.chunk00877))
    (.one 878 Outputs.chunk00878))) (.fork 881 (.fork 880 (.fork 879 (.one 879 Outputs.chunk00879) (.one 880
    Outputs.chunk00880)) (.one 881 Outputs.chunk00881)) (.fork 883 (.fork 882 (.one 882 Outputs.chunk00882) (.one 883
    Outputs.chunk00883)) (.one 884 Outputs.chunk00884)))) (.fork 890 (.fork 887 (.fork 886 (.fork 885 (.one 885
    Outputs.chunk00885) (.one 886 Outputs.chunk00886)) (.one 887 Outputs.chunk00887)) (.fork 889 (.fork 888 (.one 888
    Outputs.chunk00888) (.one 889 Outputs.chunk00889)) (.one 890 Outputs.chunk00890))) (.fork 893 (.fork 892
    (.fork 891 (.one 891 Outputs.chunk00891) (.one 892 Outputs.chunk00892)) (.one 893 Outputs.chunk00893)) (.fork 895
    (.fork 894 (.one 894 Outputs.chunk00894) (.one 895 Outputs.chunk00895)) (.one 896 Outputs.chunk00896)))))
    (.fork 911 (.fork 905 (.fork 902 (.fork 900 (.fork 899 (.one 899 Outputs.chunk00899) (.one 900
    Outputs.chunk00900)) (.fork 901 (.one 901 Outputs.chunk00901) (.one 902 Outputs.chunk00902))) (.fork 904
    (.fork 903 (.one 903 Outputs.chunk00903) (.one 904 Outputs.chunk00904)) (.one 905 Outputs.chunk00905)))
    (.fork 908 (.fork 907 (.fork 906 (.one 906 Outputs.chunk00906) (.one 907 Outputs.chunk00907)) (.one 908
    Outputs.chunk00908)) (.fork 910 (.fork 909 (.one 909 Outputs.chunk00909) (.one 910 Outputs.chunk00910)) (.one 911
    Outputs.chunk00911)))) (.fork 917 (.fork 914 (.fork 913 (.fork 912 (.one 912 Outputs.chunk00912) (.one 913
    Outputs.chunk00913)) (.one 914 Outputs.chunk00914)) (.fork 916 (.fork 915 (.one 915 Outputs.chunk00915) (.one 916
    Outputs.chunk00916)) (.one 917 Outputs.chunk00917))) (.fork 920 (.fork 919 (.fork 918 (.one 918
    Outputs.chunk00918) (.one 919 Outputs.chunk00919)) (.one 920 Outputs.chunk00920)) (.fork 922 (.fork 921 (.one 921
    Outputs.chunk00921) (.one 922 Outputs.chunk00922)) (.one 923 Outputs.chunk00923)))))) (.fork 948 (.fork 936
    (.fork 930 (.fork 927 (.fork 925 (.fork 924 (.one 924 Outputs.chunk00924) (.one 925 Outputs.chunk00925))
    (.fork 926 (.one 926 Outputs.chunk00926) (.one 927 Outputs.chunk00927))) (.fork 929 (.fork 928 (.one 928
    Outputs.chunk00928) (.one 929 Outputs.chunk00929)) (.one 930 Outputs.chunk00930))) (.fork 933 (.fork 932
    (.fork 931 (.one 931 Outputs.chunk00931) (.one 932 Outputs.chunk00932)) (.one 933 Outputs.chunk00933)) (.fork 935
    (.fork 934 (.one 934 Outputs.chunk00934) (.one 935 Outputs.chunk00935)) (.one 936 Outputs.chunk00936))))
    (.fork 942 (.fork 939 (.fork 938 (.fork 937 (.one 937 Outputs.chunk00937) (.one 938 Outputs.chunk00938))
    (.one 939 Outputs.chunk00939)) (.fork 941 (.fork 940 (.one 940 Outputs.chunk00940) (.one 941 Outputs.chunk00941))
    (.one 942 Outputs.chunk00942))) (.fork 945 (.fork 944 (.fork 943 (.one 943 Outputs.chunk00943) (.one 944
    Outputs.chunk00944)) (.one 945 Outputs.chunk00945)) (.fork 947 (.fork 946 (.one 946 Outputs.chunk00946) (.one 947
    Outputs.chunk00947)) (.one 948 Outputs.chunk00948))))) (.fork 960 (.fork 954 (.fork 951 (.fork 950 (.fork 949
    (.one 949 Outputs.chunk00949) (.one 950 Outputs.chunk00950)) (.one 951 Outputs.chunk00951)) (.fork 953 (.fork 952
    (.one 952 Outputs.chunk00952) (.one 953 Outputs.chunk00953)) (.one 954 Outputs.chunk00954))) (.fork 957
    (.fork 956 (.fork 955 (.one 955 Outputs.chunk00955) (.one 956 Outputs.chunk00956)) (.one 957 Outputs.chunk00957))
    (.fork 959 (.fork 958 (.one 958 Outputs.chunk00958) (.one 959 Outputs.chunk00959)) (.one 960
    Outputs.chunk00960)))) (.fork 966 (.fork 963 (.fork 962 (.fork 961 (.one 961 Outputs.chunk00961) (.one 962
    Outputs.chunk00962)) (.one 963 Outputs.chunk00963)) (.fork 965 (.fork 964 (.one 964 Outputs.chunk00964) (.one 965
    Outputs.chunk00965)) (.one 966 Outputs.chunk00966))) (.fork 969 (.fork 968 (.fork 967 (.one 967
    Outputs.chunk00967) (.one 968 Outputs.chunk00968)) (.one 969 Outputs.chunk00969)) (.fork 971 (.fork 970 (.one 970
    Outputs.chunk00970) (.one 971 Outputs.chunk00971)) (.one 972 Outputs.chunk00972))))))) (.fork 1395 (.fork 997
    (.fork 985 (.fork 979 (.fork 976 (.fork 974 (.fork 973 (.one 973 Outputs.chunk00973) (.one 974
    Outputs.chunk00974)) (.fork 975 (.one 975 Outputs.chunk00975) (.one 976 Outputs.chunk00976))) (.fork 978
    (.fork 977 (.one 977 Outputs.chunk00977) (.one 978 Outputs.chunk00978)) (.one 979 Outputs.chunk00979)))
    (.fork 982 (.fork 981 (.fork 980 (.one 980 Outputs.chunk00980) (.one 981 Outputs.chunk00981)) (.one 982
    Outputs.chunk00982)) (.fork 984 (.fork 983 (.one 983 Outputs.chunk00983) (.one 984 Outputs.chunk00984)) (.one 985
    Outputs.chunk00985)))) (.fork 991 (.fork 988 (.fork 987 (.fork 986 (.one 986 Outputs.chunk00986) (.one 987
    Outputs.chunk00987)) (.one 988 Outputs.chunk00988)) (.fork 990 (.fork 989 (.one 989 Outputs.chunk00989) (.one 990
    Outputs.chunk00990)) (.one 991 Outputs.chunk00991))) (.fork 994 (.fork 993 (.fork 992 (.one 992
    Outputs.chunk00992) (.one 993 Outputs.chunk00993)) (.one 994 Outputs.chunk00994)) (.fork 996 (.fork 995 (.one 995
    Outputs.chunk00995) (.one 996 Outputs.chunk00996)) (.one 997 Outputs.chunk00997))))) (.fork 1326 (.fork 1318
    (.fork 1000 (.fork 999 (.fork 998 (.one 998 Outputs.chunk00998) (.one 999 Outputs.chunk00999)) (.one 1000
    Outputs.chunk01000)) (.fork 1317 (.fork 1316 (.one 1316 Outputs.chunk01316) (.one 1317 Outputs.chunk01317))
    (.one 1318 Outputs.chunk01318))) (.fork 1323 (.fork 1322 (.fork 1319 (.one 1319 Outputs.chunk01319) (.one 1322
    Outputs.chunk01322)) (.one 1323 Outputs.chunk01323)) (.fork 1325 (.fork 1324 (.one 1324 Outputs.chunk01324)
    (.one 1325 Outputs.chunk01325)) (.one 1326 Outputs.chunk01326)))) (.fork 1332 (.fork 1329 (.fork 1328 (.fork 1327
    (.one 1327 Outputs.chunk01327) (.one 1328 Outputs.chunk01328)) (.one 1329 Outputs.chunk01329)) (.fork 1331
    (.fork 1330 (.one 1330 Outputs.chunk01330) (.one 1331 Outputs.chunk01331)) (.one 1332 Outputs.chunk01332)))
    (.fork 1335 (.fork 1334 (.fork 1333 (.one 1333 Outputs.chunk01333) (.one 1334 Outputs.chunk01334)) (.one 1335
    Outputs.chunk01335)) (.fork 1394 (.fork 1336 (.one 1336 Outputs.chunk01336) (.one 1394 Outputs.chunk01394))
    (.one 1395 Outputs.chunk01395)))))) (.fork 1421 (.fork 1409 (.fork 1402 (.fork 1399 (.fork 1397 (.fork 1396
    (.one 1396 Outputs.chunk01396) (.one 1397 Outputs.chunk01397)) (.fork 1398 (.one 1398 Outputs.chunk01398)
    (.one 1399 Outputs.chunk01399))) (.fork 1401 (.fork 1400 (.one 1400 Outputs.chunk01400) (.one 1401
    Outputs.chunk01401)) (.one 1402 Outputs.chunk01402))) (.fork 1405 (.fork 1404 (.fork 1403 (.one 1403
    Outputs.chunk01403) (.one 1404 Outputs.chunk01404)) (.one 1405 Outputs.chunk01405)) (.fork 1407 (.fork 1406
    (.one 1406 Outputs.chunk01406) (.one 1407 Outputs.chunk01407)) (.one 1409 Outputs.chunk01409)))) (.fork 1415
    (.fork 1412 (.fork 1411 (.fork 1410 (.one 1410 Outputs.chunk01410) (.one 1411 Outputs.chunk01411)) (.one 1412
    Outputs.chunk01412)) (.fork 1414 (.fork 1413 (.one 1413 Outputs.chunk01413) (.one 1414 Outputs.chunk01414))
    (.one 1415 Outputs.chunk01415))) (.fork 1418 (.fork 1417 (.fork 1416 (.one 1416 Outputs.chunk01416) (.one 1417
    Outputs.chunk01417)) (.one 1418 Outputs.chunk01418)) (.fork 1420 (.fork 1419 (.one 1419 Outputs.chunk01419)
    (.one 1420 Outputs.chunk01420)) (.one 1421 Outputs.chunk01421))))) (.fork 2417 (.fork 2411 (.fork 1436
    (.fork 1429 (.fork 1422 (.one 1422 Outputs.chunk01422) (.one 1429 Outputs.chunk01429)) (.one 1436
    Outputs.chunk01436)) (.fork 1450 (.fork 1443 (.one 1443 Outputs.chunk01443) (.one 1450 Outputs.chunk01450))
    (.one 2411 Outputs.chunk02411))) (.fork 2414 (.fork 2413 (.fork 2412 (.one 2412 Outputs.chunk02412) (.one 2413
    Outputs.chunk02413)) (.one 2414 Outputs.chunk02414)) (.fork 2416 (.fork 2415 (.one 2415 Outputs.chunk02415)
    (.one 2416 Outputs.chunk02416)) (.one 2417 Outputs.chunk02417)))) (.fork 2423 (.fork 2420 (.fork 2419 (.fork 2418
    (.one 2418 Outputs.chunk02418) (.one 2419 Outputs.chunk02419)) (.one 2420 Outputs.chunk02420)) (.fork 2422
    (.fork 2421 (.one 2421 Outputs.chunk02421) (.one 2422 Outputs.chunk02422)) (.one 2423 Outputs.chunk02423)))
    (.fork 2426 (.fork 2425 (.fork 2424 (.one 2424 Outputs.chunk02424) (.one 2425 Outputs.chunk02425)) (.one 2426
    Outputs.chunk02426)) (.fork 2428 (.fork 2427 (.one 2427 Outputs.chunk02427) (.one 2428 Outputs.chunk02428))
    (.one 2429 Outputs.chunk02429))))))))
  cstart := ChunkTree.get (.fork 14 (.fork 5 (.one 5 CopyStarts.chunk00005) (.one 14 CopyStarts.chunk00014)) (.one 15
    CopyStarts.chunk00015))
  copy := ChunkTree.get (.fork 187 (.one 187 Copies.chunk00187) (.one 188 Copies.chunk00188))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 29696 to 29703. -/
theorem rows000 : run test 29696 8 = true := by decide +kernel
/-- Rows 29704 to 29711. -/
theorem rows001 : run test 29704 8 = true := by decide +kernel
/-- Rows 29712 to 29719. -/
theorem rows002 : run test 29712 8 = true := by decide +kernel
/-- Rows 29720 to 29727. -/
theorem rows003 : run test 29720 8 = true := by decide +kernel
/-- Rows 29728 to 29735. -/
theorem rows004 : run test 29728 8 = true := by decide +kernel
/-- Rows 29736 to 29743. -/
theorem rows005 : run test 29736 8 = true := by decide +kernel
/-- Rows 29744 to 29751. -/
theorem rows006 : run test 29744 8 = true := by decide +kernel
/-- Rows 29752 to 29759. -/
theorem rows007 : run test 29752 8 = true := by decide +kernel
/-- Rows 29760 to 29767. -/
theorem rows008 : run test 29760 8 = true := by decide +kernel
/-- Rows 29768 to 29775. -/
theorem rows009 : run test 29768 8 = true := by decide +kernel
/-- Rows 29776 to 29783. -/
theorem rows010 : run test 29776 8 = true := by decide +kernel
/-- Rows 29784 to 29791. -/
theorem rows011 : run test 29784 8 = true := by decide +kernel
/-- Rows 29792 to 29799. -/
theorem rows012 : run test 29792 8 = true := by decide +kernel
/-- Rows 29800 to 29807. -/
theorem rows013 : run test 29800 8 = true := by decide +kernel
/-- Rows 29808 to 29815. -/
theorem rows014 : run test 29808 8 = true := by decide +kernel
/-- Rows 29816 to 29823. -/
theorem rows015 : run test 29816 8 = true := by decide +kernel
/-- Rows 29824 to 29831. -/
theorem rows016 : run test 29824 8 = true := by decide +kernel
/-- Rows 29832 to 29839. -/
theorem rows017 : run test 29832 8 = true := by decide +kernel
/-- Rows 29840 to 29847. -/
theorem rows018 : run test 29840 8 = true := by decide +kernel
/-- Rows 29848 to 29855. -/
theorem rows019 : run test 29848 8 = true := by decide +kernel
/-- Rows 29856 to 29863. -/
theorem rows020 : run test 29856 8 = true := by decide +kernel
/-- Rows 29864 to 29871. -/
theorem rows021 : run test 29864 8 = true := by decide +kernel
/-- Rows 29872 to 29879. -/
theorem rows022 : run test 29872 8 = true := by decide +kernel
/-- Rows 29880 to 29887. -/
theorem rows023 : run test 29880 8 = true := by decide +kernel
/-- Rows 29888 to 29895. -/
theorem rows024 : run test 29888 8 = true := by decide +kernel
/-- Rows 29896 to 29903. -/
theorem rows025 : run test 29896 8 = true := by decide +kernel
/-- Rows 29904 to 29911. -/
theorem rows026 : run test 29904 8 = true := by decide +kernel
/-- Rows 29912 to 29919. -/
theorem rows027 : run test 29912 8 = true := by decide +kernel
/-- Rows 29920 to 29927. -/
theorem rows028 : run test 29920 8 = true := by decide +kernel
/-- Rows 29928 to 29935. -/
theorem rows029 : run test 29928 8 = true := by decide +kernel
/-- Rows 29936 to 29943. -/
theorem rows030 : run test 29936 8 = true := by decide +kernel
/-- Rows 29944 to 29951. -/
theorem rows031 : run test 29944 8 = true := by decide +kernel
/-- Rows 29952 to 29959. -/
theorem rows032 : run test 29952 8 = true := by decide +kernel
/-- Rows 29960 to 29967. -/
theorem rows033 : run test 29960 8 = true := by decide +kernel
/-- Rows 29968 to 29975. -/
theorem rows034 : run test 29968 8 = true := by decide +kernel
/-- Rows 29976 to 29983. -/
theorem rows035 : run test 29976 8 = true := by decide +kernel
/-- Rows 29984 to 29991. -/
theorem rows036 : run test 29984 8 = true := by decide +kernel
/-- Rows 29992 to 29999. -/
theorem rows037 : run test 29992 8 = true := by decide +kernel
/-- Rows 30000 to 30007. -/
theorem rows038 : run test 30000 8 = true := by decide +kernel
/-- Rows 30008 to 30015. -/
theorem rows039 : run test 30008 8 = true := by decide +kernel
/-- Rows 30016 to 30023. -/
theorem rows040 : run test 30016 8 = true := by decide +kernel
/-- Rows 30024 to 30031. -/
theorem rows041 : run test 30024 8 = true := by decide +kernel
/-- Rows 30032 to 30039. -/
theorem rows042 : run test 30032 8 = true := by decide +kernel
/-- Rows 30040 to 30047. -/
theorem rows043 : run test 30040 8 = true := by decide +kernel
/-- Rows 30048 to 30055. -/
theorem rows044 : run test 30048 8 = true := by decide +kernel
/-- Rows 30056 to 30063. -/
theorem rows045 : run test 30056 8 = true := by decide +kernel
/-- Rows 30064 to 30071. -/
theorem rows046 : run test 30064 8 = true := by decide +kernel
/-- Rows 30072 to 30079. -/
theorem rows047 : run test 30072 8 = true := by decide +kernel
/-- Rows 30080 to 30087. -/
theorem rows048 : run test 30080 8 = true := by decide +kernel
/-- Rows 30088 to 30095. -/
theorem rows049 : run test 30088 8 = true := by decide +kernel
/-- Rows 30096 to 30103. -/
theorem rows050 : run test 30096 8 = true := by decide +kernel
/-- Rows 30104 to 30111. -/
theorem rows051 : run test 30104 8 = true := by decide +kernel
/-- Rows 30112 to 30119. -/
theorem rows052 : run test 30112 8 = true := by decide +kernel
/-- Rows 30120 to 30127. -/
theorem rows053 : run test 30120 8 = true := by decide +kernel
/-- Rows 30128 to 30135. -/
theorem rows054 : run test 30128 8 = true := by decide +kernel
/-- Rows 30136 to 30143. -/
theorem rows055 : run test 30136 8 = true := by decide +kernel
/-- Rows 30144 to 30151. -/
theorem rows056 : run test 30144 8 = true := by decide +kernel
/-- Rows 30152 to 30159. -/
theorem rows057 : run test 30152 8 = true := by decide +kernel
/-- Rows 30160 to 30167. -/
theorem rows058 : run test 30160 8 = true := by decide +kernel
/-- Rows 30168 to 30175. -/
theorem rows059 : run test 30168 8 = true := by decide +kernel
/-- Rows 30176 to 30183. -/
theorem rows060 : run test 30176 8 = true := by decide +kernel
/-- Rows 30184 to 30191. -/
theorem rows061 : run test 30184 8 = true := by decide +kernel
/-- Rows 30192 to 30199. -/
theorem rows062 : run test 30192 8 = true := by decide +kernel
/-- Rows 30200 to 30207. -/
theorem rows063 : run test 30200 8 = true := by decide +kernel
/-- Rows 30208 to 30215. -/
theorem rows064 : run test 30208 8 = true := by decide +kernel
/-- Rows 30216 to 30223. -/
theorem rows065 : run test 30216 8 = true := by decide +kernel
/-- Rows 30224 to 30231. -/
theorem rows066 : run test 30224 8 = true := by decide +kernel
/-- Rows 30232 to 30239. -/
theorem rows067 : run test 30232 8 = true := by decide +kernel
/-- Rows 30240 to 30247. -/
theorem rows068 : run test 30240 8 = true := by decide +kernel
/-- Rows 30248 to 30255. -/
theorem rows069 : run test 30248 8 = true := by decide +kernel
/-- Rows 30256 to 30263. -/
theorem rows070 : run test 30256 8 = true := by decide +kernel
/-- Rows 30264 to 30271. -/
theorem rows071 : run test 30264 8 = true := by decide +kernel
/-- Rows 30272 to 30279. -/
theorem rows072 : run test 30272 8 = true := by decide +kernel
/-- Rows 30280 to 30287. -/
theorem rows073 : run test 30280 8 = true := by decide +kernel
/-- Rows 30288 to 30295. -/
theorem rows074 : run test 30288 8 = true := by decide +kernel
/-- Rows 30296 to 30303. -/
theorem rows075 : run test 30296 8 = true := by decide +kernel
/-- Rows 30304 to 30311. -/
theorem rows076 : run test 30304 8 = true := by decide +kernel
/-- Rows 30312 to 30319. -/
theorem rows077 : run test 30312 8 = true := by decide +kernel
/-- Rows 30320 to 30327. -/
theorem rows078 : run test 30320 8 = true := by decide +kernel
/-- Rows 30328 to 30335. -/
theorem rows079 : run test 30328 8 = true := by decide +kernel
/-- Rows 30336 to 30343. -/
theorem rows080 : run test 30336 8 = true := by decide +kernel
/-- Rows 30344 to 30351. -/
theorem rows081 : run test 30344 8 = true := by decide +kernel
/-- Rows 30352 to 30359. -/
theorem rows082 : run test 30352 8 = true := by decide +kernel
/-- Rows 30360 to 30367. -/
theorem rows083 : run test 30360 8 = true := by decide +kernel
/-- Rows 30368 to 30375. -/
theorem rows084 : run test 30368 8 = true := by decide +kernel
/-- Rows 30376 to 30383. -/
theorem rows085 : run test 30376 8 = true := by decide +kernel
/-- Rows 30384 to 30391. -/
theorem rows086 : run test 30384 8 = true := by decide +kernel
/-- Rows 30392 to 30399. -/
theorem rows087 : run test 30392 8 = true := by decide +kernel
/-- Rows 30400 to 30407. -/
theorem rows088 : run test 30400 8 = true := by decide +kernel
/-- Rows 30408 to 30415. -/
theorem rows089 : run test 30408 8 = true := by decide +kernel
/-- Rows 30416 to 30423. -/
theorem rows090 : run test 30416 8 = true := by decide +kernel
/-- Rows 30424 to 30431. -/
theorem rows091 : run test 30424 8 = true := by decide +kernel
/-- Rows 30432 to 30439. -/
theorem rows092 : run test 30432 8 = true := by decide +kernel
/-- Rows 30440 to 30447. -/
theorem rows093 : run test 30440 8 = true := by decide +kernel
/-- Rows 30448 to 30455. -/
theorem rows094 : run test 30448 8 = true := by decide +kernel
/-- Rows 30456 to 30463. -/
theorem rows095 : run test 30456 8 = true := by decide +kernel
/-- Rows 30464 to 30471. -/
theorem rows096 : run test 30464 8 = true := by decide +kernel
/-- Rows 30472 to 30479. -/
theorem rows097 : run test 30472 8 = true := by decide +kernel
/-- Rows 30480 to 30487. -/
theorem rows098 : run test 30480 8 = true := by decide +kernel
/-- Rows 30488 to 30495. -/
theorem rows099 : run test 30488 8 = true := by decide +kernel
/-- Rows 30496 to 30503. -/
theorem rows100 : run test 30496 8 = true := by decide +kernel
/-- Rows 30504 to 30511. -/
theorem rows101 : run test 30504 8 = true := by decide +kernel
/-- Rows 30512 to 30519. -/
theorem rows102 : run test 30512 8 = true := by decide +kernel
/-- Rows 30520 to 30527. -/
theorem rows103 : run test 30520 8 = true := by decide +kernel
/-- Rows 30528 to 30535. -/
theorem rows104 : run test 30528 8 = true := by decide +kernel
/-- Rows 30536 to 30543. -/
theorem rows105 : run test 30536 8 = true := by decide +kernel
/-- Rows 30544 to 30551. -/
theorem rows106 : run test 30544 8 = true := by decide +kernel
/-- Rows 30552 to 30559. -/
theorem rows107 : run test 30552 8 = true := by decide +kernel
/-- Rows 30560 to 30567. -/
theorem rows108 : run test 30560 8 = true := by decide +kernel
/-- Rows 30568 to 30575. -/
theorem rows109 : run test 30568 8 = true := by decide +kernel
/-- Rows 30576 to 30583. -/
theorem rows110 : run test 30576 8 = true := by decide +kernel
/-- Rows 30584 to 30591. -/
theorem rows111 : run test 30584 8 = true := by decide +kernel
/-- Rows 30592 to 30599. -/
theorem rows112 : run test 30592 8 = true := by decide +kernel
/-- Rows 30600 to 30607. -/
theorem rows113 : run test 30600 8 = true := by decide +kernel
/-- Rows 30608 to 30615. -/
theorem rows114 : run test 30608 8 = true := by decide +kernel
/-- Rows 30616 to 30623. -/
theorem rows115 : run test 30616 8 = true := by decide +kernel
/-- Rows 30624 to 30631. -/
theorem rows116 : run test 30624 8 = true := by decide +kernel
/-- Rows 30632 to 30639. -/
theorem rows117 : run test 30632 8 = true := by decide +kernel
/-- Rows 30640 to 30647. -/
theorem rows118 : run test 30640 8 = true := by decide +kernel
/-- Rows 30648 to 30655. -/
theorem rows119 : run test 30648 8 = true := by decide +kernel
/-- Rows 30656 to 30663. -/
theorem rows120 : run test 30656 8 = true := by decide +kernel
/-- Rows 30664 to 30671. -/
theorem rows121 : run test 30664 8 = true := by decide +kernel
/-- Rows 30672 to 30679. -/
theorem rows122 : run test 30672 8 = true := by decide +kernel
/-- Rows 30680 to 30687. -/
theorem rows123 : run test 30680 8 = true := by decide +kernel
/-- Rows 30688 to 30695. -/
theorem rows124 : run test 30688 8 = true := by decide +kernel
/-- Rows 30696 to 30703. -/
theorem rows125 : run test 30696 8 = true := by decide +kernel
/-- Rows 30704 to 30711. -/
theorem rows126 : run test 30704 8 = true := by decide +kernel
/-- Rows 30712 to 30719. -/
theorem rows127 : run test 30712 8 = true := by decide +kernel

/-- Rows 29696 to 29823 pass. -/
theorem upto0016 : Upto test 29696 128 :=
  Upto.nil (p := test) (a := 29696) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 29696 to 29951 pass. -/
theorem upto0032 : Upto test 29696 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 29696 to 30079 pass. -/
theorem upto0048 : Upto test 29696 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 29696 to 30207 pass. -/
theorem upto0064 : Upto test 29696 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 29696 to 30335 pass. -/
theorem upto0080 : Upto test 29696 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 29696 to 30463 pass. -/
theorem upto0096 : Upto test 29696 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 29696 to 30591 pass. -/
theorem upto0112 : Upto test 29696 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 29696 to 30719 pass. -/
theorem rows : Upto test 29696 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part029
