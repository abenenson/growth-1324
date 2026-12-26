import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068

/-! Rows 99328 to 100351 of the row test, window 97 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part097` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part097
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[362,363,364,365,366,386,387,388,389,390,391],[97],[45,48,49],[4887,
    4888,4889,4890,4892,4893,4894,4895,4896,4897,4898,4899,4900,4901,4902,4903,4904,4905,4906,4907,4908,4909,4911,
    4912,4913,4914,4915,4916,4917,4918,4919,4920,4921,4922,4923,4924,4925,4926,4927,4928,4929,4930,4931,4932,4933,
    4934,4935,4936,4937,4938,4939,4940,4941,4942,4943,4944,4945,4946,4947,4948,4949,4950,4951,4952,4953,4954,4955,
    4956,4957,4958,4959,4960,4961,4962,4963,4964,4965,4966,4967,4970,4971,4972,4973,4974,4975,4976,4977,4978,4979,
    4980,4981,4982,4983,4984,4985,4986,4987,4988,4989,4990,4991,4992,4993,4994,4995,4996,4997,4998,4999,5000,5001,
    5002,5003,5004,5005,5006,5007,5008,5009,5010,5011,5012,5013,5014,5015,5297,5298,5299,5300,5301,5302,5310,5311,
    5312,5313,5314,5315,5316,5317,5318,5319,5320,5321,5322,5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333,
    5334,5335,5336,5337,5338,5339,5340,5341,5342,5343,5344,5345,5346,5347,5348,5349,5350,5351,5352,5353,5354,5355,
    5356,5357,5358,5359,5360,5361,5362,5363,5364,5365,5366],[45,48,49],[425,426,427,428,429,430,437,439,440],[8],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 386 (.fork 364 (.fork 363 (.fork 362 (.one 362 Edges.chunk00362) (.one 363
    Edges.chunk00363)) (.one 364 Edges.chunk00364)) (.fork 366 (.fork 365 (.one 365 Edges.chunk00365) (.one 366
    Edges.chunk00366)) (.one 386 Edges.chunk00386))) (.fork 389 (.fork 388 (.fork 387 (.one 387 Edges.chunk00387)
    (.one 388 Edges.chunk00388)) (.one 389 Edges.chunk00389)) (.fork 390 (.one 390 Edges.chunk00390) (.one 391
    Edges.chunk00391))))
  gauge := ChunkTree.get (.one 97 Gauges.chunk00097)
  start := ChunkTree.get (.fork 48 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 48 OutputStarts.chunk00048))
    (.one 49 OutputStarts.chunk00049))
  out := ChunkTree.get (.fork 4984 (.fork 4935 (.fork 4912 (.fork 4899 (.fork 4893 (.fork 4889 (.fork 4888
    (.fork 4887 (.one 4887 Outputs.chunk04887) (.one 4888 Outputs.chunk04888)) (.one 4889 Outputs.chunk04889))
    (.fork 4892 (.fork 4890 (.one 4890 Outputs.chunk04890) (.one 4892 Outputs.chunk04892)) (.one 4893
    Outputs.chunk04893))) (.fork 4896 (.fork 4895 (.fork 4894 (.one 4894 Outputs.chunk04894) (.one 4895
    Outputs.chunk04895)) (.one 4896 Outputs.chunk04896)) (.fork 4898 (.fork 4897 (.one 4897 Outputs.chunk04897)
    (.one 4898 Outputs.chunk04898)) (.one 4899 Outputs.chunk04899)))) (.fork 4905 (.fork 4902 (.fork 4901 (.fork 4900
    (.one 4900 Outputs.chunk04900) (.one 4901 Outputs.chunk04901)) (.one 4902 Outputs.chunk04902)) (.fork 4904
    (.fork 4903 (.one 4903 Outputs.chunk04903) (.one 4904 Outputs.chunk04904)) (.one 4905 Outputs.chunk04905)))
    (.fork 4908 (.fork 4907 (.fork 4906 (.one 4906 Outputs.chunk04906) (.one 4907 Outputs.chunk04907)) (.one 4908
    Outputs.chunk04908)) (.fork 4911 (.fork 4909 (.one 4909 Outputs.chunk04909) (.one 4911 Outputs.chunk04911))
    (.one 4912 Outputs.chunk04912))))) (.fork 4924 (.fork 4918 (.fork 4915 (.fork 4914 (.fork 4913 (.one 4913
    Outputs.chunk04913) (.one 4914 Outputs.chunk04914)) (.one 4915 Outputs.chunk04915)) (.fork 4917 (.fork 4916
    (.one 4916 Outputs.chunk04916) (.one 4917 Outputs.chunk04917)) (.one 4918 Outputs.chunk04918))) (.fork 4921
    (.fork 4920 (.fork 4919 (.one 4919 Outputs.chunk04919) (.one 4920 Outputs.chunk04920)) (.one 4921
    Outputs.chunk04921)) (.fork 4923 (.fork 4922 (.one 4922 Outputs.chunk04922) (.one 4923 Outputs.chunk04923))
    (.one 4924 Outputs.chunk04924)))) (.fork 4930 (.fork 4927 (.fork 4926 (.fork 4925 (.one 4925 Outputs.chunk04925)
    (.one 4926 Outputs.chunk04926)) (.one 4927 Outputs.chunk04927)) (.fork 4929 (.fork 4928 (.one 4928
    Outputs.chunk04928) (.one 4929 Outputs.chunk04929)) (.one 4930 Outputs.chunk04930))) (.fork 4933 (.fork 4932
    (.fork 4931 (.one 4931 Outputs.chunk04931) (.one 4932 Outputs.chunk04932)) (.one 4933 Outputs.chunk04933))
    (.fork 4934 (.one 4934 Outputs.chunk04934) (.one 4935 Outputs.chunk04935)))))) (.fork 4959 (.fork 4947
    (.fork 4941 (.fork 4938 (.fork 4937 (.fork 4936 (.one 4936 Outputs.chunk04936) (.one 4937 Outputs.chunk04937))
    (.one 4938 Outputs.chunk04938)) (.fork 4940 (.fork 4939 (.one 4939 Outputs.chunk04939) (.one 4940
    Outputs.chunk04940)) (.one 4941 Outputs.chunk04941))) (.fork 4944 (.fork 4943 (.fork 4942 (.one 4942
    Outputs.chunk04942) (.one 4943 Outputs.chunk04943)) (.one 4944 Outputs.chunk04944)) (.fork 4946 (.fork 4945
    (.one 4945 Outputs.chunk04945) (.one 4946 Outputs.chunk04946)) (.one 4947 Outputs.chunk04947)))) (.fork 4953
    (.fork 4950 (.fork 4949 (.fork 4948 (.one 4948 Outputs.chunk04948) (.one 4949 Outputs.chunk04949)) (.one 4950
    Outputs.chunk04950)) (.fork 4952 (.fork 4951 (.one 4951 Outputs.chunk04951) (.one 4952 Outputs.chunk04952))
    (.one 4953 Outputs.chunk04953))) (.fork 4956 (.fork 4955 (.fork 4954 (.one 4954 Outputs.chunk04954) (.one 4955
    Outputs.chunk04955)) (.one 4956 Outputs.chunk04956)) (.fork 4958 (.fork 4957 (.one 4957 Outputs.chunk04957)
    (.one 4958 Outputs.chunk04958)) (.one 4959 Outputs.chunk04959))))) (.fork 4973 (.fork 4965 (.fork 4962
    (.fork 4961 (.fork 4960 (.one 4960 Outputs.chunk04960) (.one 4961 Outputs.chunk04961)) (.one 4962
    Outputs.chunk04962)) (.fork 4964 (.fork 4963 (.one 4963 Outputs.chunk04963) (.one 4964 Outputs.chunk04964))
    (.one 4965 Outputs.chunk04965))) (.fork 4970 (.fork 4967 (.fork 4966 (.one 4966 Outputs.chunk04966) (.one 4967
    Outputs.chunk04967)) (.one 4970 Outputs.chunk04970)) (.fork 4972 (.fork 4971 (.one 4971 Outputs.chunk04971)
    (.one 4972 Outputs.chunk04972)) (.one 4973 Outputs.chunk04973)))) (.fork 4979 (.fork 4976 (.fork 4975 (.fork 4974
    (.one 4974 Outputs.chunk04974) (.one 4975 Outputs.chunk04975)) (.one 4976 Outputs.chunk04976)) (.fork 4978
    (.fork 4977 (.one 4977 Outputs.chunk04977) (.one 4978 Outputs.chunk04978)) (.one 4979 Outputs.chunk04979)))
    (.fork 4982 (.fork 4981 (.fork 4980 (.one 4980 Outputs.chunk04980) (.one 4981 Outputs.chunk04981)) (.one 4982
    Outputs.chunk04982)) (.fork 4983 (.one 4983 Outputs.chunk04983) (.one 4984 Outputs.chunk04984))))))) (.fork 5319
    (.fork 5008 (.fork 4996 (.fork 4990 (.fork 4987 (.fork 4986 (.fork 4985 (.one 4985 Outputs.chunk04985) (.one 4986
    Outputs.chunk04986)) (.one 4987 Outputs.chunk04987)) (.fork 4989 (.fork 4988 (.one 4988 Outputs.chunk04988)
    (.one 4989 Outputs.chunk04989)) (.one 4990 Outputs.chunk04990))) (.fork 4993 (.fork 4992 (.fork 4991 (.one 4991
    Outputs.chunk04991) (.one 4992 Outputs.chunk04992)) (.one 4993 Outputs.chunk04993)) (.fork 4995 (.fork 4994
    (.one 4994 Outputs.chunk04994) (.one 4995 Outputs.chunk04995)) (.one 4996 Outputs.chunk04996)))) (.fork 5002
    (.fork 4999 (.fork 4998 (.fork 4997 (.one 4997 Outputs.chunk04997) (.one 4998 Outputs.chunk04998)) (.one 4999
    Outputs.chunk04999)) (.fork 5001 (.fork 5000 (.one 5000 Outputs.chunk05000) (.one 5001 Outputs.chunk05001))
    (.one 5002 Outputs.chunk05002))) (.fork 5005 (.fork 5004 (.fork 5003 (.one 5003 Outputs.chunk05003) (.one 5004
    Outputs.chunk05004)) (.one 5005 Outputs.chunk05005)) (.fork 5007 (.fork 5006 (.one 5006 Outputs.chunk05006)
    (.one 5007 Outputs.chunk05007)) (.one 5008 Outputs.chunk05008))))) (.fork 5301 (.fork 5014 (.fork 5011
    (.fork 5010 (.fork 5009 (.one 5009 Outputs.chunk05009) (.one 5010 Outputs.chunk05010)) (.one 5011
    Outputs.chunk05011)) (.fork 5013 (.fork 5012 (.one 5012 Outputs.chunk05012) (.one 5013 Outputs.chunk05013))
    (.one 5014 Outputs.chunk05014))) (.fork 5298 (.fork 5297 (.fork 5015 (.one 5015 Outputs.chunk05015) (.one 5297
    Outputs.chunk05297)) (.one 5298 Outputs.chunk05298)) (.fork 5300 (.fork 5299 (.one 5299 Outputs.chunk05299)
    (.one 5300 Outputs.chunk05300)) (.one 5301 Outputs.chunk05301)))) (.fork 5314 (.fork 5311 (.fork 5310 (.fork 5302
    (.one 5302 Outputs.chunk05302) (.one 5310 Outputs.chunk05310)) (.one 5311 Outputs.chunk05311)) (.fork 5313
    (.fork 5312 (.one 5312 Outputs.chunk05312) (.one 5313 Outputs.chunk05313)) (.one 5314 Outputs.chunk05314)))
    (.fork 5317 (.fork 5316 (.fork 5315 (.one 5315 Outputs.chunk05315) (.one 5316 Outputs.chunk05316)) (.one 5317
    Outputs.chunk05317)) (.fork 5318 (.one 5318 Outputs.chunk05318) (.one 5319 Outputs.chunk05319)))))) (.fork 5343
    (.fork 5331 (.fork 5325 (.fork 5322 (.fork 5321 (.fork 5320 (.one 5320 Outputs.chunk05320) (.one 5321
    Outputs.chunk05321)) (.one 5322 Outputs.chunk05322)) (.fork 5324 (.fork 5323 (.one 5323 Outputs.chunk05323)
    (.one 5324 Outputs.chunk05324)) (.one 5325 Outputs.chunk05325))) (.fork 5328 (.fork 5327 (.fork 5326 (.one 5326
    Outputs.chunk05326) (.one 5327 Outputs.chunk05327)) (.one 5328 Outputs.chunk05328)) (.fork 5330 (.fork 5329
    (.one 5329 Outputs.chunk05329) (.one 5330 Outputs.chunk05330)) (.one 5331 Outputs.chunk05331)))) (.fork 5337
    (.fork 5334 (.fork 5333 (.fork 5332 (.one 5332 Outputs.chunk05332) (.one 5333 Outputs.chunk05333)) (.one 5334
    Outputs.chunk05334)) (.fork 5336 (.fork 5335 (.one 5335 Outputs.chunk05335) (.one 5336 Outputs.chunk05336))
    (.one 5337 Outputs.chunk05337))) (.fork 5340 (.fork 5339 (.fork 5338 (.one 5338 Outputs.chunk05338) (.one 5339
    Outputs.chunk05339)) (.one 5340 Outputs.chunk05340)) (.fork 5342 (.fork 5341 (.one 5341 Outputs.chunk05341)
    (.one 5342 Outputs.chunk05342)) (.one 5343 Outputs.chunk05343))))) (.fork 5355 (.fork 5349 (.fork 5346
    (.fork 5345 (.fork 5344 (.one 5344 Outputs.chunk05344) (.one 5345 Outputs.chunk05345)) (.one 5346
    Outputs.chunk05346)) (.fork 5348 (.fork 5347 (.one 5347 Outputs.chunk05347) (.one 5348 Outputs.chunk05348))
    (.one 5349 Outputs.chunk05349))) (.fork 5352 (.fork 5351 (.fork 5350 (.one 5350 Outputs.chunk05350) (.one 5351
    Outputs.chunk05351)) (.one 5352 Outputs.chunk05352)) (.fork 5354 (.fork 5353 (.one 5353 Outputs.chunk05353)
    (.one 5354 Outputs.chunk05354)) (.one 5355 Outputs.chunk05355)))) (.fork 5361 (.fork 5358 (.fork 5357 (.fork 5356
    (.one 5356 Outputs.chunk05356) (.one 5357 Outputs.chunk05357)) (.one 5358 Outputs.chunk05358)) (.fork 5360
    (.fork 5359 (.one 5359 Outputs.chunk05359) (.one 5360 Outputs.chunk05360)) (.one 5361 Outputs.chunk05361)))
    (.fork 5364 (.fork 5363 (.fork 5362 (.one 5362 Outputs.chunk05362) (.one 5363 Outputs.chunk05363)) (.one 5364
    Outputs.chunk05364)) (.fork 5365 (.one 5365 Outputs.chunk05365) (.one 5366 Outputs.chunk05366))))))))
  cstart := ChunkTree.get (.fork 48 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 48 CopyStarts.chunk00048))
    (.one 49 CopyStarts.chunk00049))
  copy := ChunkTree.get (.fork 429 (.fork 427 (.fork 426 (.fork 425 (.one 425 Copies.chunk00425) (.one 426
    Copies.chunk00426)) (.one 427 Copies.chunk00427)) (.fork 428 (.one 428 Copies.chunk00428) (.one 429
    Copies.chunk00429))) (.fork 437 (.fork 430 (.one 430 Copies.chunk00430) (.one 437 Copies.chunk00437)) (.fork 439
    (.one 439 Copies.chunk00439) (.one 440 Copies.chunk00440))))
  label := ChunkTree.get (.one 8 Labels.chunk00008)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 99328 to 99335. -/
theorem rows000 : run test 99328 8 = true := by decide +kernel
/-- Rows 99336 to 99343. -/
theorem rows001 : run test 99336 8 = true := by decide +kernel
/-- Rows 99344 to 99351. -/
theorem rows002 : run test 99344 8 = true := by decide +kernel
/-- Rows 99352 to 99359. -/
theorem rows003 : run test 99352 8 = true := by decide +kernel
/-- Rows 99360 to 99367. -/
theorem rows004 : run test 99360 8 = true := by decide +kernel
/-- Rows 99368 to 99375. -/
theorem rows005 : run test 99368 8 = true := by decide +kernel
/-- Rows 99376 to 99383. -/
theorem rows006 : run test 99376 8 = true := by decide +kernel
/-- Rows 99384 to 99391. -/
theorem rows007 : run test 99384 8 = true := by decide +kernel
/-- Rows 99392 to 99399. -/
theorem rows008 : run test 99392 8 = true := by decide +kernel
/-- Rows 99400 to 99407. -/
theorem rows009 : run test 99400 8 = true := by decide +kernel
/-- Rows 99408 to 99415. -/
theorem rows010 : run test 99408 8 = true := by decide +kernel
/-- Rows 99416 to 99423. -/
theorem rows011 : run test 99416 8 = true := by decide +kernel
/-- Rows 99424 to 99431. -/
theorem rows012 : run test 99424 8 = true := by decide +kernel
/-- Rows 99432 to 99439. -/
theorem rows013 : run test 99432 8 = true := by decide +kernel
/-- Rows 99440 to 99447. -/
theorem rows014 : run test 99440 8 = true := by decide +kernel
/-- Rows 99448 to 99455. -/
theorem rows015 : run test 99448 8 = true := by decide +kernel
/-- Rows 99456 to 99463. -/
theorem rows016 : run test 99456 8 = true := by decide +kernel
/-- Rows 99464 to 99471. -/
theorem rows017 : run test 99464 8 = true := by decide +kernel
/-- Rows 99472 to 99479. -/
theorem rows018 : run test 99472 8 = true := by decide +kernel
/-- Rows 99480 to 99487. -/
theorem rows019 : run test 99480 8 = true := by decide +kernel
/-- Rows 99488 to 99495. -/
theorem rows020 : run test 99488 8 = true := by decide +kernel
/-- Rows 99496 to 99503. -/
theorem rows021 : run test 99496 8 = true := by decide +kernel
/-- Rows 99504 to 99511. -/
theorem rows022 : run test 99504 8 = true := by decide +kernel
/-- Rows 99512 to 99519. -/
theorem rows023 : run test 99512 8 = true := by decide +kernel
/-- Rows 99520 to 99527. -/
theorem rows024 : run test 99520 8 = true := by decide +kernel
/-- Rows 99528 to 99535. -/
theorem rows025 : run test 99528 8 = true := by decide +kernel
/-- Rows 99536 to 99543. -/
theorem rows026 : run test 99536 8 = true := by decide +kernel
/-- Rows 99544 to 99551. -/
theorem rows027 : run test 99544 8 = true := by decide +kernel
/-- Rows 99552 to 99559. -/
theorem rows028 : run test 99552 8 = true := by decide +kernel
/-- Rows 99560 to 99567. -/
theorem rows029 : run test 99560 8 = true := by decide +kernel
/-- Rows 99568 to 99575. -/
theorem rows030 : run test 99568 8 = true := by decide +kernel
/-- Rows 99576 to 99583. -/
theorem rows031 : run test 99576 8 = true := by decide +kernel
/-- Rows 99584 to 99591. -/
theorem rows032 : run test 99584 8 = true := by decide +kernel
/-- Rows 99592 to 99599. -/
theorem rows033 : run test 99592 8 = true := by decide +kernel
/-- Rows 99600 to 99607. -/
theorem rows034 : run test 99600 8 = true := by decide +kernel
/-- Rows 99608 to 99615. -/
theorem rows035 : run test 99608 8 = true := by decide +kernel
/-- Rows 99616 to 99623. -/
theorem rows036 : run test 99616 8 = true := by decide +kernel
/-- Rows 99624 to 99631. -/
theorem rows037 : run test 99624 8 = true := by decide +kernel
/-- Rows 99632 to 99639. -/
theorem rows038 : run test 99632 8 = true := by decide +kernel
/-- Rows 99640 to 99647. -/
theorem rows039 : run test 99640 8 = true := by decide +kernel
/-- Rows 99648 to 99655. -/
theorem rows040 : run test 99648 8 = true := by decide +kernel
/-- Rows 99656 to 99663. -/
theorem rows041 : run test 99656 8 = true := by decide +kernel
/-- Rows 99664 to 99671. -/
theorem rows042 : run test 99664 8 = true := by decide +kernel
/-- Rows 99672 to 99679. -/
theorem rows043 : run test 99672 8 = true := by decide +kernel
/-- Rows 99680 to 99687. -/
theorem rows044 : run test 99680 8 = true := by decide +kernel
/-- Rows 99688 to 99695. -/
theorem rows045 : run test 99688 8 = true := by decide +kernel
/-- Rows 99696 to 99703. -/
theorem rows046 : run test 99696 8 = true := by decide +kernel
/-- Rows 99704 to 99711. -/
theorem rows047 : run test 99704 8 = true := by decide +kernel
/-- Rows 99712 to 99719. -/
theorem rows048 : run test 99712 8 = true := by decide +kernel
/-- Rows 99720 to 99727. -/
theorem rows049 : run test 99720 8 = true := by decide +kernel
/-- Rows 99728 to 99735. -/
theorem rows050 : run test 99728 8 = true := by decide +kernel
/-- Rows 99736 to 99743. -/
theorem rows051 : run test 99736 8 = true := by decide +kernel
/-- Rows 99744 to 99751. -/
theorem rows052 : run test 99744 8 = true := by decide +kernel
/-- Rows 99752 to 99759. -/
theorem rows053 : run test 99752 8 = true := by decide +kernel
/-- Rows 99760 to 99767. -/
theorem rows054 : run test 99760 8 = true := by decide +kernel
/-- Rows 99768 to 99775. -/
theorem rows055 : run test 99768 8 = true := by decide +kernel
/-- Rows 99776 to 99783. -/
theorem rows056 : run test 99776 8 = true := by decide +kernel
/-- Rows 99784 to 99791. -/
theorem rows057 : run test 99784 8 = true := by decide +kernel
/-- Rows 99792 to 99799. -/
theorem rows058 : run test 99792 8 = true := by decide +kernel
/-- Rows 99800 to 99807. -/
theorem rows059 : run test 99800 8 = true := by decide +kernel
/-- Rows 99808 to 99815. -/
theorem rows060 : run test 99808 8 = true := by decide +kernel
/-- Rows 99816 to 99823. -/
theorem rows061 : run test 99816 8 = true := by decide +kernel
/-- Rows 99824 to 99831. -/
theorem rows062 : run test 99824 8 = true := by decide +kernel
/-- Rows 99832 to 99839. -/
theorem rows063 : run test 99832 8 = true := by decide +kernel
/-- Rows 99840 to 99847. -/
theorem rows064 : run test 99840 8 = true := by decide +kernel
/-- Rows 99848 to 99855. -/
theorem rows065 : run test 99848 8 = true := by decide +kernel
/-- Rows 99856 to 99863. -/
theorem rows066 : run test 99856 8 = true := by decide +kernel
/-- Rows 99864 to 99871. -/
theorem rows067 : run test 99864 8 = true := by decide +kernel
/-- Rows 99872 to 99879. -/
theorem rows068 : run test 99872 8 = true := by decide +kernel
/-- Rows 99880 to 99887. -/
theorem rows069 : run test 99880 8 = true := by decide +kernel
/-- Rows 99888 to 99895. -/
theorem rows070 : run test 99888 8 = true := by decide +kernel
/-- Rows 99896 to 99903. -/
theorem rows071 : run test 99896 8 = true := by decide +kernel
/-- Rows 99904 to 99911. -/
theorem rows072 : run test 99904 8 = true := by decide +kernel
/-- Rows 99912 to 99919. -/
theorem rows073 : run test 99912 8 = true := by decide +kernel
/-- Rows 99920 to 99927. -/
theorem rows074 : run test 99920 8 = true := by decide +kernel
/-- Rows 99928 to 99935. -/
theorem rows075 : run test 99928 8 = true := by decide +kernel
/-- Rows 99936 to 99943. -/
theorem rows076 : run test 99936 8 = true := by decide +kernel
/-- Rows 99944 to 99951. -/
theorem rows077 : run test 99944 8 = true := by decide +kernel
/-- Rows 99952 to 99959. -/
theorem rows078 : run test 99952 8 = true := by decide +kernel
/-- Rows 99960 to 99967. -/
theorem rows079 : run test 99960 8 = true := by decide +kernel
/-- Rows 99968 to 99975. -/
theorem rows080 : run test 99968 8 = true := by decide +kernel
/-- Rows 99976 to 99983. -/
theorem rows081 : run test 99976 8 = true := by decide +kernel
/-- Rows 99984 to 99991. -/
theorem rows082 : run test 99984 8 = true := by decide +kernel
/-- Rows 99992 to 99999. -/
theorem rows083 : run test 99992 8 = true := by decide +kernel
/-- Rows 100000 to 100007. -/
theorem rows084 : run test 100000 8 = true := by decide +kernel
/-- Rows 100008 to 100015. -/
theorem rows085 : run test 100008 8 = true := by decide +kernel
/-- Rows 100016 to 100023. -/
theorem rows086 : run test 100016 8 = true := by decide +kernel
/-- Rows 100024 to 100031. -/
theorem rows087 : run test 100024 8 = true := by decide +kernel
/-- Rows 100032 to 100039. -/
theorem rows088 : run test 100032 8 = true := by decide +kernel
/-- Rows 100040 to 100047. -/
theorem rows089 : run test 100040 8 = true := by decide +kernel
/-- Rows 100048 to 100055. -/
theorem rows090 : run test 100048 8 = true := by decide +kernel
/-- Rows 100056 to 100063. -/
theorem rows091 : run test 100056 8 = true := by decide +kernel
/-- Rows 100064 to 100071. -/
theorem rows092 : run test 100064 8 = true := by decide +kernel
/-- Rows 100072 to 100079. -/
theorem rows093 : run test 100072 8 = true := by decide +kernel
/-- Rows 100080 to 100087. -/
theorem rows094 : run test 100080 8 = true := by decide +kernel
/-- Rows 100088 to 100095. -/
theorem rows095 : run test 100088 8 = true := by decide +kernel
/-- Rows 100096 to 100103. -/
theorem rows096 : run test 100096 8 = true := by decide +kernel
/-- Rows 100104 to 100111. -/
theorem rows097 : run test 100104 8 = true := by decide +kernel
/-- Rows 100112 to 100119. -/
theorem rows098 : run test 100112 8 = true := by decide +kernel
/-- Rows 100120 to 100127. -/
theorem rows099 : run test 100120 8 = true := by decide +kernel
/-- Rows 100128 to 100135. -/
theorem rows100 : run test 100128 8 = true := by decide +kernel
/-- Rows 100136 to 100143. -/
theorem rows101 : run test 100136 8 = true := by decide +kernel
/-- Rows 100144 to 100151. -/
theorem rows102 : run test 100144 8 = true := by decide +kernel
/-- Rows 100152 to 100159. -/
theorem rows103 : run test 100152 8 = true := by decide +kernel
/-- Rows 100160 to 100167. -/
theorem rows104 : run test 100160 8 = true := by decide +kernel
/-- Rows 100168 to 100175. -/
theorem rows105 : run test 100168 8 = true := by decide +kernel
/-- Rows 100176 to 100183. -/
theorem rows106 : run test 100176 8 = true := by decide +kernel
/-- Rows 100184 to 100191. -/
theorem rows107 : run test 100184 8 = true := by decide +kernel
/-- Rows 100192 to 100199. -/
theorem rows108 : run test 100192 8 = true := by decide +kernel
/-- Rows 100200 to 100207. -/
theorem rows109 : run test 100200 8 = true := by decide +kernel
/-- Rows 100208 to 100215. -/
theorem rows110 : run test 100208 8 = true := by decide +kernel
/-- Rows 100216 to 100223. -/
theorem rows111 : run test 100216 8 = true := by decide +kernel
/-- Rows 100224 to 100231. -/
theorem rows112 : run test 100224 8 = true := by decide +kernel
/-- Rows 100232 to 100239. -/
theorem rows113 : run test 100232 8 = true := by decide +kernel
/-- Rows 100240 to 100247. -/
theorem rows114 : run test 100240 8 = true := by decide +kernel
/-- Rows 100248 to 100255. -/
theorem rows115 : run test 100248 8 = true := by decide +kernel
/-- Rows 100256 to 100263. -/
theorem rows116 : run test 100256 8 = true := by decide +kernel
/-- Rows 100264 to 100271. -/
theorem rows117 : run test 100264 8 = true := by decide +kernel
/-- Rows 100272 to 100279. -/
theorem rows118 : run test 100272 8 = true := by decide +kernel
/-- Rows 100280 to 100287. -/
theorem rows119 : run test 100280 8 = true := by decide +kernel
/-- Rows 100288 to 100295. -/
theorem rows120 : run test 100288 8 = true := by decide +kernel
/-- Rows 100296 to 100303. -/
theorem rows121 : run test 100296 8 = true := by decide +kernel
/-- Rows 100304 to 100311. -/
theorem rows122 : run test 100304 8 = true := by decide +kernel
/-- Rows 100312 to 100319. -/
theorem rows123 : run test 100312 8 = true := by decide +kernel
/-- Rows 100320 to 100327. -/
theorem rows124 : run test 100320 8 = true := by decide +kernel
/-- Rows 100328 to 100335. -/
theorem rows125 : run test 100328 8 = true := by decide +kernel
/-- Rows 100336 to 100343. -/
theorem rows126 : run test 100336 8 = true := by decide +kernel
/-- Rows 100344 to 100351. -/
theorem rows127 : run test 100344 8 = true := by decide +kernel

/-- Rows 99328 to 99455 pass. -/
theorem upto0016 : Upto test 99328 128 :=
  Upto.nil (p := test) (a := 99328) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 99328 to 99583 pass. -/
theorem upto0032 : Upto test 99328 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 99328 to 99711 pass. -/
theorem upto0048 : Upto test 99328 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 99328 to 99839 pass. -/
theorem upto0064 : Upto test 99328 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 99328 to 99967 pass. -/
theorem upto0080 : Upto test 99328 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 99328 to 100095 pass. -/
theorem upto0096 : Upto test 99328 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 99328 to 100223 pass. -/
theorem upto0112 : Upto test 99328 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 99328 to 100351 pass. -/
theorem rows : Upto test 99328 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part097
