import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part165

/-! Rows 268288 to 269311 of the row test, window 262 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part262` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part262
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[830,831,833,834,836,837,839,1047,1048,1049,1050,1051],[262],[103,104,
    130,131],[10942,10943,10944,10945,10946,10947,10948,10949,10950,10951,10952,10953,10954,10955,10956,10957,10958,
    10959,10960,10961,10962,10963,10964,10965,10966,10967,10968,10969,10970,10971,10972,10973,10974,10975,10976,10977,
    10978,10985,10986,10987,10988,10989,10990,10991,10992,10993,10994,10995,10996,10997,10998,10999,11000,11001,11002,
    11003,11004,11005,11006,11007,11008,11009,11010,11011,11012,11013,11014,11015,11016,11017,11018,11019,11020,11021,
    11022,11023,11024,11025,11026,11027,11028,11029,11030,11031,11032,11033,11040,11041,11042,11043,11044,11045,11046,
    11047,11048,11049,11050,11051,11052,11053,11054,11055,11056,11057,11058,11059,11060,11061,11062,11063,11064,11065,
    11066,11067,11068,11069,11070,11071,11072,11073,11074,11086,11087,11088,11089,11090,11091,11092,11093,11094,12911,
    12912,12913,12914,12915,12916,12917,12918,12919,12920,12921,12922,12923,12924,12925,12926,12927,12928,12929,12930,
    12931,12932,12933,12934,12935,12936,12937,12938,12939],[103,104,131],[770,771,772,773,774,775,776,777,850,851],
    [41],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 837 (.fork 833 (.fork 831 (.fork 830 (.one 830 Edges.chunk00830) (.one 831
    Edges.chunk00831)) (.one 833 Edges.chunk00833)) (.fork 836 (.fork 834 (.one 834 Edges.chunk00834) (.one 836
    Edges.chunk00836)) (.one 837 Edges.chunk00837))) (.fork 1048 (.fork 1047 (.fork 839 (.one 839 Edges.chunk00839)
    (.one 1047 Edges.chunk01047)) (.one 1048 Edges.chunk01048)) (.fork 1050 (.fork 1049 (.one 1049 Edges.chunk01049)
    (.one 1050 Edges.chunk01050)) (.one 1051 Edges.chunk01051))))
  gauge := ChunkTree.get (.one 262 Gauges.chunk00262)
  start := ChunkTree.get (.fork 104 (.fork 103 (.one 103 OutputStarts.chunk00103) (.one 104 OutputStarts.chunk00104))
    (.fork 130 (.one 130 OutputStarts.chunk00130) (.one 131 OutputStarts.chunk00131)))
  out := ChunkTree.get (.fork 11027 (.fork 10987 (.fork 10961 (.fork 10951 (.fork 10946 (.fork 10944 (.fork 10943
    (.fork 10942 (.one 10942 Outputs.chunk10942) (.one 10943 Outputs.chunk10943)) (.one 10944 Outputs.chunk10944))
    (.fork 10945 (.one 10945 Outputs.chunk10945) (.one 10946 Outputs.chunk10946))) (.fork 10949 (.fork 10948
    (.fork 10947 (.one 10947 Outputs.chunk10947) (.one 10948 Outputs.chunk10948)) (.one 10949 Outputs.chunk10949))
    (.fork 10950 (.one 10950 Outputs.chunk10950) (.one 10951 Outputs.chunk10951)))) (.fork 10956 (.fork 10954
    (.fork 10953 (.fork 10952 (.one 10952 Outputs.chunk10952) (.one 10953 Outputs.chunk10953)) (.one 10954
    Outputs.chunk10954)) (.fork 10955 (.one 10955 Outputs.chunk10955) (.one 10956 Outputs.chunk10956))) (.fork 10959
    (.fork 10958 (.fork 10957 (.one 10957 Outputs.chunk10957) (.one 10958 Outputs.chunk10958)) (.one 10959
    Outputs.chunk10959)) (.fork 10960 (.one 10960 Outputs.chunk10960) (.one 10961 Outputs.chunk10961)))))
    (.fork 10971 (.fork 10966 (.fork 10964 (.fork 10963 (.fork 10962 (.one 10962 Outputs.chunk10962) (.one 10963
    Outputs.chunk10963)) (.one 10964 Outputs.chunk10964)) (.fork 10965 (.one 10965 Outputs.chunk10965) (.one 10966
    Outputs.chunk10966))) (.fork 10969 (.fork 10968 (.fork 10967 (.one 10967 Outputs.chunk10967) (.one 10968
    Outputs.chunk10968)) (.one 10969 Outputs.chunk10969)) (.fork 10970 (.one 10970 Outputs.chunk10970) (.one 10971
    Outputs.chunk10971)))) (.fork 10976 (.fork 10974 (.fork 10973 (.fork 10972 (.one 10972 Outputs.chunk10972)
    (.one 10973 Outputs.chunk10973)) (.one 10974 Outputs.chunk10974)) (.fork 10975 (.one 10975 Outputs.chunk10975)
    (.one 10976 Outputs.chunk10976))) (.fork 10985 (.fork 10978 (.fork 10977 (.one 10977 Outputs.chunk10977)
    (.one 10978 Outputs.chunk10978)) (.one 10985 Outputs.chunk10985)) (.fork 10986 (.one 10986 Outputs.chunk10986)
    (.one 10987 Outputs.chunk10987)))))) (.fork 11007 (.fork 10997 (.fork 10992 (.fork 10990 (.fork 10989
    (.fork 10988 (.one 10988 Outputs.chunk10988) (.one 10989 Outputs.chunk10989)) (.one 10990 Outputs.chunk10990))
    (.fork 10991 (.one 10991 Outputs.chunk10991) (.one 10992 Outputs.chunk10992))) (.fork 10995 (.fork 10994
    (.fork 10993 (.one 10993 Outputs.chunk10993) (.one 10994 Outputs.chunk10994)) (.one 10995 Outputs.chunk10995))
    (.fork 10996 (.one 10996 Outputs.chunk10996) (.one 10997 Outputs.chunk10997)))) (.fork 11002 (.fork 11000
    (.fork 10999 (.fork 10998 (.one 10998 Outputs.chunk10998) (.one 10999 Outputs.chunk10999)) (.one 11000
    Outputs.chunk11000)) (.fork 11001 (.one 11001 Outputs.chunk11001) (.one 11002 Outputs.chunk11002))) (.fork 11005
    (.fork 11004 (.fork 11003 (.one 11003 Outputs.chunk11003) (.one 11004 Outputs.chunk11004)) (.one 11005
    Outputs.chunk11005)) (.fork 11006 (.one 11006 Outputs.chunk11006) (.one 11007 Outputs.chunk11007)))))
    (.fork 11017 (.fork 11012 (.fork 11010 (.fork 11009 (.fork 11008 (.one 11008 Outputs.chunk11008) (.one 11009
    Outputs.chunk11009)) (.one 11010 Outputs.chunk11010)) (.fork 11011 (.one 11011 Outputs.chunk11011) (.one 11012
    Outputs.chunk11012))) (.fork 11015 (.fork 11014 (.fork 11013 (.one 11013 Outputs.chunk11013) (.one 11014
    Outputs.chunk11014)) (.one 11015 Outputs.chunk11015)) (.fork 11016 (.one 11016 Outputs.chunk11016) (.one 11017
    Outputs.chunk11017)))) (.fork 11022 (.fork 11020 (.fork 11019 (.fork 11018 (.one 11018 Outputs.chunk11018)
    (.one 11019 Outputs.chunk11019)) (.one 11020 Outputs.chunk11020)) (.fork 11021 (.one 11021 Outputs.chunk11021)
    (.one 11022 Outputs.chunk11022))) (.fork 11025 (.fork 11024 (.fork 11023 (.one 11023 Outputs.chunk11023)
    (.one 11024 Outputs.chunk11024)) (.one 11025 Outputs.chunk11025)) (.fork 11026 (.one 11026 Outputs.chunk11026)
    (.one 11027 Outputs.chunk11027))))))) (.fork 11073 (.fork 11053 (.fork 11043 (.fork 11032 (.fork 11030
    (.fork 11029 (.fork 11028 (.one 11028 Outputs.chunk11028) (.one 11029 Outputs.chunk11029)) (.one 11030
    Outputs.chunk11030)) (.fork 11031 (.one 11031 Outputs.chunk11031) (.one 11032 Outputs.chunk11032))) (.fork 11041
    (.fork 11040 (.fork 11033 (.one 11033 Outputs.chunk11033) (.one 11040 Outputs.chunk11040)) (.one 11041
    Outputs.chunk11041)) (.fork 11042 (.one 11042 Outputs.chunk11042) (.one 11043 Outputs.chunk11043)))) (.fork 11048
    (.fork 11046 (.fork 11045 (.fork 11044 (.one 11044 Outputs.chunk11044) (.one 11045 Outputs.chunk11045))
    (.one 11046 Outputs.chunk11046)) (.fork 11047 (.one 11047 Outputs.chunk11047) (.one 11048 Outputs.chunk11048)))
    (.fork 11051 (.fork 11050 (.fork 11049 (.one 11049 Outputs.chunk11049) (.one 11050 Outputs.chunk11050))
    (.one 11051 Outputs.chunk11051)) (.fork 11052 (.one 11052 Outputs.chunk11052) (.one 11053 Outputs.chunk11053)))))
    (.fork 11063 (.fork 11058 (.fork 11056 (.fork 11055 (.fork 11054 (.one 11054 Outputs.chunk11054) (.one 11055
    Outputs.chunk11055)) (.one 11056 Outputs.chunk11056)) (.fork 11057 (.one 11057 Outputs.chunk11057) (.one 11058
    Outputs.chunk11058))) (.fork 11061 (.fork 11060 (.fork 11059 (.one 11059 Outputs.chunk11059) (.one 11060
    Outputs.chunk11060)) (.one 11061 Outputs.chunk11061)) (.fork 11062 (.one 11062 Outputs.chunk11062) (.one 11063
    Outputs.chunk11063)))) (.fork 11068 (.fork 11066 (.fork 11065 (.fork 11064 (.one 11064 Outputs.chunk11064)
    (.one 11065 Outputs.chunk11065)) (.one 11066 Outputs.chunk11066)) (.fork 11067 (.one 11067 Outputs.chunk11067)
    (.one 11068 Outputs.chunk11068))) (.fork 11071 (.fork 11070 (.fork 11069 (.one 11069 Outputs.chunk11069)
    (.one 11070 Outputs.chunk11070)) (.one 11071 Outputs.chunk11071)) (.fork 11072 (.one 11072 Outputs.chunk11072)
    (.one 11073 Outputs.chunk11073)))))) (.fork 12920 (.fork 11094 (.fork 11089 (.fork 11087 (.fork 11086
    (.fork 11074 (.one 11074 Outputs.chunk11074) (.one 11086 Outputs.chunk11086)) (.one 11087 Outputs.chunk11087))
    (.fork 11088 (.one 11088 Outputs.chunk11088) (.one 11089 Outputs.chunk11089))) (.fork 11092 (.fork 11091
    (.fork 11090 (.one 11090 Outputs.chunk11090) (.one 11091 Outputs.chunk11091)) (.one 11092 Outputs.chunk11092))
    (.fork 11093 (.one 11093 Outputs.chunk11093) (.one 11094 Outputs.chunk11094)))) (.fork 12915 (.fork 12913
    (.fork 12912 (.fork 12911 (.one 12911 Outputs.chunk12911) (.one 12912 Outputs.chunk12912)) (.one 12913
    Outputs.chunk12913)) (.fork 12914 (.one 12914 Outputs.chunk12914) (.one 12915 Outputs.chunk12915))) (.fork 12918
    (.fork 12917 (.fork 12916 (.one 12916 Outputs.chunk12916) (.one 12917 Outputs.chunk12917)) (.one 12918
    Outputs.chunk12918)) (.fork 12919 (.one 12919 Outputs.chunk12919) (.one 12920 Outputs.chunk12920)))))
    (.fork 12930 (.fork 12925 (.fork 12923 (.fork 12922 (.fork 12921 (.one 12921 Outputs.chunk12921) (.one 12922
    Outputs.chunk12922)) (.one 12923 Outputs.chunk12923)) (.fork 12924 (.one 12924 Outputs.chunk12924) (.one 12925
    Outputs.chunk12925))) (.fork 12928 (.fork 12927 (.fork 12926 (.one 12926 Outputs.chunk12926) (.one 12927
    Outputs.chunk12927)) (.one 12928 Outputs.chunk12928)) (.fork 12929 (.one 12929 Outputs.chunk12929) (.one 12930
    Outputs.chunk12930)))) (.fork 12935 (.fork 12933 (.fork 12932 (.fork 12931 (.one 12931 Outputs.chunk12931)
    (.one 12932 Outputs.chunk12932)) (.one 12933 Outputs.chunk12933)) (.fork 12934 (.one 12934 Outputs.chunk12934)
    (.one 12935 Outputs.chunk12935))) (.fork 12937 (.fork 12936 (.one 12936 Outputs.chunk12936) (.one 12937
    Outputs.chunk12937)) (.fork 12938 (.one 12938 Outputs.chunk12938) (.one 12939 Outputs.chunk12939))))))))
  cstart := ChunkTree.get (.fork 104 (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 104 CopyStarts.chunk00104))
    (.one 131 CopyStarts.chunk00131))
  copy := ChunkTree.get (.fork 774 (.fork 772 (.fork 771 (.fork 770 (.one 770 Copies.chunk00770) (.one 771
    Copies.chunk00771)) (.one 772 Copies.chunk00772)) (.fork 773 (.one 773 Copies.chunk00773) (.one 774
    Copies.chunk00774))) (.fork 777 (.fork 776 (.fork 775 (.one 775 Copies.chunk00775) (.one 776 Copies.chunk00776))
    (.one 777 Copies.chunk00777)) (.fork 850 (.one 850 Copies.chunk00850) (.one 851 Copies.chunk00851))))
  label := ChunkTree.get (.one 41 Labels.chunk00041)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 268288 to 268295. -/
theorem rows000 : run test 268288 8 = true := by decide +kernel
/-- Rows 268296 to 268303. -/
theorem rows001 : run test 268296 8 = true := by decide +kernel
/-- Rows 268304 to 268311. -/
theorem rows002 : run test 268304 8 = true := by decide +kernel
/-- Rows 268312 to 268319. -/
theorem rows003 : run test 268312 8 = true := by decide +kernel
/-- Rows 268320 to 268327. -/
theorem rows004 : run test 268320 8 = true := by decide +kernel
/-- Rows 268328 to 268335. -/
theorem rows005 : run test 268328 8 = true := by decide +kernel
/-- Rows 268336 to 268343. -/
theorem rows006 : run test 268336 8 = true := by decide +kernel
/-- Rows 268344 to 268351. -/
theorem rows007 : run test 268344 8 = true := by decide +kernel
/-- Rows 268352 to 268359. -/
theorem rows008 : run test 268352 8 = true := by decide +kernel
/-- Rows 268360 to 268367. -/
theorem rows009 : run test 268360 8 = true := by decide +kernel
/-- Rows 268368 to 268375. -/
theorem rows010 : run test 268368 8 = true := by decide +kernel
/-- Rows 268376 to 268383. -/
theorem rows011 : run test 268376 8 = true := by decide +kernel
/-- Rows 268384 to 268391. -/
theorem rows012 : run test 268384 8 = true := by decide +kernel
/-- Rows 268392 to 268399. -/
theorem rows013 : run test 268392 8 = true := by decide +kernel
/-- Rows 268400 to 268407. -/
theorem rows014 : run test 268400 8 = true := by decide +kernel
/-- Rows 268408 to 268415. -/
theorem rows015 : run test 268408 8 = true := by decide +kernel
/-- Rows 268416 to 268423. -/
theorem rows016 : run test 268416 8 = true := by decide +kernel
/-- Rows 268424 to 268431. -/
theorem rows017 : run test 268424 8 = true := by decide +kernel
/-- Rows 268432 to 268439. -/
theorem rows018 : run test 268432 8 = true := by decide +kernel
/-- Rows 268440 to 268447. -/
theorem rows019 : run test 268440 8 = true := by decide +kernel
/-- Rows 268448 to 268455. -/
theorem rows020 : run test 268448 8 = true := by decide +kernel
/-- Rows 268456 to 268463. -/
theorem rows021 : run test 268456 8 = true := by decide +kernel
/-- Rows 268464 to 268471. -/
theorem rows022 : run test 268464 8 = true := by decide +kernel
/-- Rows 268472 to 268479. -/
theorem rows023 : run test 268472 8 = true := by decide +kernel
/-- Rows 268480 to 268487. -/
theorem rows024 : run test 268480 8 = true := by decide +kernel
/-- Rows 268488 to 268495. -/
theorem rows025 : run test 268488 8 = true := by decide +kernel
/-- Rows 268496 to 268503. -/
theorem rows026 : run test 268496 8 = true := by decide +kernel
/-- Rows 268504 to 268511. -/
theorem rows027 : run test 268504 8 = true := by decide +kernel
/-- Rows 268512 to 268519. -/
theorem rows028 : run test 268512 8 = true := by decide +kernel
/-- Rows 268520 to 268527. -/
theorem rows029 : run test 268520 8 = true := by decide +kernel
/-- Rows 268528 to 268535. -/
theorem rows030 : run test 268528 8 = true := by decide +kernel
/-- Rows 268536 to 268543. -/
theorem rows031 : run test 268536 8 = true := by decide +kernel
/-- Rows 268544 to 268551. -/
theorem rows032 : run test 268544 8 = true := by decide +kernel
/-- Rows 268552 to 268559. -/
theorem rows033 : run test 268552 8 = true := by decide +kernel
/-- Rows 268560 to 268567. -/
theorem rows034 : run test 268560 8 = true := by decide +kernel
/-- Rows 268568 to 268575. -/
theorem rows035 : run test 268568 8 = true := by decide +kernel
/-- Rows 268576 to 268583. -/
theorem rows036 : run test 268576 8 = true := by decide +kernel
/-- Rows 268584 to 268591. -/
theorem rows037 : run test 268584 8 = true := by decide +kernel
/-- Rows 268592 to 268599. -/
theorem rows038 : run test 268592 8 = true := by decide +kernel
/-- Rows 268600 to 268607. -/
theorem rows039 : run test 268600 8 = true := by decide +kernel
/-- Rows 268608 to 268615. -/
theorem rows040 : run test 268608 8 = true := by decide +kernel
/-- Rows 268616 to 268623. -/
theorem rows041 : run test 268616 8 = true := by decide +kernel
/-- Rows 268624 to 268631. -/
theorem rows042 : run test 268624 8 = true := by decide +kernel
/-- Rows 268632 to 268639. -/
theorem rows043 : run test 268632 8 = true := by decide +kernel
/-- Rows 268640 to 268647. -/
theorem rows044 : run test 268640 8 = true := by decide +kernel
/-- Rows 268648 to 268655. -/
theorem rows045 : run test 268648 8 = true := by decide +kernel
/-- Rows 268656 to 268663. -/
theorem rows046 : run test 268656 8 = true := by decide +kernel
/-- Rows 268664 to 268671. -/
theorem rows047 : run test 268664 8 = true := by decide +kernel
/-- Rows 268672 to 268679. -/
theorem rows048 : run test 268672 8 = true := by decide +kernel
/-- Rows 268680 to 268687. -/
theorem rows049 : run test 268680 8 = true := by decide +kernel
/-- Rows 268688 to 268695. -/
theorem rows050 : run test 268688 8 = true := by decide +kernel
/-- Rows 268696 to 268703. -/
theorem rows051 : run test 268696 8 = true := by decide +kernel
/-- Rows 268704 to 268711. -/
theorem rows052 : run test 268704 8 = true := by decide +kernel
/-- Rows 268712 to 268719. -/
theorem rows053 : run test 268712 8 = true := by decide +kernel
/-- Rows 268720 to 268727. -/
theorem rows054 : run test 268720 8 = true := by decide +kernel
/-- Rows 268728 to 268735. -/
theorem rows055 : run test 268728 8 = true := by decide +kernel
/-- Rows 268736 to 268743. -/
theorem rows056 : run test 268736 8 = true := by decide +kernel
/-- Rows 268744 to 268751. -/
theorem rows057 : run test 268744 8 = true := by decide +kernel
/-- Rows 268752 to 268759. -/
theorem rows058 : run test 268752 8 = true := by decide +kernel
/-- Rows 268760 to 268767. -/
theorem rows059 : run test 268760 8 = true := by decide +kernel
/-- Rows 268768 to 268775. -/
theorem rows060 : run test 268768 8 = true := by decide +kernel
/-- Rows 268776 to 268783. -/
theorem rows061 : run test 268776 8 = true := by decide +kernel
/-- Rows 268784 to 268791. -/
theorem rows062 : run test 268784 8 = true := by decide +kernel
/-- Rows 268792 to 268799. -/
theorem rows063 : run test 268792 8 = true := by decide +kernel
/-- Rows 268800 to 268807. -/
theorem rows064 : run test 268800 8 = true := by decide +kernel
/-- Rows 268808 to 268815. -/
theorem rows065 : run test 268808 8 = true := by decide +kernel
/-- Rows 268816 to 268823. -/
theorem rows066 : run test 268816 8 = true := by decide +kernel
/-- Rows 268824 to 268831. -/
theorem rows067 : run test 268824 8 = true := by decide +kernel
/-- Rows 268832 to 268839. -/
theorem rows068 : run test 268832 8 = true := by decide +kernel
/-- Rows 268840 to 268847. -/
theorem rows069 : run test 268840 8 = true := by decide +kernel
/-- Rows 268848 to 268855. -/
theorem rows070 : run test 268848 8 = true := by decide +kernel
/-- Rows 268856 to 268863. -/
theorem rows071 : run test 268856 8 = true := by decide +kernel
/-- Rows 268864 to 268871. -/
theorem rows072 : run test 268864 8 = true := by decide +kernel
/-- Rows 268872 to 268879. -/
theorem rows073 : run test 268872 8 = true := by decide +kernel
/-- Rows 268880 to 268887. -/
theorem rows074 : run test 268880 8 = true := by decide +kernel
/-- Rows 268888 to 268895. -/
theorem rows075 : run test 268888 8 = true := by decide +kernel
/-- Rows 268896 to 268903. -/
theorem rows076 : run test 268896 8 = true := by decide +kernel
/-- Rows 268904 to 268911. -/
theorem rows077 : run test 268904 8 = true := by decide +kernel
/-- Rows 268912 to 268919. -/
theorem rows078 : run test 268912 8 = true := by decide +kernel
/-- Rows 268920 to 268927. -/
theorem rows079 : run test 268920 8 = true := by decide +kernel
/-- Rows 268928 to 268935. -/
theorem rows080 : run test 268928 8 = true := by decide +kernel
/-- Rows 268936 to 268943. -/
theorem rows081 : run test 268936 8 = true := by decide +kernel
/-- Rows 268944 to 268951. -/
theorem rows082 : run test 268944 8 = true := by decide +kernel
/-- Rows 268952 to 268959. -/
theorem rows083 : run test 268952 8 = true := by decide +kernel
/-- Rows 268960 to 268967. -/
theorem rows084 : run test 268960 8 = true := by decide +kernel
/-- Rows 268968 to 268975. -/
theorem rows085 : run test 268968 8 = true := by decide +kernel
/-- Rows 268976 to 268983. -/
theorem rows086 : run test 268976 8 = true := by decide +kernel
/-- Rows 268984 to 268991. -/
theorem rows087 : run test 268984 8 = true := by decide +kernel
/-- Rows 268992 to 268999. -/
theorem rows088 : run test 268992 8 = true := by decide +kernel
/-- Rows 269000 to 269007. -/
theorem rows089 : run test 269000 8 = true := by decide +kernel
/-- Rows 269008 to 269015. -/
theorem rows090 : run test 269008 8 = true := by decide +kernel
/-- Rows 269016 to 269023. -/
theorem rows091 : run test 269016 8 = true := by decide +kernel
/-- Rows 269024 to 269031. -/
theorem rows092 : run test 269024 8 = true := by decide +kernel
/-- Rows 269032 to 269039. -/
theorem rows093 : run test 269032 8 = true := by decide +kernel
/-- Rows 269040 to 269047. -/
theorem rows094 : run test 269040 8 = true := by decide +kernel
/-- Rows 269048 to 269055. -/
theorem rows095 : run test 269048 8 = true := by decide +kernel
/-- Rows 269056 to 269063. -/
theorem rows096 : run test 269056 8 = true := by decide +kernel
/-- Rows 269064 to 269071. -/
theorem rows097 : run test 269064 8 = true := by decide +kernel
/-- Rows 269072 to 269079. -/
theorem rows098 : run test 269072 8 = true := by decide +kernel
/-- Rows 269080 to 269087. -/
theorem rows099 : run test 269080 8 = true := by decide +kernel
/-- Rows 269088 to 269095. -/
theorem rows100 : run test 269088 8 = true := by decide +kernel
/-- Rows 269096 to 269103. -/
theorem rows101 : run test 269096 8 = true := by decide +kernel
/-- Rows 269104 to 269111. -/
theorem rows102 : run test 269104 8 = true := by decide +kernel
/-- Rows 269112 to 269119. -/
theorem rows103 : run test 269112 8 = true := by decide +kernel
/-- Rows 269120 to 269127. -/
theorem rows104 : run test 269120 8 = true := by decide +kernel
/-- Rows 269128 to 269135. -/
theorem rows105 : run test 269128 8 = true := by decide +kernel
/-- Rows 269136 to 269143. -/
theorem rows106 : run test 269136 8 = true := by decide +kernel
/-- Rows 269144 to 269151. -/
theorem rows107 : run test 269144 8 = true := by decide +kernel
/-- Rows 269152 to 269159. -/
theorem rows108 : run test 269152 8 = true := by decide +kernel
/-- Rows 269160 to 269167. -/
theorem rows109 : run test 269160 8 = true := by decide +kernel
/-- Rows 269168 to 269175. -/
theorem rows110 : run test 269168 8 = true := by decide +kernel
/-- Rows 269176 to 269183. -/
theorem rows111 : run test 269176 8 = true := by decide +kernel
/-- Rows 269184 to 269191. -/
theorem rows112 : run test 269184 8 = true := by decide +kernel
/-- Rows 269192 to 269199. -/
theorem rows113 : run test 269192 8 = true := by decide +kernel
/-- Rows 269200 to 269207. -/
theorem rows114 : run test 269200 8 = true := by decide +kernel
/-- Rows 269208 to 269215. -/
theorem rows115 : run test 269208 8 = true := by decide +kernel
/-- Rows 269216 to 269223. -/
theorem rows116 : run test 269216 8 = true := by decide +kernel
/-- Rows 269224 to 269231. -/
theorem rows117 : run test 269224 8 = true := by decide +kernel
/-- Rows 269232 to 269239. -/
theorem rows118 : run test 269232 8 = true := by decide +kernel
/-- Rows 269240 to 269247. -/
theorem rows119 : run test 269240 8 = true := by decide +kernel
/-- Rows 269248 to 269255. -/
theorem rows120 : run test 269248 8 = true := by decide +kernel
/-- Rows 269256 to 269263. -/
theorem rows121 : run test 269256 8 = true := by decide +kernel
/-- Rows 269264 to 269271. -/
theorem rows122 : run test 269264 8 = true := by decide +kernel
/-- Rows 269272 to 269279. -/
theorem rows123 : run test 269272 8 = true := by decide +kernel
/-- Rows 269280 to 269287. -/
theorem rows124 : run test 269280 8 = true := by decide +kernel
/-- Rows 269288 to 269295. -/
theorem rows125 : run test 269288 8 = true := by decide +kernel
/-- Rows 269296 to 269303. -/
theorem rows126 : run test 269296 8 = true := by decide +kernel
/-- Rows 269304 to 269311. -/
theorem rows127 : run test 269304 8 = true := by decide +kernel

/-- Rows 268288 to 268415 pass. -/
theorem upto0016 : Upto test 268288 128 :=
  Upto.nil (p := test) (a := 268288) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 268288 to 268543 pass. -/
theorem upto0032 : Upto test 268288 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 268288 to 268671 pass. -/
theorem upto0048 : Upto test 268288 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 268288 to 268799 pass. -/
theorem upto0064 : Upto test 268288 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 268288 to 268927 pass. -/
theorem upto0080 : Upto test 268288 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 268288 to 269055 pass. -/
theorem upto0096 : Upto test 268288 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 268288 to 269183 pass. -/
theorem upto0112 : Upto test 268288 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 268288 to 269311 pass. -/
theorem rows : Upto test 268288 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part262
