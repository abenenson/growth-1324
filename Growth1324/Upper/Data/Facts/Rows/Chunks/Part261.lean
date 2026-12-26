import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part164
import Growth1324.Upper.Data.Rows.Outputs.Part165

/-! Rows 267264 to 268287 of the row test, window 261 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part261` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part261
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[688,689,828,829,830,963,964,965,966,968,971,972,973,975,977,980,982,
    984,987,989,995,996,997,999,1001,1004,1006,1008,1011,1013,1019,1021,1023,1026,1028,1043,1044,1045,1046,1047],
    [261],[86,103,120,121,122,123,124,125,126,127,128,130,131],[9352,9355,9358,9359,9361,9362,9365,9366,9369,9372,
    9373,9375,9376,9379,9380,9382,9383,10904,10906,10907,10908,10909,10910,10911,10913,10914,10915,10916,10918,10920,
    10921,10922,10923,10924,10925,10930,10931,10932,10933,10934,10935,10936,10937,10938,10939,10940,10941,10942,10943,
    12304,12305,12306,12307,12308,12309,12318,12319,12320,12321,12322,12323,12332,12333,12334,12335,12336,12344,12345,
    12346,12347,12348,12349,12365,12366,12367,12368,12369,12377,12378,12379,12380,12381,12382,12383,12392,12393,12394,
    12395,12396,12404,12405,12406,12407,12408,12409,12425,12426,12427,12428,12429,12439,12440,12441,12442,12452,12453,
    12454,12455,12456,12470,12471,12472,12473,12474,12475,12484,12485,12486,12487,12488,12489,12517,12518,12519,12520,
    12521,12530,12531,12532,12533,12534,12545,12546,12547,12548,12557,12558,12559,12560,12561,12577,12578,12579,12580,
    12581,12588,12589,12590,12591,12592,12593,12594,12604,12605,12606,12607,12608,12623,12624,12625,12626,12627,12636,
    12637,12638,12639,12640,12641,12669,12670,12671,12672,12673,12682,12683,12684,12685,12686,12693,12694,12695,12696,
    12697,12698,12699,12715,12716,12717,12718,12719,12727,12728,12729,12730,12731,12732,12823,12824,12825,12826,12827,
    12828,12829,12830,12831,12832,12833,12834,12835,12836,12837,12838,12839,12840,12841,12842,12843,12844,12845,12846,
    12847,12848,12849,12850,12851,12852,12853,12854,12855,12856,12857,12858,12859,12860,12861,12862,12863,12864,12865,
    12866,12867,12868,12869,12870,12871,12872,12873,12874,12875,12876,12877,12878,12879,12880,12881,12882,12883,12884,
    12885,12886,12887,12888,12889,12890,12891,12892,12893,12894,12895,12896,12897,12898,12899,12900,12901,12902,12903,
    12904,12905,12906,12907,12908,12909,12910,12911],[86,103,120,121,122,123,124,125,126,127,128,130,131],[632,633,
    634,635,636,637,638,639,640,642,643,644,645,763,764,765,766,767,768,769,770,834,835,836,837,838,839,840,844,845,
    846,847,848,849],[40,41],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 989 (.fork 968 (.fork 830 (.fork 828 (.fork 689 (.fork 688 (.one 688 Edges.chunk00688)
    (.one 689 Edges.chunk00689)) (.one 828 Edges.chunk00828)) (.fork 829 (.one 829 Edges.chunk00829) (.one 830
    Edges.chunk00830))) (.fork 965 (.fork 964 (.fork 963 (.one 963 Edges.chunk00963) (.one 964 Edges.chunk00964))
    (.one 965 Edges.chunk00965)) (.fork 966 (.one 966 Edges.chunk00966) (.one 968 Edges.chunk00968)))) (.fork 977
    (.fork 973 (.fork 972 (.fork 971 (.one 971 Edges.chunk00971) (.one 972 Edges.chunk00972)) (.one 973
    Edges.chunk00973)) (.fork 975 (.one 975 Edges.chunk00975) (.one 977 Edges.chunk00977))) (.fork 984 (.fork 982
    (.fork 980 (.one 980 Edges.chunk00980) (.one 982 Edges.chunk00982)) (.one 984 Edges.chunk00984)) (.fork 987
    (.one 987 Edges.chunk00987) (.one 989 Edges.chunk00989))))) (.fork 1013 (.fork 1001 (.fork 997 (.fork 996
    (.fork 995 (.one 995 Edges.chunk00995) (.one 996 Edges.chunk00996)) (.one 997 Edges.chunk00997)) (.fork 999
    (.one 999 Edges.chunk00999) (.one 1001 Edges.chunk01001))) (.fork 1008 (.fork 1006 (.fork 1004 (.one 1004
    Edges.chunk01004) (.one 1006 Edges.chunk01006)) (.one 1008 Edges.chunk01008)) (.fork 1011 (.one 1011
    Edges.chunk01011) (.one 1013 Edges.chunk01013)))) (.fork 1028 (.fork 1023 (.fork 1021 (.fork 1019 (.one 1019
    Edges.chunk01019) (.one 1021 Edges.chunk01021)) (.one 1023 Edges.chunk01023)) (.fork 1026 (.one 1026
    Edges.chunk01026) (.one 1028 Edges.chunk01028))) (.fork 1045 (.fork 1044 (.fork 1043 (.one 1043 Edges.chunk01043)
    (.one 1044 Edges.chunk01044)) (.one 1045 Edges.chunk01045)) (.fork 1046 (.one 1046 Edges.chunk01046) (.one 1047
    Edges.chunk01047))))))
  gauge := ChunkTree.get (.one 261 Gauges.chunk00261)
  start := ChunkTree.get (.fork 124 (.fork 121 (.fork 103 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 103
    OutputStarts.chunk00103)) (.fork 120 (.one 120 OutputStarts.chunk00120) (.one 121 OutputStarts.chunk00121)))
    (.fork 123 (.fork 122 (.one 122 OutputStarts.chunk00122) (.one 123 OutputStarts.chunk00123)) (.one 124
    OutputStarts.chunk00124))) (.fork 127 (.fork 126 (.fork 125 (.one 125 OutputStarts.chunk00125) (.one 126
    OutputStarts.chunk00126)) (.one 127 OutputStarts.chunk00127)) (.fork 130 (.fork 128 (.one 128
    OutputStarts.chunk00128) (.one 130 OutputStarts.chunk00130)) (.one 131 OutputStarts.chunk00131))))
  out := ChunkTree.get (.fork 12579 (.fork 12349 (.fork 10930 (.fork 10904 (.fork 9369 (.fork 9361 (.fork 9358
    (.fork 9355 (.fork 9352 (.one 9352 Outputs.chunk09352) (.one 9355 Outputs.chunk09355)) (.one 9358
    Outputs.chunk09358)) (.fork 9359 (.one 9359 Outputs.chunk09359) (.one 9361 Outputs.chunk09361))) (.fork 9365
    (.fork 9362 (.one 9362 Outputs.chunk09362) (.one 9365 Outputs.chunk09365)) (.fork 9366 (.one 9366
    Outputs.chunk09366) (.one 9369 Outputs.chunk09369)))) (.fork 9379 (.fork 9375 (.fork 9373 (.fork 9372 (.one 9372
    Outputs.chunk09372) (.one 9373 Outputs.chunk09373)) (.one 9375 Outputs.chunk09375)) (.fork 9376 (.one 9376
    Outputs.chunk09376) (.one 9379 Outputs.chunk09379))) (.fork 9382 (.fork 9380 (.one 9380 Outputs.chunk09380)
    (.one 9382 Outputs.chunk09382)) (.fork 9383 (.one 9383 Outputs.chunk09383) (.one 10904 Outputs.chunk10904)))))
    (.fork 10915 (.fork 10910 (.fork 10908 (.fork 10907 (.fork 10906 (.one 10906 Outputs.chunk10906) (.one 10907
    Outputs.chunk10907)) (.one 10908 Outputs.chunk10908)) (.fork 10909 (.one 10909 Outputs.chunk10909) (.one 10910
    Outputs.chunk10910))) (.fork 10913 (.fork 10911 (.one 10911 Outputs.chunk10911) (.one 10913 Outputs.chunk10913))
    (.fork 10914 (.one 10914 Outputs.chunk10914) (.one 10915 Outputs.chunk10915)))) (.fork 10922 (.fork 10920
    (.fork 10918 (.fork 10916 (.one 10916 Outputs.chunk10916) (.one 10918 Outputs.chunk10918)) (.one 10920
    Outputs.chunk10920)) (.fork 10921 (.one 10921 Outputs.chunk10921) (.one 10922 Outputs.chunk10922))) (.fork 10924
    (.fork 10923 (.one 10923 Outputs.chunk10923) (.one 10924 Outputs.chunk10924)) (.fork 10925 (.one 10925
    Outputs.chunk10925) (.one 10930 Outputs.chunk10930)))))) (.fork 12308 (.fork 10939 (.fork 10935 (.fork 10933
    (.fork 10932 (.fork 10931 (.one 10931 Outputs.chunk10931) (.one 10932 Outputs.chunk10932)) (.one 10933
    Outputs.chunk10933)) (.fork 10934 (.one 10934 Outputs.chunk10934) (.one 10935 Outputs.chunk10935))) (.fork 10937
    (.fork 10936 (.one 10936 Outputs.chunk10936) (.one 10937 Outputs.chunk10937)) (.fork 10938 (.one 10938
    Outputs.chunk10938) (.one 10939 Outputs.chunk10939)))) (.fork 12304 (.fork 10942 (.fork 10941 (.fork 10940
    (.one 10940 Outputs.chunk10940) (.one 10941 Outputs.chunk10941)) (.one 10942 Outputs.chunk10942)) (.fork 10943
    (.one 10943 Outputs.chunk10943) (.one 12304 Outputs.chunk12304))) (.fork 12306 (.fork 12305 (.one 12305
    Outputs.chunk12305) (.one 12306 Outputs.chunk12306)) (.fork 12307 (.one 12307 Outputs.chunk12307) (.one 12308
    Outputs.chunk12308))))) (.fork 12333 (.fork 12321 (.fork 12319 (.fork 12318 (.fork 12309 (.one 12309
    Outputs.chunk12309) (.one 12318 Outputs.chunk12318)) (.one 12319 Outputs.chunk12319)) (.fork 12320 (.one 12320
    Outputs.chunk12320) (.one 12321 Outputs.chunk12321))) (.fork 12323 (.fork 12322 (.one 12322 Outputs.chunk12322)
    (.one 12323 Outputs.chunk12323)) (.fork 12332 (.one 12332 Outputs.chunk12332) (.one 12333 Outputs.chunk12333))))
    (.fork 12345 (.fork 12336 (.fork 12335 (.fork 12334 (.one 12334 Outputs.chunk12334) (.one 12335
    Outputs.chunk12335)) (.one 12336 Outputs.chunk12336)) (.fork 12344 (.one 12344 Outputs.chunk12344) (.one 12345
    Outputs.chunk12345))) (.fork 12347 (.fork 12346 (.one 12346 Outputs.chunk12346) (.one 12347 Outputs.chunk12347))
    (.fork 12348 (.one 12348 Outputs.chunk12348) (.one 12349 Outputs.chunk12349))))))) (.fork 12455 (.fork 12404
    (.fork 12380 (.fork 12369 (.fork 12367 (.fork 12366 (.fork 12365 (.one 12365 Outputs.chunk12365) (.one 12366
    Outputs.chunk12366)) (.one 12367 Outputs.chunk12367)) (.fork 12368 (.one 12368 Outputs.chunk12368) (.one 12369
    Outputs.chunk12369))) (.fork 12378 (.fork 12377 (.one 12377 Outputs.chunk12377) (.one 12378 Outputs.chunk12378))
    (.fork 12379 (.one 12379 Outputs.chunk12379) (.one 12380 Outputs.chunk12380)))) (.fork 12393 (.fork 12383
    (.fork 12382 (.fork 12381 (.one 12381 Outputs.chunk12381) (.one 12382 Outputs.chunk12382)) (.one 12383
    Outputs.chunk12383)) (.fork 12392 (.one 12392 Outputs.chunk12392) (.one 12393 Outputs.chunk12393))) (.fork 12395
    (.fork 12394 (.one 12394 Outputs.chunk12394) (.one 12395 Outputs.chunk12395)) (.fork 12396 (.one 12396
    Outputs.chunk12396) (.one 12404 Outputs.chunk12404))))) (.fork 12428 (.fork 12409 (.fork 12407 (.fork 12406
    (.fork 12405 (.one 12405 Outputs.chunk12405) (.one 12406 Outputs.chunk12406)) (.one 12407 Outputs.chunk12407))
    (.fork 12408 (.one 12408 Outputs.chunk12408) (.one 12409 Outputs.chunk12409))) (.fork 12426 (.fork 12425
    (.one 12425 Outputs.chunk12425) (.one 12426 Outputs.chunk12426)) (.fork 12427 (.one 12427 Outputs.chunk12427)
    (.one 12428 Outputs.chunk12428)))) (.fork 12442 (.fork 12440 (.fork 12439 (.fork 12429 (.one 12429
    Outputs.chunk12429) (.one 12439 Outputs.chunk12439)) (.one 12440 Outputs.chunk12440)) (.fork 12441 (.one 12441
    Outputs.chunk12441) (.one 12442 Outputs.chunk12442))) (.fork 12453 (.fork 12452 (.one 12452 Outputs.chunk12452)
    (.one 12453 Outputs.chunk12453)) (.fork 12454 (.one 12454 Outputs.chunk12454) (.one 12455
    Outputs.chunk12455)))))) (.fork 12521 (.fork 12485 (.fork 12473 (.fork 12471 (.fork 12470 (.fork 12456
    (.one 12456 Outputs.chunk12456) (.one 12470 Outputs.chunk12470)) (.one 12471 Outputs.chunk12471)) (.fork 12472
    (.one 12472 Outputs.chunk12472) (.one 12473 Outputs.chunk12473))) (.fork 12475 (.fork 12474 (.one 12474
    Outputs.chunk12474) (.one 12475 Outputs.chunk12475)) (.fork 12484 (.one 12484 Outputs.chunk12484) (.one 12485
    Outputs.chunk12485)))) (.fork 12517 (.fork 12488 (.fork 12487 (.fork 12486 (.one 12486 Outputs.chunk12486)
    (.one 12487 Outputs.chunk12487)) (.one 12488 Outputs.chunk12488)) (.fork 12489 (.one 12489 Outputs.chunk12489)
    (.one 12517 Outputs.chunk12517))) (.fork 12519 (.fork 12518 (.one 12518 Outputs.chunk12518) (.one 12519
    Outputs.chunk12519)) (.fork 12520 (.one 12520 Outputs.chunk12520) (.one 12521 Outputs.chunk12521)))))
    (.fork 12548 (.fork 12534 (.fork 12532 (.fork 12531 (.fork 12530 (.one 12530 Outputs.chunk12530) (.one 12531
    Outputs.chunk12531)) (.one 12532 Outputs.chunk12532)) (.fork 12533 (.one 12533 Outputs.chunk12533) (.one 12534
    Outputs.chunk12534))) (.fork 12546 (.fork 12545 (.one 12545 Outputs.chunk12545) (.one 12546 Outputs.chunk12546))
    (.fork 12547 (.one 12547 Outputs.chunk12547) (.one 12548 Outputs.chunk12548)))) (.fork 12560 (.fork 12558
    (.fork 12557 (.one 12557 Outputs.chunk12557) (.one 12558 Outputs.chunk12558)) (.fork 12559 (.one 12559
    Outputs.chunk12559) (.one 12560 Outputs.chunk12560))) (.fork 12577 (.fork 12561 (.one 12561 Outputs.chunk12561)
    (.one 12577 Outputs.chunk12577)) (.fork 12578 (.one 12578 Outputs.chunk12578) (.one 12579
    Outputs.chunk12579)))))))) (.fork 12840 (.fork 12693 (.fork 12626 (.fork 12594 (.fork 12590 (.fork 12588
    (.fork 12581 (.fork 12580 (.one 12580 Outputs.chunk12580) (.one 12581 Outputs.chunk12581)) (.one 12588
    Outputs.chunk12588)) (.fork 12589 (.one 12589 Outputs.chunk12589) (.one 12590 Outputs.chunk12590))) (.fork 12592
    (.fork 12591 (.one 12591 Outputs.chunk12591) (.one 12592 Outputs.chunk12592)) (.fork 12593 (.one 12593
    Outputs.chunk12593) (.one 12594 Outputs.chunk12594)))) (.fork 12608 (.fork 12606 (.fork 12605 (.fork 12604
    (.one 12604 Outputs.chunk12604) (.one 12605 Outputs.chunk12605)) (.one 12606 Outputs.chunk12606)) (.fork 12607
    (.one 12607 Outputs.chunk12607) (.one 12608 Outputs.chunk12608))) (.fork 12624 (.fork 12623 (.one 12623
    Outputs.chunk12623) (.one 12624 Outputs.chunk12624)) (.fork 12625 (.one 12625 Outputs.chunk12625) (.one 12626
    Outputs.chunk12626))))) (.fork 12670 (.fork 12639 (.fork 12637 (.fork 12636 (.fork 12627 (.one 12627
    Outputs.chunk12627) (.one 12636 Outputs.chunk12636)) (.one 12637 Outputs.chunk12637)) (.fork 12638 (.one 12638
    Outputs.chunk12638) (.one 12639 Outputs.chunk12639))) (.fork 12641 (.fork 12640 (.one 12640 Outputs.chunk12640)
    (.one 12641 Outputs.chunk12641)) (.fork 12669 (.one 12669 Outputs.chunk12669) (.one 12670 Outputs.chunk12670))))
    (.fork 12683 (.fork 12673 (.fork 12672 (.fork 12671 (.one 12671 Outputs.chunk12671) (.one 12672
    Outputs.chunk12672)) (.one 12673 Outputs.chunk12673)) (.fork 12682 (.one 12682 Outputs.chunk12682) (.one 12683
    Outputs.chunk12683))) (.fork 12685 (.fork 12684 (.one 12684 Outputs.chunk12684) (.one 12685 Outputs.chunk12685))
    (.fork 12686 (.one 12686 Outputs.chunk12686) (.one 12693 Outputs.chunk12693)))))) (.fork 12823 (.fork 12717
    (.fork 12698 (.fork 12696 (.fork 12695 (.fork 12694 (.one 12694 Outputs.chunk12694) (.one 12695
    Outputs.chunk12695)) (.one 12696 Outputs.chunk12696)) (.fork 12697 (.one 12697 Outputs.chunk12697) (.one 12698
    Outputs.chunk12698))) (.fork 12715 (.fork 12699 (.one 12699 Outputs.chunk12699) (.one 12715 Outputs.chunk12715))
    (.fork 12716 (.one 12716 Outputs.chunk12716) (.one 12717 Outputs.chunk12717)))) (.fork 12729 (.fork 12727
    (.fork 12719 (.fork 12718 (.one 12718 Outputs.chunk12718) (.one 12719 Outputs.chunk12719)) (.one 12727
    Outputs.chunk12727)) (.fork 12728 (.one 12728 Outputs.chunk12728) (.one 12729 Outputs.chunk12729))) (.fork 12731
    (.fork 12730 (.one 12730 Outputs.chunk12730) (.one 12731 Outputs.chunk12731)) (.fork 12732 (.one 12732
    Outputs.chunk12732) (.one 12823 Outputs.chunk12823))))) (.fork 12832 (.fork 12828 (.fork 12826 (.fork 12825
    (.fork 12824 (.one 12824 Outputs.chunk12824) (.one 12825 Outputs.chunk12825)) (.one 12826 Outputs.chunk12826))
    (.fork 12827 (.one 12827 Outputs.chunk12827) (.one 12828 Outputs.chunk12828))) (.fork 12830 (.fork 12829
    (.one 12829 Outputs.chunk12829) (.one 12830 Outputs.chunk12830)) (.fork 12831 (.one 12831 Outputs.chunk12831)
    (.one 12832 Outputs.chunk12832)))) (.fork 12836 (.fork 12834 (.fork 12833 (.one 12833 Outputs.chunk12833)
    (.one 12834 Outputs.chunk12834)) (.fork 12835 (.one 12835 Outputs.chunk12835) (.one 12836 Outputs.chunk12836)))
    (.fork 12838 (.fork 12837 (.one 12837 Outputs.chunk12837) (.one 12838 Outputs.chunk12838)) (.fork 12839
    (.one 12839 Outputs.chunk12839) (.one 12840 Outputs.chunk12840))))))) (.fork 12876 (.fork 12858 (.fork 12849
    (.fork 12845 (.fork 12843 (.fork 12842 (.fork 12841 (.one 12841 Outputs.chunk12841) (.one 12842
    Outputs.chunk12842)) (.one 12843 Outputs.chunk12843)) (.fork 12844 (.one 12844 Outputs.chunk12844) (.one 12845
    Outputs.chunk12845))) (.fork 12847 (.fork 12846 (.one 12846 Outputs.chunk12846) (.one 12847 Outputs.chunk12847))
    (.fork 12848 (.one 12848 Outputs.chunk12848) (.one 12849 Outputs.chunk12849)))) (.fork 12854 (.fork 12852
    (.fork 12851 (.fork 12850 (.one 12850 Outputs.chunk12850) (.one 12851 Outputs.chunk12851)) (.one 12852
    Outputs.chunk12852)) (.fork 12853 (.one 12853 Outputs.chunk12853) (.one 12854 Outputs.chunk12854))) (.fork 12856
    (.fork 12855 (.one 12855 Outputs.chunk12855) (.one 12856 Outputs.chunk12856)) (.fork 12857 (.one 12857
    Outputs.chunk12857) (.one 12858 Outputs.chunk12858))))) (.fork 12867 (.fork 12863 (.fork 12861 (.fork 12860
    (.fork 12859 (.one 12859 Outputs.chunk12859) (.one 12860 Outputs.chunk12860)) (.one 12861 Outputs.chunk12861))
    (.fork 12862 (.one 12862 Outputs.chunk12862) (.one 12863 Outputs.chunk12863))) (.fork 12865 (.fork 12864
    (.one 12864 Outputs.chunk12864) (.one 12865 Outputs.chunk12865)) (.fork 12866 (.one 12866 Outputs.chunk12866)
    (.one 12867 Outputs.chunk12867)))) (.fork 12872 (.fork 12870 (.fork 12869 (.fork 12868 (.one 12868
    Outputs.chunk12868) (.one 12869 Outputs.chunk12869)) (.one 12870 Outputs.chunk12870)) (.fork 12871 (.one 12871
    Outputs.chunk12871) (.one 12872 Outputs.chunk12872))) (.fork 12874 (.fork 12873 (.one 12873 Outputs.chunk12873)
    (.one 12874 Outputs.chunk12874)) (.fork 12875 (.one 12875 Outputs.chunk12875) (.one 12876
    Outputs.chunk12876)))))) (.fork 12894 (.fork 12885 (.fork 12881 (.fork 12879 (.fork 12878 (.fork 12877
    (.one 12877 Outputs.chunk12877) (.one 12878 Outputs.chunk12878)) (.one 12879 Outputs.chunk12879)) (.fork 12880
    (.one 12880 Outputs.chunk12880) (.one 12881 Outputs.chunk12881))) (.fork 12883 (.fork 12882 (.one 12882
    Outputs.chunk12882) (.one 12883 Outputs.chunk12883)) (.fork 12884 (.one 12884 Outputs.chunk12884) (.one 12885
    Outputs.chunk12885)))) (.fork 12890 (.fork 12888 (.fork 12887 (.fork 12886 (.one 12886 Outputs.chunk12886)
    (.one 12887 Outputs.chunk12887)) (.one 12888 Outputs.chunk12888)) (.fork 12889 (.one 12889 Outputs.chunk12889)
    (.one 12890 Outputs.chunk12890))) (.fork 12892 (.fork 12891 (.one 12891 Outputs.chunk12891) (.one 12892
    Outputs.chunk12892)) (.fork 12893 (.one 12893 Outputs.chunk12893) (.one 12894 Outputs.chunk12894)))))
    (.fork 12903 (.fork 12899 (.fork 12897 (.fork 12896 (.fork 12895 (.one 12895 Outputs.chunk12895) (.one 12896
    Outputs.chunk12896)) (.one 12897 Outputs.chunk12897)) (.fork 12898 (.one 12898 Outputs.chunk12898) (.one 12899
    Outputs.chunk12899))) (.fork 12901 (.fork 12900 (.one 12900 Outputs.chunk12900) (.one 12901 Outputs.chunk12901))
    (.fork 12902 (.one 12902 Outputs.chunk12902) (.one 12903 Outputs.chunk12903)))) (.fork 12907 (.fork 12905
    (.fork 12904 (.one 12904 Outputs.chunk12904) (.one 12905 Outputs.chunk12905)) (.fork 12906 (.one 12906
    Outputs.chunk12906) (.one 12907 Outputs.chunk12907))) (.fork 12909 (.fork 12908 (.one 12908 Outputs.chunk12908)
    (.one 12909 Outputs.chunk12909)) (.fork 12910 (.one 12910 Outputs.chunk12910) (.one 12911
    Outputs.chunk12911)))))))))
  cstart := ChunkTree.get (.fork 124 (.fork 121 (.fork 103 (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 103
    CopyStarts.chunk00103)) (.fork 120 (.one 120 CopyStarts.chunk00120) (.one 121 CopyStarts.chunk00121))) (.fork 123
    (.fork 122 (.one 122 CopyStarts.chunk00122) (.one 123 CopyStarts.chunk00123)) (.one 124 CopyStarts.chunk00124)))
    (.fork 127 (.fork 126 (.fork 125 (.one 125 CopyStarts.chunk00125) (.one 126 CopyStarts.chunk00126)) (.one 127
    CopyStarts.chunk00127)) (.fork 130 (.fork 128 (.one 128 CopyStarts.chunk00128) (.one 130 CopyStarts.chunk00130))
    (.one 131 CopyStarts.chunk00131))))
  copy := ChunkTree.get (.fork 766 (.fork 640 (.fork 636 (.fork 634 (.fork 633 (.fork 632 (.one 632
    Copies.chunk00632) (.one 633 Copies.chunk00633)) (.one 634 Copies.chunk00634)) (.fork 635 (.one 635
    Copies.chunk00635) (.one 636 Copies.chunk00636))) (.fork 638 (.fork 637 (.one 637 Copies.chunk00637) (.one 638
    Copies.chunk00638)) (.fork 639 (.one 639 Copies.chunk00639) (.one 640 Copies.chunk00640)))) (.fork 645 (.fork 643
    (.fork 642 (.one 642 Copies.chunk00642) (.one 643 Copies.chunk00643)) (.fork 644 (.one 644 Copies.chunk00644)
    (.one 645 Copies.chunk00645))) (.fork 764 (.fork 763 (.one 763 Copies.chunk00763) (.one 764 Copies.chunk00764))
    (.fork 765 (.one 765 Copies.chunk00765) (.one 766 Copies.chunk00766))))) (.fork 838 (.fork 834 (.fork 769
    (.fork 768 (.fork 767 (.one 767 Copies.chunk00767) (.one 768 Copies.chunk00768)) (.one 769 Copies.chunk00769))
    (.fork 770 (.one 770 Copies.chunk00770) (.one 834 Copies.chunk00834))) (.fork 836 (.fork 835 (.one 835
    Copies.chunk00835) (.one 836 Copies.chunk00836)) (.fork 837 (.one 837 Copies.chunk00837) (.one 838
    Copies.chunk00838)))) (.fork 845 (.fork 840 (.fork 839 (.one 839 Copies.chunk00839) (.one 840 Copies.chunk00840))
    (.fork 844 (.one 844 Copies.chunk00844) (.one 845 Copies.chunk00845))) (.fork 847 (.fork 846 (.one 846
    Copies.chunk00846) (.one 847 Copies.chunk00847)) (.fork 848 (.one 848 Copies.chunk00848) (.one 849
    Copies.chunk00849))))))
  label := ChunkTree.get (.fork 40 (.one 40 Labels.chunk00040) (.one 41 Labels.chunk00041))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 267264 to 267271. -/
theorem rows000 : run test 267264 8 = true := by decide +kernel
/-- Rows 267272 to 267279. -/
theorem rows001 : run test 267272 8 = true := by decide +kernel
/-- Rows 267280 to 267287. -/
theorem rows002 : run test 267280 8 = true := by decide +kernel
/-- Rows 267288 to 267295. -/
theorem rows003 : run test 267288 8 = true := by decide +kernel
/-- Rows 267296 to 267303. -/
theorem rows004 : run test 267296 8 = true := by decide +kernel
/-- Rows 267304 to 267311. -/
theorem rows005 : run test 267304 8 = true := by decide +kernel
/-- Rows 267312 to 267319. -/
theorem rows006 : run test 267312 8 = true := by decide +kernel
/-- Rows 267320 to 267327. -/
theorem rows007 : run test 267320 8 = true := by decide +kernel
/-- Rows 267328 to 267335. -/
theorem rows008 : run test 267328 8 = true := by decide +kernel
/-- Rows 267336 to 267343. -/
theorem rows009 : run test 267336 8 = true := by decide +kernel
/-- Rows 267344 to 267351. -/
theorem rows010 : run test 267344 8 = true := by decide +kernel
/-- Rows 267352 to 267359. -/
theorem rows011 : run test 267352 8 = true := by decide +kernel
/-- Rows 267360 to 267367. -/
theorem rows012 : run test 267360 8 = true := by decide +kernel
/-- Rows 267368 to 267375. -/
theorem rows013 : run test 267368 8 = true := by decide +kernel
/-- Rows 267376 to 267383. -/
theorem rows014 : run test 267376 8 = true := by decide +kernel
/-- Rows 267384 to 267391. -/
theorem rows015 : run test 267384 8 = true := by decide +kernel
/-- Rows 267392 to 267399. -/
theorem rows016 : run test 267392 8 = true := by decide +kernel
/-- Rows 267400 to 267407. -/
theorem rows017 : run test 267400 8 = true := by decide +kernel
/-- Rows 267408 to 267415. -/
theorem rows018 : run test 267408 8 = true := by decide +kernel
/-- Rows 267416 to 267423. -/
theorem rows019 : run test 267416 8 = true := by decide +kernel
/-- Rows 267424 to 267431. -/
theorem rows020 : run test 267424 8 = true := by decide +kernel
/-- Rows 267432 to 267439. -/
theorem rows021 : run test 267432 8 = true := by decide +kernel
/-- Rows 267440 to 267447. -/
theorem rows022 : run test 267440 8 = true := by decide +kernel
/-- Rows 267448 to 267455. -/
theorem rows023 : run test 267448 8 = true := by decide +kernel
/-- Rows 267456 to 267463. -/
theorem rows024 : run test 267456 8 = true := by decide +kernel
/-- Rows 267464 to 267471. -/
theorem rows025 : run test 267464 8 = true := by decide +kernel
/-- Rows 267472 to 267479. -/
theorem rows026 : run test 267472 8 = true := by decide +kernel
/-- Rows 267480 to 267487. -/
theorem rows027 : run test 267480 8 = true := by decide +kernel
/-- Rows 267488 to 267495. -/
theorem rows028 : run test 267488 8 = true := by decide +kernel
/-- Rows 267496 to 267503. -/
theorem rows029 : run test 267496 8 = true := by decide +kernel
/-- Rows 267504 to 267511. -/
theorem rows030 : run test 267504 8 = true := by decide +kernel
/-- Rows 267512 to 267519. -/
theorem rows031 : run test 267512 8 = true := by decide +kernel
/-- Rows 267520 to 267527. -/
theorem rows032 : run test 267520 8 = true := by decide +kernel
/-- Rows 267528 to 267535. -/
theorem rows033 : run test 267528 8 = true := by decide +kernel
/-- Rows 267536 to 267543. -/
theorem rows034 : run test 267536 8 = true := by decide +kernel
/-- Rows 267544 to 267551. -/
theorem rows035 : run test 267544 8 = true := by decide +kernel
/-- Rows 267552 to 267559. -/
theorem rows036 : run test 267552 8 = true := by decide +kernel
/-- Rows 267560 to 267567. -/
theorem rows037 : run test 267560 8 = true := by decide +kernel
/-- Rows 267568 to 267575. -/
theorem rows038 : run test 267568 8 = true := by decide +kernel
/-- Rows 267576 to 267583. -/
theorem rows039 : run test 267576 8 = true := by decide +kernel
/-- Rows 267584 to 267591. -/
theorem rows040 : run test 267584 8 = true := by decide +kernel
/-- Rows 267592 to 267599. -/
theorem rows041 : run test 267592 8 = true := by decide +kernel
/-- Rows 267600 to 267607. -/
theorem rows042 : run test 267600 8 = true := by decide +kernel
/-- Rows 267608 to 267615. -/
theorem rows043 : run test 267608 8 = true := by decide +kernel
/-- Rows 267616 to 267623. -/
theorem rows044 : run test 267616 8 = true := by decide +kernel
/-- Rows 267624 to 267631. -/
theorem rows045 : run test 267624 8 = true := by decide +kernel
/-- Rows 267632 to 267639. -/
theorem rows046 : run test 267632 8 = true := by decide +kernel
/-- Rows 267640 to 267647. -/
theorem rows047 : run test 267640 8 = true := by decide +kernel
/-- Rows 267648 to 267655. -/
theorem rows048 : run test 267648 8 = true := by decide +kernel
/-- Rows 267656 to 267663. -/
theorem rows049 : run test 267656 8 = true := by decide +kernel
/-- Rows 267664 to 267671. -/
theorem rows050 : run test 267664 8 = true := by decide +kernel
/-- Rows 267672 to 267679. -/
theorem rows051 : run test 267672 8 = true := by decide +kernel
/-- Rows 267680 to 267687. -/
theorem rows052 : run test 267680 8 = true := by decide +kernel
/-- Rows 267688 to 267695. -/
theorem rows053 : run test 267688 8 = true := by decide +kernel
/-- Rows 267696 to 267703. -/
theorem rows054 : run test 267696 8 = true := by decide +kernel
/-- Rows 267704 to 267711. -/
theorem rows055 : run test 267704 8 = true := by decide +kernel
/-- Rows 267712 to 267719. -/
theorem rows056 : run test 267712 8 = true := by decide +kernel
/-- Rows 267720 to 267727. -/
theorem rows057 : run test 267720 8 = true := by decide +kernel
/-- Rows 267728 to 267735. -/
theorem rows058 : run test 267728 8 = true := by decide +kernel
/-- Rows 267736 to 267743. -/
theorem rows059 : run test 267736 8 = true := by decide +kernel
/-- Rows 267744 to 267751. -/
theorem rows060 : run test 267744 8 = true := by decide +kernel
/-- Rows 267752 to 267759. -/
theorem rows061 : run test 267752 8 = true := by decide +kernel
/-- Rows 267760 to 267767. -/
theorem rows062 : run test 267760 8 = true := by decide +kernel
/-- Rows 267768 to 267775. -/
theorem rows063 : run test 267768 8 = true := by decide +kernel
/-- Rows 267776 to 267783. -/
theorem rows064 : run test 267776 8 = true := by decide +kernel
/-- Rows 267784 to 267791. -/
theorem rows065 : run test 267784 8 = true := by decide +kernel
/-- Rows 267792 to 267799. -/
theorem rows066 : run test 267792 8 = true := by decide +kernel
/-- Rows 267800 to 267807. -/
theorem rows067 : run test 267800 8 = true := by decide +kernel
/-- Rows 267808 to 267815. -/
theorem rows068 : run test 267808 8 = true := by decide +kernel
/-- Rows 267816 to 267823. -/
theorem rows069 : run test 267816 8 = true := by decide +kernel
/-- Rows 267824 to 267831. -/
theorem rows070 : run test 267824 8 = true := by decide +kernel
/-- Rows 267832 to 267839. -/
theorem rows071 : run test 267832 8 = true := by decide +kernel
/-- Rows 267840 to 267847. -/
theorem rows072 : run test 267840 8 = true := by decide +kernel
/-- Rows 267848 to 267855. -/
theorem rows073 : run test 267848 8 = true := by decide +kernel
/-- Rows 267856 to 267863. -/
theorem rows074 : run test 267856 8 = true := by decide +kernel
/-- Rows 267864 to 267871. -/
theorem rows075 : run test 267864 8 = true := by decide +kernel
/-- Rows 267872 to 267879. -/
theorem rows076 : run test 267872 8 = true := by decide +kernel
/-- Rows 267880 to 267887. -/
theorem rows077 : run test 267880 8 = true := by decide +kernel
/-- Rows 267888 to 267895. -/
theorem rows078 : run test 267888 8 = true := by decide +kernel
/-- Rows 267896 to 267903. -/
theorem rows079 : run test 267896 8 = true := by decide +kernel
/-- Rows 267904 to 267911. -/
theorem rows080 : run test 267904 8 = true := by decide +kernel
/-- Rows 267912 to 267919. -/
theorem rows081 : run test 267912 8 = true := by decide +kernel
/-- Rows 267920 to 267927. -/
theorem rows082 : run test 267920 8 = true := by decide +kernel
/-- Rows 267928 to 267935. -/
theorem rows083 : run test 267928 8 = true := by decide +kernel
/-- Rows 267936 to 267943. -/
theorem rows084 : run test 267936 8 = true := by decide +kernel
/-- Rows 267944 to 267951. -/
theorem rows085 : run test 267944 8 = true := by decide +kernel
/-- Rows 267952 to 267959. -/
theorem rows086 : run test 267952 8 = true := by decide +kernel
/-- Rows 267960 to 267967. -/
theorem rows087 : run test 267960 8 = true := by decide +kernel
/-- Rows 267968 to 267975. -/
theorem rows088 : run test 267968 8 = true := by decide +kernel
/-- Rows 267976 to 267983. -/
theorem rows089 : run test 267976 8 = true := by decide +kernel
/-- Rows 267984 to 267991. -/
theorem rows090 : run test 267984 8 = true := by decide +kernel
/-- Rows 267992 to 267999. -/
theorem rows091 : run test 267992 8 = true := by decide +kernel
/-- Rows 268000 to 268007. -/
theorem rows092 : run test 268000 8 = true := by decide +kernel
/-- Rows 268008 to 268015. -/
theorem rows093 : run test 268008 8 = true := by decide +kernel
/-- Rows 268016 to 268023. -/
theorem rows094 : run test 268016 8 = true := by decide +kernel
/-- Rows 268024 to 268031. -/
theorem rows095 : run test 268024 8 = true := by decide +kernel
/-- Rows 268032 to 268039. -/
theorem rows096 : run test 268032 8 = true := by decide +kernel
/-- Rows 268040 to 268047. -/
theorem rows097 : run test 268040 8 = true := by decide +kernel
/-- Rows 268048 to 268055. -/
theorem rows098 : run test 268048 8 = true := by decide +kernel
/-- Rows 268056 to 268063. -/
theorem rows099 : run test 268056 8 = true := by decide +kernel
/-- Rows 268064 to 268071. -/
theorem rows100 : run test 268064 8 = true := by decide +kernel
/-- Rows 268072 to 268079. -/
theorem rows101 : run test 268072 8 = true := by decide +kernel
/-- Rows 268080 to 268087. -/
theorem rows102 : run test 268080 8 = true := by decide +kernel
/-- Rows 268088 to 268095. -/
theorem rows103 : run test 268088 8 = true := by decide +kernel
/-- Rows 268096 to 268103. -/
theorem rows104 : run test 268096 8 = true := by decide +kernel
/-- Rows 268104 to 268111. -/
theorem rows105 : run test 268104 8 = true := by decide +kernel
/-- Rows 268112 to 268119. -/
theorem rows106 : run test 268112 8 = true := by decide +kernel
/-- Rows 268120 to 268127. -/
theorem rows107 : run test 268120 8 = true := by decide +kernel
/-- Rows 268128 to 268135. -/
theorem rows108 : run test 268128 8 = true := by decide +kernel
/-- Rows 268136 to 268143. -/
theorem rows109 : run test 268136 8 = true := by decide +kernel
/-- Rows 268144 to 268151. -/
theorem rows110 : run test 268144 8 = true := by decide +kernel
/-- Rows 268152 to 268159. -/
theorem rows111 : run test 268152 8 = true := by decide +kernel
/-- Rows 268160 to 268167. -/
theorem rows112 : run test 268160 8 = true := by decide +kernel
/-- Rows 268168 to 268175. -/
theorem rows113 : run test 268168 8 = true := by decide +kernel
/-- Rows 268176 to 268183. -/
theorem rows114 : run test 268176 8 = true := by decide +kernel
/-- Rows 268184 to 268191. -/
theorem rows115 : run test 268184 8 = true := by decide +kernel
/-- Rows 268192 to 268199. -/
theorem rows116 : run test 268192 8 = true := by decide +kernel
/-- Rows 268200 to 268207. -/
theorem rows117 : run test 268200 8 = true := by decide +kernel
/-- Rows 268208 to 268215. -/
theorem rows118 : run test 268208 8 = true := by decide +kernel
/-- Rows 268216 to 268223. -/
theorem rows119 : run test 268216 8 = true := by decide +kernel
/-- Rows 268224 to 268231. -/
theorem rows120 : run test 268224 8 = true := by decide +kernel
/-- Rows 268232 to 268239. -/
theorem rows121 : run test 268232 8 = true := by decide +kernel
/-- Rows 268240 to 268247. -/
theorem rows122 : run test 268240 8 = true := by decide +kernel
/-- Rows 268248 to 268255. -/
theorem rows123 : run test 268248 8 = true := by decide +kernel
/-- Rows 268256 to 268263. -/
theorem rows124 : run test 268256 8 = true := by decide +kernel
/-- Rows 268264 to 268271. -/
theorem rows125 : run test 268264 8 = true := by decide +kernel
/-- Rows 268272 to 268279. -/
theorem rows126 : run test 268272 8 = true := by decide +kernel
/-- Rows 268280 to 268287. -/
theorem rows127 : run test 268280 8 = true := by decide +kernel

/-- Rows 267264 to 267391 pass. -/
theorem upto0016 : Upto test 267264 128 :=
  Upto.nil (p := test) (a := 267264) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 267264 to 267519 pass. -/
theorem upto0032 : Upto test 267264 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 267264 to 267647 pass. -/
theorem upto0048 : Upto test 267264 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 267264 to 267775 pass. -/
theorem upto0064 : Upto test 267264 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 267264 to 267903 pass. -/
theorem upto0080 : Upto test 267264 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 267264 to 268031 pass. -/
theorem upto0096 : Upto test 267264 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 267264 to 268159 pass. -/
theorem upto0112 : Upto test 267264 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 267264 to 268287 pass. -/
theorem rows : Upto test 267264 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part261
