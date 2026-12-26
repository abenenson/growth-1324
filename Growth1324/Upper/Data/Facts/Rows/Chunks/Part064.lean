import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part038

/-! Rows 65536 to 66559 of the row test, window 64 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part064` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part064
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,
    68,255,256,257,258,259],[64],[2,3,4,8,31,32],[567,568,569,571,572,573,574,575,576,577,578,579,580,581,589,596,603,
    610,617,625,632,633,634,635,636,637,638,639,640,641,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,
    658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,
    686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,708,715,722,729,736,743,750,751,752,754,755,756,757,
    758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,776,777,778,779,780,781,782,783,784,785,786,
    787,788,789,790,791,799,806,813,820,827,834,841,842,843,844,845,846,854,861,868,875,882,889,896,897,898,906,913,
    920,927,935,942,949,956,963,971,978,985,992,999,1006,1013,1021,1028,1035,1042,1049,1056,1063,1071,1078,1085,1092,
    1099,1100,1101,1102,1103,1104,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1121,1122,
    1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,
    1145,1146,1147,1148,1150,1151,1152,1153,1154,1155,1156,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,
    1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,
    1191,1193,1194,1195,1196,1197,1198,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,
    1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,
    1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,2181,2182,2183,2184,
    2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,2196,2197,2198,2199,2200,2973,2974,2975,2976,2977,2978,
    2979,2980,2981,2982,2983,2984,2985,2986,2987,2988,2989],[2,3,4,8,32],[175,176,177,178,179,180,181,182,183,184,237,
    238,239,240],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 31 (.fork 24 (.fork 20 (.fork 18 (.fork 17 (.one 17 Edges.chunk00017) (.one 18
    Edges.chunk00018)) (.fork 19 (.one 19 Edges.chunk00019) (.one 20 Edges.chunk00020))) (.fork 22 (.fork 21 (.one 21
    Edges.chunk00021) (.one 22 Edges.chunk00022)) (.fork 23 (.one 23 Edges.chunk00023) (.one 24 Edges.chunk00024))))
    (.fork 28 (.fork 26 (.fork 25 (.one 25 Edges.chunk00025) (.one 26 Edges.chunk00026)) (.fork 27 (.one 27
    Edges.chunk00027) (.one 28 Edges.chunk00028))) (.fork 30 (.fork 29 (.one 29 Edges.chunk00029) (.one 30
    Edges.chunk00030)) (.one 31 Edges.chunk00031)))) (.fork 38 (.fork 35 (.fork 33 (.fork 32 (.one 32
    Edges.chunk00032) (.one 33 Edges.chunk00033)) (.fork 34 (.one 34 Edges.chunk00034) (.one 35 Edges.chunk00035)))
    (.fork 37 (.fork 36 (.one 36 Edges.chunk00036) (.one 37 Edges.chunk00037)) (.one 38 Edges.chunk00038)))
    (.fork 256 (.fork 68 (.fork 39 (.one 39 Edges.chunk00039) (.one 68 Edges.chunk00068)) (.fork 255 (.one 255
    Edges.chunk00255) (.one 256 Edges.chunk00256))) (.fork 258 (.fork 257 (.one 257 Edges.chunk00257) (.one 258
    Edges.chunk00258)) (.one 259 Edges.chunk00259)))))
  gauge := ChunkTree.get (.one 64 Gauges.chunk00064)
  start := ChunkTree.get (.fork 4 (.fork 3 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 3
    OutputStarts.chunk00003)) (.one 4 OutputStarts.chunk00004)) (.fork 31 (.fork 8 (.one 8 OutputStarts.chunk00008)
    (.one 31 OutputStarts.chunk00031)) (.one 32 OutputStarts.chunk00032)))
  out := ChunkTree.get (.fork 1101 (.fork 736 (.fork 659 (.fork 635 (.fork 579 (.fork 573 (.fork 569 (.fork 568
    (.fork 567 (.one 567 Outputs.chunk00567) (.one 568 Outputs.chunk00568)) (.one 569 Outputs.chunk00569)) (.fork 572
    (.fork 571 (.one 571 Outputs.chunk00571) (.one 572 Outputs.chunk00572)) (.one 573 Outputs.chunk00573)))
    (.fork 576 (.fork 575 (.fork 574 (.one 574 Outputs.chunk00574) (.one 575 Outputs.chunk00575)) (.one 576
    Outputs.chunk00576)) (.fork 578 (.fork 577 (.one 577 Outputs.chunk00577) (.one 578 Outputs.chunk00578)) (.one 579
    Outputs.chunk00579)))) (.fork 610 (.fork 589 (.fork 581 (.fork 580 (.one 580 Outputs.chunk00580) (.one 581
    Outputs.chunk00581)) (.one 589 Outputs.chunk00589)) (.fork 603 (.fork 596 (.one 596 Outputs.chunk00596) (.one 603
    Outputs.chunk00603)) (.one 610 Outputs.chunk00610))) (.fork 632 (.fork 625 (.fork 617 (.one 617
    Outputs.chunk00617) (.one 625 Outputs.chunk00625)) (.one 632 Outputs.chunk00632)) (.fork 634 (.fork 633 (.one 633
    Outputs.chunk00633) (.one 634 Outputs.chunk00634)) (.one 635 Outputs.chunk00635))))) (.fork 648 (.fork 641
    (.fork 638 (.fork 637 (.fork 636 (.one 636 Outputs.chunk00636) (.one 637 Outputs.chunk00637)) (.one 638
    Outputs.chunk00638)) (.fork 640 (.fork 639 (.one 639 Outputs.chunk00639) (.one 640 Outputs.chunk00640)) (.one 641
    Outputs.chunk00641))) (.fork 645 (.fork 644 (.fork 643 (.one 643 Outputs.chunk00643) (.one 644
    Outputs.chunk00644)) (.one 645 Outputs.chunk00645)) (.fork 647 (.fork 646 (.one 646 Outputs.chunk00646) (.one 647
    Outputs.chunk00647)) (.one 648 Outputs.chunk00648)))) (.fork 654 (.fork 651 (.fork 650 (.fork 649 (.one 649
    Outputs.chunk00649) (.one 650 Outputs.chunk00650)) (.one 651 Outputs.chunk00651)) (.fork 653 (.fork 652 (.one 652
    Outputs.chunk00652) (.one 653 Outputs.chunk00653)) (.one 654 Outputs.chunk00654))) (.fork 657 (.fork 656
    (.fork 655 (.one 655 Outputs.chunk00655) (.one 656 Outputs.chunk00656)) (.one 657 Outputs.chunk00657)) (.fork 658
    (.one 658 Outputs.chunk00658) (.one 659 Outputs.chunk00659)))))) (.fork 682 (.fork 671 (.fork 665 (.fork 662
    (.fork 661 (.fork 660 (.one 660 Outputs.chunk00660) (.one 661 Outputs.chunk00661)) (.one 662 Outputs.chunk00662))
    (.fork 664 (.fork 663 (.one 663 Outputs.chunk00663) (.one 664 Outputs.chunk00664)) (.one 665
    Outputs.chunk00665))) (.fork 668 (.fork 667 (.fork 666 (.one 666 Outputs.chunk00666) (.one 667
    Outputs.chunk00667)) (.one 668 Outputs.chunk00668)) (.fork 670 (.fork 669 (.one 669 Outputs.chunk00669) (.one 670
    Outputs.chunk00670)) (.one 671 Outputs.chunk00671)))) (.fork 677 (.fork 674 (.fork 673 (.fork 672 (.one 672
    Outputs.chunk00672) (.one 673 Outputs.chunk00673)) (.one 674 Outputs.chunk00674)) (.fork 676 (.fork 675 (.one 675
    Outputs.chunk00675) (.one 676 Outputs.chunk00676)) (.one 677 Outputs.chunk00677))) (.fork 680 (.fork 679
    (.fork 678 (.one 678 Outputs.chunk00678) (.one 679 Outputs.chunk00679)) (.one 680 Outputs.chunk00680)) (.fork 681
    (.one 681 Outputs.chunk00681) (.one 682 Outputs.chunk00682))))) (.fork 694 (.fork 688 (.fork 685 (.fork 684
    (.fork 683 (.one 683 Outputs.chunk00683) (.one 684 Outputs.chunk00684)) (.one 685 Outputs.chunk00685)) (.fork 687
    (.fork 686 (.one 686 Outputs.chunk00686) (.one 687 Outputs.chunk00687)) (.one 688 Outputs.chunk00688)))
    (.fork 691 (.fork 690 (.fork 689 (.one 689 Outputs.chunk00689) (.one 690 Outputs.chunk00690)) (.one 691
    Outputs.chunk00691)) (.fork 693 (.fork 692 (.one 692 Outputs.chunk00692) (.one 693 Outputs.chunk00693)) (.one 694
    Outputs.chunk00694)))) (.fork 700 (.fork 697 (.fork 696 (.fork 695 (.one 695 Outputs.chunk00695) (.one 696
    Outputs.chunk00696)) (.one 697 Outputs.chunk00697)) (.fork 699 (.fork 698 (.one 698 Outputs.chunk00698) (.one 699
    Outputs.chunk00699)) (.one 700 Outputs.chunk00700))) (.fork 722 (.fork 715 (.fork 708 (.one 708
    Outputs.chunk00708) (.one 715 Outputs.chunk00715)) (.one 722 Outputs.chunk00722)) (.fork 729 (.one 729
    Outputs.chunk00729) (.one 736 Outputs.chunk00736))))))) (.fork 827 (.fork 772 (.fork 761 (.fork 755 (.fork 751
    (.fork 750 (.fork 743 (.one 743 Outputs.chunk00743) (.one 750 Outputs.chunk00750)) (.one 751 Outputs.chunk00751))
    (.fork 754 (.fork 752 (.one 752 Outputs.chunk00752) (.one 754 Outputs.chunk00754)) (.one 755
    Outputs.chunk00755))) (.fork 758 (.fork 757 (.fork 756 (.one 756 Outputs.chunk00756) (.one 757
    Outputs.chunk00757)) (.one 758 Outputs.chunk00758)) (.fork 760 (.fork 759 (.one 759 Outputs.chunk00759) (.one 760
    Outputs.chunk00760)) (.one 761 Outputs.chunk00761)))) (.fork 767 (.fork 764 (.fork 763 (.fork 762 (.one 762
    Outputs.chunk00762) (.one 763 Outputs.chunk00763)) (.one 764 Outputs.chunk00764)) (.fork 766 (.fork 765 (.one 765
    Outputs.chunk00765) (.one 766 Outputs.chunk00766)) (.one 767 Outputs.chunk00767))) (.fork 770 (.fork 769
    (.fork 768 (.one 768 Outputs.chunk00768) (.one 769 Outputs.chunk00769)) (.one 770 Outputs.chunk00770)) (.fork 771
    (.one 771 Outputs.chunk00771) (.one 772 Outputs.chunk00772))))) (.fork 785 (.fork 779 (.fork 776 (.fork 774
    (.fork 773 (.one 773 Outputs.chunk00773) (.one 774 Outputs.chunk00774)) (.one 776 Outputs.chunk00776)) (.fork 778
    (.fork 777 (.one 777 Outputs.chunk00777) (.one 778 Outputs.chunk00778)) (.one 779 Outputs.chunk00779)))
    (.fork 782 (.fork 781 (.fork 780 (.one 780 Outputs.chunk00780) (.one 781 Outputs.chunk00781)) (.one 782
    Outputs.chunk00782)) (.fork 784 (.fork 783 (.one 783 Outputs.chunk00783) (.one 784 Outputs.chunk00784)) (.one 785
    Outputs.chunk00785)))) (.fork 791 (.fork 788 (.fork 787 (.fork 786 (.one 786 Outputs.chunk00786) (.one 787
    Outputs.chunk00787)) (.one 788 Outputs.chunk00788)) (.fork 790 (.fork 789 (.one 789 Outputs.chunk00789) (.one 790
    Outputs.chunk00790)) (.one 791 Outputs.chunk00791))) (.fork 813 (.fork 806 (.fork 799 (.one 799
    Outputs.chunk00799) (.one 806 Outputs.chunk00806)) (.one 813 Outputs.chunk00813)) (.fork 820 (.one 820
    Outputs.chunk00820) (.one 827 Outputs.chunk00827)))))) (.fork 949 (.fork 882 (.fork 845 (.fork 842 (.fork 841
    (.fork 834 (.one 834 Outputs.chunk00834) (.one 841 Outputs.chunk00841)) (.one 842 Outputs.chunk00842)) (.fork 844
    (.fork 843 (.one 843 Outputs.chunk00843) (.one 844 Outputs.chunk00844)) (.one 845 Outputs.chunk00845)))
    (.fork 861 (.fork 854 (.fork 846 (.one 846 Outputs.chunk00846) (.one 854 Outputs.chunk00854)) (.one 861
    Outputs.chunk00861)) (.fork 875 (.fork 868 (.one 868 Outputs.chunk00868) (.one 875 Outputs.chunk00875)) (.one 882
    Outputs.chunk00882)))) (.fork 913 (.fork 897 (.fork 896 (.fork 889 (.one 889 Outputs.chunk00889) (.one 896
    Outputs.chunk00896)) (.one 897 Outputs.chunk00897)) (.fork 906 (.fork 898 (.one 898 Outputs.chunk00898) (.one 906
    Outputs.chunk00906)) (.one 913 Outputs.chunk00913))) (.fork 935 (.fork 927 (.fork 920 (.one 920
    Outputs.chunk00920) (.one 927 Outputs.chunk00927)) (.one 935 Outputs.chunk00935)) (.fork 942 (.one 942
    Outputs.chunk00942) (.one 949 Outputs.chunk00949))))) (.fork 1035 (.fork 992 (.fork 971 (.fork 963 (.fork 956
    (.one 956 Outputs.chunk00956) (.one 963 Outputs.chunk00963)) (.one 971 Outputs.chunk00971)) (.fork 985 (.fork 978
    (.one 978 Outputs.chunk00978) (.one 985 Outputs.chunk00985)) (.one 992 Outputs.chunk00992))) (.fork 1013
    (.fork 1006 (.fork 999 (.one 999 Outputs.chunk00999) (.one 1006 Outputs.chunk01006)) (.one 1013
    Outputs.chunk01013)) (.fork 1028 (.fork 1021 (.one 1021 Outputs.chunk01021) (.one 1028 Outputs.chunk01028))
    (.one 1035 Outputs.chunk01035)))) (.fork 1078 (.fork 1056 (.fork 1049 (.fork 1042 (.one 1042 Outputs.chunk01042)
    (.one 1049 Outputs.chunk01049)) (.one 1056 Outputs.chunk01056)) (.fork 1071 (.fork 1063 (.one 1063
    Outputs.chunk01063) (.one 1071 Outputs.chunk01071)) (.one 1078 Outputs.chunk01078))) (.fork 1099 (.fork 1092
    (.fork 1085 (.one 1085 Outputs.chunk01085) (.one 1092 Outputs.chunk01092)) (.one 1099 Outputs.chunk01099))
    (.fork 1100 (.one 1100 Outputs.chunk01100) (.one 1101 Outputs.chunk01101)))))))) (.fork 1198 (.fork 1150
    (.fork 1126 (.fork 1114 (.fork 1108 (.fork 1104 (.fork 1103 (.fork 1102 (.one 1102 Outputs.chunk01102) (.one 1103
    Outputs.chunk01103)) (.one 1104 Outputs.chunk01104)) (.fork 1107 (.fork 1106 (.one 1106 Outputs.chunk01106)
    (.one 1107 Outputs.chunk01107)) (.one 1108 Outputs.chunk01108))) (.fork 1111 (.fork 1110 (.fork 1109 (.one 1109
    Outputs.chunk01109) (.one 1110 Outputs.chunk01110)) (.one 1111 Outputs.chunk01111)) (.fork 1113 (.fork 1112
    (.one 1112 Outputs.chunk01112) (.one 1113 Outputs.chunk01113)) (.one 1114 Outputs.chunk01114)))) (.fork 1121
    (.fork 1117 (.fork 1116 (.fork 1115 (.one 1115 Outputs.chunk01115) (.one 1116 Outputs.chunk01116)) (.one 1117
    Outputs.chunk01117)) (.fork 1119 (.fork 1118 (.one 1118 Outputs.chunk01118) (.one 1119 Outputs.chunk01119))
    (.one 1121 Outputs.chunk01121))) (.fork 1124 (.fork 1123 (.fork 1122 (.one 1122 Outputs.chunk01122) (.one 1123
    Outputs.chunk01123)) (.one 1124 Outputs.chunk01124)) (.fork 1125 (.one 1125 Outputs.chunk01125) (.one 1126
    Outputs.chunk01126))))) (.fork 1138 (.fork 1132 (.fork 1129 (.fork 1128 (.fork 1127 (.one 1127
    Outputs.chunk01127) (.one 1128 Outputs.chunk01128)) (.one 1129 Outputs.chunk01129)) (.fork 1131 (.fork 1130
    (.one 1130 Outputs.chunk01130) (.one 1131 Outputs.chunk01131)) (.one 1132 Outputs.chunk01132))) (.fork 1135
    (.fork 1134 (.fork 1133 (.one 1133 Outputs.chunk01133) (.one 1134 Outputs.chunk01134)) (.one 1135
    Outputs.chunk01135)) (.fork 1137 (.fork 1136 (.one 1136 Outputs.chunk01136) (.one 1137 Outputs.chunk01137))
    (.one 1138 Outputs.chunk01138)))) (.fork 1144 (.fork 1141 (.fork 1140 (.fork 1139 (.one 1139 Outputs.chunk01139)
    (.one 1140 Outputs.chunk01140)) (.one 1141 Outputs.chunk01141)) (.fork 1143 (.fork 1142 (.one 1142
    Outputs.chunk01142) (.one 1143 Outputs.chunk01143)) (.one 1144 Outputs.chunk01144))) (.fork 1147 (.fork 1146
    (.fork 1145 (.one 1145 Outputs.chunk01145) (.one 1146 Outputs.chunk01146)) (.one 1147 Outputs.chunk01147))
    (.fork 1148 (.one 1148 Outputs.chunk01148) (.one 1150 Outputs.chunk01150)))))) (.fork 1174 (.fork 1163
    (.fork 1156 (.fork 1153 (.fork 1152 (.fork 1151 (.one 1151 Outputs.chunk01151) (.one 1152 Outputs.chunk01152))
    (.one 1153 Outputs.chunk01153)) (.fork 1155 (.fork 1154 (.one 1154 Outputs.chunk01154) (.one 1155
    Outputs.chunk01155)) (.one 1156 Outputs.chunk01156))) (.fork 1160 (.fork 1159 (.fork 1158 (.one 1158
    Outputs.chunk01158) (.one 1159 Outputs.chunk01159)) (.one 1160 Outputs.chunk01160)) (.fork 1162 (.fork 1161
    (.one 1161 Outputs.chunk01161) (.one 1162 Outputs.chunk01162)) (.one 1163 Outputs.chunk01163)))) (.fork 1169
    (.fork 1166 (.fork 1165 (.fork 1164 (.one 1164 Outputs.chunk01164) (.one 1165 Outputs.chunk01165)) (.one 1166
    Outputs.chunk01166)) (.fork 1168 (.fork 1167 (.one 1167 Outputs.chunk01167) (.one 1168 Outputs.chunk01168))
    (.one 1169 Outputs.chunk01169))) (.fork 1172 (.fork 1171 (.fork 1170 (.one 1170 Outputs.chunk01170) (.one 1171
    Outputs.chunk01171)) (.one 1172 Outputs.chunk01172)) (.fork 1173 (.one 1173 Outputs.chunk01173) (.one 1174
    Outputs.chunk01174))))) (.fork 1186 (.fork 1180 (.fork 1177 (.fork 1176 (.fork 1175 (.one 1175
    Outputs.chunk01175) (.one 1176 Outputs.chunk01176)) (.one 1177 Outputs.chunk01177)) (.fork 1179 (.fork 1178
    (.one 1178 Outputs.chunk01178) (.one 1179 Outputs.chunk01179)) (.one 1180 Outputs.chunk01180))) (.fork 1183
    (.fork 1182 (.fork 1181 (.one 1181 Outputs.chunk01181) (.one 1182 Outputs.chunk01182)) (.one 1183
    Outputs.chunk01183)) (.fork 1185 (.fork 1184 (.one 1184 Outputs.chunk01184) (.one 1185 Outputs.chunk01185))
    (.one 1186 Outputs.chunk01186)))) (.fork 1193 (.fork 1189 (.fork 1188 (.fork 1187 (.one 1187 Outputs.chunk01187)
    (.one 1188 Outputs.chunk01188)) (.one 1189 Outputs.chunk01189)) (.fork 1191 (.fork 1190 (.one 1190
    Outputs.chunk01190) (.one 1191 Outputs.chunk01191)) (.one 1193 Outputs.chunk01193))) (.fork 1196 (.fork 1195
    (.fork 1194 (.one 1194 Outputs.chunk01194) (.one 1195 Outputs.chunk01195)) (.one 1196 Outputs.chunk01196))
    (.fork 1197 (.one 1197 Outputs.chunk01197) (.one 1198 Outputs.chunk01198))))))) (.fork 1246 (.fork 1223
    (.fork 1212 (.fork 1206 (.fork 1203 (.fork 1202 (.fork 1201 (.one 1201 Outputs.chunk01201) (.one 1202
    Outputs.chunk01202)) (.one 1203 Outputs.chunk01203)) (.fork 1205 (.fork 1204 (.one 1204 Outputs.chunk01204)
    (.one 1205 Outputs.chunk01205)) (.one 1206 Outputs.chunk01206))) (.fork 1209 (.fork 1208 (.fork 1207 (.one 1207
    Outputs.chunk01207) (.one 1208 Outputs.chunk01208)) (.one 1209 Outputs.chunk01209)) (.fork 1211 (.fork 1210
    (.one 1210 Outputs.chunk01210) (.one 1211 Outputs.chunk01211)) (.one 1212 Outputs.chunk01212)))) (.fork 1218
    (.fork 1215 (.fork 1214 (.fork 1213 (.one 1213 Outputs.chunk01213) (.one 1214 Outputs.chunk01214)) (.one 1215
    Outputs.chunk01215)) (.fork 1217 (.fork 1216 (.one 1216 Outputs.chunk01216) (.one 1217 Outputs.chunk01217))
    (.one 1218 Outputs.chunk01218))) (.fork 1221 (.fork 1220 (.fork 1219 (.one 1219 Outputs.chunk01219) (.one 1220
    Outputs.chunk01220)) (.one 1221 Outputs.chunk01221)) (.fork 1222 (.one 1222 Outputs.chunk01222) (.one 1223
    Outputs.chunk01223))))) (.fork 1235 (.fork 1229 (.fork 1226 (.fork 1225 (.fork 1224 (.one 1224
    Outputs.chunk01224) (.one 1225 Outputs.chunk01225)) (.one 1226 Outputs.chunk01226)) (.fork 1228 (.fork 1227
    (.one 1227 Outputs.chunk01227) (.one 1228 Outputs.chunk01228)) (.one 1229 Outputs.chunk01229))) (.fork 1232
    (.fork 1231 (.fork 1230 (.one 1230 Outputs.chunk01230) (.one 1231 Outputs.chunk01231)) (.one 1232
    Outputs.chunk01232)) (.fork 1234 (.fork 1233 (.one 1233 Outputs.chunk01233) (.one 1234 Outputs.chunk01234))
    (.one 1235 Outputs.chunk01235)))) (.fork 1241 (.fork 1238 (.fork 1237 (.fork 1236 (.one 1236 Outputs.chunk01236)
    (.one 1237 Outputs.chunk01237)) (.one 1238 Outputs.chunk01238)) (.fork 1240 (.fork 1239 (.one 1239
    Outputs.chunk01239) (.one 1240 Outputs.chunk01240)) (.one 1241 Outputs.chunk01241))) (.fork 1244 (.fork 1243
    (.fork 1242 (.one 1242 Outputs.chunk01242) (.one 1243 Outputs.chunk01243)) (.one 1244 Outputs.chunk01244))
    (.fork 1245 (.one 1245 Outputs.chunk01245) (.one 1246 Outputs.chunk01246)))))) (.fork 2194 (.fork 2183
    (.fork 1252 (.fork 1249 (.fork 1248 (.fork 1247 (.one 1247 Outputs.chunk01247) (.one 1248 Outputs.chunk01248))
    (.one 1249 Outputs.chunk01249)) (.fork 1251 (.fork 1250 (.one 1250 Outputs.chunk01250) (.one 1251
    Outputs.chunk01251)) (.one 1252 Outputs.chunk01252))) (.fork 1255 (.fork 1254 (.fork 1253 (.one 1253
    Outputs.chunk01253) (.one 1254 Outputs.chunk01254)) (.one 1255 Outputs.chunk01255)) (.fork 2182 (.fork 2181
    (.one 2181 Outputs.chunk02181) (.one 2182 Outputs.chunk02182)) (.one 2183 Outputs.chunk02183)))) (.fork 2189
    (.fork 2186 (.fork 2185 (.fork 2184 (.one 2184 Outputs.chunk02184) (.one 2185 Outputs.chunk02185)) (.one 2186
    Outputs.chunk02186)) (.fork 2188 (.fork 2187 (.one 2187 Outputs.chunk02187) (.one 2188 Outputs.chunk02188))
    (.one 2189 Outputs.chunk02189))) (.fork 2192 (.fork 2191 (.fork 2190 (.one 2190 Outputs.chunk02190) (.one 2191
    Outputs.chunk02191)) (.one 2192 Outputs.chunk02192)) (.fork 2193 (.one 2193 Outputs.chunk02193) (.one 2194
    Outputs.chunk02194))))) (.fork 2978 (.fork 2200 (.fork 2197 (.fork 2196 (.fork 2195 (.one 2195
    Outputs.chunk02195) (.one 2196 Outputs.chunk02196)) (.one 2197 Outputs.chunk02197)) (.fork 2199 (.fork 2198
    (.one 2198 Outputs.chunk02198) (.one 2199 Outputs.chunk02199)) (.one 2200 Outputs.chunk02200))) (.fork 2975
    (.fork 2974 (.fork 2973 (.one 2973 Outputs.chunk02973) (.one 2974 Outputs.chunk02974)) (.one 2975
    Outputs.chunk02975)) (.fork 2977 (.fork 2976 (.one 2976 Outputs.chunk02976) (.one 2977 Outputs.chunk02977))
    (.one 2978 Outputs.chunk02978)))) (.fork 2984 (.fork 2981 (.fork 2980 (.fork 2979 (.one 2979 Outputs.chunk02979)
    (.one 2980 Outputs.chunk02980)) (.one 2981 Outputs.chunk02981)) (.fork 2983 (.fork 2982 (.one 2982
    Outputs.chunk02982) (.one 2983 Outputs.chunk02983)) (.one 2984 Outputs.chunk02984))) (.fork 2987 (.fork 2986
    (.fork 2985 (.one 2985 Outputs.chunk02985) (.one 2986 Outputs.chunk02986)) (.one 2987 Outputs.chunk02987))
    (.fork 2988 (.one 2988 Outputs.chunk02988) (.one 2989 Outputs.chunk02989)))))))))
  cstart := ChunkTree.get (.fork 4 (.fork 3 (.fork 2 (.one 2 CopyStarts.chunk00002) (.one 3 CopyStarts.chunk00003))
    (.one 4 CopyStarts.chunk00004)) (.fork 8 (.one 8 CopyStarts.chunk00008) (.one 32 CopyStarts.chunk00032)))
  copy := ChunkTree.get (.fork 181 (.fork 178 (.fork 176 (.fork 175 (.one 175 Copies.chunk00175) (.one 176
    Copies.chunk00176)) (.fork 177 (.one 177 Copies.chunk00177) (.one 178 Copies.chunk00178))) (.fork 180 (.fork 179
    (.one 179 Copies.chunk00179) (.one 180 Copies.chunk00180)) (.one 181 Copies.chunk00181))) (.fork 237 (.fork 183
    (.fork 182 (.one 182 Copies.chunk00182) (.one 183 Copies.chunk00183)) (.fork 184 (.one 184 Copies.chunk00184)
    (.one 237 Copies.chunk00237))) (.fork 239 (.fork 238 (.one 238 Copies.chunk00238) (.one 239 Copies.chunk00239))
    (.one 240 Copies.chunk00240))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 65536 to 65543. -/
theorem rows000 : run test 65536 8 = true := by decide +kernel
/-- Rows 65544 to 65551. -/
theorem rows001 : run test 65544 8 = true := by decide +kernel
/-- Rows 65552 to 65559. -/
theorem rows002 : run test 65552 8 = true := by decide +kernel
/-- Rows 65560 to 65567. -/
theorem rows003 : run test 65560 8 = true := by decide +kernel
/-- Rows 65568 to 65575. -/
theorem rows004 : run test 65568 8 = true := by decide +kernel
/-- Rows 65576 to 65583. -/
theorem rows005 : run test 65576 8 = true := by decide +kernel
/-- Rows 65584 to 65591. -/
theorem rows006 : run test 65584 8 = true := by decide +kernel
/-- Rows 65592 to 65599. -/
theorem rows007 : run test 65592 8 = true := by decide +kernel
/-- Rows 65600 to 65607. -/
theorem rows008 : run test 65600 8 = true := by decide +kernel
/-- Rows 65608 to 65615. -/
theorem rows009 : run test 65608 8 = true := by decide +kernel
/-- Rows 65616 to 65623. -/
theorem rows010 : run test 65616 8 = true := by decide +kernel
/-- Rows 65624 to 65631. -/
theorem rows011 : run test 65624 8 = true := by decide +kernel
/-- Rows 65632 to 65639. -/
theorem rows012 : run test 65632 8 = true := by decide +kernel
/-- Rows 65640 to 65647. -/
theorem rows013 : run test 65640 8 = true := by decide +kernel
/-- Rows 65648 to 65655. -/
theorem rows014 : run test 65648 8 = true := by decide +kernel
/-- Rows 65656 to 65663. -/
theorem rows015 : run test 65656 8 = true := by decide +kernel
/-- Rows 65664 to 65671. -/
theorem rows016 : run test 65664 8 = true := by decide +kernel
/-- Rows 65672 to 65679. -/
theorem rows017 : run test 65672 8 = true := by decide +kernel
/-- Rows 65680 to 65687. -/
theorem rows018 : run test 65680 8 = true := by decide +kernel
/-- Rows 65688 to 65695. -/
theorem rows019 : run test 65688 8 = true := by decide +kernel
/-- Rows 65696 to 65703. -/
theorem rows020 : run test 65696 8 = true := by decide +kernel
/-- Rows 65704 to 65711. -/
theorem rows021 : run test 65704 8 = true := by decide +kernel
/-- Rows 65712 to 65719. -/
theorem rows022 : run test 65712 8 = true := by decide +kernel
/-- Rows 65720 to 65727. -/
theorem rows023 : run test 65720 8 = true := by decide +kernel
/-- Rows 65728 to 65735. -/
theorem rows024 : run test 65728 8 = true := by decide +kernel
/-- Rows 65736 to 65743. -/
theorem rows025 : run test 65736 8 = true := by decide +kernel
/-- Rows 65744 to 65751. -/
theorem rows026 : run test 65744 8 = true := by decide +kernel
/-- Rows 65752 to 65759. -/
theorem rows027 : run test 65752 8 = true := by decide +kernel
/-- Rows 65760 to 65767. -/
theorem rows028 : run test 65760 8 = true := by decide +kernel
/-- Rows 65768 to 65775. -/
theorem rows029 : run test 65768 8 = true := by decide +kernel
/-- Rows 65776 to 65783. -/
theorem rows030 : run test 65776 8 = true := by decide +kernel
/-- Rows 65784 to 65791. -/
theorem rows031 : run test 65784 8 = true := by decide +kernel
/-- Rows 65792 to 65799. -/
theorem rows032 : run test 65792 8 = true := by decide +kernel
/-- Rows 65800 to 65807. -/
theorem rows033 : run test 65800 8 = true := by decide +kernel
/-- Rows 65808 to 65815. -/
theorem rows034 : run test 65808 8 = true := by decide +kernel
/-- Rows 65816 to 65823. -/
theorem rows035 : run test 65816 8 = true := by decide +kernel
/-- Rows 65824 to 65831. -/
theorem rows036 : run test 65824 8 = true := by decide +kernel
/-- Rows 65832 to 65839. -/
theorem rows037 : run test 65832 8 = true := by decide +kernel
/-- Rows 65840 to 65847. -/
theorem rows038 : run test 65840 8 = true := by decide +kernel
/-- Rows 65848 to 65855. -/
theorem rows039 : run test 65848 8 = true := by decide +kernel
/-- Rows 65856 to 65863. -/
theorem rows040 : run test 65856 8 = true := by decide +kernel
/-- Rows 65864 to 65871. -/
theorem rows041 : run test 65864 8 = true := by decide +kernel
/-- Rows 65872 to 65879. -/
theorem rows042 : run test 65872 8 = true := by decide +kernel
/-- Rows 65880 to 65887. -/
theorem rows043 : run test 65880 8 = true := by decide +kernel
/-- Rows 65888 to 65895. -/
theorem rows044 : run test 65888 8 = true := by decide +kernel
/-- Rows 65896 to 65903. -/
theorem rows045 : run test 65896 8 = true := by decide +kernel
/-- Rows 65904 to 65911. -/
theorem rows046 : run test 65904 8 = true := by decide +kernel
/-- Rows 65912 to 65919. -/
theorem rows047 : run test 65912 8 = true := by decide +kernel
/-- Rows 65920 to 65927. -/
theorem rows048 : run test 65920 8 = true := by decide +kernel
/-- Rows 65928 to 65935. -/
theorem rows049 : run test 65928 8 = true := by decide +kernel
/-- Rows 65936 to 65943. -/
theorem rows050 : run test 65936 8 = true := by decide +kernel
/-- Rows 65944 to 65951. -/
theorem rows051 : run test 65944 8 = true := by decide +kernel
/-- Rows 65952 to 65959. -/
theorem rows052 : run test 65952 8 = true := by decide +kernel
/-- Rows 65960 to 65967. -/
theorem rows053 : run test 65960 8 = true := by decide +kernel
/-- Rows 65968 to 65975. -/
theorem rows054 : run test 65968 8 = true := by decide +kernel
/-- Rows 65976 to 65983. -/
theorem rows055 : run test 65976 8 = true := by decide +kernel
/-- Rows 65984 to 65991. -/
theorem rows056 : run test 65984 8 = true := by decide +kernel
/-- Rows 65992 to 65999. -/
theorem rows057 : run test 65992 8 = true := by decide +kernel
/-- Rows 66000 to 66007. -/
theorem rows058 : run test 66000 8 = true := by decide +kernel
/-- Rows 66008 to 66015. -/
theorem rows059 : run test 66008 8 = true := by decide +kernel
/-- Rows 66016 to 66023. -/
theorem rows060 : run test 66016 8 = true := by decide +kernel
/-- Rows 66024 to 66031. -/
theorem rows061 : run test 66024 8 = true := by decide +kernel
/-- Rows 66032 to 66039. -/
theorem rows062 : run test 66032 8 = true := by decide +kernel
/-- Rows 66040 to 66047. -/
theorem rows063 : run test 66040 8 = true := by decide +kernel
/-- Rows 66048 to 66055. -/
theorem rows064 : run test 66048 8 = true := by decide +kernel
/-- Rows 66056 to 66063. -/
theorem rows065 : run test 66056 8 = true := by decide +kernel
/-- Rows 66064 to 66071. -/
theorem rows066 : run test 66064 8 = true := by decide +kernel
/-- Rows 66072 to 66079. -/
theorem rows067 : run test 66072 8 = true := by decide +kernel
/-- Rows 66080 to 66087. -/
theorem rows068 : run test 66080 8 = true := by decide +kernel
/-- Rows 66088 to 66095. -/
theorem rows069 : run test 66088 8 = true := by decide +kernel
/-- Rows 66096 to 66103. -/
theorem rows070 : run test 66096 8 = true := by decide +kernel
/-- Rows 66104 to 66111. -/
theorem rows071 : run test 66104 8 = true := by decide +kernel
/-- Rows 66112 to 66119. -/
theorem rows072 : run test 66112 8 = true := by decide +kernel
/-- Rows 66120 to 66127. -/
theorem rows073 : run test 66120 8 = true := by decide +kernel
/-- Rows 66128 to 66135. -/
theorem rows074 : run test 66128 8 = true := by decide +kernel
/-- Rows 66136 to 66143. -/
theorem rows075 : run test 66136 8 = true := by decide +kernel
/-- Rows 66144 to 66151. -/
theorem rows076 : run test 66144 8 = true := by decide +kernel
/-- Rows 66152 to 66159. -/
theorem rows077 : run test 66152 8 = true := by decide +kernel
/-- Rows 66160 to 66167. -/
theorem rows078 : run test 66160 8 = true := by decide +kernel
/-- Rows 66168 to 66175. -/
theorem rows079 : run test 66168 8 = true := by decide +kernel
/-- Rows 66176 to 66183. -/
theorem rows080 : run test 66176 8 = true := by decide +kernel
/-- Rows 66184 to 66191. -/
theorem rows081 : run test 66184 8 = true := by decide +kernel
/-- Rows 66192 to 66199. -/
theorem rows082 : run test 66192 8 = true := by decide +kernel
/-- Rows 66200 to 66207. -/
theorem rows083 : run test 66200 8 = true := by decide +kernel
/-- Rows 66208 to 66215. -/
theorem rows084 : run test 66208 8 = true := by decide +kernel
/-- Rows 66216 to 66223. -/
theorem rows085 : run test 66216 8 = true := by decide +kernel
/-- Rows 66224 to 66231. -/
theorem rows086 : run test 66224 8 = true := by decide +kernel
/-- Rows 66232 to 66239. -/
theorem rows087 : run test 66232 8 = true := by decide +kernel
/-- Rows 66240 to 66247. -/
theorem rows088 : run test 66240 8 = true := by decide +kernel
/-- Rows 66248 to 66255. -/
theorem rows089 : run test 66248 8 = true := by decide +kernel
/-- Rows 66256 to 66263. -/
theorem rows090 : run test 66256 8 = true := by decide +kernel
/-- Rows 66264 to 66271. -/
theorem rows091 : run test 66264 8 = true := by decide +kernel
/-- Rows 66272 to 66279. -/
theorem rows092 : run test 66272 8 = true := by decide +kernel
/-- Rows 66280 to 66287. -/
theorem rows093 : run test 66280 8 = true := by decide +kernel
/-- Rows 66288 to 66295. -/
theorem rows094 : run test 66288 8 = true := by decide +kernel
/-- Rows 66296 to 66303. -/
theorem rows095 : run test 66296 8 = true := by decide +kernel
/-- Rows 66304 to 66311. -/
theorem rows096 : run test 66304 8 = true := by decide +kernel
/-- Rows 66312 to 66319. -/
theorem rows097 : run test 66312 8 = true := by decide +kernel
/-- Rows 66320 to 66327. -/
theorem rows098 : run test 66320 8 = true := by decide +kernel
/-- Rows 66328 to 66335. -/
theorem rows099 : run test 66328 8 = true := by decide +kernel
/-- Rows 66336 to 66343. -/
theorem rows100 : run test 66336 8 = true := by decide +kernel
/-- Rows 66344 to 66351. -/
theorem rows101 : run test 66344 8 = true := by decide +kernel
/-- Rows 66352 to 66359. -/
theorem rows102 : run test 66352 8 = true := by decide +kernel
/-- Rows 66360 to 66367. -/
theorem rows103 : run test 66360 8 = true := by decide +kernel
/-- Rows 66368 to 66375. -/
theorem rows104 : run test 66368 8 = true := by decide +kernel
/-- Rows 66376 to 66383. -/
theorem rows105 : run test 66376 8 = true := by decide +kernel
/-- Rows 66384 to 66391. -/
theorem rows106 : run test 66384 8 = true := by decide +kernel
/-- Rows 66392 to 66399. -/
theorem rows107 : run test 66392 8 = true := by decide +kernel
/-- Rows 66400 to 66407. -/
theorem rows108 : run test 66400 8 = true := by decide +kernel
/-- Rows 66408 to 66415. -/
theorem rows109 : run test 66408 8 = true := by decide +kernel
/-- Rows 66416 to 66423. -/
theorem rows110 : run test 66416 8 = true := by decide +kernel
/-- Rows 66424 to 66431. -/
theorem rows111 : run test 66424 8 = true := by decide +kernel
/-- Rows 66432 to 66439. -/
theorem rows112 : run test 66432 8 = true := by decide +kernel
/-- Rows 66440 to 66447. -/
theorem rows113 : run test 66440 8 = true := by decide +kernel
/-- Rows 66448 to 66455. -/
theorem rows114 : run test 66448 8 = true := by decide +kernel
/-- Rows 66456 to 66463. -/
theorem rows115 : run test 66456 8 = true := by decide +kernel
/-- Rows 66464 to 66471. -/
theorem rows116 : run test 66464 8 = true := by decide +kernel
/-- Rows 66472 to 66479. -/
theorem rows117 : run test 66472 8 = true := by decide +kernel
/-- Rows 66480 to 66487. -/
theorem rows118 : run test 66480 8 = true := by decide +kernel
/-- Rows 66488 to 66495. -/
theorem rows119 : run test 66488 8 = true := by decide +kernel
/-- Rows 66496 to 66503. -/
theorem rows120 : run test 66496 8 = true := by decide +kernel
/-- Rows 66504 to 66511. -/
theorem rows121 : run test 66504 8 = true := by decide +kernel
/-- Rows 66512 to 66519. -/
theorem rows122 : run test 66512 8 = true := by decide +kernel
/-- Rows 66520 to 66527. -/
theorem rows123 : run test 66520 8 = true := by decide +kernel
/-- Rows 66528 to 66535. -/
theorem rows124 : run test 66528 8 = true := by decide +kernel
/-- Rows 66536 to 66543. -/
theorem rows125 : run test 66536 8 = true := by decide +kernel
/-- Rows 66544 to 66551. -/
theorem rows126 : run test 66544 8 = true := by decide +kernel
/-- Rows 66552 to 66559. -/
theorem rows127 : run test 66552 8 = true := by decide +kernel

/-- Rows 65536 to 65663 pass. -/
theorem upto0016 : Upto test 65536 128 :=
  Upto.nil (p := test) (a := 65536) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 65536 to 65791 pass. -/
theorem upto0032 : Upto test 65536 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 65536 to 65919 pass. -/
theorem upto0048 : Upto test 65536 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 65536 to 66047 pass. -/
theorem upto0064 : Upto test 65536 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 65536 to 66175 pass. -/
theorem upto0080 : Upto test 65536 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 65536 to 66303 pass. -/
theorem upto0096 : Upto test 65536 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 65536 to 66431 pass. -/
theorem upto0112 : Upto test 65536 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 65536 to 66559 pass. -/
theorem rows : Upto test 65536 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part064
