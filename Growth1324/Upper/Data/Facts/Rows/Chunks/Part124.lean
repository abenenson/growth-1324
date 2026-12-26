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
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part090
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092

/-! Rows 126976 to 127999 of the row test, window 124 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part124` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part124
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[306,313,314,410,414,415,478,479,480,481,482,483,484,495,496,497,498,
    499],[124],[38,39,51,59,60,61,62],[3461,3462,3463,3464,3465,3466,3602,3603,3607,3612,3613,3616,3620,3621,3625,
    5643,5644,5645,5646,5647,5648,5695,5698,5699,5702,5705,5706,5708,5709,5712,6851,6852,6853,6854,6856,6857,6858,
    6859,6860,6861,6862,6863,6864,6865,6866,6867,6868,6869,6870,6871,6872,6873,6874,6875,6876,6877,6878,6879,6880,
    6881,6882,6883,6884,6885,6886,6887,6888,6889,6890,6891,6892,6893,6894,6895,6896,6897,6898,6899,6900,6901,6902,
    6903,6904,6905,6906,6907,6908,6909,6910,6911,6912,6914,6915,6916,6917,6918,6919,6920,6921,6922,6923,6924,6925,
    6926,6927,6928,6929,6930,6931,6932,6933,6934,6935,6936,6937,6938,6939,6940,6941,6942,6943,6944,6945,6946,6947,
    6948,6949,6950,6951,6952,6953,6954,6955,6956,6957,6958,6959,6960,6961,6962,6963,6964,6965,6966,6967,6968,6969,
    6970,6971,6972,6973,6974,6975,6976,6977,6978,6979,6980,6981,6982,6983,6984,6985,6986,6987,6988,6989,6990,6991,
    6992,6993,6994,6995,6996,6997,6998,6999,7000,7001,7002,7003,7004,7005,7006,7007,7008,7009,7010,7011,7012,7013,
    7014,7015,7016,7017,7018,7019,7020,7065,7066,7067,7068,7069,7070,7071,7072,7073,7074,7075,7076,7077,7078,7079,
    7080,7081,7082,7083,7084,7085,7086,7087,7088,7089,7090,7091,7092,7093,7094,7095,7096,7097,7098,7099,7100,7101,
    7102,7103,7104,7105,7106,7107,7108,7109,7110,7111,7112,7113,7114,7115,7116,7117,7118,7119,7120,7121,7122,7123,
    7124,7125,7126,7127,7128,7129,7130,7131,7132,7133,7134,7135,7136,7137,7138,7139,7140,7141,7142,7143,7144,7145,
    7146,7147,7148,7149,7150,7151,7152,7153,7154,7155,7156,7157,7158,7159,7160,7161,7162,7163,7164,7165,7166,7167,
    7168,7169,7170,7171,7172,7173,7174,7175,7176,7177,7178,7179],[39,51,59,60,61,62],[332,335,337,338,339,340,342,343,
    344,481,482,483,484,485,486,553,554,555,556,557,558,559,560,561,562,563],[16],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 480 (.fork 414 (.fork 314 (.fork 313 (.fork 306 (.one 306 Edges.chunk00306) (.one 313
    Edges.chunk00313)) (.one 314 Edges.chunk00314)) (.fork 410 (.one 410 Edges.chunk00410) (.one 414
    Edges.chunk00414))) (.fork 478 (.fork 415 (.one 415 Edges.chunk00415) (.one 478 Edges.chunk00478)) (.fork 479
    (.one 479 Edges.chunk00479) (.one 480 Edges.chunk00480)))) (.fork 495 (.fork 483 (.fork 482 (.fork 481 (.one 481
    Edges.chunk00481) (.one 482 Edges.chunk00482)) (.one 483 Edges.chunk00483)) (.fork 484 (.one 484
    Edges.chunk00484) (.one 495 Edges.chunk00495))) (.fork 497 (.fork 496 (.one 496 Edges.chunk00496) (.one 497
    Edges.chunk00497)) (.fork 498 (.one 498 Edges.chunk00498) (.one 499 Edges.chunk00499)))))
  gauge := ChunkTree.get (.one 124 Gauges.chunk00124)
  start := ChunkTree.get (.fork 59 (.fork 39 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 39
    OutputStarts.chunk00039)) (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 59 OutputStarts.chunk00059)))
    (.fork 61 (.fork 60 (.one 60 OutputStarts.chunk00060) (.one 61 OutputStarts.chunk00061)) (.one 62
    OutputStarts.chunk00062)))
  out := ChunkTree.get (.fork 6979 (.fork 6900 (.fork 6861 (.fork 5647 (.fork 3612 (.fork 3465 (.fork 3463
    (.fork 3462 (.fork 3461 (.one 3461 Outputs.chunk03461) (.one 3462 Outputs.chunk03462)) (.one 3463
    Outputs.chunk03463)) (.fork 3464 (.one 3464 Outputs.chunk03464) (.one 3465 Outputs.chunk03465))) (.fork 3603
    (.fork 3602 (.fork 3466 (.one 3466 Outputs.chunk03466) (.one 3602 Outputs.chunk03602)) (.one 3603
    Outputs.chunk03603)) (.fork 3607 (.one 3607 Outputs.chunk03607) (.one 3612 Outputs.chunk03612)))) (.fork 3625
    (.fork 3620 (.fork 3616 (.fork 3613 (.one 3613 Outputs.chunk03613) (.one 3616 Outputs.chunk03616)) (.one 3620
    Outputs.chunk03620)) (.fork 3621 (.one 3621 Outputs.chunk03621) (.one 3625 Outputs.chunk03625))) (.fork 5645
    (.fork 5644 (.fork 5643 (.one 5643 Outputs.chunk05643) (.one 5644 Outputs.chunk05644)) (.one 5645
    Outputs.chunk05645)) (.fork 5646 (.one 5646 Outputs.chunk05646) (.one 5647 Outputs.chunk05647))))) (.fork 5712
    (.fork 5702 (.fork 5698 (.fork 5695 (.fork 5648 (.one 5648 Outputs.chunk05648) (.one 5695 Outputs.chunk05695))
    (.one 5698 Outputs.chunk05698)) (.fork 5699 (.one 5699 Outputs.chunk05699) (.one 5702 Outputs.chunk05702)))
    (.fork 5708 (.fork 5706 (.fork 5705 (.one 5705 Outputs.chunk05705) (.one 5706 Outputs.chunk05706)) (.one 5708
    Outputs.chunk05708)) (.fork 5709 (.one 5709 Outputs.chunk05709) (.one 5712 Outputs.chunk05712)))) (.fork 6856
    (.fork 6853 (.fork 6852 (.fork 6851 (.one 6851 Outputs.chunk06851) (.one 6852 Outputs.chunk06852)) (.one 6853
    Outputs.chunk06853)) (.fork 6854 (.one 6854 Outputs.chunk06854) (.one 6856 Outputs.chunk06856))) (.fork 6859
    (.fork 6858 (.fork 6857 (.one 6857 Outputs.chunk06857) (.one 6858 Outputs.chunk06858)) (.one 6859
    Outputs.chunk06859)) (.fork 6860 (.one 6860 Outputs.chunk06860) (.one 6861 Outputs.chunk06861)))))) (.fork 6881
    (.fork 6871 (.fork 6866 (.fork 6864 (.fork 6863 (.fork 6862 (.one 6862 Outputs.chunk06862) (.one 6863
    Outputs.chunk06863)) (.one 6864 Outputs.chunk06864)) (.fork 6865 (.one 6865 Outputs.chunk06865) (.one 6866
    Outputs.chunk06866))) (.fork 6869 (.fork 6868 (.fork 6867 (.one 6867 Outputs.chunk06867) (.one 6868
    Outputs.chunk06868)) (.one 6869 Outputs.chunk06869)) (.fork 6870 (.one 6870 Outputs.chunk06870) (.one 6871
    Outputs.chunk06871)))) (.fork 6876 (.fork 6874 (.fork 6873 (.fork 6872 (.one 6872 Outputs.chunk06872) (.one 6873
    Outputs.chunk06873)) (.one 6874 Outputs.chunk06874)) (.fork 6875 (.one 6875 Outputs.chunk06875) (.one 6876
    Outputs.chunk06876))) (.fork 6879 (.fork 6878 (.fork 6877 (.one 6877 Outputs.chunk06877) (.one 6878
    Outputs.chunk06878)) (.one 6879 Outputs.chunk06879)) (.fork 6880 (.one 6880 Outputs.chunk06880) (.one 6881
    Outputs.chunk06881))))) (.fork 6891 (.fork 6886 (.fork 6884 (.fork 6883 (.fork 6882 (.one 6882
    Outputs.chunk06882) (.one 6883 Outputs.chunk06883)) (.one 6884 Outputs.chunk06884)) (.fork 6885 (.one 6885
    Outputs.chunk06885) (.one 6886 Outputs.chunk06886))) (.fork 6889 (.fork 6888 (.fork 6887 (.one 6887
    Outputs.chunk06887) (.one 6888 Outputs.chunk06888)) (.one 6889 Outputs.chunk06889)) (.fork 6890 (.one 6890
    Outputs.chunk06890) (.one 6891 Outputs.chunk06891)))) (.fork 6896 (.fork 6894 (.fork 6893 (.fork 6892 (.one 6892
    Outputs.chunk06892) (.one 6893 Outputs.chunk06893)) (.one 6894 Outputs.chunk06894)) (.fork 6895 (.one 6895
    Outputs.chunk06895) (.one 6896 Outputs.chunk06896))) (.fork 6898 (.fork 6897 (.one 6897 Outputs.chunk06897)
    (.one 6898 Outputs.chunk06898)) (.fork 6899 (.one 6899 Outputs.chunk06899) (.one 6900 Outputs.chunk06900)))))))
    (.fork 6940 (.fork 6921 (.fork 6910 (.fork 6905 (.fork 6903 (.fork 6902 (.fork 6901 (.one 6901
    Outputs.chunk06901) (.one 6902 Outputs.chunk06902)) (.one 6903 Outputs.chunk06903)) (.fork 6904 (.one 6904
    Outputs.chunk06904) (.one 6905 Outputs.chunk06905))) (.fork 6908 (.fork 6907 (.fork 6906 (.one 6906
    Outputs.chunk06906) (.one 6907 Outputs.chunk06907)) (.one 6908 Outputs.chunk06908)) (.fork 6909 (.one 6909
    Outputs.chunk06909) (.one 6910 Outputs.chunk06910)))) (.fork 6916 (.fork 6914 (.fork 6912 (.fork 6911 (.one 6911
    Outputs.chunk06911) (.one 6912 Outputs.chunk06912)) (.one 6914 Outputs.chunk06914)) (.fork 6915 (.one 6915
    Outputs.chunk06915) (.one 6916 Outputs.chunk06916))) (.fork 6919 (.fork 6918 (.fork 6917 (.one 6917
    Outputs.chunk06917) (.one 6918 Outputs.chunk06918)) (.one 6919 Outputs.chunk06919)) (.fork 6920 (.one 6920
    Outputs.chunk06920) (.one 6921 Outputs.chunk06921))))) (.fork 6931 (.fork 6926 (.fork 6924 (.fork 6923
    (.fork 6922 (.one 6922 Outputs.chunk06922) (.one 6923 Outputs.chunk06923)) (.one 6924 Outputs.chunk06924))
    (.fork 6925 (.one 6925 Outputs.chunk06925) (.one 6926 Outputs.chunk06926))) (.fork 6929 (.fork 6928 (.fork 6927
    (.one 6927 Outputs.chunk06927) (.one 6928 Outputs.chunk06928)) (.one 6929 Outputs.chunk06929)) (.fork 6930
    (.one 6930 Outputs.chunk06930) (.one 6931 Outputs.chunk06931)))) (.fork 6936 (.fork 6934 (.fork 6933 (.fork 6932
    (.one 6932 Outputs.chunk06932) (.one 6933 Outputs.chunk06933)) (.one 6934 Outputs.chunk06934)) (.fork 6935
    (.one 6935 Outputs.chunk06935) (.one 6936 Outputs.chunk06936))) (.fork 6938 (.fork 6937 (.one 6937
    Outputs.chunk06937) (.one 6938 Outputs.chunk06938)) (.fork 6939 (.one 6939 Outputs.chunk06939) (.one 6940
    Outputs.chunk06940)))))) (.fork 6960 (.fork 6950 (.fork 6945 (.fork 6943 (.fork 6942 (.fork 6941 (.one 6941
    Outputs.chunk06941) (.one 6942 Outputs.chunk06942)) (.one 6943 Outputs.chunk06943)) (.fork 6944 (.one 6944
    Outputs.chunk06944) (.one 6945 Outputs.chunk06945))) (.fork 6948 (.fork 6947 (.fork 6946 (.one 6946
    Outputs.chunk06946) (.one 6947 Outputs.chunk06947)) (.one 6948 Outputs.chunk06948)) (.fork 6949 (.one 6949
    Outputs.chunk06949) (.one 6950 Outputs.chunk06950)))) (.fork 6955 (.fork 6953 (.fork 6952 (.fork 6951 (.one 6951
    Outputs.chunk06951) (.one 6952 Outputs.chunk06952)) (.one 6953 Outputs.chunk06953)) (.fork 6954 (.one 6954
    Outputs.chunk06954) (.one 6955 Outputs.chunk06955))) (.fork 6958 (.fork 6957 (.fork 6956 (.one 6956
    Outputs.chunk06956) (.one 6957 Outputs.chunk06957)) (.one 6958 Outputs.chunk06958)) (.fork 6959 (.one 6959
    Outputs.chunk06959) (.one 6960 Outputs.chunk06960))))) (.fork 6970 (.fork 6965 (.fork 6963 (.fork 6962
    (.fork 6961 (.one 6961 Outputs.chunk06961) (.one 6962 Outputs.chunk06962)) (.one 6963 Outputs.chunk06963))
    (.fork 6964 (.one 6964 Outputs.chunk06964) (.one 6965 Outputs.chunk06965))) (.fork 6968 (.fork 6967 (.fork 6966
    (.one 6966 Outputs.chunk06966) (.one 6967 Outputs.chunk06967)) (.one 6968 Outputs.chunk06968)) (.fork 6969
    (.one 6969 Outputs.chunk06969) (.one 6970 Outputs.chunk06970)))) (.fork 6975 (.fork 6973 (.fork 6972 (.fork 6971
    (.one 6971 Outputs.chunk06971) (.one 6972 Outputs.chunk06972)) (.one 6973 Outputs.chunk06973)) (.fork 6974
    (.one 6974 Outputs.chunk06974) (.one 6975 Outputs.chunk06975))) (.fork 6977 (.fork 6976 (.one 6976
    Outputs.chunk06976) (.one 6977 Outputs.chunk06977)) (.fork 6978 (.one 6978 Outputs.chunk06978) (.one 6979
    Outputs.chunk06979)))))))) (.fork 7101 (.fork 7018 (.fork 6999 (.fork 6989 (.fork 6984 (.fork 6982 (.fork 6981
    (.fork 6980 (.one 6980 Outputs.chunk06980) (.one 6981 Outputs.chunk06981)) (.one 6982 Outputs.chunk06982))
    (.fork 6983 (.one 6983 Outputs.chunk06983) (.one 6984 Outputs.chunk06984))) (.fork 6987 (.fork 6986 (.fork 6985
    (.one 6985 Outputs.chunk06985) (.one 6986 Outputs.chunk06986)) (.one 6987 Outputs.chunk06987)) (.fork 6988
    (.one 6988 Outputs.chunk06988) (.one 6989 Outputs.chunk06989)))) (.fork 6994 (.fork 6992 (.fork 6991 (.fork 6990
    (.one 6990 Outputs.chunk06990) (.one 6991 Outputs.chunk06991)) (.one 6992 Outputs.chunk06992)) (.fork 6993
    (.one 6993 Outputs.chunk06993) (.one 6994 Outputs.chunk06994))) (.fork 6997 (.fork 6996 (.fork 6995 (.one 6995
    Outputs.chunk06995) (.one 6996 Outputs.chunk06996)) (.one 6997 Outputs.chunk06997)) (.fork 6998 (.one 6998
    Outputs.chunk06998) (.one 6999 Outputs.chunk06999))))) (.fork 7009 (.fork 7004 (.fork 7002 (.fork 7001
    (.fork 7000 (.one 7000 Outputs.chunk07000) (.one 7001 Outputs.chunk07001)) (.one 7002 Outputs.chunk07002))
    (.fork 7003 (.one 7003 Outputs.chunk07003) (.one 7004 Outputs.chunk07004))) (.fork 7007 (.fork 7006 (.fork 7005
    (.one 7005 Outputs.chunk07005) (.one 7006 Outputs.chunk07006)) (.one 7007 Outputs.chunk07007)) (.fork 7008
    (.one 7008 Outputs.chunk07008) (.one 7009 Outputs.chunk07009)))) (.fork 7014 (.fork 7012 (.fork 7011 (.fork 7010
    (.one 7010 Outputs.chunk07010) (.one 7011 Outputs.chunk07011)) (.one 7012 Outputs.chunk07012)) (.fork 7013
    (.one 7013 Outputs.chunk07013) (.one 7014 Outputs.chunk07014))) (.fork 7016 (.fork 7015 (.one 7015
    Outputs.chunk07015) (.one 7016 Outputs.chunk07016)) (.fork 7017 (.one 7017 Outputs.chunk07017) (.one 7018
    Outputs.chunk07018)))))) (.fork 7082 (.fork 7072 (.fork 7067 (.fork 7065 (.fork 7020 (.fork 7019 (.one 7019
    Outputs.chunk07019) (.one 7020 Outputs.chunk07020)) (.one 7065 Outputs.chunk07065)) (.fork 7066 (.one 7066
    Outputs.chunk07066) (.one 7067 Outputs.chunk07067))) (.fork 7070 (.fork 7069 (.fork 7068 (.one 7068
    Outputs.chunk07068) (.one 7069 Outputs.chunk07069)) (.one 7070 Outputs.chunk07070)) (.fork 7071 (.one 7071
    Outputs.chunk07071) (.one 7072 Outputs.chunk07072)))) (.fork 7077 (.fork 7075 (.fork 7074 (.fork 7073 (.one 7073
    Outputs.chunk07073) (.one 7074 Outputs.chunk07074)) (.one 7075 Outputs.chunk07075)) (.fork 7076 (.one 7076
    Outputs.chunk07076) (.one 7077 Outputs.chunk07077))) (.fork 7080 (.fork 7079 (.fork 7078 (.one 7078
    Outputs.chunk07078) (.one 7079 Outputs.chunk07079)) (.one 7080 Outputs.chunk07080)) (.fork 7081 (.one 7081
    Outputs.chunk07081) (.one 7082 Outputs.chunk07082))))) (.fork 7092 (.fork 7087 (.fork 7085 (.fork 7084
    (.fork 7083 (.one 7083 Outputs.chunk07083) (.one 7084 Outputs.chunk07084)) (.one 7085 Outputs.chunk07085))
    (.fork 7086 (.one 7086 Outputs.chunk07086) (.one 7087 Outputs.chunk07087))) (.fork 7090 (.fork 7089 (.fork 7088
    (.one 7088 Outputs.chunk07088) (.one 7089 Outputs.chunk07089)) (.one 7090 Outputs.chunk07090)) (.fork 7091
    (.one 7091 Outputs.chunk07091) (.one 7092 Outputs.chunk07092)))) (.fork 7097 (.fork 7095 (.fork 7094 (.fork 7093
    (.one 7093 Outputs.chunk07093) (.one 7094 Outputs.chunk07094)) (.one 7095 Outputs.chunk07095)) (.fork 7096
    (.one 7096 Outputs.chunk07096) (.one 7097 Outputs.chunk07097))) (.fork 7099 (.fork 7098 (.one 7098
    Outputs.chunk07098) (.one 7099 Outputs.chunk07099)) (.fork 7100 (.one 7100 Outputs.chunk07100) (.one 7101
    Outputs.chunk07101))))))) (.fork 7140 (.fork 7121 (.fork 7111 (.fork 7106 (.fork 7104 (.fork 7103 (.fork 7102
    (.one 7102 Outputs.chunk07102) (.one 7103 Outputs.chunk07103)) (.one 7104 Outputs.chunk07104)) (.fork 7105
    (.one 7105 Outputs.chunk07105) (.one 7106 Outputs.chunk07106))) (.fork 7109 (.fork 7108 (.fork 7107 (.one 7107
    Outputs.chunk07107) (.one 7108 Outputs.chunk07108)) (.one 7109 Outputs.chunk07109)) (.fork 7110 (.one 7110
    Outputs.chunk07110) (.one 7111 Outputs.chunk07111)))) (.fork 7116 (.fork 7114 (.fork 7113 (.fork 7112 (.one 7112
    Outputs.chunk07112) (.one 7113 Outputs.chunk07113)) (.one 7114 Outputs.chunk07114)) (.fork 7115 (.one 7115
    Outputs.chunk07115) (.one 7116 Outputs.chunk07116))) (.fork 7119 (.fork 7118 (.fork 7117 (.one 7117
    Outputs.chunk07117) (.one 7118 Outputs.chunk07118)) (.one 7119 Outputs.chunk07119)) (.fork 7120 (.one 7120
    Outputs.chunk07120) (.one 7121 Outputs.chunk07121))))) (.fork 7131 (.fork 7126 (.fork 7124 (.fork 7123
    (.fork 7122 (.one 7122 Outputs.chunk07122) (.one 7123 Outputs.chunk07123)) (.one 7124 Outputs.chunk07124))
    (.fork 7125 (.one 7125 Outputs.chunk07125) (.one 7126 Outputs.chunk07126))) (.fork 7129 (.fork 7128 (.fork 7127
    (.one 7127 Outputs.chunk07127) (.one 7128 Outputs.chunk07128)) (.one 7129 Outputs.chunk07129)) (.fork 7130
    (.one 7130 Outputs.chunk07130) (.one 7131 Outputs.chunk07131)))) (.fork 7136 (.fork 7134 (.fork 7133 (.fork 7132
    (.one 7132 Outputs.chunk07132) (.one 7133 Outputs.chunk07133)) (.one 7134 Outputs.chunk07134)) (.fork 7135
    (.one 7135 Outputs.chunk07135) (.one 7136 Outputs.chunk07136))) (.fork 7138 (.fork 7137 (.one 7137
    Outputs.chunk07137) (.one 7138 Outputs.chunk07138)) (.fork 7139 (.one 7139 Outputs.chunk07139) (.one 7140
    Outputs.chunk07140)))))) (.fork 7160 (.fork 7150 (.fork 7145 (.fork 7143 (.fork 7142 (.fork 7141 (.one 7141
    Outputs.chunk07141) (.one 7142 Outputs.chunk07142)) (.one 7143 Outputs.chunk07143)) (.fork 7144 (.one 7144
    Outputs.chunk07144) (.one 7145 Outputs.chunk07145))) (.fork 7148 (.fork 7147 (.fork 7146 (.one 7146
    Outputs.chunk07146) (.one 7147 Outputs.chunk07147)) (.one 7148 Outputs.chunk07148)) (.fork 7149 (.one 7149
    Outputs.chunk07149) (.one 7150 Outputs.chunk07150)))) (.fork 7155 (.fork 7153 (.fork 7152 (.fork 7151 (.one 7151
    Outputs.chunk07151) (.one 7152 Outputs.chunk07152)) (.one 7153 Outputs.chunk07153)) (.fork 7154 (.one 7154
    Outputs.chunk07154) (.one 7155 Outputs.chunk07155))) (.fork 7158 (.fork 7157 (.fork 7156 (.one 7156
    Outputs.chunk07156) (.one 7157 Outputs.chunk07157)) (.one 7158 Outputs.chunk07158)) (.fork 7159 (.one 7159
    Outputs.chunk07159) (.one 7160 Outputs.chunk07160))))) (.fork 7170 (.fork 7165 (.fork 7163 (.fork 7162
    (.fork 7161 (.one 7161 Outputs.chunk07161) (.one 7162 Outputs.chunk07162)) (.one 7163 Outputs.chunk07163))
    (.fork 7164 (.one 7164 Outputs.chunk07164) (.one 7165 Outputs.chunk07165))) (.fork 7168 (.fork 7167 (.fork 7166
    (.one 7166 Outputs.chunk07166) (.one 7167 Outputs.chunk07167)) (.one 7168 Outputs.chunk07168)) (.fork 7169
    (.one 7169 Outputs.chunk07169) (.one 7170 Outputs.chunk07170)))) (.fork 7175 (.fork 7173 (.fork 7172 (.fork 7171
    (.one 7171 Outputs.chunk07171) (.one 7172 Outputs.chunk07172)) (.one 7173 Outputs.chunk07173)) (.fork 7174
    (.one 7174 Outputs.chunk07174) (.one 7175 Outputs.chunk07175))) (.fork 7177 (.fork 7176 (.one 7176
    Outputs.chunk07176) (.one 7177 Outputs.chunk07177)) (.fork 7178 (.one 7178 Outputs.chunk07178) (.one 7179
    Outputs.chunk07179)))))))))
  cstart := ChunkTree.get (.fork 59 (.fork 51 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 51
    CopyStarts.chunk00051)) (.one 59 CopyStarts.chunk00059)) (.fork 61 (.fork 60 (.one 60 CopyStarts.chunk00060)
    (.one 61 CopyStarts.chunk00061)) (.one 62 CopyStarts.chunk00062)))
  copy := ChunkTree.get (.fork 484 (.fork 342 (.fork 338 (.fork 335 (.fork 332 (.one 332 Copies.chunk00332) (.one 335
    Copies.chunk00335)) (.fork 337 (.one 337 Copies.chunk00337) (.one 338 Copies.chunk00338))) (.fork 340 (.fork 339
    (.one 339 Copies.chunk00339) (.one 340 Copies.chunk00340)) (.one 342 Copies.chunk00342))) (.fork 481 (.fork 344
    (.fork 343 (.one 343 Copies.chunk00343) (.one 344 Copies.chunk00344)) (.one 481 Copies.chunk00481)) (.fork 483
    (.fork 482 (.one 482 Copies.chunk00482) (.one 483 Copies.chunk00483)) (.one 484 Copies.chunk00484)))) (.fork 557
    (.fork 554 (.fork 486 (.fork 485 (.one 485 Copies.chunk00485) (.one 486 Copies.chunk00486)) (.fork 553 (.one 553
    Copies.chunk00553) (.one 554 Copies.chunk00554))) (.fork 556 (.fork 555 (.one 555 Copies.chunk00555) (.one 556
    Copies.chunk00556)) (.one 557 Copies.chunk00557))) (.fork 560 (.fork 559 (.fork 558 (.one 558 Copies.chunk00558)
    (.one 559 Copies.chunk00559)) (.one 560 Copies.chunk00560)) (.fork 562 (.fork 561 (.one 561 Copies.chunk00561)
    (.one 562 Copies.chunk00562)) (.one 563 Copies.chunk00563)))))
  label := ChunkTree.get (.one 16 Labels.chunk00016)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 126976 to 126983. -/
theorem rows000 : run test 126976 8 = true := by decide +kernel
/-- Rows 126984 to 126991. -/
theorem rows001 : run test 126984 8 = true := by decide +kernel
/-- Rows 126992 to 126999. -/
theorem rows002 : run test 126992 8 = true := by decide +kernel
/-- Rows 127000 to 127007. -/
theorem rows003 : run test 127000 8 = true := by decide +kernel
/-- Rows 127008 to 127015. -/
theorem rows004 : run test 127008 8 = true := by decide +kernel
/-- Rows 127016 to 127023. -/
theorem rows005 : run test 127016 8 = true := by decide +kernel
/-- Rows 127024 to 127031. -/
theorem rows006 : run test 127024 8 = true := by decide +kernel
/-- Rows 127032 to 127039. -/
theorem rows007 : run test 127032 8 = true := by decide +kernel
/-- Rows 127040 to 127047. -/
theorem rows008 : run test 127040 8 = true := by decide +kernel
/-- Rows 127048 to 127055. -/
theorem rows009 : run test 127048 8 = true := by decide +kernel
/-- Rows 127056 to 127063. -/
theorem rows010 : run test 127056 8 = true := by decide +kernel
/-- Rows 127064 to 127071. -/
theorem rows011 : run test 127064 8 = true := by decide +kernel
/-- Rows 127072 to 127079. -/
theorem rows012 : run test 127072 8 = true := by decide +kernel
/-- Rows 127080 to 127087. -/
theorem rows013 : run test 127080 8 = true := by decide +kernel
/-- Rows 127088 to 127095. -/
theorem rows014 : run test 127088 8 = true := by decide +kernel
/-- Rows 127096 to 127103. -/
theorem rows015 : run test 127096 8 = true := by decide +kernel
/-- Rows 127104 to 127111. -/
theorem rows016 : run test 127104 8 = true := by decide +kernel
/-- Rows 127112 to 127119. -/
theorem rows017 : run test 127112 8 = true := by decide +kernel
/-- Rows 127120 to 127127. -/
theorem rows018 : run test 127120 8 = true := by decide +kernel
/-- Rows 127128 to 127135. -/
theorem rows019 : run test 127128 8 = true := by decide +kernel
/-- Rows 127136 to 127143. -/
theorem rows020 : run test 127136 8 = true := by decide +kernel
/-- Rows 127144 to 127151. -/
theorem rows021 : run test 127144 8 = true := by decide +kernel
/-- Rows 127152 to 127159. -/
theorem rows022 : run test 127152 8 = true := by decide +kernel
/-- Rows 127160 to 127167. -/
theorem rows023 : run test 127160 8 = true := by decide +kernel
/-- Rows 127168 to 127175. -/
theorem rows024 : run test 127168 8 = true := by decide +kernel
/-- Rows 127176 to 127183. -/
theorem rows025 : run test 127176 8 = true := by decide +kernel
/-- Rows 127184 to 127191. -/
theorem rows026 : run test 127184 8 = true := by decide +kernel
/-- Rows 127192 to 127199. -/
theorem rows027 : run test 127192 8 = true := by decide +kernel
/-- Rows 127200 to 127207. -/
theorem rows028 : run test 127200 8 = true := by decide +kernel
/-- Rows 127208 to 127215. -/
theorem rows029 : run test 127208 8 = true := by decide +kernel
/-- Rows 127216 to 127223. -/
theorem rows030 : run test 127216 8 = true := by decide +kernel
/-- Rows 127224 to 127231. -/
theorem rows031 : run test 127224 8 = true := by decide +kernel
/-- Rows 127232 to 127239. -/
theorem rows032 : run test 127232 8 = true := by decide +kernel
/-- Rows 127240 to 127247. -/
theorem rows033 : run test 127240 8 = true := by decide +kernel
/-- Rows 127248 to 127255. -/
theorem rows034 : run test 127248 8 = true := by decide +kernel
/-- Rows 127256 to 127263. -/
theorem rows035 : run test 127256 8 = true := by decide +kernel
/-- Rows 127264 to 127271. -/
theorem rows036 : run test 127264 8 = true := by decide +kernel
/-- Rows 127272 to 127279. -/
theorem rows037 : run test 127272 8 = true := by decide +kernel
/-- Rows 127280 to 127287. -/
theorem rows038 : run test 127280 8 = true := by decide +kernel
/-- Rows 127288 to 127295. -/
theorem rows039 : run test 127288 8 = true := by decide +kernel
/-- Rows 127296 to 127303. -/
theorem rows040 : run test 127296 8 = true := by decide +kernel
/-- Rows 127304 to 127311. -/
theorem rows041 : run test 127304 8 = true := by decide +kernel
/-- Rows 127312 to 127319. -/
theorem rows042 : run test 127312 8 = true := by decide +kernel
/-- Rows 127320 to 127327. -/
theorem rows043 : run test 127320 8 = true := by decide +kernel
/-- Rows 127328 to 127335. -/
theorem rows044 : run test 127328 8 = true := by decide +kernel
/-- Rows 127336 to 127343. -/
theorem rows045 : run test 127336 8 = true := by decide +kernel
/-- Rows 127344 to 127351. -/
theorem rows046 : run test 127344 8 = true := by decide +kernel
/-- Rows 127352 to 127359. -/
theorem rows047 : run test 127352 8 = true := by decide +kernel
/-- Rows 127360 to 127367. -/
theorem rows048 : run test 127360 8 = true := by decide +kernel
/-- Rows 127368 to 127375. -/
theorem rows049 : run test 127368 8 = true := by decide +kernel
/-- Rows 127376 to 127383. -/
theorem rows050 : run test 127376 8 = true := by decide +kernel
/-- Rows 127384 to 127391. -/
theorem rows051 : run test 127384 8 = true := by decide +kernel
/-- Rows 127392 to 127399. -/
theorem rows052 : run test 127392 8 = true := by decide +kernel
/-- Rows 127400 to 127407. -/
theorem rows053 : run test 127400 8 = true := by decide +kernel
/-- Rows 127408 to 127415. -/
theorem rows054 : run test 127408 8 = true := by decide +kernel
/-- Rows 127416 to 127423. -/
theorem rows055 : run test 127416 8 = true := by decide +kernel
/-- Rows 127424 to 127431. -/
theorem rows056 : run test 127424 8 = true := by decide +kernel
/-- Rows 127432 to 127439. -/
theorem rows057 : run test 127432 8 = true := by decide +kernel
/-- Rows 127440 to 127447. -/
theorem rows058 : run test 127440 8 = true := by decide +kernel
/-- Rows 127448 to 127455. -/
theorem rows059 : run test 127448 8 = true := by decide +kernel
/-- Rows 127456 to 127463. -/
theorem rows060 : run test 127456 8 = true := by decide +kernel
/-- Rows 127464 to 127471. -/
theorem rows061 : run test 127464 8 = true := by decide +kernel
/-- Rows 127472 to 127479. -/
theorem rows062 : run test 127472 8 = true := by decide +kernel
/-- Rows 127480 to 127487. -/
theorem rows063 : run test 127480 8 = true := by decide +kernel
/-- Rows 127488 to 127495. -/
theorem rows064 : run test 127488 8 = true := by decide +kernel
/-- Rows 127496 to 127503. -/
theorem rows065 : run test 127496 8 = true := by decide +kernel
/-- Rows 127504 to 127511. -/
theorem rows066 : run test 127504 8 = true := by decide +kernel
/-- Rows 127512 to 127519. -/
theorem rows067 : run test 127512 8 = true := by decide +kernel
/-- Rows 127520 to 127527. -/
theorem rows068 : run test 127520 8 = true := by decide +kernel
/-- Rows 127528 to 127535. -/
theorem rows069 : run test 127528 8 = true := by decide +kernel
/-- Rows 127536 to 127543. -/
theorem rows070 : run test 127536 8 = true := by decide +kernel
/-- Rows 127544 to 127551. -/
theorem rows071 : run test 127544 8 = true := by decide +kernel
/-- Rows 127552 to 127559. -/
theorem rows072 : run test 127552 8 = true := by decide +kernel
/-- Rows 127560 to 127567. -/
theorem rows073 : run test 127560 8 = true := by decide +kernel
/-- Rows 127568 to 127575. -/
theorem rows074 : run test 127568 8 = true := by decide +kernel
/-- Rows 127576 to 127583. -/
theorem rows075 : run test 127576 8 = true := by decide +kernel
/-- Rows 127584 to 127591. -/
theorem rows076 : run test 127584 8 = true := by decide +kernel
/-- Rows 127592 to 127599. -/
theorem rows077 : run test 127592 8 = true := by decide +kernel
/-- Rows 127600 to 127607. -/
theorem rows078 : run test 127600 8 = true := by decide +kernel
/-- Rows 127608 to 127615. -/
theorem rows079 : run test 127608 8 = true := by decide +kernel
/-- Rows 127616 to 127623. -/
theorem rows080 : run test 127616 8 = true := by decide +kernel
/-- Rows 127624 to 127631. -/
theorem rows081 : run test 127624 8 = true := by decide +kernel
/-- Rows 127632 to 127639. -/
theorem rows082 : run test 127632 8 = true := by decide +kernel
/-- Rows 127640 to 127647. -/
theorem rows083 : run test 127640 8 = true := by decide +kernel
/-- Rows 127648 to 127655. -/
theorem rows084 : run test 127648 8 = true := by decide +kernel
/-- Rows 127656 to 127663. -/
theorem rows085 : run test 127656 8 = true := by decide +kernel
/-- Rows 127664 to 127671. -/
theorem rows086 : run test 127664 8 = true := by decide +kernel
/-- Rows 127672 to 127679. -/
theorem rows087 : run test 127672 8 = true := by decide +kernel
/-- Rows 127680 to 127687. -/
theorem rows088 : run test 127680 8 = true := by decide +kernel
/-- Rows 127688 to 127695. -/
theorem rows089 : run test 127688 8 = true := by decide +kernel
/-- Rows 127696 to 127703. -/
theorem rows090 : run test 127696 8 = true := by decide +kernel
/-- Rows 127704 to 127711. -/
theorem rows091 : run test 127704 8 = true := by decide +kernel
/-- Rows 127712 to 127719. -/
theorem rows092 : run test 127712 8 = true := by decide +kernel
/-- Rows 127720 to 127727. -/
theorem rows093 : run test 127720 8 = true := by decide +kernel
/-- Rows 127728 to 127735. -/
theorem rows094 : run test 127728 8 = true := by decide +kernel
/-- Rows 127736 to 127743. -/
theorem rows095 : run test 127736 8 = true := by decide +kernel
/-- Rows 127744 to 127751. -/
theorem rows096 : run test 127744 8 = true := by decide +kernel
/-- Rows 127752 to 127759. -/
theorem rows097 : run test 127752 8 = true := by decide +kernel
/-- Rows 127760 to 127767. -/
theorem rows098 : run test 127760 8 = true := by decide +kernel
/-- Rows 127768 to 127775. -/
theorem rows099 : run test 127768 8 = true := by decide +kernel
/-- Rows 127776 to 127783. -/
theorem rows100 : run test 127776 8 = true := by decide +kernel
/-- Rows 127784 to 127791. -/
theorem rows101 : run test 127784 8 = true := by decide +kernel
/-- Rows 127792 to 127799. -/
theorem rows102 : run test 127792 8 = true := by decide +kernel
/-- Rows 127800 to 127807. -/
theorem rows103 : run test 127800 8 = true := by decide +kernel
/-- Rows 127808 to 127815. -/
theorem rows104 : run test 127808 8 = true := by decide +kernel
/-- Rows 127816 to 127823. -/
theorem rows105 : run test 127816 8 = true := by decide +kernel
/-- Rows 127824 to 127831. -/
theorem rows106 : run test 127824 8 = true := by decide +kernel
/-- Rows 127832 to 127839. -/
theorem rows107 : run test 127832 8 = true := by decide +kernel
/-- Rows 127840 to 127847. -/
theorem rows108 : run test 127840 8 = true := by decide +kernel
/-- Rows 127848 to 127855. -/
theorem rows109 : run test 127848 8 = true := by decide +kernel
/-- Rows 127856 to 127863. -/
theorem rows110 : run test 127856 8 = true := by decide +kernel
/-- Rows 127864 to 127871. -/
theorem rows111 : run test 127864 8 = true := by decide +kernel
/-- Rows 127872 to 127879. -/
theorem rows112 : run test 127872 8 = true := by decide +kernel
/-- Rows 127880 to 127887. -/
theorem rows113 : run test 127880 8 = true := by decide +kernel
/-- Rows 127888 to 127895. -/
theorem rows114 : run test 127888 8 = true := by decide +kernel
/-- Rows 127896 to 127903. -/
theorem rows115 : run test 127896 8 = true := by decide +kernel
/-- Rows 127904 to 127911. -/
theorem rows116 : run test 127904 8 = true := by decide +kernel
/-- Rows 127912 to 127919. -/
theorem rows117 : run test 127912 8 = true := by decide +kernel
/-- Rows 127920 to 127927. -/
theorem rows118 : run test 127920 8 = true := by decide +kernel
/-- Rows 127928 to 127935. -/
theorem rows119 : run test 127928 8 = true := by decide +kernel
/-- Rows 127936 to 127943. -/
theorem rows120 : run test 127936 8 = true := by decide +kernel
/-- Rows 127944 to 127951. -/
theorem rows121 : run test 127944 8 = true := by decide +kernel
/-- Rows 127952 to 127959. -/
theorem rows122 : run test 127952 8 = true := by decide +kernel
/-- Rows 127960 to 127967. -/
theorem rows123 : run test 127960 8 = true := by decide +kernel
/-- Rows 127968 to 127975. -/
theorem rows124 : run test 127968 8 = true := by decide +kernel
/-- Rows 127976 to 127983. -/
theorem rows125 : run test 127976 8 = true := by decide +kernel
/-- Rows 127984 to 127991. -/
theorem rows126 : run test 127984 8 = true := by decide +kernel
/-- Rows 127992 to 127999. -/
theorem rows127 : run test 127992 8 = true := by decide +kernel

/-- Rows 126976 to 127103 pass. -/
theorem upto0016 : Upto test 126976 128 :=
  Upto.nil (p := test) (a := 126976) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 126976 to 127231 pass. -/
theorem upto0032 : Upto test 126976 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 126976 to 127359 pass. -/
theorem upto0048 : Upto test 126976 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 126976 to 127487 pass. -/
theorem upto0064 : Upto test 126976 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 126976 to 127615 pass. -/
theorem upto0080 : Upto test 126976 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 126976 to 127743 pass. -/
theorem upto0096 : Upto test 126976 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 126976 to 127871 pass. -/
theorem upto0112 : Upto test 126976 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 126976 to 127999 pass. -/
theorem rows : Upto test 126976 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part124
