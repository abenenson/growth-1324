import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part090
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part113
import Growth1324.Upper.Data.Rows.Outputs.Part114

/-! Rows 162816 to 163839 of the row test, window 159 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part159` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part159
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[483,484,498,499,500,501,502,627,629,631,633,635,636,637,638,639],
    [159],[60,62,78,79,80],[7004,7005,7006,7007,7008,7009,7010,7011,7012,7013,7014,7015,7016,7017,7018,7019,7020,7128,
    7129,7130,7131,7132,7133,7134,7135,7136,7137,7138,7139,7140,7141,7142,7143,7144,7145,7147,7148,7149,7150,7151,
    7152,7153,7154,7155,7156,7157,7158,7159,7160,7161,7162,7163,7164,7166,7167,7168,7169,7170,7171,7172,7173,7175,
    7176,7177,7178,7179,7180,7181,7182,7183,7184,7185,7186,7187,7188,7189,7190,7191,7192,7193,7194,7195,7196,7197,
    7198,7199,7200,7201,7202,7203,7204,7205,7206,7207,7208,7209,7210,7211,7212,7213,7214,7215,7216,7217,7218,7219,
    7220,7221,7222,7223,7224,7225,7226,7227,7228,7229,7230,7231,7232,7234,7235,7236,7237,7238,8843,8844,8845,8862,
    8863,8864,8865,8866,8867,8876,8877,8878,8879,8880,8889,8890,8891,8892,8893,8894,8901,8902,8903,8904,8905,8906,
    8907,8908,8909,8910,8911,8912,8913,8914,8915,8916,8917,8918,8919,8920,8921,8922,8923,8924,8925,8926,8927,8928,
    8929,8930,8931,8932,8933,8934,8935,8936,8937,8938,8939,8940,8941,8942,8943,8944,8945,8946,8947,8948,8949,8950,
    8951,8952,8953,8954,8955,8956,8957,8958,8959,8960,8961,8962,8963,8964,8965,8966],[62,78,79,80],[557,558,559,560,
    561,562,563,564,565,605,606],[19],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 627 (.fork 499 (.fork 484 (.fork 483 (.one 483 Edges.chunk00483) (.one 484
    Edges.chunk00484)) (.fork 498 (.one 498 Edges.chunk00498) (.one 499 Edges.chunk00499))) (.fork 501 (.fork 500
    (.one 500 Edges.chunk00500) (.one 501 Edges.chunk00501)) (.fork 502 (.one 502 Edges.chunk00502) (.one 627
    Edges.chunk00627)))) (.fork 635 (.fork 631 (.fork 629 (.one 629 Edges.chunk00629) (.one 631 Edges.chunk00631))
    (.fork 633 (.one 633 Edges.chunk00633) (.one 635 Edges.chunk00635))) (.fork 637 (.fork 636 (.one 636
    Edges.chunk00636) (.one 637 Edges.chunk00637)) (.fork 638 (.one 638 Edges.chunk00638) (.one 639
    Edges.chunk00639)))))
  gauge := ChunkTree.get (.one 159 Gauges.chunk00159)
  start := ChunkTree.get (.fork 78 (.fork 62 (.fork 60 (.one 60 OutputStarts.chunk00060) (.one 62
    OutputStarts.chunk00062)) (.one 78 OutputStarts.chunk00078)) (.fork 79 (.one 79 OutputStarts.chunk00079) (.one 80
    OutputStarts.chunk00080)))
  out := ChunkTree.get (.fork 7218 (.fork 7164 (.fork 7137 (.fork 7017 (.fork 7010 (.fork 7007 (.fork 7005
    (.fork 7004 (.one 7004 Outputs.chunk07004) (.one 7005 Outputs.chunk07005)) (.fork 7006 (.one 7006
    Outputs.chunk07006) (.one 7007 Outputs.chunk07007))) (.fork 7009 (.fork 7008 (.one 7008 Outputs.chunk07008)
    (.one 7009 Outputs.chunk07009)) (.one 7010 Outputs.chunk07010))) (.fork 7014 (.fork 7012 (.fork 7011 (.one 7011
    Outputs.chunk07011) (.one 7012 Outputs.chunk07012)) (.fork 7013 (.one 7013 Outputs.chunk07013) (.one 7014
    Outputs.chunk07014))) (.fork 7016 (.fork 7015 (.one 7015 Outputs.chunk07015) (.one 7016 Outputs.chunk07016))
    (.one 7017 Outputs.chunk07017)))) (.fork 7131 (.fork 7128 (.fork 7019 (.fork 7018 (.one 7018 Outputs.chunk07018)
    (.one 7019 Outputs.chunk07019)) (.fork 7020 (.one 7020 Outputs.chunk07020) (.one 7128 Outputs.chunk07128)))
    (.fork 7130 (.fork 7129 (.one 7129 Outputs.chunk07129) (.one 7130 Outputs.chunk07130)) (.one 7131
    Outputs.chunk07131))) (.fork 7134 (.fork 7133 (.fork 7132 (.one 7132 Outputs.chunk07132) (.one 7133
    Outputs.chunk07133)) (.one 7134 Outputs.chunk07134)) (.fork 7136 (.fork 7135 (.one 7135 Outputs.chunk07135)
    (.one 7136 Outputs.chunk07136)) (.one 7137 Outputs.chunk07137))))) (.fork 7151 (.fork 7144 (.fork 7141
    (.fork 7139 (.fork 7138 (.one 7138 Outputs.chunk07138) (.one 7139 Outputs.chunk07139)) (.fork 7140 (.one 7140
    Outputs.chunk07140) (.one 7141 Outputs.chunk07141))) (.fork 7143 (.fork 7142 (.one 7142 Outputs.chunk07142)
    (.one 7143 Outputs.chunk07143)) (.one 7144 Outputs.chunk07144))) (.fork 7148 (.fork 7147 (.fork 7145 (.one 7145
    Outputs.chunk07145) (.one 7147 Outputs.chunk07147)) (.one 7148 Outputs.chunk07148)) (.fork 7150 (.fork 7149
    (.one 7149 Outputs.chunk07149) (.one 7150 Outputs.chunk07150)) (.one 7151 Outputs.chunk07151)))) (.fork 7158
    (.fork 7155 (.fork 7153 (.fork 7152 (.one 7152 Outputs.chunk07152) (.one 7153 Outputs.chunk07153)) (.fork 7154
    (.one 7154 Outputs.chunk07154) (.one 7155 Outputs.chunk07155))) (.fork 7157 (.fork 7156 (.one 7156
    Outputs.chunk07156) (.one 7157 Outputs.chunk07157)) (.one 7158 Outputs.chunk07158))) (.fork 7161 (.fork 7160
    (.fork 7159 (.one 7159 Outputs.chunk07159) (.one 7160 Outputs.chunk07160)) (.one 7161 Outputs.chunk07161))
    (.fork 7163 (.fork 7162 (.one 7162 Outputs.chunk07162) (.one 7163 Outputs.chunk07163)) (.one 7164
    Outputs.chunk07164)))))) (.fork 7192 (.fork 7179 (.fork 7172 (.fork 7169 (.fork 7167 (.fork 7166 (.one 7166
    Outputs.chunk07166) (.one 7167 Outputs.chunk07167)) (.fork 7168 (.one 7168 Outputs.chunk07168) (.one 7169
    Outputs.chunk07169))) (.fork 7171 (.fork 7170 (.one 7170 Outputs.chunk07170) (.one 7171 Outputs.chunk07171))
    (.one 7172 Outputs.chunk07172))) (.fork 7176 (.fork 7175 (.fork 7173 (.one 7173 Outputs.chunk07173) (.one 7175
    Outputs.chunk07175)) (.one 7176 Outputs.chunk07176)) (.fork 7178 (.fork 7177 (.one 7177 Outputs.chunk07177)
    (.one 7178 Outputs.chunk07178)) (.one 7179 Outputs.chunk07179)))) (.fork 7186 (.fork 7183 (.fork 7181 (.fork 7180
    (.one 7180 Outputs.chunk07180) (.one 7181 Outputs.chunk07181)) (.fork 7182 (.one 7182 Outputs.chunk07182)
    (.one 7183 Outputs.chunk07183))) (.fork 7185 (.fork 7184 (.one 7184 Outputs.chunk07184) (.one 7185
    Outputs.chunk07185)) (.one 7186 Outputs.chunk07186))) (.fork 7189 (.fork 7188 (.fork 7187 (.one 7187
    Outputs.chunk07187) (.one 7188 Outputs.chunk07188)) (.one 7189 Outputs.chunk07189)) (.fork 7191 (.fork 7190
    (.one 7190 Outputs.chunk07190) (.one 7191 Outputs.chunk07191)) (.one 7192 Outputs.chunk07192))))) (.fork 7205
    (.fork 7199 (.fork 7196 (.fork 7194 (.fork 7193 (.one 7193 Outputs.chunk07193) (.one 7194 Outputs.chunk07194))
    (.fork 7195 (.one 7195 Outputs.chunk07195) (.one 7196 Outputs.chunk07196))) (.fork 7198 (.fork 7197 (.one 7197
    Outputs.chunk07197) (.one 7198 Outputs.chunk07198)) (.one 7199 Outputs.chunk07199))) (.fork 7202 (.fork 7201
    (.fork 7200 (.one 7200 Outputs.chunk07200) (.one 7201 Outputs.chunk07201)) (.one 7202 Outputs.chunk07202))
    (.fork 7204 (.fork 7203 (.one 7203 Outputs.chunk07203) (.one 7204 Outputs.chunk07204)) (.one 7205
    Outputs.chunk07205)))) (.fork 7212 (.fork 7209 (.fork 7207 (.fork 7206 (.one 7206 Outputs.chunk07206) (.one 7207
    Outputs.chunk07207)) (.fork 7208 (.one 7208 Outputs.chunk07208) (.one 7209 Outputs.chunk07209))) (.fork 7211
    (.fork 7210 (.one 7210 Outputs.chunk07210) (.one 7211 Outputs.chunk07211)) (.one 7212 Outputs.chunk07212)))
    (.fork 7215 (.fork 7214 (.fork 7213 (.one 7213 Outputs.chunk07213) (.one 7214 Outputs.chunk07214)) (.one 7215
    Outputs.chunk07215)) (.fork 7217 (.fork 7216 (.one 7216 Outputs.chunk07216) (.one 7217 Outputs.chunk07217))
    (.one 7218 Outputs.chunk07218))))))) (.fork 8914 (.fork 8866 (.fork 7232 (.fork 7225 (.fork 7222 (.fork 7220
    (.fork 7219 (.one 7219 Outputs.chunk07219) (.one 7220 Outputs.chunk07220)) (.fork 7221 (.one 7221
    Outputs.chunk07221) (.one 7222 Outputs.chunk07222))) (.fork 7224 (.fork 7223 (.one 7223 Outputs.chunk07223)
    (.one 7224 Outputs.chunk07224)) (.one 7225 Outputs.chunk07225))) (.fork 7229 (.fork 7227 (.fork 7226 (.one 7226
    Outputs.chunk07226) (.one 7227 Outputs.chunk07227)) (.fork 7228 (.one 7228 Outputs.chunk07228) (.one 7229
    Outputs.chunk07229))) (.fork 7231 (.fork 7230 (.one 7230 Outputs.chunk07230) (.one 7231 Outputs.chunk07231))
    (.one 7232 Outputs.chunk07232)))) (.fork 8844 (.fork 7237 (.fork 7235 (.fork 7234 (.one 7234 Outputs.chunk07234)
    (.one 7235 Outputs.chunk07235)) (.fork 7236 (.one 7236 Outputs.chunk07236) (.one 7237 Outputs.chunk07237)))
    (.fork 8843 (.fork 7238 (.one 7238 Outputs.chunk07238) (.one 8843 Outputs.chunk08843)) (.one 8844
    Outputs.chunk08844))) (.fork 8863 (.fork 8862 (.fork 8845 (.one 8845 Outputs.chunk08845) (.one 8862
    Outputs.chunk08862)) (.one 8863 Outputs.chunk08863)) (.fork 8865 (.fork 8864 (.one 8864 Outputs.chunk08864)
    (.one 8865 Outputs.chunk08865)) (.one 8866 Outputs.chunk08866))))) (.fork 8901 (.fork 8889 (.fork 8878
    (.fork 8876 (.fork 8867 (.one 8867 Outputs.chunk08867) (.one 8876 Outputs.chunk08876)) (.fork 8877 (.one 8877
    Outputs.chunk08877) (.one 8878 Outputs.chunk08878))) (.fork 8880 (.fork 8879 (.one 8879 Outputs.chunk08879)
    (.one 8880 Outputs.chunk08880)) (.one 8889 Outputs.chunk08889))) (.fork 8892 (.fork 8891 (.fork 8890 (.one 8890
    Outputs.chunk08890) (.one 8891 Outputs.chunk08891)) (.one 8892 Outputs.chunk08892)) (.fork 8894 (.fork 8893
    (.one 8893 Outputs.chunk08893) (.one 8894 Outputs.chunk08894)) (.one 8901 Outputs.chunk08901)))) (.fork 8908
    (.fork 8905 (.fork 8903 (.fork 8902 (.one 8902 Outputs.chunk08902) (.one 8903 Outputs.chunk08903)) (.fork 8904
    (.one 8904 Outputs.chunk08904) (.one 8905 Outputs.chunk08905))) (.fork 8907 (.fork 8906 (.one 8906
    Outputs.chunk08906) (.one 8907 Outputs.chunk08907)) (.one 8908 Outputs.chunk08908))) (.fork 8911 (.fork 8910
    (.fork 8909 (.one 8909 Outputs.chunk08909) (.one 8910 Outputs.chunk08910)) (.one 8911 Outputs.chunk08911))
    (.fork 8913 (.fork 8912 (.one 8912 Outputs.chunk08912) (.one 8913 Outputs.chunk08913)) (.one 8914
    Outputs.chunk08914)))))) (.fork 8940 (.fork 8927 (.fork 8921 (.fork 8918 (.fork 8916 (.fork 8915 (.one 8915
    Outputs.chunk08915) (.one 8916 Outputs.chunk08916)) (.fork 8917 (.one 8917 Outputs.chunk08917) (.one 8918
    Outputs.chunk08918))) (.fork 8920 (.fork 8919 (.one 8919 Outputs.chunk08919) (.one 8920 Outputs.chunk08920))
    (.one 8921 Outputs.chunk08921))) (.fork 8924 (.fork 8923 (.fork 8922 (.one 8922 Outputs.chunk08922) (.one 8923
    Outputs.chunk08923)) (.one 8924 Outputs.chunk08924)) (.fork 8926 (.fork 8925 (.one 8925 Outputs.chunk08925)
    (.one 8926 Outputs.chunk08926)) (.one 8927 Outputs.chunk08927)))) (.fork 8934 (.fork 8931 (.fork 8929 (.fork 8928
    (.one 8928 Outputs.chunk08928) (.one 8929 Outputs.chunk08929)) (.fork 8930 (.one 8930 Outputs.chunk08930)
    (.one 8931 Outputs.chunk08931))) (.fork 8933 (.fork 8932 (.one 8932 Outputs.chunk08932) (.one 8933
    Outputs.chunk08933)) (.one 8934 Outputs.chunk08934))) (.fork 8937 (.fork 8936 (.fork 8935 (.one 8935
    Outputs.chunk08935) (.one 8936 Outputs.chunk08936)) (.one 8937 Outputs.chunk08937)) (.fork 8939 (.fork 8938
    (.one 8938 Outputs.chunk08938) (.one 8939 Outputs.chunk08939)) (.one 8940 Outputs.chunk08940))))) (.fork 8953
    (.fork 8947 (.fork 8944 (.fork 8942 (.fork 8941 (.one 8941 Outputs.chunk08941) (.one 8942 Outputs.chunk08942))
    (.fork 8943 (.one 8943 Outputs.chunk08943) (.one 8944 Outputs.chunk08944))) (.fork 8946 (.fork 8945 (.one 8945
    Outputs.chunk08945) (.one 8946 Outputs.chunk08946)) (.one 8947 Outputs.chunk08947))) (.fork 8950 (.fork 8949
    (.fork 8948 (.one 8948 Outputs.chunk08948) (.one 8949 Outputs.chunk08949)) (.one 8950 Outputs.chunk08950))
    (.fork 8952 (.fork 8951 (.one 8951 Outputs.chunk08951) (.one 8952 Outputs.chunk08952)) (.one 8953
    Outputs.chunk08953)))) (.fork 8960 (.fork 8957 (.fork 8955 (.fork 8954 (.one 8954 Outputs.chunk08954) (.one 8955
    Outputs.chunk08955)) (.fork 8956 (.one 8956 Outputs.chunk08956) (.one 8957 Outputs.chunk08957))) (.fork 8959
    (.fork 8958 (.one 8958 Outputs.chunk08958) (.one 8959 Outputs.chunk08959)) (.one 8960 Outputs.chunk08960)))
    (.fork 8963 (.fork 8962 (.fork 8961 (.one 8961 Outputs.chunk08961) (.one 8962 Outputs.chunk08962)) (.one 8963
    Outputs.chunk08963)) (.fork 8965 (.fork 8964 (.one 8964 Outputs.chunk08964) (.one 8965 Outputs.chunk08965))
    (.one 8966 Outputs.chunk08966))))))))
  cstart := ChunkTree.get (.fork 78 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 78 CopyStarts.chunk00078))
    (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 80 CopyStarts.chunk00080)))
  copy := ChunkTree.get (.fork 562 (.fork 559 (.fork 558 (.fork 557 (.one 557 Copies.chunk00557) (.one 558
    Copies.chunk00558)) (.one 559 Copies.chunk00559)) (.fork 561 (.fork 560 (.one 560 Copies.chunk00560) (.one 561
    Copies.chunk00561)) (.one 562 Copies.chunk00562))) (.fork 565 (.fork 564 (.fork 563 (.one 563 Copies.chunk00563)
    (.one 564 Copies.chunk00564)) (.one 565 Copies.chunk00565)) (.fork 605 (.one 605 Copies.chunk00605) (.one 606
    Copies.chunk00606))))
  label := ChunkTree.get (.one 19 Labels.chunk00019)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 162816 to 162823. -/
theorem rows000 : run test 162816 8 = true := by decide +kernel
/-- Rows 162824 to 162831. -/
theorem rows001 : run test 162824 8 = true := by decide +kernel
/-- Rows 162832 to 162839. -/
theorem rows002 : run test 162832 8 = true := by decide +kernel
/-- Rows 162840 to 162847. -/
theorem rows003 : run test 162840 8 = true := by decide +kernel
/-- Rows 162848 to 162855. -/
theorem rows004 : run test 162848 8 = true := by decide +kernel
/-- Rows 162856 to 162863. -/
theorem rows005 : run test 162856 8 = true := by decide +kernel
/-- Rows 162864 to 162871. -/
theorem rows006 : run test 162864 8 = true := by decide +kernel
/-- Rows 162872 to 162879. -/
theorem rows007 : run test 162872 8 = true := by decide +kernel
/-- Rows 162880 to 162887. -/
theorem rows008 : run test 162880 8 = true := by decide +kernel
/-- Rows 162888 to 162895. -/
theorem rows009 : run test 162888 8 = true := by decide +kernel
/-- Rows 162896 to 162903. -/
theorem rows010 : run test 162896 8 = true := by decide +kernel
/-- Rows 162904 to 162911. -/
theorem rows011 : run test 162904 8 = true := by decide +kernel
/-- Rows 162912 to 162919. -/
theorem rows012 : run test 162912 8 = true := by decide +kernel
/-- Rows 162920 to 162927. -/
theorem rows013 : run test 162920 8 = true := by decide +kernel
/-- Rows 162928 to 162935. -/
theorem rows014 : run test 162928 8 = true := by decide +kernel
/-- Rows 162936 to 162943. -/
theorem rows015 : run test 162936 8 = true := by decide +kernel
/-- Rows 162944 to 162951. -/
theorem rows016 : run test 162944 8 = true := by decide +kernel
/-- Rows 162952 to 162959. -/
theorem rows017 : run test 162952 8 = true := by decide +kernel
/-- Rows 162960 to 162967. -/
theorem rows018 : run test 162960 8 = true := by decide +kernel
/-- Rows 162968 to 162975. -/
theorem rows019 : run test 162968 8 = true := by decide +kernel
/-- Rows 162976 to 162983. -/
theorem rows020 : run test 162976 8 = true := by decide +kernel
/-- Rows 162984 to 162991. -/
theorem rows021 : run test 162984 8 = true := by decide +kernel
/-- Rows 162992 to 162999. -/
theorem rows022 : run test 162992 8 = true := by decide +kernel
/-- Rows 163000 to 163007. -/
theorem rows023 : run test 163000 8 = true := by decide +kernel
/-- Rows 163008 to 163015. -/
theorem rows024 : run test 163008 8 = true := by decide +kernel
/-- Rows 163016 to 163023. -/
theorem rows025 : run test 163016 8 = true := by decide +kernel
/-- Rows 163024 to 163031. -/
theorem rows026 : run test 163024 8 = true := by decide +kernel
/-- Rows 163032 to 163039. -/
theorem rows027 : run test 163032 8 = true := by decide +kernel
/-- Rows 163040 to 163047. -/
theorem rows028 : run test 163040 8 = true := by decide +kernel
/-- Rows 163048 to 163055. -/
theorem rows029 : run test 163048 8 = true := by decide +kernel
/-- Rows 163056 to 163063. -/
theorem rows030 : run test 163056 8 = true := by decide +kernel
/-- Rows 163064 to 163071. -/
theorem rows031 : run test 163064 8 = true := by decide +kernel
/-- Rows 163072 to 163079. -/
theorem rows032 : run test 163072 8 = true := by decide +kernel
/-- Rows 163080 to 163087. -/
theorem rows033 : run test 163080 8 = true := by decide +kernel
/-- Rows 163088 to 163095. -/
theorem rows034 : run test 163088 8 = true := by decide +kernel
/-- Rows 163096 to 163103. -/
theorem rows035 : run test 163096 8 = true := by decide +kernel
/-- Rows 163104 to 163111. -/
theorem rows036 : run test 163104 8 = true := by decide +kernel
/-- Rows 163112 to 163119. -/
theorem rows037 : run test 163112 8 = true := by decide +kernel
/-- Rows 163120 to 163127. -/
theorem rows038 : run test 163120 8 = true := by decide +kernel
/-- Rows 163128 to 163135. -/
theorem rows039 : run test 163128 8 = true := by decide +kernel
/-- Rows 163136 to 163143. -/
theorem rows040 : run test 163136 8 = true := by decide +kernel
/-- Rows 163144 to 163151. -/
theorem rows041 : run test 163144 8 = true := by decide +kernel
/-- Rows 163152 to 163159. -/
theorem rows042 : run test 163152 8 = true := by decide +kernel
/-- Rows 163160 to 163167. -/
theorem rows043 : run test 163160 8 = true := by decide +kernel
/-- Rows 163168 to 163175. -/
theorem rows044 : run test 163168 8 = true := by decide +kernel
/-- Rows 163176 to 163183. -/
theorem rows045 : run test 163176 8 = true := by decide +kernel
/-- Rows 163184 to 163191. -/
theorem rows046 : run test 163184 8 = true := by decide +kernel
/-- Rows 163192 to 163199. -/
theorem rows047 : run test 163192 8 = true := by decide +kernel
/-- Rows 163200 to 163207. -/
theorem rows048 : run test 163200 8 = true := by decide +kernel
/-- Rows 163208 to 163215. -/
theorem rows049 : run test 163208 8 = true := by decide +kernel
/-- Rows 163216 to 163223. -/
theorem rows050 : run test 163216 8 = true := by decide +kernel
/-- Rows 163224 to 163231. -/
theorem rows051 : run test 163224 8 = true := by decide +kernel
/-- Rows 163232 to 163239. -/
theorem rows052 : run test 163232 8 = true := by decide +kernel
/-- Rows 163240 to 163247. -/
theorem rows053 : run test 163240 8 = true := by decide +kernel
/-- Rows 163248 to 163255. -/
theorem rows054 : run test 163248 8 = true := by decide +kernel
/-- Rows 163256 to 163263. -/
theorem rows055 : run test 163256 8 = true := by decide +kernel
/-- Rows 163264 to 163271. -/
theorem rows056 : run test 163264 8 = true := by decide +kernel
/-- Rows 163272 to 163279. -/
theorem rows057 : run test 163272 8 = true := by decide +kernel
/-- Rows 163280 to 163287. -/
theorem rows058 : run test 163280 8 = true := by decide +kernel
/-- Rows 163288 to 163295. -/
theorem rows059 : run test 163288 8 = true := by decide +kernel
/-- Rows 163296 to 163303. -/
theorem rows060 : run test 163296 8 = true := by decide +kernel
/-- Rows 163304 to 163311. -/
theorem rows061 : run test 163304 8 = true := by decide +kernel
/-- Rows 163312 to 163319. -/
theorem rows062 : run test 163312 8 = true := by decide +kernel
/-- Rows 163320 to 163327. -/
theorem rows063 : run test 163320 8 = true := by decide +kernel
/-- Rows 163328 to 163335. -/
theorem rows064 : run test 163328 8 = true := by decide +kernel
/-- Rows 163336 to 163343. -/
theorem rows065 : run test 163336 8 = true := by decide +kernel
/-- Rows 163344 to 163351. -/
theorem rows066 : run test 163344 8 = true := by decide +kernel
/-- Rows 163352 to 163359. -/
theorem rows067 : run test 163352 8 = true := by decide +kernel
/-- Rows 163360 to 163367. -/
theorem rows068 : run test 163360 8 = true := by decide +kernel
/-- Rows 163368 to 163375. -/
theorem rows069 : run test 163368 8 = true := by decide +kernel
/-- Rows 163376 to 163383. -/
theorem rows070 : run test 163376 8 = true := by decide +kernel
/-- Rows 163384 to 163391. -/
theorem rows071 : run test 163384 8 = true := by decide +kernel
/-- Rows 163392 to 163399. -/
theorem rows072 : run test 163392 8 = true := by decide +kernel
/-- Rows 163400 to 163407. -/
theorem rows073 : run test 163400 8 = true := by decide +kernel
/-- Rows 163408 to 163415. -/
theorem rows074 : run test 163408 8 = true := by decide +kernel
/-- Rows 163416 to 163423. -/
theorem rows075 : run test 163416 8 = true := by decide +kernel
/-- Rows 163424 to 163431. -/
theorem rows076 : run test 163424 8 = true := by decide +kernel
/-- Rows 163432 to 163439. -/
theorem rows077 : run test 163432 8 = true := by decide +kernel
/-- Rows 163440 to 163447. -/
theorem rows078 : run test 163440 8 = true := by decide +kernel
/-- Rows 163448 to 163455. -/
theorem rows079 : run test 163448 8 = true := by decide +kernel
/-- Rows 163456 to 163463. -/
theorem rows080 : run test 163456 8 = true := by decide +kernel
/-- Rows 163464 to 163471. -/
theorem rows081 : run test 163464 8 = true := by decide +kernel
/-- Rows 163472 to 163479. -/
theorem rows082 : run test 163472 8 = true := by decide +kernel
/-- Rows 163480 to 163487. -/
theorem rows083 : run test 163480 8 = true := by decide +kernel
/-- Rows 163488 to 163495. -/
theorem rows084 : run test 163488 8 = true := by decide +kernel
/-- Rows 163496 to 163503. -/
theorem rows085 : run test 163496 8 = true := by decide +kernel
/-- Rows 163504 to 163511. -/
theorem rows086 : run test 163504 8 = true := by decide +kernel
/-- Rows 163512 to 163519. -/
theorem rows087 : run test 163512 8 = true := by decide +kernel
/-- Rows 163520 to 163527. -/
theorem rows088 : run test 163520 8 = true := by decide +kernel
/-- Rows 163528 to 163535. -/
theorem rows089 : run test 163528 8 = true := by decide +kernel
/-- Rows 163536 to 163543. -/
theorem rows090 : run test 163536 8 = true := by decide +kernel
/-- Rows 163544 to 163551. -/
theorem rows091 : run test 163544 8 = true := by decide +kernel
/-- Rows 163552 to 163559. -/
theorem rows092 : run test 163552 8 = true := by decide +kernel
/-- Rows 163560 to 163567. -/
theorem rows093 : run test 163560 8 = true := by decide +kernel
/-- Rows 163568 to 163575. -/
theorem rows094 : run test 163568 8 = true := by decide +kernel
/-- Rows 163576 to 163583. -/
theorem rows095 : run test 163576 8 = true := by decide +kernel
/-- Rows 163584 to 163591. -/
theorem rows096 : run test 163584 8 = true := by decide +kernel
/-- Rows 163592 to 163599. -/
theorem rows097 : run test 163592 8 = true := by decide +kernel
/-- Rows 163600 to 163607. -/
theorem rows098 : run test 163600 8 = true := by decide +kernel
/-- Rows 163608 to 163615. -/
theorem rows099 : run test 163608 8 = true := by decide +kernel
/-- Rows 163616 to 163623. -/
theorem rows100 : run test 163616 8 = true := by decide +kernel
/-- Rows 163624 to 163631. -/
theorem rows101 : run test 163624 8 = true := by decide +kernel
/-- Rows 163632 to 163639. -/
theorem rows102 : run test 163632 8 = true := by decide +kernel
/-- Rows 163640 to 163647. -/
theorem rows103 : run test 163640 8 = true := by decide +kernel
/-- Rows 163648 to 163655. -/
theorem rows104 : run test 163648 8 = true := by decide +kernel
/-- Rows 163656 to 163663. -/
theorem rows105 : run test 163656 8 = true := by decide +kernel
/-- Rows 163664 to 163671. -/
theorem rows106 : run test 163664 8 = true := by decide +kernel
/-- Rows 163672 to 163679. -/
theorem rows107 : run test 163672 8 = true := by decide +kernel
/-- Rows 163680 to 163687. -/
theorem rows108 : run test 163680 8 = true := by decide +kernel
/-- Rows 163688 to 163695. -/
theorem rows109 : run test 163688 8 = true := by decide +kernel
/-- Rows 163696 to 163703. -/
theorem rows110 : run test 163696 8 = true := by decide +kernel
/-- Rows 163704 to 163711. -/
theorem rows111 : run test 163704 8 = true := by decide +kernel
/-- Rows 163712 to 163719. -/
theorem rows112 : run test 163712 8 = true := by decide +kernel
/-- Rows 163720 to 163727. -/
theorem rows113 : run test 163720 8 = true := by decide +kernel
/-- Rows 163728 to 163735. -/
theorem rows114 : run test 163728 8 = true := by decide +kernel
/-- Rows 163736 to 163743. -/
theorem rows115 : run test 163736 8 = true := by decide +kernel
/-- Rows 163744 to 163751. -/
theorem rows116 : run test 163744 8 = true := by decide +kernel
/-- Rows 163752 to 163759. -/
theorem rows117 : run test 163752 8 = true := by decide +kernel
/-- Rows 163760 to 163767. -/
theorem rows118 : run test 163760 8 = true := by decide +kernel
/-- Rows 163768 to 163775. -/
theorem rows119 : run test 163768 8 = true := by decide +kernel
/-- Rows 163776 to 163783. -/
theorem rows120 : run test 163776 8 = true := by decide +kernel
/-- Rows 163784 to 163791. -/
theorem rows121 : run test 163784 8 = true := by decide +kernel
/-- Rows 163792 to 163799. -/
theorem rows122 : run test 163792 8 = true := by decide +kernel
/-- Rows 163800 to 163807. -/
theorem rows123 : run test 163800 8 = true := by decide +kernel
/-- Rows 163808 to 163815. -/
theorem rows124 : run test 163808 8 = true := by decide +kernel
/-- Rows 163816 to 163823. -/
theorem rows125 : run test 163816 8 = true := by decide +kernel
/-- Rows 163824 to 163831. -/
theorem rows126 : run test 163824 8 = true := by decide +kernel
/-- Rows 163832 to 163839. -/
theorem rows127 : run test 163832 8 = true := by decide +kernel

/-- Rows 162816 to 162943 pass. -/
theorem upto0016 : Upto test 162816 128 :=
  Upto.nil (p := test) (a := 162816) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 162816 to 163071 pass. -/
theorem upto0032 : Upto test 162816 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 162816 to 163199 pass. -/
theorem upto0048 : Upto test 162816 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 162816 to 163327 pass. -/
theorem upto0064 : Upto test 162816 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 162816 to 163455 pass. -/
theorem upto0080 : Upto test 162816 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 162816 to 163583 pass. -/
theorem upto0096 : Upto test 162816 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 162816 to 163711 pass. -/
theorem upto0112 : Upto test 162816 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 162816 to 163839 pass. -/
theorem rows : Upto test 162816 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part159
