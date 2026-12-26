import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115

/-! Rows 163840 to 164863 of the row test, window 160 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part160` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part160
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[502,503,504,505,506,638,639,640,641,642,643],[160],[62,63,79,80],
    [7238,7239,7240,7241,7242,7243,7244,7245,7246,7247,7248,7249,7250,7251,7253,7254,7255,7256,7257,7258,7259,7260,
    7261,7262,7263,7264,7265,7266,7267,7268,7269,7270,7271,7272,7273,7274,7275,7276,7277,7278,7279,7280,7281,7282,
    7283,7284,7285,7286,7287,7288,7289,7290,7291,7292,7293,7294,7295,7296,7297,7298,7299,7300,7301,7302,7303,7304,
    7305,7306,7307,7308,7309,7310,7311,7312,7313,7314,7315,7316,7317,7318,7319,7321,7322,7323,7324,7325,7326,7327,
    7328,7329,7331,7332,7333,7334,7335,7336,7337,7338,7339,7340,7341,7342,7343,7344,7345,7346,7347,7348,7349,7350,
    7351,7352,7353,7354,7355,7356,7357,7358,7359,7360,7361,7362,7363,7364,7365,7366,8950,8951,8952,8953,8954,8955,
    8963,8964,8965,8966,8967,8968,8969,8970,8971,8972,8973,8974,8975,8976,8977,8978,8979,8980,8981,8982,8983,8984,
    8985,8986,8987,8988,8989,8990,8991,8992,8993,8994,8995,8996,8997,8998,8999,9000,9001,9002,9003,9004,9005,9006,
    9007,9008,9009,9010,9011,9012,9013,9014,9015,9016,9017,9018,9019],[62,63,79,80],[566,567,568,569,570,571,609,610,
    611,612,613],[19,20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 638 (.fork 504 (.fork 503 (.fork 502 (.one 502 Edges.chunk00502) (.one 503
    Edges.chunk00503)) (.one 504 Edges.chunk00504)) (.fork 506 (.fork 505 (.one 505 Edges.chunk00505) (.one 506
    Edges.chunk00506)) (.one 638 Edges.chunk00638))) (.fork 641 (.fork 640 (.fork 639 (.one 639 Edges.chunk00639)
    (.one 640 Edges.chunk00640)) (.one 641 Edges.chunk00641)) (.fork 642 (.one 642 Edges.chunk00642) (.one 643
    Edges.chunk00643))))
  gauge := ChunkTree.get (.one 160 Gauges.chunk00160)
  start := ChunkTree.get (.fork 63 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63 OutputStarts.chunk00063))
    (.fork 79 (.one 79 OutputStarts.chunk00079) (.one 80 OutputStarts.chunk00080)))
  out := ChunkTree.get (.fork 7335 (.fork 7286 (.fork 7262 (.fork 7249 (.fork 7243 (.fork 7240 (.fork 7239
    (.fork 7238 (.one 7238 Outputs.chunk07238) (.one 7239 Outputs.chunk07239)) (.one 7240 Outputs.chunk07240))
    (.fork 7242 (.fork 7241 (.one 7241 Outputs.chunk07241) (.one 7242 Outputs.chunk07242)) (.one 7243
    Outputs.chunk07243))) (.fork 7246 (.fork 7245 (.fork 7244 (.one 7244 Outputs.chunk07244) (.one 7245
    Outputs.chunk07245)) (.one 7246 Outputs.chunk07246)) (.fork 7248 (.fork 7247 (.one 7247 Outputs.chunk07247)
    (.one 7248 Outputs.chunk07248)) (.one 7249 Outputs.chunk07249)))) (.fork 7256 (.fork 7253 (.fork 7251 (.fork 7250
    (.one 7250 Outputs.chunk07250) (.one 7251 Outputs.chunk07251)) (.one 7253 Outputs.chunk07253)) (.fork 7255
    (.fork 7254 (.one 7254 Outputs.chunk07254) (.one 7255 Outputs.chunk07255)) (.one 7256 Outputs.chunk07256)))
    (.fork 7259 (.fork 7258 (.fork 7257 (.one 7257 Outputs.chunk07257) (.one 7258 Outputs.chunk07258)) (.one 7259
    Outputs.chunk07259)) (.fork 7261 (.fork 7260 (.one 7260 Outputs.chunk07260) (.one 7261 Outputs.chunk07261))
    (.one 7262 Outputs.chunk07262))))) (.fork 7274 (.fork 7268 (.fork 7265 (.fork 7264 (.fork 7263 (.one 7263
    Outputs.chunk07263) (.one 7264 Outputs.chunk07264)) (.one 7265 Outputs.chunk07265)) (.fork 7267 (.fork 7266
    (.one 7266 Outputs.chunk07266) (.one 7267 Outputs.chunk07267)) (.one 7268 Outputs.chunk07268))) (.fork 7271
    (.fork 7270 (.fork 7269 (.one 7269 Outputs.chunk07269) (.one 7270 Outputs.chunk07270)) (.one 7271
    Outputs.chunk07271)) (.fork 7273 (.fork 7272 (.one 7272 Outputs.chunk07272) (.one 7273 Outputs.chunk07273))
    (.one 7274 Outputs.chunk07274)))) (.fork 7280 (.fork 7277 (.fork 7276 (.fork 7275 (.one 7275 Outputs.chunk07275)
    (.one 7276 Outputs.chunk07276)) (.one 7277 Outputs.chunk07277)) (.fork 7279 (.fork 7278 (.one 7278
    Outputs.chunk07278) (.one 7279 Outputs.chunk07279)) (.one 7280 Outputs.chunk07280))) (.fork 7283 (.fork 7282
    (.fork 7281 (.one 7281 Outputs.chunk07281) (.one 7282 Outputs.chunk07282)) (.one 7283 Outputs.chunk07283))
    (.fork 7285 (.fork 7284 (.one 7284 Outputs.chunk07284) (.one 7285 Outputs.chunk07285)) (.one 7286
    Outputs.chunk07286)))))) (.fork 7310 (.fork 7298 (.fork 7292 (.fork 7289 (.fork 7288 (.fork 7287 (.one 7287
    Outputs.chunk07287) (.one 7288 Outputs.chunk07288)) (.one 7289 Outputs.chunk07289)) (.fork 7291 (.fork 7290
    (.one 7290 Outputs.chunk07290) (.one 7291 Outputs.chunk07291)) (.one 7292 Outputs.chunk07292))) (.fork 7295
    (.fork 7294 (.fork 7293 (.one 7293 Outputs.chunk07293) (.one 7294 Outputs.chunk07294)) (.one 7295
    Outputs.chunk07295)) (.fork 7297 (.fork 7296 (.one 7296 Outputs.chunk07296) (.one 7297 Outputs.chunk07297))
    (.one 7298 Outputs.chunk07298)))) (.fork 7304 (.fork 7301 (.fork 7300 (.fork 7299 (.one 7299 Outputs.chunk07299)
    (.one 7300 Outputs.chunk07300)) (.one 7301 Outputs.chunk07301)) (.fork 7303 (.fork 7302 (.one 7302
    Outputs.chunk07302) (.one 7303 Outputs.chunk07303)) (.one 7304 Outputs.chunk07304))) (.fork 7307 (.fork 7306
    (.fork 7305 (.one 7305 Outputs.chunk07305) (.one 7306 Outputs.chunk07306)) (.one 7307 Outputs.chunk07307))
    (.fork 7309 (.fork 7308 (.one 7308 Outputs.chunk07308) (.one 7309 Outputs.chunk07309)) (.one 7310
    Outputs.chunk07310))))) (.fork 7323 (.fork 7316 (.fork 7313 (.fork 7312 (.fork 7311 (.one 7311
    Outputs.chunk07311) (.one 7312 Outputs.chunk07312)) (.one 7313 Outputs.chunk07313)) (.fork 7315 (.fork 7314
    (.one 7314 Outputs.chunk07314) (.one 7315 Outputs.chunk07315)) (.one 7316 Outputs.chunk07316))) (.fork 7319
    (.fork 7318 (.fork 7317 (.one 7317 Outputs.chunk07317) (.one 7318 Outputs.chunk07318)) (.one 7319
    Outputs.chunk07319)) (.fork 7322 (.fork 7321 (.one 7321 Outputs.chunk07321) (.one 7322 Outputs.chunk07322))
    (.one 7323 Outputs.chunk07323)))) (.fork 7329 (.fork 7326 (.fork 7325 (.fork 7324 (.one 7324 Outputs.chunk07324)
    (.one 7325 Outputs.chunk07325)) (.one 7326 Outputs.chunk07326)) (.fork 7328 (.fork 7327 (.one 7327
    Outputs.chunk07327) (.one 7328 Outputs.chunk07328)) (.one 7329 Outputs.chunk07329))) (.fork 7333 (.fork 7332
    (.fork 7331 (.one 7331 Outputs.chunk07331) (.one 7332 Outputs.chunk07332)) (.one 7333 Outputs.chunk07333))
    (.fork 7334 (.one 7334 Outputs.chunk07334) (.one 7335 Outputs.chunk07335))))))) (.fork 8972 (.fork 7359
    (.fork 7347 (.fork 7341 (.fork 7338 (.fork 7337 (.fork 7336 (.one 7336 Outputs.chunk07336) (.one 7337
    Outputs.chunk07337)) (.one 7338 Outputs.chunk07338)) (.fork 7340 (.fork 7339 (.one 7339 Outputs.chunk07339)
    (.one 7340 Outputs.chunk07340)) (.one 7341 Outputs.chunk07341))) (.fork 7344 (.fork 7343 (.fork 7342 (.one 7342
    Outputs.chunk07342) (.one 7343 Outputs.chunk07343)) (.one 7344 Outputs.chunk07344)) (.fork 7346 (.fork 7345
    (.one 7345 Outputs.chunk07345) (.one 7346 Outputs.chunk07346)) (.one 7347 Outputs.chunk07347)))) (.fork 7353
    (.fork 7350 (.fork 7349 (.fork 7348 (.one 7348 Outputs.chunk07348) (.one 7349 Outputs.chunk07349)) (.one 7350
    Outputs.chunk07350)) (.fork 7352 (.fork 7351 (.one 7351 Outputs.chunk07351) (.one 7352 Outputs.chunk07352))
    (.one 7353 Outputs.chunk07353))) (.fork 7356 (.fork 7355 (.fork 7354 (.one 7354 Outputs.chunk07354) (.one 7355
    Outputs.chunk07355)) (.one 7356 Outputs.chunk07356)) (.fork 7358 (.fork 7357 (.one 7357 Outputs.chunk07357)
    (.one 7358 Outputs.chunk07358)) (.one 7359 Outputs.chunk07359))))) (.fork 8954 (.fork 7365 (.fork 7362
    (.fork 7361 (.fork 7360 (.one 7360 Outputs.chunk07360) (.one 7361 Outputs.chunk07361)) (.one 7362
    Outputs.chunk07362)) (.fork 7364 (.fork 7363 (.one 7363 Outputs.chunk07363) (.one 7364 Outputs.chunk07364))
    (.one 7365 Outputs.chunk07365))) (.fork 8951 (.fork 8950 (.fork 7366 (.one 7366 Outputs.chunk07366) (.one 8950
    Outputs.chunk08950)) (.one 8951 Outputs.chunk08951)) (.fork 8953 (.fork 8952 (.one 8952 Outputs.chunk08952)
    (.one 8953 Outputs.chunk08953)) (.one 8954 Outputs.chunk08954)))) (.fork 8967 (.fork 8964 (.fork 8963 (.fork 8955
    (.one 8955 Outputs.chunk08955) (.one 8963 Outputs.chunk08963)) (.one 8964 Outputs.chunk08964)) (.fork 8966
    (.fork 8965 (.one 8965 Outputs.chunk08965) (.one 8966 Outputs.chunk08966)) (.one 8967 Outputs.chunk08967)))
    (.fork 8970 (.fork 8969 (.fork 8968 (.one 8968 Outputs.chunk08968) (.one 8969 Outputs.chunk08969)) (.one 8970
    Outputs.chunk08970)) (.fork 8971 (.one 8971 Outputs.chunk08971) (.one 8972 Outputs.chunk08972)))))) (.fork 8996
    (.fork 8984 (.fork 8978 (.fork 8975 (.fork 8974 (.fork 8973 (.one 8973 Outputs.chunk08973) (.one 8974
    Outputs.chunk08974)) (.one 8975 Outputs.chunk08975)) (.fork 8977 (.fork 8976 (.one 8976 Outputs.chunk08976)
    (.one 8977 Outputs.chunk08977)) (.one 8978 Outputs.chunk08978))) (.fork 8981 (.fork 8980 (.fork 8979 (.one 8979
    Outputs.chunk08979) (.one 8980 Outputs.chunk08980)) (.one 8981 Outputs.chunk08981)) (.fork 8983 (.fork 8982
    (.one 8982 Outputs.chunk08982) (.one 8983 Outputs.chunk08983)) (.one 8984 Outputs.chunk08984)))) (.fork 8990
    (.fork 8987 (.fork 8986 (.fork 8985 (.one 8985 Outputs.chunk08985) (.one 8986 Outputs.chunk08986)) (.one 8987
    Outputs.chunk08987)) (.fork 8989 (.fork 8988 (.one 8988 Outputs.chunk08988) (.one 8989 Outputs.chunk08989))
    (.one 8990 Outputs.chunk08990))) (.fork 8993 (.fork 8992 (.fork 8991 (.one 8991 Outputs.chunk08991) (.one 8992
    Outputs.chunk08992)) (.one 8993 Outputs.chunk08993)) (.fork 8995 (.fork 8994 (.one 8994 Outputs.chunk08994)
    (.one 8995 Outputs.chunk08995)) (.one 8996 Outputs.chunk08996))))) (.fork 9008 (.fork 9002 (.fork 8999
    (.fork 8998 (.fork 8997 (.one 8997 Outputs.chunk08997) (.one 8998 Outputs.chunk08998)) (.one 8999
    Outputs.chunk08999)) (.fork 9001 (.fork 9000 (.one 9000 Outputs.chunk09000) (.one 9001 Outputs.chunk09001))
    (.one 9002 Outputs.chunk09002))) (.fork 9005 (.fork 9004 (.fork 9003 (.one 9003 Outputs.chunk09003) (.one 9004
    Outputs.chunk09004)) (.one 9005 Outputs.chunk09005)) (.fork 9007 (.fork 9006 (.one 9006 Outputs.chunk09006)
    (.one 9007 Outputs.chunk09007)) (.one 9008 Outputs.chunk09008)))) (.fork 9014 (.fork 9011 (.fork 9010 (.fork 9009
    (.one 9009 Outputs.chunk09009) (.one 9010 Outputs.chunk09010)) (.one 9011 Outputs.chunk09011)) (.fork 9013
    (.fork 9012 (.one 9012 Outputs.chunk09012) (.one 9013 Outputs.chunk09013)) (.one 9014 Outputs.chunk09014)))
    (.fork 9017 (.fork 9016 (.fork 9015 (.one 9015 Outputs.chunk09015) (.one 9016 Outputs.chunk09016)) (.one 9017
    Outputs.chunk09017)) (.fork 9018 (.one 9018 Outputs.chunk09018) (.one 9019 Outputs.chunk09019))))))))
  cstart := ChunkTree.get (.fork 63 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63 CopyStarts.chunk00063))
    (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 80 CopyStarts.chunk00080)))
  copy := ChunkTree.get (.fork 571 (.fork 568 (.fork 567 (.fork 566 (.one 566 Copies.chunk00566) (.one 567
    Copies.chunk00567)) (.one 568 Copies.chunk00568)) (.fork 570 (.fork 569 (.one 569 Copies.chunk00569) (.one 570
    Copies.chunk00570)) (.one 571 Copies.chunk00571))) (.fork 611 (.fork 610 (.fork 609 (.one 609 Copies.chunk00609)
    (.one 610 Copies.chunk00610)) (.one 611 Copies.chunk00611)) (.fork 612 (.one 612 Copies.chunk00612) (.one 613
    Copies.chunk00613))))
  label := ChunkTree.get (.fork 19 (.one 19 Labels.chunk00019) (.one 20 Labels.chunk00020))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 163840 to 163847. -/
theorem rows000 : run test 163840 8 = true := by decide +kernel
/-- Rows 163848 to 163855. -/
theorem rows001 : run test 163848 8 = true := by decide +kernel
/-- Rows 163856 to 163863. -/
theorem rows002 : run test 163856 8 = true := by decide +kernel
/-- Rows 163864 to 163871. -/
theorem rows003 : run test 163864 8 = true := by decide +kernel
/-- Rows 163872 to 163879. -/
theorem rows004 : run test 163872 8 = true := by decide +kernel
/-- Rows 163880 to 163887. -/
theorem rows005 : run test 163880 8 = true := by decide +kernel
/-- Rows 163888 to 163895. -/
theorem rows006 : run test 163888 8 = true := by decide +kernel
/-- Rows 163896 to 163903. -/
theorem rows007 : run test 163896 8 = true := by decide +kernel
/-- Rows 163904 to 163911. -/
theorem rows008 : run test 163904 8 = true := by decide +kernel
/-- Rows 163912 to 163919. -/
theorem rows009 : run test 163912 8 = true := by decide +kernel
/-- Rows 163920 to 163927. -/
theorem rows010 : run test 163920 8 = true := by decide +kernel
/-- Rows 163928 to 163935. -/
theorem rows011 : run test 163928 8 = true := by decide +kernel
/-- Rows 163936 to 163943. -/
theorem rows012 : run test 163936 8 = true := by decide +kernel
/-- Rows 163944 to 163951. -/
theorem rows013 : run test 163944 8 = true := by decide +kernel
/-- Rows 163952 to 163959. -/
theorem rows014 : run test 163952 8 = true := by decide +kernel
/-- Rows 163960 to 163967. -/
theorem rows015 : run test 163960 8 = true := by decide +kernel
/-- Rows 163968 to 163975. -/
theorem rows016 : run test 163968 8 = true := by decide +kernel
/-- Rows 163976 to 163983. -/
theorem rows017 : run test 163976 8 = true := by decide +kernel
/-- Rows 163984 to 163991. -/
theorem rows018 : run test 163984 8 = true := by decide +kernel
/-- Rows 163992 to 163999. -/
theorem rows019 : run test 163992 8 = true := by decide +kernel
/-- Rows 164000 to 164007. -/
theorem rows020 : run test 164000 8 = true := by decide +kernel
/-- Rows 164008 to 164015. -/
theorem rows021 : run test 164008 8 = true := by decide +kernel
/-- Rows 164016 to 164023. -/
theorem rows022 : run test 164016 8 = true := by decide +kernel
/-- Rows 164024 to 164031. -/
theorem rows023 : run test 164024 8 = true := by decide +kernel
/-- Rows 164032 to 164039. -/
theorem rows024 : run test 164032 8 = true := by decide +kernel
/-- Rows 164040 to 164047. -/
theorem rows025 : run test 164040 8 = true := by decide +kernel
/-- Rows 164048 to 164055. -/
theorem rows026 : run test 164048 8 = true := by decide +kernel
/-- Rows 164056 to 164063. -/
theorem rows027 : run test 164056 8 = true := by decide +kernel
/-- Rows 164064 to 164071. -/
theorem rows028 : run test 164064 8 = true := by decide +kernel
/-- Rows 164072 to 164079. -/
theorem rows029 : run test 164072 8 = true := by decide +kernel
/-- Rows 164080 to 164087. -/
theorem rows030 : run test 164080 8 = true := by decide +kernel
/-- Rows 164088 to 164095. -/
theorem rows031 : run test 164088 8 = true := by decide +kernel
/-- Rows 164096 to 164103. -/
theorem rows032 : run test 164096 8 = true := by decide +kernel
/-- Rows 164104 to 164111. -/
theorem rows033 : run test 164104 8 = true := by decide +kernel
/-- Rows 164112 to 164119. -/
theorem rows034 : run test 164112 8 = true := by decide +kernel
/-- Rows 164120 to 164127. -/
theorem rows035 : run test 164120 8 = true := by decide +kernel
/-- Rows 164128 to 164135. -/
theorem rows036 : run test 164128 8 = true := by decide +kernel
/-- Rows 164136 to 164143. -/
theorem rows037 : run test 164136 8 = true := by decide +kernel
/-- Rows 164144 to 164151. -/
theorem rows038 : run test 164144 8 = true := by decide +kernel
/-- Rows 164152 to 164159. -/
theorem rows039 : run test 164152 8 = true := by decide +kernel
/-- Rows 164160 to 164167. -/
theorem rows040 : run test 164160 8 = true := by decide +kernel
/-- Rows 164168 to 164175. -/
theorem rows041 : run test 164168 8 = true := by decide +kernel
/-- Rows 164176 to 164183. -/
theorem rows042 : run test 164176 8 = true := by decide +kernel
/-- Rows 164184 to 164191. -/
theorem rows043 : run test 164184 8 = true := by decide +kernel
/-- Rows 164192 to 164199. -/
theorem rows044 : run test 164192 8 = true := by decide +kernel
/-- Rows 164200 to 164207. -/
theorem rows045 : run test 164200 8 = true := by decide +kernel
/-- Rows 164208 to 164215. -/
theorem rows046 : run test 164208 8 = true := by decide +kernel
/-- Rows 164216 to 164223. -/
theorem rows047 : run test 164216 8 = true := by decide +kernel
/-- Rows 164224 to 164231. -/
theorem rows048 : run test 164224 8 = true := by decide +kernel
/-- Rows 164232 to 164239. -/
theorem rows049 : run test 164232 8 = true := by decide +kernel
/-- Rows 164240 to 164247. -/
theorem rows050 : run test 164240 8 = true := by decide +kernel
/-- Rows 164248 to 164255. -/
theorem rows051 : run test 164248 8 = true := by decide +kernel
/-- Rows 164256 to 164263. -/
theorem rows052 : run test 164256 8 = true := by decide +kernel
/-- Rows 164264 to 164271. -/
theorem rows053 : run test 164264 8 = true := by decide +kernel
/-- Rows 164272 to 164279. -/
theorem rows054 : run test 164272 8 = true := by decide +kernel
/-- Rows 164280 to 164287. -/
theorem rows055 : run test 164280 8 = true := by decide +kernel
/-- Rows 164288 to 164295. -/
theorem rows056 : run test 164288 8 = true := by decide +kernel
/-- Rows 164296 to 164303. -/
theorem rows057 : run test 164296 8 = true := by decide +kernel
/-- Rows 164304 to 164311. -/
theorem rows058 : run test 164304 8 = true := by decide +kernel
/-- Rows 164312 to 164319. -/
theorem rows059 : run test 164312 8 = true := by decide +kernel
/-- Rows 164320 to 164327. -/
theorem rows060 : run test 164320 8 = true := by decide +kernel
/-- Rows 164328 to 164335. -/
theorem rows061 : run test 164328 8 = true := by decide +kernel
/-- Rows 164336 to 164343. -/
theorem rows062 : run test 164336 8 = true := by decide +kernel
/-- Rows 164344 to 164351. -/
theorem rows063 : run test 164344 8 = true := by decide +kernel
/-- Rows 164352 to 164359. -/
theorem rows064 : run test 164352 8 = true := by decide +kernel
/-- Rows 164360 to 164367. -/
theorem rows065 : run test 164360 8 = true := by decide +kernel
/-- Rows 164368 to 164375. -/
theorem rows066 : run test 164368 8 = true := by decide +kernel
/-- Rows 164376 to 164383. -/
theorem rows067 : run test 164376 8 = true := by decide +kernel
/-- Rows 164384 to 164391. -/
theorem rows068 : run test 164384 8 = true := by decide +kernel
/-- Rows 164392 to 164399. -/
theorem rows069 : run test 164392 8 = true := by decide +kernel
/-- Rows 164400 to 164407. -/
theorem rows070 : run test 164400 8 = true := by decide +kernel
/-- Rows 164408 to 164415. -/
theorem rows071 : run test 164408 8 = true := by decide +kernel
/-- Rows 164416 to 164423. -/
theorem rows072 : run test 164416 8 = true := by decide +kernel
/-- Rows 164424 to 164431. -/
theorem rows073 : run test 164424 8 = true := by decide +kernel
/-- Rows 164432 to 164439. -/
theorem rows074 : run test 164432 8 = true := by decide +kernel
/-- Rows 164440 to 164447. -/
theorem rows075 : run test 164440 8 = true := by decide +kernel
/-- Rows 164448 to 164455. -/
theorem rows076 : run test 164448 8 = true := by decide +kernel
/-- Rows 164456 to 164463. -/
theorem rows077 : run test 164456 8 = true := by decide +kernel
/-- Rows 164464 to 164471. -/
theorem rows078 : run test 164464 8 = true := by decide +kernel
/-- Rows 164472 to 164479. -/
theorem rows079 : run test 164472 8 = true := by decide +kernel
/-- Rows 164480 to 164487. -/
theorem rows080 : run test 164480 8 = true := by decide +kernel
/-- Rows 164488 to 164495. -/
theorem rows081 : run test 164488 8 = true := by decide +kernel
/-- Rows 164496 to 164503. -/
theorem rows082 : run test 164496 8 = true := by decide +kernel
/-- Rows 164504 to 164511. -/
theorem rows083 : run test 164504 8 = true := by decide +kernel
/-- Rows 164512 to 164519. -/
theorem rows084 : run test 164512 8 = true := by decide +kernel
/-- Rows 164520 to 164527. -/
theorem rows085 : run test 164520 8 = true := by decide +kernel
/-- Rows 164528 to 164535. -/
theorem rows086 : run test 164528 8 = true := by decide +kernel
/-- Rows 164536 to 164543. -/
theorem rows087 : run test 164536 8 = true := by decide +kernel
/-- Rows 164544 to 164551. -/
theorem rows088 : run test 164544 8 = true := by decide +kernel
/-- Rows 164552 to 164559. -/
theorem rows089 : run test 164552 8 = true := by decide +kernel
/-- Rows 164560 to 164567. -/
theorem rows090 : run test 164560 8 = true := by decide +kernel
/-- Rows 164568 to 164575. -/
theorem rows091 : run test 164568 8 = true := by decide +kernel
/-- Rows 164576 to 164583. -/
theorem rows092 : run test 164576 8 = true := by decide +kernel
/-- Rows 164584 to 164591. -/
theorem rows093 : run test 164584 8 = true := by decide +kernel
/-- Rows 164592 to 164599. -/
theorem rows094 : run test 164592 8 = true := by decide +kernel
/-- Rows 164600 to 164607. -/
theorem rows095 : run test 164600 8 = true := by decide +kernel
/-- Rows 164608 to 164615. -/
theorem rows096 : run test 164608 8 = true := by decide +kernel
/-- Rows 164616 to 164623. -/
theorem rows097 : run test 164616 8 = true := by decide +kernel
/-- Rows 164624 to 164631. -/
theorem rows098 : run test 164624 8 = true := by decide +kernel
/-- Rows 164632 to 164639. -/
theorem rows099 : run test 164632 8 = true := by decide +kernel
/-- Rows 164640 to 164647. -/
theorem rows100 : run test 164640 8 = true := by decide +kernel
/-- Rows 164648 to 164655. -/
theorem rows101 : run test 164648 8 = true := by decide +kernel
/-- Rows 164656 to 164663. -/
theorem rows102 : run test 164656 8 = true := by decide +kernel
/-- Rows 164664 to 164671. -/
theorem rows103 : run test 164664 8 = true := by decide +kernel
/-- Rows 164672 to 164679. -/
theorem rows104 : run test 164672 8 = true := by decide +kernel
/-- Rows 164680 to 164687. -/
theorem rows105 : run test 164680 8 = true := by decide +kernel
/-- Rows 164688 to 164695. -/
theorem rows106 : run test 164688 8 = true := by decide +kernel
/-- Rows 164696 to 164703. -/
theorem rows107 : run test 164696 8 = true := by decide +kernel
/-- Rows 164704 to 164711. -/
theorem rows108 : run test 164704 8 = true := by decide +kernel
/-- Rows 164712 to 164719. -/
theorem rows109 : run test 164712 8 = true := by decide +kernel
/-- Rows 164720 to 164727. -/
theorem rows110 : run test 164720 8 = true := by decide +kernel
/-- Rows 164728 to 164735. -/
theorem rows111 : run test 164728 8 = true := by decide +kernel
/-- Rows 164736 to 164743. -/
theorem rows112 : run test 164736 8 = true := by decide +kernel
/-- Rows 164744 to 164751. -/
theorem rows113 : run test 164744 8 = true := by decide +kernel
/-- Rows 164752 to 164759. -/
theorem rows114 : run test 164752 8 = true := by decide +kernel
/-- Rows 164760 to 164767. -/
theorem rows115 : run test 164760 8 = true := by decide +kernel
/-- Rows 164768 to 164775. -/
theorem rows116 : run test 164768 8 = true := by decide +kernel
/-- Rows 164776 to 164783. -/
theorem rows117 : run test 164776 8 = true := by decide +kernel
/-- Rows 164784 to 164791. -/
theorem rows118 : run test 164784 8 = true := by decide +kernel
/-- Rows 164792 to 164799. -/
theorem rows119 : run test 164792 8 = true := by decide +kernel
/-- Rows 164800 to 164807. -/
theorem rows120 : run test 164800 8 = true := by decide +kernel
/-- Rows 164808 to 164815. -/
theorem rows121 : run test 164808 8 = true := by decide +kernel
/-- Rows 164816 to 164823. -/
theorem rows122 : run test 164816 8 = true := by decide +kernel
/-- Rows 164824 to 164831. -/
theorem rows123 : run test 164824 8 = true := by decide +kernel
/-- Rows 164832 to 164839. -/
theorem rows124 : run test 164832 8 = true := by decide +kernel
/-- Rows 164840 to 164847. -/
theorem rows125 : run test 164840 8 = true := by decide +kernel
/-- Rows 164848 to 164855. -/
theorem rows126 : run test 164848 8 = true := by decide +kernel
/-- Rows 164856 to 164863. -/
theorem rows127 : run test 164856 8 = true := by decide +kernel

/-- Rows 163840 to 163967 pass. -/
theorem upto0016 : Upto test 163840 128 :=
  Upto.nil (p := test) (a := 163840) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 163840 to 164095 pass. -/
theorem upto0032 : Upto test 163840 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 163840 to 164223 pass. -/
theorem upto0048 : Upto test 163840 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 163840 to 164351 pass. -/
theorem upto0064 : Upto test 163840 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 163840 to 164479 pass. -/
theorem upto0080 : Upto test 163840 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 163840 to 164607 pass. -/
theorem upto0096 : Upto test 163840 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 163840 to 164735 pass. -/
theorem upto0112 : Upto test 163840 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 163840 to 164863 pass. -/
theorem rows : Upto test 163840 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part160
