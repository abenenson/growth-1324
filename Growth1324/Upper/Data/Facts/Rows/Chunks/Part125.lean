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
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093

/-! Rows 128000 to 129023 of the row test, window 125 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part125` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part125
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[314,315,316,415,416,499,500,501,502,503],[125],[39,51,52,62,63],
    [3626,3627,3628,3629,3630,3631,3632,3633,3655,3659,3660,3663,3664,3668,3669,3670,3671,3672,5712,5713,5714,5715,
    5716,5717,5718,5719,5731,5732,5735,5738,5739,5741,5742,5743,5744,5745,5746,7166,7169,7170,7171,7172,7173,7176,
    7177,7178,7179,7180,7181,7182,7183,7184,7185,7186,7187,7188,7189,7190,7191,7192,7193,7194,7195,7196,7197,7198,
    7199,7200,7201,7202,7203,7204,7205,7206,7207,7208,7209,7210,7211,7212,7213,7214,7215,7216,7217,7218,7219,7220,
    7221,7222,7223,7224,7225,7226,7227,7228,7229,7230,7231,7232,7233,7234,7235,7236,7237,7238,7239,7240,7241,7242,
    7243,7244,7245,7246,7247,7248,7249,7250,7251,7252,7253,7254,7255,7256,7257,7258,7259,7260,7261,7262,7263,7264,
    7265,7266,7267,7268,7269,7270,7271,7272,7273,7274,7275,7276,7277,7278,7279,7280,7281,7282,7283,7284,7285,7286,
    7287,7288,7289,7290,7291,7292,7293,7294,7295],[39,51,52,62,63],[344,345,348,349,350,352,353,354,355,487,489,490,
    491,492,563,564,565,566,567],[16,17],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 416 (.fork 316 (.fork 315 (.fork 314 (.one 314 Edges.chunk00314) (.one 315
    Edges.chunk00315)) (.one 316 Edges.chunk00316)) (.fork 415 (.one 415 Edges.chunk00415) (.one 416
    Edges.chunk00416))) (.fork 501 (.fork 500 (.fork 499 (.one 499 Edges.chunk00499) (.one 500 Edges.chunk00500))
    (.one 501 Edges.chunk00501)) (.fork 502 (.one 502 Edges.chunk00502) (.one 503 Edges.chunk00503))))
  gauge := ChunkTree.get (.one 125 Gauges.chunk00125)
  start := ChunkTree.get (.fork 52 (.fork 51 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 51
    OutputStarts.chunk00051)) (.one 52 OutputStarts.chunk00052)) (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63
    OutputStarts.chunk00063)))
  out := ChunkTree.get (.fork 7214 (.fork 7171 (.fork 5714 (.fork 3660 (.fork 3631 (.fork 3628 (.fork 3627
    (.fork 3626 (.one 3626 Outputs.chunk03626) (.one 3627 Outputs.chunk03627)) (.one 3628 Outputs.chunk03628))
    (.fork 3630 (.fork 3629 (.one 3629 Outputs.chunk03629) (.one 3630 Outputs.chunk03630)) (.one 3631
    Outputs.chunk03631))) (.fork 3655 (.fork 3633 (.fork 3632 (.one 3632 Outputs.chunk03632) (.one 3633
    Outputs.chunk03633)) (.one 3655 Outputs.chunk03655)) (.fork 3659 (.one 3659 Outputs.chunk03659) (.one 3660
    Outputs.chunk03660)))) (.fork 3670 (.fork 3668 (.fork 3664 (.fork 3663 (.one 3663 Outputs.chunk03663) (.one 3664
    Outputs.chunk03664)) (.one 3668 Outputs.chunk03668)) (.fork 3669 (.one 3669 Outputs.chunk03669) (.one 3670
    Outputs.chunk03670))) (.fork 5712 (.fork 3672 (.fork 3671 (.one 3671 Outputs.chunk03671) (.one 3672
    Outputs.chunk03672)) (.one 5712 Outputs.chunk05712)) (.fork 5713 (.one 5713 Outputs.chunk05713) (.one 5714
    Outputs.chunk05714))))) (.fork 5739 (.fork 5719 (.fork 5717 (.fork 5716 (.fork 5715 (.one 5715
    Outputs.chunk05715) (.one 5716 Outputs.chunk05716)) (.one 5717 Outputs.chunk05717)) (.fork 5718 (.one 5718
    Outputs.chunk05718) (.one 5719 Outputs.chunk05719))) (.fork 5735 (.fork 5732 (.fork 5731 (.one 5731
    Outputs.chunk05731) (.one 5732 Outputs.chunk05732)) (.one 5735 Outputs.chunk05735)) (.fork 5738 (.one 5738
    Outputs.chunk05738) (.one 5739 Outputs.chunk05739)))) (.fork 5745 (.fork 5743 (.fork 5742 (.fork 5741 (.one 5741
    Outputs.chunk05741) (.one 5742 Outputs.chunk05742)) (.one 5743 Outputs.chunk05743)) (.fork 5744 (.one 5744
    Outputs.chunk05744) (.one 5745 Outputs.chunk05745))) (.fork 7169 (.fork 7166 (.fork 5746 (.one 5746
    Outputs.chunk05746) (.one 7166 Outputs.chunk07166)) (.one 7169 Outputs.chunk07169)) (.fork 7170 (.one 7170
    Outputs.chunk07170) (.one 7171 Outputs.chunk07171)))))) (.fork 7194 (.fork 7184 (.fork 7179 (.fork 7176
    (.fork 7173 (.fork 7172 (.one 7172 Outputs.chunk07172) (.one 7173 Outputs.chunk07173)) (.one 7176
    Outputs.chunk07176)) (.fork 7178 (.fork 7177 (.one 7177 Outputs.chunk07177) (.one 7178 Outputs.chunk07178))
    (.one 7179 Outputs.chunk07179))) (.fork 7182 (.fork 7181 (.fork 7180 (.one 7180 Outputs.chunk07180) (.one 7181
    Outputs.chunk07181)) (.one 7182 Outputs.chunk07182)) (.fork 7183 (.one 7183 Outputs.chunk07183) (.one 7184
    Outputs.chunk07184)))) (.fork 7189 (.fork 7187 (.fork 7186 (.fork 7185 (.one 7185 Outputs.chunk07185) (.one 7186
    Outputs.chunk07186)) (.one 7187 Outputs.chunk07187)) (.fork 7188 (.one 7188 Outputs.chunk07188) (.one 7189
    Outputs.chunk07189))) (.fork 7192 (.fork 7191 (.fork 7190 (.one 7190 Outputs.chunk07190) (.one 7191
    Outputs.chunk07191)) (.one 7192 Outputs.chunk07192)) (.fork 7193 (.one 7193 Outputs.chunk07193) (.one 7194
    Outputs.chunk07194))))) (.fork 7204 (.fork 7199 (.fork 7197 (.fork 7196 (.fork 7195 (.one 7195
    Outputs.chunk07195) (.one 7196 Outputs.chunk07196)) (.one 7197 Outputs.chunk07197)) (.fork 7198 (.one 7198
    Outputs.chunk07198) (.one 7199 Outputs.chunk07199))) (.fork 7202 (.fork 7201 (.fork 7200 (.one 7200
    Outputs.chunk07200) (.one 7201 Outputs.chunk07201)) (.one 7202 Outputs.chunk07202)) (.fork 7203 (.one 7203
    Outputs.chunk07203) (.one 7204 Outputs.chunk07204)))) (.fork 7209 (.fork 7207 (.fork 7206 (.fork 7205 (.one 7205
    Outputs.chunk07205) (.one 7206 Outputs.chunk07206)) (.one 7207 Outputs.chunk07207)) (.fork 7208 (.one 7208
    Outputs.chunk07208) (.one 7209 Outputs.chunk07209))) (.fork 7212 (.fork 7211 (.fork 7210 (.one 7210
    Outputs.chunk07210) (.one 7211 Outputs.chunk07211)) (.one 7212 Outputs.chunk07212)) (.fork 7213 (.one 7213
    Outputs.chunk07213) (.one 7214 Outputs.chunk07214))))))) (.fork 7255 (.fork 7235 (.fork 7225 (.fork 7220
    (.fork 7217 (.fork 7216 (.fork 7215 (.one 7215 Outputs.chunk07215) (.one 7216 Outputs.chunk07216)) (.one 7217
    Outputs.chunk07217)) (.fork 7219 (.fork 7218 (.one 7218 Outputs.chunk07218) (.one 7219 Outputs.chunk07219))
    (.one 7220 Outputs.chunk07220))) (.fork 7223 (.fork 7222 (.fork 7221 (.one 7221 Outputs.chunk07221) (.one 7222
    Outputs.chunk07222)) (.one 7223 Outputs.chunk07223)) (.fork 7224 (.one 7224 Outputs.chunk07224) (.one 7225
    Outputs.chunk07225)))) (.fork 7230 (.fork 7228 (.fork 7227 (.fork 7226 (.one 7226 Outputs.chunk07226) (.one 7227
    Outputs.chunk07227)) (.one 7228 Outputs.chunk07228)) (.fork 7229 (.one 7229 Outputs.chunk07229) (.one 7230
    Outputs.chunk07230))) (.fork 7233 (.fork 7232 (.fork 7231 (.one 7231 Outputs.chunk07231) (.one 7232
    Outputs.chunk07232)) (.one 7233 Outputs.chunk07233)) (.fork 7234 (.one 7234 Outputs.chunk07234) (.one 7235
    Outputs.chunk07235))))) (.fork 7245 (.fork 7240 (.fork 7238 (.fork 7237 (.fork 7236 (.one 7236
    Outputs.chunk07236) (.one 7237 Outputs.chunk07237)) (.one 7238 Outputs.chunk07238)) (.fork 7239 (.one 7239
    Outputs.chunk07239) (.one 7240 Outputs.chunk07240))) (.fork 7243 (.fork 7242 (.fork 7241 (.one 7241
    Outputs.chunk07241) (.one 7242 Outputs.chunk07242)) (.one 7243 Outputs.chunk07243)) (.fork 7244 (.one 7244
    Outputs.chunk07244) (.one 7245 Outputs.chunk07245)))) (.fork 7250 (.fork 7248 (.fork 7247 (.fork 7246 (.one 7246
    Outputs.chunk07246) (.one 7247 Outputs.chunk07247)) (.one 7248 Outputs.chunk07248)) (.fork 7249 (.one 7249
    Outputs.chunk07249) (.one 7250 Outputs.chunk07250))) (.fork 7253 (.fork 7252 (.fork 7251 (.one 7251
    Outputs.chunk07251) (.one 7252 Outputs.chunk07252)) (.one 7253 Outputs.chunk07253)) (.fork 7254 (.one 7254
    Outputs.chunk07254) (.one 7255 Outputs.chunk07255)))))) (.fork 7275 (.fork 7265 (.fork 7260 (.fork 7258
    (.fork 7257 (.fork 7256 (.one 7256 Outputs.chunk07256) (.one 7257 Outputs.chunk07257)) (.one 7258
    Outputs.chunk07258)) (.fork 7259 (.one 7259 Outputs.chunk07259) (.one 7260 Outputs.chunk07260))) (.fork 7263
    (.fork 7262 (.fork 7261 (.one 7261 Outputs.chunk07261) (.one 7262 Outputs.chunk07262)) (.one 7263
    Outputs.chunk07263)) (.fork 7264 (.one 7264 Outputs.chunk07264) (.one 7265 Outputs.chunk07265)))) (.fork 7270
    (.fork 7268 (.fork 7267 (.fork 7266 (.one 7266 Outputs.chunk07266) (.one 7267 Outputs.chunk07267)) (.one 7268
    Outputs.chunk07268)) (.fork 7269 (.one 7269 Outputs.chunk07269) (.one 7270 Outputs.chunk07270))) (.fork 7273
    (.fork 7272 (.fork 7271 (.one 7271 Outputs.chunk07271) (.one 7272 Outputs.chunk07272)) (.one 7273
    Outputs.chunk07273)) (.fork 7274 (.one 7274 Outputs.chunk07274) (.one 7275 Outputs.chunk07275))))) (.fork 7285
    (.fork 7280 (.fork 7278 (.fork 7277 (.fork 7276 (.one 7276 Outputs.chunk07276) (.one 7277 Outputs.chunk07277))
    (.one 7278 Outputs.chunk07278)) (.fork 7279 (.one 7279 Outputs.chunk07279) (.one 7280 Outputs.chunk07280)))
    (.fork 7283 (.fork 7282 (.fork 7281 (.one 7281 Outputs.chunk07281) (.one 7282 Outputs.chunk07282)) (.one 7283
    Outputs.chunk07283)) (.fork 7284 (.one 7284 Outputs.chunk07284) (.one 7285 Outputs.chunk07285)))) (.fork 7290
    (.fork 7288 (.fork 7287 (.fork 7286 (.one 7286 Outputs.chunk07286) (.one 7287 Outputs.chunk07287)) (.one 7288
    Outputs.chunk07288)) (.fork 7289 (.one 7289 Outputs.chunk07289) (.one 7290 Outputs.chunk07290))) (.fork 7293
    (.fork 7292 (.fork 7291 (.one 7291 Outputs.chunk07291) (.one 7292 Outputs.chunk07292)) (.one 7293
    Outputs.chunk07293)) (.fork 7294 (.one 7294 Outputs.chunk07294) (.one 7295 Outputs.chunk07295))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 51 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 51
    CopyStarts.chunk00051)) (.one 52 CopyStarts.chunk00052)) (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63
    CopyStarts.chunk00063)))
  copy := ChunkTree.get (.fork 487 (.fork 350 (.fork 348 (.fork 345 (.fork 344 (.one 344 Copies.chunk00344) (.one 345
    Copies.chunk00345)) (.one 348 Copies.chunk00348)) (.fork 349 (.one 349 Copies.chunk00349) (.one 350
    Copies.chunk00350))) (.fork 354 (.fork 353 (.fork 352 (.one 352 Copies.chunk00352) (.one 353 Copies.chunk00353))
    (.one 354 Copies.chunk00354)) (.fork 355 (.one 355 Copies.chunk00355) (.one 487 Copies.chunk00487)))) (.fork 563
    (.fork 491 (.fork 490 (.fork 489 (.one 489 Copies.chunk00489) (.one 490 Copies.chunk00490)) (.one 491
    Copies.chunk00491)) (.fork 492 (.one 492 Copies.chunk00492) (.one 563 Copies.chunk00563))) (.fork 565 (.fork 564
    (.one 564 Copies.chunk00564) (.one 565 Copies.chunk00565)) (.fork 566 (.one 566 Copies.chunk00566) (.one 567
    Copies.chunk00567)))))
  label := ChunkTree.get (.fork 16 (.one 16 Labels.chunk00016) (.one 17 Labels.chunk00017))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 128000 to 128007. -/
theorem rows000 : run test 128000 8 = true := by decide +kernel
/-- Rows 128008 to 128015. -/
theorem rows001 : run test 128008 8 = true := by decide +kernel
/-- Rows 128016 to 128023. -/
theorem rows002 : run test 128016 8 = true := by decide +kernel
/-- Rows 128024 to 128031. -/
theorem rows003 : run test 128024 8 = true := by decide +kernel
/-- Rows 128032 to 128039. -/
theorem rows004 : run test 128032 8 = true := by decide +kernel
/-- Rows 128040 to 128047. -/
theorem rows005 : run test 128040 8 = true := by decide +kernel
/-- Rows 128048 to 128055. -/
theorem rows006 : run test 128048 8 = true := by decide +kernel
/-- Rows 128056 to 128063. -/
theorem rows007 : run test 128056 8 = true := by decide +kernel
/-- Rows 128064 to 128071. -/
theorem rows008 : run test 128064 8 = true := by decide +kernel
/-- Rows 128072 to 128079. -/
theorem rows009 : run test 128072 8 = true := by decide +kernel
/-- Rows 128080 to 128087. -/
theorem rows010 : run test 128080 8 = true := by decide +kernel
/-- Rows 128088 to 128095. -/
theorem rows011 : run test 128088 8 = true := by decide +kernel
/-- Rows 128096 to 128103. -/
theorem rows012 : run test 128096 8 = true := by decide +kernel
/-- Rows 128104 to 128111. -/
theorem rows013 : run test 128104 8 = true := by decide +kernel
/-- Rows 128112 to 128119. -/
theorem rows014 : run test 128112 8 = true := by decide +kernel
/-- Rows 128120 to 128127. -/
theorem rows015 : run test 128120 8 = true := by decide +kernel
/-- Rows 128128 to 128135. -/
theorem rows016 : run test 128128 8 = true := by decide +kernel
/-- Rows 128136 to 128143. -/
theorem rows017 : run test 128136 8 = true := by decide +kernel
/-- Rows 128144 to 128151. -/
theorem rows018 : run test 128144 8 = true := by decide +kernel
/-- Rows 128152 to 128159. -/
theorem rows019 : run test 128152 8 = true := by decide +kernel
/-- Rows 128160 to 128167. -/
theorem rows020 : run test 128160 8 = true := by decide +kernel
/-- Rows 128168 to 128175. -/
theorem rows021 : run test 128168 8 = true := by decide +kernel
/-- Rows 128176 to 128183. -/
theorem rows022 : run test 128176 8 = true := by decide +kernel
/-- Rows 128184 to 128191. -/
theorem rows023 : run test 128184 8 = true := by decide +kernel
/-- Rows 128192 to 128199. -/
theorem rows024 : run test 128192 8 = true := by decide +kernel
/-- Rows 128200 to 128207. -/
theorem rows025 : run test 128200 8 = true := by decide +kernel
/-- Rows 128208 to 128215. -/
theorem rows026 : run test 128208 8 = true := by decide +kernel
/-- Rows 128216 to 128223. -/
theorem rows027 : run test 128216 8 = true := by decide +kernel
/-- Rows 128224 to 128231. -/
theorem rows028 : run test 128224 8 = true := by decide +kernel
/-- Rows 128232 to 128239. -/
theorem rows029 : run test 128232 8 = true := by decide +kernel
/-- Rows 128240 to 128247. -/
theorem rows030 : run test 128240 8 = true := by decide +kernel
/-- Rows 128248 to 128255. -/
theorem rows031 : run test 128248 8 = true := by decide +kernel
/-- Rows 128256 to 128263. -/
theorem rows032 : run test 128256 8 = true := by decide +kernel
/-- Rows 128264 to 128271. -/
theorem rows033 : run test 128264 8 = true := by decide +kernel
/-- Rows 128272 to 128279. -/
theorem rows034 : run test 128272 8 = true := by decide +kernel
/-- Rows 128280 to 128287. -/
theorem rows035 : run test 128280 8 = true := by decide +kernel
/-- Rows 128288 to 128295. -/
theorem rows036 : run test 128288 8 = true := by decide +kernel
/-- Rows 128296 to 128303. -/
theorem rows037 : run test 128296 8 = true := by decide +kernel
/-- Rows 128304 to 128311. -/
theorem rows038 : run test 128304 8 = true := by decide +kernel
/-- Rows 128312 to 128319. -/
theorem rows039 : run test 128312 8 = true := by decide +kernel
/-- Rows 128320 to 128327. -/
theorem rows040 : run test 128320 8 = true := by decide +kernel
/-- Rows 128328 to 128335. -/
theorem rows041 : run test 128328 8 = true := by decide +kernel
/-- Rows 128336 to 128343. -/
theorem rows042 : run test 128336 8 = true := by decide +kernel
/-- Rows 128344 to 128351. -/
theorem rows043 : run test 128344 8 = true := by decide +kernel
/-- Rows 128352 to 128359. -/
theorem rows044 : run test 128352 8 = true := by decide +kernel
/-- Rows 128360 to 128367. -/
theorem rows045 : run test 128360 8 = true := by decide +kernel
/-- Rows 128368 to 128375. -/
theorem rows046 : run test 128368 8 = true := by decide +kernel
/-- Rows 128376 to 128383. -/
theorem rows047 : run test 128376 8 = true := by decide +kernel
/-- Rows 128384 to 128391. -/
theorem rows048 : run test 128384 8 = true := by decide +kernel
/-- Rows 128392 to 128399. -/
theorem rows049 : run test 128392 8 = true := by decide +kernel
/-- Rows 128400 to 128407. -/
theorem rows050 : run test 128400 8 = true := by decide +kernel
/-- Rows 128408 to 128415. -/
theorem rows051 : run test 128408 8 = true := by decide +kernel
/-- Rows 128416 to 128423. -/
theorem rows052 : run test 128416 8 = true := by decide +kernel
/-- Rows 128424 to 128431. -/
theorem rows053 : run test 128424 8 = true := by decide +kernel
/-- Rows 128432 to 128439. -/
theorem rows054 : run test 128432 8 = true := by decide +kernel
/-- Rows 128440 to 128447. -/
theorem rows055 : run test 128440 8 = true := by decide +kernel
/-- Rows 128448 to 128455. -/
theorem rows056 : run test 128448 8 = true := by decide +kernel
/-- Rows 128456 to 128463. -/
theorem rows057 : run test 128456 8 = true := by decide +kernel
/-- Rows 128464 to 128471. -/
theorem rows058 : run test 128464 8 = true := by decide +kernel
/-- Rows 128472 to 128479. -/
theorem rows059 : run test 128472 8 = true := by decide +kernel
/-- Rows 128480 to 128487. -/
theorem rows060 : run test 128480 8 = true := by decide +kernel
/-- Rows 128488 to 128495. -/
theorem rows061 : run test 128488 8 = true := by decide +kernel
/-- Rows 128496 to 128503. -/
theorem rows062 : run test 128496 8 = true := by decide +kernel
/-- Rows 128504 to 128511. -/
theorem rows063 : run test 128504 8 = true := by decide +kernel
/-- Rows 128512 to 128519. -/
theorem rows064 : run test 128512 8 = true := by decide +kernel
/-- Rows 128520 to 128527. -/
theorem rows065 : run test 128520 8 = true := by decide +kernel
/-- Rows 128528 to 128535. -/
theorem rows066 : run test 128528 8 = true := by decide +kernel
/-- Rows 128536 to 128543. -/
theorem rows067 : run test 128536 8 = true := by decide +kernel
/-- Rows 128544 to 128551. -/
theorem rows068 : run test 128544 8 = true := by decide +kernel
/-- Rows 128552 to 128559. -/
theorem rows069 : run test 128552 8 = true := by decide +kernel
/-- Rows 128560 to 128567. -/
theorem rows070 : run test 128560 8 = true := by decide +kernel
/-- Rows 128568 to 128575. -/
theorem rows071 : run test 128568 8 = true := by decide +kernel
/-- Rows 128576 to 128583. -/
theorem rows072 : run test 128576 8 = true := by decide +kernel
/-- Rows 128584 to 128591. -/
theorem rows073 : run test 128584 8 = true := by decide +kernel
/-- Rows 128592 to 128599. -/
theorem rows074 : run test 128592 8 = true := by decide +kernel
/-- Rows 128600 to 128607. -/
theorem rows075 : run test 128600 8 = true := by decide +kernel
/-- Rows 128608 to 128615. -/
theorem rows076 : run test 128608 8 = true := by decide +kernel
/-- Rows 128616 to 128623. -/
theorem rows077 : run test 128616 8 = true := by decide +kernel
/-- Rows 128624 to 128631. -/
theorem rows078 : run test 128624 8 = true := by decide +kernel
/-- Rows 128632 to 128639. -/
theorem rows079 : run test 128632 8 = true := by decide +kernel
/-- Rows 128640 to 128647. -/
theorem rows080 : run test 128640 8 = true := by decide +kernel
/-- Rows 128648 to 128655. -/
theorem rows081 : run test 128648 8 = true := by decide +kernel
/-- Rows 128656 to 128663. -/
theorem rows082 : run test 128656 8 = true := by decide +kernel
/-- Rows 128664 to 128671. -/
theorem rows083 : run test 128664 8 = true := by decide +kernel
/-- Rows 128672 to 128679. -/
theorem rows084 : run test 128672 8 = true := by decide +kernel
/-- Rows 128680 to 128687. -/
theorem rows085 : run test 128680 8 = true := by decide +kernel
/-- Rows 128688 to 128695. -/
theorem rows086 : run test 128688 8 = true := by decide +kernel
/-- Rows 128696 to 128703. -/
theorem rows087 : run test 128696 8 = true := by decide +kernel
/-- Rows 128704 to 128711. -/
theorem rows088 : run test 128704 8 = true := by decide +kernel
/-- Rows 128712 to 128719. -/
theorem rows089 : run test 128712 8 = true := by decide +kernel
/-- Rows 128720 to 128727. -/
theorem rows090 : run test 128720 8 = true := by decide +kernel
/-- Rows 128728 to 128735. -/
theorem rows091 : run test 128728 8 = true := by decide +kernel
/-- Rows 128736 to 128743. -/
theorem rows092 : run test 128736 8 = true := by decide +kernel
/-- Rows 128744 to 128751. -/
theorem rows093 : run test 128744 8 = true := by decide +kernel
/-- Rows 128752 to 128759. -/
theorem rows094 : run test 128752 8 = true := by decide +kernel
/-- Rows 128760 to 128767. -/
theorem rows095 : run test 128760 8 = true := by decide +kernel
/-- Rows 128768 to 128775. -/
theorem rows096 : run test 128768 8 = true := by decide +kernel
/-- Rows 128776 to 128783. -/
theorem rows097 : run test 128776 8 = true := by decide +kernel
/-- Rows 128784 to 128791. -/
theorem rows098 : run test 128784 8 = true := by decide +kernel
/-- Rows 128792 to 128799. -/
theorem rows099 : run test 128792 8 = true := by decide +kernel
/-- Rows 128800 to 128807. -/
theorem rows100 : run test 128800 8 = true := by decide +kernel
/-- Rows 128808 to 128815. -/
theorem rows101 : run test 128808 8 = true := by decide +kernel
/-- Rows 128816 to 128823. -/
theorem rows102 : run test 128816 8 = true := by decide +kernel
/-- Rows 128824 to 128831. -/
theorem rows103 : run test 128824 8 = true := by decide +kernel
/-- Rows 128832 to 128839. -/
theorem rows104 : run test 128832 8 = true := by decide +kernel
/-- Rows 128840 to 128847. -/
theorem rows105 : run test 128840 8 = true := by decide +kernel
/-- Rows 128848 to 128855. -/
theorem rows106 : run test 128848 8 = true := by decide +kernel
/-- Rows 128856 to 128863. -/
theorem rows107 : run test 128856 8 = true := by decide +kernel
/-- Rows 128864 to 128871. -/
theorem rows108 : run test 128864 8 = true := by decide +kernel
/-- Rows 128872 to 128879. -/
theorem rows109 : run test 128872 8 = true := by decide +kernel
/-- Rows 128880 to 128887. -/
theorem rows110 : run test 128880 8 = true := by decide +kernel
/-- Rows 128888 to 128895. -/
theorem rows111 : run test 128888 8 = true := by decide +kernel
/-- Rows 128896 to 128903. -/
theorem rows112 : run test 128896 8 = true := by decide +kernel
/-- Rows 128904 to 128911. -/
theorem rows113 : run test 128904 8 = true := by decide +kernel
/-- Rows 128912 to 128919. -/
theorem rows114 : run test 128912 8 = true := by decide +kernel
/-- Rows 128920 to 128927. -/
theorem rows115 : run test 128920 8 = true := by decide +kernel
/-- Rows 128928 to 128935. -/
theorem rows116 : run test 128928 8 = true := by decide +kernel
/-- Rows 128936 to 128943. -/
theorem rows117 : run test 128936 8 = true := by decide +kernel
/-- Rows 128944 to 128951. -/
theorem rows118 : run test 128944 8 = true := by decide +kernel
/-- Rows 128952 to 128959. -/
theorem rows119 : run test 128952 8 = true := by decide +kernel
/-- Rows 128960 to 128967. -/
theorem rows120 : run test 128960 8 = true := by decide +kernel
/-- Rows 128968 to 128975. -/
theorem rows121 : run test 128968 8 = true := by decide +kernel
/-- Rows 128976 to 128983. -/
theorem rows122 : run test 128976 8 = true := by decide +kernel
/-- Rows 128984 to 128991. -/
theorem rows123 : run test 128984 8 = true := by decide +kernel
/-- Rows 128992 to 128999. -/
theorem rows124 : run test 128992 8 = true := by decide +kernel
/-- Rows 129000 to 129007. -/
theorem rows125 : run test 129000 8 = true := by decide +kernel
/-- Rows 129008 to 129015. -/
theorem rows126 : run test 129008 8 = true := by decide +kernel
/-- Rows 129016 to 129023. -/
theorem rows127 : run test 129016 8 = true := by decide +kernel

/-- Rows 128000 to 128127 pass. -/
theorem upto0016 : Upto test 128000 128 :=
  Upto.nil (p := test) (a := 128000) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 128000 to 128255 pass. -/
theorem upto0032 : Upto test 128000 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 128000 to 128383 pass. -/
theorem upto0048 : Upto test 128000 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 128000 to 128511 pass. -/
theorem upto0064 : Upto test 128000 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 128000 to 128639 pass. -/
theorem upto0080 : Upto test 128000 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 128000 to 128767 pass. -/
theorem upto0096 : Upto test 128000 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 128000 to 128895 pass. -/
theorem upto0112 : Upto test 128000 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 128000 to 129023 pass. -/
theorem rows : Upto test 128000 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part125
