module
public import Growth1324.Upper.Data.Copies.Records.Part002
public import Growth1324.Upper.Data.Copies.Starts.Part000
public import Growth1324.Upper.Data.Rows.Blocks.Part000
public import Growth1324.Upper.Data.Labels.Copies.Part000
public import Growth1324.Upper.Data.Rows.OutputStarts.Part000
public import Growth1324.Upper.Data.Rows.Outputs.Part014
public import Growth1324.Upper.Data.Rows.Outputs.Part015
public import Growth1324.Upper.Data.Rows.Outputs.Part016
public import Growth1324.Upper.Data.Rows.Outputs.Part017
public import Growth1324.Upper.Data.Rows.Outputs.Part018
public import Growth1324.Upper.Data.Rows.Outputs.Part019

/-! The records that copy window 2 and the label marks read, at the fixed chunk sizes.
Each one is a name of a chunk of the record files and holds no second copy. -/

@[expose] public section
namespace WindowRaw
open Growth1324.Upper.Data.Decode

noncomputable def edge00032 : Nat := Edges.chunk00032
noncomputable def edge00033 : Nat := Edges.chunk00033
noncomputable def edge00034 : Nat := Edges.chunk00034
noncomputable def edge00035 : Nat := Edges.chunk00035
noncomputable def edge00036 : Nat := Edges.chunk00036
noncomputable def edge00037 : Nat := Edges.chunk00037
noncomputable def edge00038 : Nat := Edges.chunk00038
noncomputable def edge00039 : Nat := Edges.chunk00039
noncomputable def edge00040 : Nat := Edges.chunk00040
noncomputable def edge00041 : Nat := Edges.chunk00041
noncomputable def edge00042 : Nat := Edges.chunk00042
noncomputable def edge00043 : Nat := Edges.chunk00043
noncomputable def edge00044 : Nat := Edges.chunk00044
noncomputable def edge00045 : Nat := Edges.chunk00045
noncomputable def edge00046 : Nat := Edges.chunk00046
noncomputable def edge00047 : Nat := Edges.chunk00047
noncomputable def start00004 : Nat := OutputStarts.chunk00004
noncomputable def start00005 : Nat := OutputStarts.chunk00005
noncomputable def cstart00004 : Nat := CopyStarts.chunk00004
noncomputable def cstart00005 : Nat := CopyStarts.chunk00005
noncomputable def out01099 : Nat := Outputs.chunk01099
noncomputable def out01101 : Nat := Outputs.chunk01101
noncomputable def out01102 : Nat := Outputs.chunk01102
noncomputable def out01103 : Nat := Outputs.chunk01103
noncomputable def out01104 : Nat := Outputs.chunk01104
noncomputable def out01112 : Nat := Outputs.chunk01112
noncomputable def out01119 : Nat := Outputs.chunk01119
noncomputable def out01127 : Nat := Outputs.chunk01127
noncomputable def out01141 : Nat := Outputs.chunk01141
noncomputable def out01148 : Nat := Outputs.chunk01148
noncomputable def out01149 : Nat := Outputs.chunk01149
noncomputable def out01156 : Nat := Outputs.chunk01156
noncomputable def out01157 : Nat := Outputs.chunk01157
noncomputable def out01170 : Nat := Outputs.chunk01170
noncomputable def out01184 : Nat := Outputs.chunk01184
noncomputable def out01191 : Nat := Outputs.chunk01191
noncomputable def out01192 : Nat := Outputs.chunk01192
noncomputable def out01200 : Nat := Outputs.chunk01200
noncomputable def out01206 : Nat := Outputs.chunk01206
noncomputable def out01207 : Nat := Outputs.chunk01207
noncomputable def out01209 : Nat := Outputs.chunk01209
noncomputable def out01210 : Nat := Outputs.chunk01210
noncomputable def out01212 : Nat := Outputs.chunk01212
noncomputable def out01213 : Nat := Outputs.chunk01213
noncomputable def out01214 : Nat := Outputs.chunk01214
noncomputable def out01215 : Nat := Outputs.chunk01215
noncomputable def out01216 : Nat := Outputs.chunk01216
noncomputable def out01217 : Nat := Outputs.chunk01217
noncomputable def out01218 : Nat := Outputs.chunk01218
noncomputable def out01219 : Nat := Outputs.chunk01219
noncomputable def out01220 : Nat := Outputs.chunk01220
noncomputable def out01221 : Nat := Outputs.chunk01221
noncomputable def out01223 : Nat := Outputs.chunk01223
noncomputable def out01225 : Nat := Outputs.chunk01225
noncomputable def out01226 : Nat := Outputs.chunk01226
noncomputable def out01233 : Nat := Outputs.chunk01233
noncomputable def out01234 : Nat := Outputs.chunk01234
noncomputable def out01235 : Nat := Outputs.chunk01235
noncomputable def out01237 : Nat := Outputs.chunk01237
noncomputable def out01238 : Nat := Outputs.chunk01238
noncomputable def out01240 : Nat := Outputs.chunk01240
noncomputable def out01247 : Nat := Outputs.chunk01247
noncomputable def out01248 : Nat := Outputs.chunk01248
noncomputable def out01249 : Nat := Outputs.chunk01249
noncomputable def out01252 : Nat := Outputs.chunk01252
noncomputable def out01259 : Nat := Outputs.chunk01259
noncomputable def out01261 : Nat := Outputs.chunk01261
noncomputable def out01269 : Nat := Outputs.chunk01269
noncomputable def out01276 : Nat := Outputs.chunk01276
noncomputable def out01291 : Nat := Outputs.chunk01291
noncomputable def out01293 : Nat := Outputs.chunk01293
noncomputable def out01294 : Nat := Outputs.chunk01294
noncomputable def out01295 : Nat := Outputs.chunk01295
noncomputable def out01296 : Nat := Outputs.chunk01296
noncomputable def out01299 : Nat := Outputs.chunk01299
noncomputable def out01300 : Nat := Outputs.chunk01300
noncomputable def out01307 : Nat := Outputs.chunk01307
noncomputable def out01309 : Nat := Outputs.chunk01309
noncomputable def out01311 : Nat := Outputs.chunk01311
noncomputable def out01312 : Nat := Outputs.chunk01312
noncomputable def out01320 : Nat := Outputs.chunk01320
noncomputable def out01322 : Nat := Outputs.chunk01322
noncomputable def out01329 : Nat := Outputs.chunk01329
noncomputable def out01351 : Nat := Outputs.chunk01351
noncomputable def out01352 : Nat := Outputs.chunk01352
noncomputable def out01354 : Nat := Outputs.chunk01354
noncomputable def out01356 : Nat := Outputs.chunk01356
noncomputable def out01363 : Nat := Outputs.chunk01363
noncomputable def out01371 : Nat := Outputs.chunk01371
noncomputable def out01378 : Nat := Outputs.chunk01378
noncomputable def out01393 : Nat := Outputs.chunk01393
noncomputable def out01400 : Nat := Outputs.chunk01400
noncomputable def out01407 : Nat := Outputs.chunk01407
noncomputable def out01408 : Nat := Outputs.chunk01408
noncomputable def out01422 : Nat := Outputs.chunk01422
noncomputable def out01430 : Nat := Outputs.chunk01430
noncomputable def out01443 : Nat := Outputs.chunk01443
noncomputable def out01444 : Nat := Outputs.chunk01444
noncomputable def out01457 : Nat := Outputs.chunk01457
noncomputable def out01458 : Nat := Outputs.chunk01458
noncomputable def out01460 : Nat := Outputs.chunk01460
noncomputable def out01461 : Nat := Outputs.chunk01461
noncomputable def out01463 : Nat := Outputs.chunk01463
noncomputable def out01464 : Nat := Outputs.chunk01464
noncomputable def out01465 : Nat := Outputs.chunk01465
noncomputable def out01466 : Nat := Outputs.chunk01466
noncomputable def out01467 : Nat := Outputs.chunk01467
noncomputable def out01469 : Nat := Outputs.chunk01469
noncomputable def out01470 : Nat := Outputs.chunk01470
noncomputable def out01471 : Nat := Outputs.chunk01471
noncomputable def out01479 : Nat := Outputs.chunk01479
noncomputable def out01487 : Nat := Outputs.chunk01487
noncomputable def out01494 : Nat := Outputs.chunk01494
noncomputable def out01502 : Nat := Outputs.chunk01502
noncomputable def out01510 : Nat := Outputs.chunk01510
noncomputable def out01516 : Nat := Outputs.chunk01516
noncomputable def out01531 : Nat := Outputs.chunk01531
noncomputable def copy00180 : Nat := Copies.chunk00180
noncomputable def copy00181 : Nat := Copies.chunk00181
noncomputable def copy00182 : Nat := Copies.chunk00182
noncomputable def copy00183 : Nat := Copies.chunk00183
noncomputable def copy00184 : Nat := Copies.chunk00184
noncomputable def copy00185 : Nat := Copies.chunk00185
noncomputable def copy00186 : Nat := Copies.chunk00186
noncomputable def copy00187 : Nat := Copies.chunk00187
noncomputable def copy00188 : Nat := Copies.chunk00188
noncomputable def copy00189 : Nat := Copies.chunk00189
noncomputable def copy00190 : Nat := Copies.chunk00190
noncomputable def labc00000 : Nat := LabelFlags.chunk00000
noncomputable def labc00001 : Nat := LabelFlags.chunk00001
noncomputable def labc00002 : Nat := LabelFlags.chunk00002
noncomputable def labc00003 : Nat := LabelFlags.chunk00003

end WindowRaw
