import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069

/-! Rows 100352 to 101375 of the row test, window 98 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part098` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part098
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[366,367,368,369,381,382,383,388,390,391,392,393,394,395],[98],[45,46,
    47,48,49],[5015,5016,5017,5018,5019,5020,5021,5022,5023,5024,5025,5026,5027,5028,5029,5030,5031,5032,5033,5034,
    5035,5036,5037,5038,5039,5040,5041,5042,5043,5044,5045,5046,5047,5048,5049,5050,5051,5052,5053,5054,5055,5056,
    5057,5058,5059,5060,5061,5062,5063,5064,5065,5066,5067,5068,5069,5070,5071,5072,5073,5074,5075,5076,5077,5078,
    5079,5080,5081,5082,5083,5084,5085,5086,5087,5088,5089,5090,5091,5092,5093,5188,5189,5190,5191,5192,5193,5194,
    5195,5196,5197,5198,5199,5200,5201,5202,5203,5204,5205,5206,5207,5208,5209,5210,5211,5212,5213,5214,5215,5216,
    5217,5218,5219,5220,5221,5222,5223,5224,5225,5226,5227,5228,5229,5230,5231,5232,5233,5234,5235,5236,5237,5322,
    5323,5324,5325,5326,5327,5328,5329,5330,5331,5332,5333,5348,5350,5351,5352,5353,5363,5364,5365,5366,5367,5368,
    5369,5370,5371,5372,5373,5374,5375,5376,5377,5378,5379,5380,5381,5382,5383,5384,5385,5386,5387,5388,5389,5390,
    5391,5392,5393,5394,5395],[45,47,48,49],[430,431,432,440],[8],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 383 (.fork 369 (.fork 367 (.fork 366 (.one 366 Edges.chunk00366) (.one 367
    Edges.chunk00367)) (.fork 368 (.one 368 Edges.chunk00368) (.one 369 Edges.chunk00369))) (.fork 382 (.fork 381
    (.one 381 Edges.chunk00381) (.one 382 Edges.chunk00382)) (.one 383 Edges.chunk00383))) (.fork 392 (.fork 390
    (.fork 388 (.one 388 Edges.chunk00388) (.one 390 Edges.chunk00390)) (.fork 391 (.one 391 Edges.chunk00391)
    (.one 392 Edges.chunk00392))) (.fork 394 (.fork 393 (.one 393 Edges.chunk00393) (.one 394 Edges.chunk00394))
    (.one 395 Edges.chunk00395))))
  gauge := ChunkTree.get (.one 98 Gauges.chunk00098)
  start := ChunkTree.get (.fork 47 (.fork 46 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 46
    OutputStarts.chunk00046)) (.one 47 OutputStarts.chunk00047)) (.fork 48 (.one 48 OutputStarts.chunk00048) (.one 49
    OutputStarts.chunk00049)))
  out := ChunkTree.get (.fork 5198 (.fork 5059 (.fork 5037 (.fork 5026 (.fork 5020 (.fork 5017 (.fork 5016
    (.fork 5015 (.one 5015 Outputs.chunk05015) (.one 5016 Outputs.chunk05016)) (.one 5017 Outputs.chunk05017))
    (.fork 5019 (.fork 5018 (.one 5018 Outputs.chunk05018) (.one 5019 Outputs.chunk05019)) (.one 5020
    Outputs.chunk05020))) (.fork 5023 (.fork 5022 (.fork 5021 (.one 5021 Outputs.chunk05021) (.one 5022
    Outputs.chunk05022)) (.one 5023 Outputs.chunk05023)) (.fork 5025 (.fork 5024 (.one 5024 Outputs.chunk05024)
    (.one 5025 Outputs.chunk05025)) (.one 5026 Outputs.chunk05026)))) (.fork 5032 (.fork 5029 (.fork 5028 (.fork 5027
    (.one 5027 Outputs.chunk05027) (.one 5028 Outputs.chunk05028)) (.one 5029 Outputs.chunk05029)) (.fork 5031
    (.fork 5030 (.one 5030 Outputs.chunk05030) (.one 5031 Outputs.chunk05031)) (.one 5032 Outputs.chunk05032)))
    (.fork 5035 (.fork 5034 (.fork 5033 (.one 5033 Outputs.chunk05033) (.one 5034 Outputs.chunk05034)) (.one 5035
    Outputs.chunk05035)) (.fork 5036 (.one 5036 Outputs.chunk05036) (.one 5037 Outputs.chunk05037))))) (.fork 5048
    (.fork 5043 (.fork 5040 (.fork 5039 (.fork 5038 (.one 5038 Outputs.chunk05038) (.one 5039 Outputs.chunk05039))
    (.one 5040 Outputs.chunk05040)) (.fork 5042 (.fork 5041 (.one 5041 Outputs.chunk05041) (.one 5042
    Outputs.chunk05042)) (.one 5043 Outputs.chunk05043))) (.fork 5046 (.fork 5045 (.fork 5044 (.one 5044
    Outputs.chunk05044) (.one 5045 Outputs.chunk05045)) (.one 5046 Outputs.chunk05046)) (.fork 5047 (.one 5047
    Outputs.chunk05047) (.one 5048 Outputs.chunk05048)))) (.fork 5054 (.fork 5051 (.fork 5050 (.fork 5049 (.one 5049
    Outputs.chunk05049) (.one 5050 Outputs.chunk05050)) (.one 5051 Outputs.chunk05051)) (.fork 5053 (.fork 5052
    (.one 5052 Outputs.chunk05052) (.one 5053 Outputs.chunk05053)) (.one 5054 Outputs.chunk05054))) (.fork 5057
    (.fork 5056 (.fork 5055 (.one 5055 Outputs.chunk05055) (.one 5056 Outputs.chunk05056)) (.one 5057
    Outputs.chunk05057)) (.fork 5058 (.one 5058 Outputs.chunk05058) (.one 5059 Outputs.chunk05059)))))) (.fork 5082
    (.fork 5071 (.fork 5065 (.fork 5062 (.fork 5061 (.fork 5060 (.one 5060 Outputs.chunk05060) (.one 5061
    Outputs.chunk05061)) (.one 5062 Outputs.chunk05062)) (.fork 5064 (.fork 5063 (.one 5063 Outputs.chunk05063)
    (.one 5064 Outputs.chunk05064)) (.one 5065 Outputs.chunk05065))) (.fork 5068 (.fork 5067 (.fork 5066 (.one 5066
    Outputs.chunk05066) (.one 5067 Outputs.chunk05067)) (.one 5068 Outputs.chunk05068)) (.fork 5070 (.fork 5069
    (.one 5069 Outputs.chunk05069) (.one 5070 Outputs.chunk05070)) (.one 5071 Outputs.chunk05071)))) (.fork 5077
    (.fork 5074 (.fork 5073 (.fork 5072 (.one 5072 Outputs.chunk05072) (.one 5073 Outputs.chunk05073)) (.one 5074
    Outputs.chunk05074)) (.fork 5076 (.fork 5075 (.one 5075 Outputs.chunk05075) (.one 5076 Outputs.chunk05076))
    (.one 5077 Outputs.chunk05077))) (.fork 5080 (.fork 5079 (.fork 5078 (.one 5078 Outputs.chunk05078) (.one 5079
    Outputs.chunk05079)) (.one 5080 Outputs.chunk05080)) (.fork 5081 (.one 5081 Outputs.chunk05081) (.one 5082
    Outputs.chunk05082))))) (.fork 5093 (.fork 5088 (.fork 5085 (.fork 5084 (.fork 5083 (.one 5083
    Outputs.chunk05083) (.one 5084 Outputs.chunk05084)) (.one 5085 Outputs.chunk05085)) (.fork 5087 (.fork 5086
    (.one 5086 Outputs.chunk05086) (.one 5087 Outputs.chunk05087)) (.one 5088 Outputs.chunk05088))) (.fork 5091
    (.fork 5090 (.fork 5089 (.one 5089 Outputs.chunk05089) (.one 5090 Outputs.chunk05090)) (.one 5091
    Outputs.chunk05091)) (.fork 5092 (.one 5092 Outputs.chunk05092) (.one 5093 Outputs.chunk05093)))) (.fork 5193
    (.fork 5190 (.fork 5189 (.fork 5188 (.one 5188 Outputs.chunk05188) (.one 5189 Outputs.chunk05189)) (.one 5190
    Outputs.chunk05190)) (.fork 5192 (.fork 5191 (.one 5191 Outputs.chunk05191) (.one 5192 Outputs.chunk05192))
    (.one 5193 Outputs.chunk05193))) (.fork 5196 (.fork 5195 (.fork 5194 (.one 5194 Outputs.chunk05194) (.one 5195
    Outputs.chunk05195)) (.one 5196 Outputs.chunk05196)) (.fork 5197 (.one 5197 Outputs.chunk05197) (.one 5198
    Outputs.chunk05198))))))) (.fork 5327 (.fork 5221 (.fork 5210 (.fork 5204 (.fork 5201 (.fork 5200 (.fork 5199
    (.one 5199 Outputs.chunk05199) (.one 5200 Outputs.chunk05200)) (.one 5201 Outputs.chunk05201)) (.fork 5203
    (.fork 5202 (.one 5202 Outputs.chunk05202) (.one 5203 Outputs.chunk05203)) (.one 5204 Outputs.chunk05204)))
    (.fork 5207 (.fork 5206 (.fork 5205 (.one 5205 Outputs.chunk05205) (.one 5206 Outputs.chunk05206)) (.one 5207
    Outputs.chunk05207)) (.fork 5209 (.fork 5208 (.one 5208 Outputs.chunk05208) (.one 5209 Outputs.chunk05209))
    (.one 5210 Outputs.chunk05210)))) (.fork 5216 (.fork 5213 (.fork 5212 (.fork 5211 (.one 5211 Outputs.chunk05211)
    (.one 5212 Outputs.chunk05212)) (.one 5213 Outputs.chunk05213)) (.fork 5215 (.fork 5214 (.one 5214
    Outputs.chunk05214) (.one 5215 Outputs.chunk05215)) (.one 5216 Outputs.chunk05216))) (.fork 5219 (.fork 5218
    (.fork 5217 (.one 5217 Outputs.chunk05217) (.one 5218 Outputs.chunk05218)) (.one 5219 Outputs.chunk05219))
    (.fork 5220 (.one 5220 Outputs.chunk05220) (.one 5221 Outputs.chunk05221))))) (.fork 5232 (.fork 5227 (.fork 5224
    (.fork 5223 (.fork 5222 (.one 5222 Outputs.chunk05222) (.one 5223 Outputs.chunk05223)) (.one 5224
    Outputs.chunk05224)) (.fork 5226 (.fork 5225 (.one 5225 Outputs.chunk05225) (.one 5226 Outputs.chunk05226))
    (.one 5227 Outputs.chunk05227))) (.fork 5230 (.fork 5229 (.fork 5228 (.one 5228 Outputs.chunk05228) (.one 5229
    Outputs.chunk05229)) (.one 5230 Outputs.chunk05230)) (.fork 5231 (.one 5231 Outputs.chunk05231) (.one 5232
    Outputs.chunk05232)))) (.fork 5322 (.fork 5235 (.fork 5234 (.fork 5233 (.one 5233 Outputs.chunk05233) (.one 5234
    Outputs.chunk05234)) (.one 5235 Outputs.chunk05235)) (.fork 5237 (.fork 5236 (.one 5236 Outputs.chunk05236)
    (.one 5237 Outputs.chunk05237)) (.one 5322 Outputs.chunk05322))) (.fork 5325 (.fork 5324 (.fork 5323 (.one 5323
    Outputs.chunk05323) (.one 5324 Outputs.chunk05324)) (.one 5325 Outputs.chunk05325)) (.fork 5326 (.one 5326
    Outputs.chunk05326) (.one 5327 Outputs.chunk05327)))))) (.fork 5373 (.fork 5353 (.fork 5333 (.fork 5330
    (.fork 5329 (.fork 5328 (.one 5328 Outputs.chunk05328) (.one 5329 Outputs.chunk05329)) (.one 5330
    Outputs.chunk05330)) (.fork 5332 (.fork 5331 (.one 5331 Outputs.chunk05331) (.one 5332 Outputs.chunk05332))
    (.one 5333 Outputs.chunk05333))) (.fork 5351 (.fork 5350 (.fork 5348 (.one 5348 Outputs.chunk05348) (.one 5350
    Outputs.chunk05350)) (.one 5351 Outputs.chunk05351)) (.fork 5352 (.one 5352 Outputs.chunk05352) (.one 5353
    Outputs.chunk05353)))) (.fork 5368 (.fork 5365 (.fork 5364 (.fork 5363 (.one 5363 Outputs.chunk05363) (.one 5364
    Outputs.chunk05364)) (.one 5365 Outputs.chunk05365)) (.fork 5367 (.fork 5366 (.one 5366 Outputs.chunk05366)
    (.one 5367 Outputs.chunk05367)) (.one 5368 Outputs.chunk05368))) (.fork 5371 (.fork 5370 (.fork 5369 (.one 5369
    Outputs.chunk05369) (.one 5370 Outputs.chunk05370)) (.one 5371 Outputs.chunk05371)) (.fork 5372 (.one 5372
    Outputs.chunk05372) (.one 5373 Outputs.chunk05373))))) (.fork 5384 (.fork 5379 (.fork 5376 (.fork 5375
    (.fork 5374 (.one 5374 Outputs.chunk05374) (.one 5375 Outputs.chunk05375)) (.one 5376 Outputs.chunk05376))
    (.fork 5378 (.fork 5377 (.one 5377 Outputs.chunk05377) (.one 5378 Outputs.chunk05378)) (.one 5379
    Outputs.chunk05379))) (.fork 5382 (.fork 5381 (.fork 5380 (.one 5380 Outputs.chunk05380) (.one 5381
    Outputs.chunk05381)) (.one 5382 Outputs.chunk05382)) (.fork 5383 (.one 5383 Outputs.chunk05383) (.one 5384
    Outputs.chunk05384)))) (.fork 5390 (.fork 5387 (.fork 5386 (.fork 5385 (.one 5385 Outputs.chunk05385) (.one 5386
    Outputs.chunk05386)) (.one 5387 Outputs.chunk05387)) (.fork 5389 (.fork 5388 (.one 5388 Outputs.chunk05388)
    (.one 5389 Outputs.chunk05389)) (.one 5390 Outputs.chunk05390))) (.fork 5393 (.fork 5392 (.fork 5391 (.one 5391
    Outputs.chunk05391) (.one 5392 Outputs.chunk05392)) (.one 5393 Outputs.chunk05393)) (.fork 5394 (.one 5394
    Outputs.chunk05394) (.one 5395 Outputs.chunk05395))))))))
  cstart := ChunkTree.get (.fork 47 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 47 CopyStarts.chunk00047))
    (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 49 CopyStarts.chunk00049)))
  copy := ChunkTree.get (.fork 431 (.fork 430 (.one 430 Copies.chunk00430) (.one 431 Copies.chunk00431)) (.fork 432
    (.one 432 Copies.chunk00432) (.one 440 Copies.chunk00440)))
  label := ChunkTree.get (.one 8 Labels.chunk00008)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 100352 to 100359. -/
theorem rows000 : run test 100352 8 = true := by decide +kernel
/-- Rows 100360 to 100367. -/
theorem rows001 : run test 100360 8 = true := by decide +kernel
/-- Rows 100368 to 100375. -/
theorem rows002 : run test 100368 8 = true := by decide +kernel
/-- Rows 100376 to 100383. -/
theorem rows003 : run test 100376 8 = true := by decide +kernel
/-- Rows 100384 to 100391. -/
theorem rows004 : run test 100384 8 = true := by decide +kernel
/-- Rows 100392 to 100399. -/
theorem rows005 : run test 100392 8 = true := by decide +kernel
/-- Rows 100400 to 100407. -/
theorem rows006 : run test 100400 8 = true := by decide +kernel
/-- Rows 100408 to 100415. -/
theorem rows007 : run test 100408 8 = true := by decide +kernel
/-- Rows 100416 to 100423. -/
theorem rows008 : run test 100416 8 = true := by decide +kernel
/-- Rows 100424 to 100431. -/
theorem rows009 : run test 100424 8 = true := by decide +kernel
/-- Rows 100432 to 100439. -/
theorem rows010 : run test 100432 8 = true := by decide +kernel
/-- Rows 100440 to 100447. -/
theorem rows011 : run test 100440 8 = true := by decide +kernel
/-- Rows 100448 to 100455. -/
theorem rows012 : run test 100448 8 = true := by decide +kernel
/-- Rows 100456 to 100463. -/
theorem rows013 : run test 100456 8 = true := by decide +kernel
/-- Rows 100464 to 100471. -/
theorem rows014 : run test 100464 8 = true := by decide +kernel
/-- Rows 100472 to 100479. -/
theorem rows015 : run test 100472 8 = true := by decide +kernel
/-- Rows 100480 to 100487. -/
theorem rows016 : run test 100480 8 = true := by decide +kernel
/-- Rows 100488 to 100495. -/
theorem rows017 : run test 100488 8 = true := by decide +kernel
/-- Rows 100496 to 100503. -/
theorem rows018 : run test 100496 8 = true := by decide +kernel
/-- Rows 100504 to 100511. -/
theorem rows019 : run test 100504 8 = true := by decide +kernel
/-- Rows 100512 to 100519. -/
theorem rows020 : run test 100512 8 = true := by decide +kernel
/-- Rows 100520 to 100527. -/
theorem rows021 : run test 100520 8 = true := by decide +kernel
/-- Rows 100528 to 100535. -/
theorem rows022 : run test 100528 8 = true := by decide +kernel
/-- Rows 100536 to 100543. -/
theorem rows023 : run test 100536 8 = true := by decide +kernel
/-- Rows 100544 to 100551. -/
theorem rows024 : run test 100544 8 = true := by decide +kernel
/-- Rows 100552 to 100559. -/
theorem rows025 : run test 100552 8 = true := by decide +kernel
/-- Rows 100560 to 100567. -/
theorem rows026 : run test 100560 8 = true := by decide +kernel
/-- Rows 100568 to 100575. -/
theorem rows027 : run test 100568 8 = true := by decide +kernel
/-- Rows 100576 to 100583. -/
theorem rows028 : run test 100576 8 = true := by decide +kernel
/-- Rows 100584 to 100591. -/
theorem rows029 : run test 100584 8 = true := by decide +kernel
/-- Rows 100592 to 100599. -/
theorem rows030 : run test 100592 8 = true := by decide +kernel
/-- Rows 100600 to 100607. -/
theorem rows031 : run test 100600 8 = true := by decide +kernel
/-- Rows 100608 to 100615. -/
theorem rows032 : run test 100608 8 = true := by decide +kernel
/-- Rows 100616 to 100623. -/
theorem rows033 : run test 100616 8 = true := by decide +kernel
/-- Rows 100624 to 100631. -/
theorem rows034 : run test 100624 8 = true := by decide +kernel
/-- Rows 100632 to 100639. -/
theorem rows035 : run test 100632 8 = true := by decide +kernel
/-- Rows 100640 to 100647. -/
theorem rows036 : run test 100640 8 = true := by decide +kernel
/-- Rows 100648 to 100655. -/
theorem rows037 : run test 100648 8 = true := by decide +kernel
/-- Rows 100656 to 100663. -/
theorem rows038 : run test 100656 8 = true := by decide +kernel
/-- Rows 100664 to 100671. -/
theorem rows039 : run test 100664 8 = true := by decide +kernel
/-- Rows 100672 to 100679. -/
theorem rows040 : run test 100672 8 = true := by decide +kernel
/-- Rows 100680 to 100687. -/
theorem rows041 : run test 100680 8 = true := by decide +kernel
/-- Rows 100688 to 100695. -/
theorem rows042 : run test 100688 8 = true := by decide +kernel
/-- Rows 100696 to 100703. -/
theorem rows043 : run test 100696 8 = true := by decide +kernel
/-- Rows 100704 to 100711. -/
theorem rows044 : run test 100704 8 = true := by decide +kernel
/-- Rows 100712 to 100719. -/
theorem rows045 : run test 100712 8 = true := by decide +kernel
/-- Rows 100720 to 100727. -/
theorem rows046 : run test 100720 8 = true := by decide +kernel
/-- Rows 100728 to 100735. -/
theorem rows047 : run test 100728 8 = true := by decide +kernel
/-- Rows 100736 to 100743. -/
theorem rows048 : run test 100736 8 = true := by decide +kernel
/-- Rows 100744 to 100751. -/
theorem rows049 : run test 100744 8 = true := by decide +kernel
/-- Rows 100752 to 100759. -/
theorem rows050 : run test 100752 8 = true := by decide +kernel
/-- Rows 100760 to 100767. -/
theorem rows051 : run test 100760 8 = true := by decide +kernel
/-- Rows 100768 to 100775. -/
theorem rows052 : run test 100768 8 = true := by decide +kernel
/-- Rows 100776 to 100783. -/
theorem rows053 : run test 100776 8 = true := by decide +kernel
/-- Rows 100784 to 100791. -/
theorem rows054 : run test 100784 8 = true := by decide +kernel
/-- Rows 100792 to 100799. -/
theorem rows055 : run test 100792 8 = true := by decide +kernel
/-- Rows 100800 to 100807. -/
theorem rows056 : run test 100800 8 = true := by decide +kernel
/-- Rows 100808 to 100815. -/
theorem rows057 : run test 100808 8 = true := by decide +kernel
/-- Rows 100816 to 100823. -/
theorem rows058 : run test 100816 8 = true := by decide +kernel
/-- Rows 100824 to 100831. -/
theorem rows059 : run test 100824 8 = true := by decide +kernel
/-- Rows 100832 to 100839. -/
theorem rows060 : run test 100832 8 = true := by decide +kernel
/-- Rows 100840 to 100847. -/
theorem rows061 : run test 100840 8 = true := by decide +kernel
/-- Rows 100848 to 100855. -/
theorem rows062 : run test 100848 8 = true := by decide +kernel
/-- Rows 100856 to 100863. -/
theorem rows063 : run test 100856 8 = true := by decide +kernel
/-- Rows 100864 to 100871. -/
theorem rows064 : run test 100864 8 = true := by decide +kernel
/-- Rows 100872 to 100879. -/
theorem rows065 : run test 100872 8 = true := by decide +kernel
/-- Rows 100880 to 100887. -/
theorem rows066 : run test 100880 8 = true := by decide +kernel
/-- Rows 100888 to 100895. -/
theorem rows067 : run test 100888 8 = true := by decide +kernel
/-- Rows 100896 to 100903. -/
theorem rows068 : run test 100896 8 = true := by decide +kernel
/-- Rows 100904 to 100911. -/
theorem rows069 : run test 100904 8 = true := by decide +kernel
/-- Rows 100912 to 100919. -/
theorem rows070 : run test 100912 8 = true := by decide +kernel
/-- Rows 100920 to 100927. -/
theorem rows071 : run test 100920 8 = true := by decide +kernel
/-- Rows 100928 to 100935. -/
theorem rows072 : run test 100928 8 = true := by decide +kernel
/-- Rows 100936 to 100943. -/
theorem rows073 : run test 100936 8 = true := by decide +kernel
/-- Rows 100944 to 100951. -/
theorem rows074 : run test 100944 8 = true := by decide +kernel
/-- Rows 100952 to 100959. -/
theorem rows075 : run test 100952 8 = true := by decide +kernel
/-- Rows 100960 to 100967. -/
theorem rows076 : run test 100960 8 = true := by decide +kernel
/-- Rows 100968 to 100975. -/
theorem rows077 : run test 100968 8 = true := by decide +kernel
/-- Rows 100976 to 100983. -/
theorem rows078 : run test 100976 8 = true := by decide +kernel
/-- Rows 100984 to 100991. -/
theorem rows079 : run test 100984 8 = true := by decide +kernel
/-- Rows 100992 to 100999. -/
theorem rows080 : run test 100992 8 = true := by decide +kernel
/-- Rows 101000 to 101007. -/
theorem rows081 : run test 101000 8 = true := by decide +kernel
/-- Rows 101008 to 101015. -/
theorem rows082 : run test 101008 8 = true := by decide +kernel
/-- Rows 101016 to 101023. -/
theorem rows083 : run test 101016 8 = true := by decide +kernel
/-- Rows 101024 to 101031. -/
theorem rows084 : run test 101024 8 = true := by decide +kernel
/-- Rows 101032 to 101039. -/
theorem rows085 : run test 101032 8 = true := by decide +kernel
/-- Rows 101040 to 101047. -/
theorem rows086 : run test 101040 8 = true := by decide +kernel
/-- Rows 101048 to 101055. -/
theorem rows087 : run test 101048 8 = true := by decide +kernel
/-- Rows 101056 to 101063. -/
theorem rows088 : run test 101056 8 = true := by decide +kernel
/-- Rows 101064 to 101071. -/
theorem rows089 : run test 101064 8 = true := by decide +kernel
/-- Rows 101072 to 101079. -/
theorem rows090 : run test 101072 8 = true := by decide +kernel
/-- Rows 101080 to 101087. -/
theorem rows091 : run test 101080 8 = true := by decide +kernel
/-- Rows 101088 to 101095. -/
theorem rows092 : run test 101088 8 = true := by decide +kernel
/-- Rows 101096 to 101103. -/
theorem rows093 : run test 101096 8 = true := by decide +kernel
/-- Rows 101104 to 101111. -/
theorem rows094 : run test 101104 8 = true := by decide +kernel
/-- Rows 101112 to 101119. -/
theorem rows095 : run test 101112 8 = true := by decide +kernel
/-- Rows 101120 to 101127. -/
theorem rows096 : run test 101120 8 = true := by decide +kernel
/-- Rows 101128 to 101135. -/
theorem rows097 : run test 101128 8 = true := by decide +kernel
/-- Rows 101136 to 101143. -/
theorem rows098 : run test 101136 8 = true := by decide +kernel
/-- Rows 101144 to 101151. -/
theorem rows099 : run test 101144 8 = true := by decide +kernel
/-- Rows 101152 to 101159. -/
theorem rows100 : run test 101152 8 = true := by decide +kernel
/-- Rows 101160 to 101167. -/
theorem rows101 : run test 101160 8 = true := by decide +kernel
/-- Rows 101168 to 101175. -/
theorem rows102 : run test 101168 8 = true := by decide +kernel
/-- Rows 101176 to 101183. -/
theorem rows103 : run test 101176 8 = true := by decide +kernel
/-- Rows 101184 to 101191. -/
theorem rows104 : run test 101184 8 = true := by decide +kernel
/-- Rows 101192 to 101199. -/
theorem rows105 : run test 101192 8 = true := by decide +kernel
/-- Rows 101200 to 101207. -/
theorem rows106 : run test 101200 8 = true := by decide +kernel
/-- Rows 101208 to 101215. -/
theorem rows107 : run test 101208 8 = true := by decide +kernel
/-- Rows 101216 to 101223. -/
theorem rows108 : run test 101216 8 = true := by decide +kernel
/-- Rows 101224 to 101231. -/
theorem rows109 : run test 101224 8 = true := by decide +kernel
/-- Rows 101232 to 101239. -/
theorem rows110 : run test 101232 8 = true := by decide +kernel
/-- Rows 101240 to 101247. -/
theorem rows111 : run test 101240 8 = true := by decide +kernel
/-- Rows 101248 to 101255. -/
theorem rows112 : run test 101248 8 = true := by decide +kernel
/-- Rows 101256 to 101263. -/
theorem rows113 : run test 101256 8 = true := by decide +kernel
/-- Rows 101264 to 101271. -/
theorem rows114 : run test 101264 8 = true := by decide +kernel
/-- Rows 101272 to 101279. -/
theorem rows115 : run test 101272 8 = true := by decide +kernel
/-- Rows 101280 to 101287. -/
theorem rows116 : run test 101280 8 = true := by decide +kernel
/-- Rows 101288 to 101295. -/
theorem rows117 : run test 101288 8 = true := by decide +kernel
/-- Rows 101296 to 101303. -/
theorem rows118 : run test 101296 8 = true := by decide +kernel
/-- Rows 101304 to 101311. -/
theorem rows119 : run test 101304 8 = true := by decide +kernel
/-- Rows 101312 to 101319. -/
theorem rows120 : run test 101312 8 = true := by decide +kernel
/-- Rows 101320 to 101327. -/
theorem rows121 : run test 101320 8 = true := by decide +kernel
/-- Rows 101328 to 101335. -/
theorem rows122 : run test 101328 8 = true := by decide +kernel
/-- Rows 101336 to 101343. -/
theorem rows123 : run test 101336 8 = true := by decide +kernel
/-- Rows 101344 to 101351. -/
theorem rows124 : run test 101344 8 = true := by decide +kernel
/-- Rows 101352 to 101359. -/
theorem rows125 : run test 101352 8 = true := by decide +kernel
/-- Rows 101360 to 101367. -/
theorem rows126 : run test 101360 8 = true := by decide +kernel
/-- Rows 101368 to 101375. -/
theorem rows127 : run test 101368 8 = true := by decide +kernel

/-- Rows 100352 to 100479 pass. -/
theorem upto0016 : Upto test 100352 128 :=
  Upto.nil (p := test) (a := 100352) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 100352 to 100607 pass. -/
theorem upto0032 : Upto test 100352 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 100352 to 100735 pass. -/
theorem upto0048 : Upto test 100352 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 100352 to 100863 pass. -/
theorem upto0064 : Upto test 100352 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 100352 to 100991 pass. -/
theorem upto0080 : Upto test 100352 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 100352 to 101119 pass. -/
theorem upto0096 : Upto test 100352 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 100352 to 101247 pass. -/
theorem upto0112 : Upto test 100352 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 100352 to 101375 pass. -/
theorem rows : Upto test 100352 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part098
