import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part142

/-! Rows 214016 to 215039 of the row test, window 209 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part209` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part209
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[298,299,300,301,302,303,692,693,694,834,835,836,837,838,839],[209],
    [37,86,104,105],[3237,3238,3239,3252,3253,3264,3265,3275,3276,3286,3321,3328,3338,3339,3340,3341,3342,3343,3344,
    3345,3346,3365,3366,3370,3375,3376,9428,9429,9430,9432,9433,9435,9437,9438,9439,9440,9441,9442,9443,9444,9445,
    9446,9447,9448,9449,9452,9453,9454,9455,11024,11025,11026,11028,11029,11030,11031,11032,11033,11034,11035,11036,
    11037,11038,11039,11040,11041,11042,11043,11044,11045,11046,11047,11048,11049,11050,11051,11052,11053,11054,11055,
    11056,11057,11058,11059,11060,11061,11062,11063,11064,11065,11066,11067,11068,11069,11070,11071,11072,11073,11074,
    11075,11076,11077,11078,11079,11080,11081,11082,11083,11084,11085,11086,11087,11088,11089,11090,11091,11092,11093,
    11094,11095,11096,11097,11098,11099,11100,11101],[37,86,104,105],[293,294,297,298,302,303,306,307,308,309,313,314,
    315,316,652,653,654,655,775,777],[35],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 693 (.fork 301 (.fork 299 (.fork 298 (.one 298 Edges.chunk00298) (.one 299
    Edges.chunk00299)) (.fork 300 (.one 300 Edges.chunk00300) (.one 301 Edges.chunk00301))) (.fork 303 (.fork 302
    (.one 302 Edges.chunk00302) (.one 303 Edges.chunk00303)) (.fork 692 (.one 692 Edges.chunk00692) (.one 693
    Edges.chunk00693)))) (.fork 836 (.fork 834 (.fork 694 (.one 694 Edges.chunk00694) (.one 834 Edges.chunk00834))
    (.fork 835 (.one 835 Edges.chunk00835) (.one 836 Edges.chunk00836))) (.fork 838 (.fork 837 (.one 837
    Edges.chunk00837) (.one 838 Edges.chunk00838)) (.one 839 Edges.chunk00839))))
  gauge := ChunkTree.get (.one 209 Gauges.chunk00209)
  start := ChunkTree.get (.fork 86 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 86 OutputStarts.chunk00086))
    (.fork 104 (.one 104 OutputStarts.chunk00104) (.one 105 OutputStarts.chunk00105)))
  out := ChunkTree.get (.fork 11038 (.fork 9435 (.fork 3341 (.fork 3275 (.fork 3252 (.fork 3238 (.fork 3237
    (.one 3237 Outputs.chunk03237) (.one 3238 Outputs.chunk03238)) (.fork 3239 (.one 3239 Outputs.chunk03239)
    (.one 3252 Outputs.chunk03252))) (.fork 3264 (.fork 3253 (.one 3253 Outputs.chunk03253) (.one 3264
    Outputs.chunk03264)) (.fork 3265 (.one 3265 Outputs.chunk03265) (.one 3275 Outputs.chunk03275)))) (.fork 3328
    (.fork 3286 (.fork 3276 (.one 3276 Outputs.chunk03276) (.one 3286 Outputs.chunk03286)) (.fork 3321 (.one 3321
    Outputs.chunk03321) (.one 3328 Outputs.chunk03328))) (.fork 3339 (.fork 3338 (.one 3338 Outputs.chunk03338)
    (.one 3339 Outputs.chunk03339)) (.fork 3340 (.one 3340 Outputs.chunk03340) (.one 3341 Outputs.chunk03341)))))
    (.fork 3370 (.fork 3345 (.fork 3343 (.fork 3342 (.one 3342 Outputs.chunk03342) (.one 3343 Outputs.chunk03343))
    (.fork 3344 (.one 3344 Outputs.chunk03344) (.one 3345 Outputs.chunk03345))) (.fork 3365 (.fork 3346 (.one 3346
    Outputs.chunk03346) (.one 3365 Outputs.chunk03365)) (.fork 3366 (.one 3366 Outputs.chunk03366) (.one 3370
    Outputs.chunk03370)))) (.fork 9429 (.fork 3376 (.fork 3375 (.one 3375 Outputs.chunk03375) (.one 3376
    Outputs.chunk03376)) (.fork 9428 (.one 9428 Outputs.chunk09428) (.one 9429 Outputs.chunk09429))) (.fork 9432
    (.fork 9430 (.one 9430 Outputs.chunk09430) (.one 9432 Outputs.chunk09432)) (.fork 9433 (.one 9433
    Outputs.chunk09433) (.one 9435 Outputs.chunk09435)))))) (.fork 9454 (.fork 9444 (.fork 9440 (.fork 9438
    (.fork 9437 (.one 9437 Outputs.chunk09437) (.one 9438 Outputs.chunk09438)) (.fork 9439 (.one 9439
    Outputs.chunk09439) (.one 9440 Outputs.chunk09440))) (.fork 9442 (.fork 9441 (.one 9441 Outputs.chunk09441)
    (.one 9442 Outputs.chunk09442)) (.fork 9443 (.one 9443 Outputs.chunk09443) (.one 9444 Outputs.chunk09444))))
    (.fork 9448 (.fork 9446 (.fork 9445 (.one 9445 Outputs.chunk09445) (.one 9446 Outputs.chunk09446)) (.fork 9447
    (.one 9447 Outputs.chunk09447) (.one 9448 Outputs.chunk09448))) (.fork 9452 (.fork 9449 (.one 9449
    Outputs.chunk09449) (.one 9452 Outputs.chunk09452)) (.fork 9453 (.one 9453 Outputs.chunk09453) (.one 9454
    Outputs.chunk09454))))) (.fork 11031 (.fork 11026 (.fork 11024 (.fork 9455 (.one 9455 Outputs.chunk09455)
    (.one 11024 Outputs.chunk11024)) (.fork 11025 (.one 11025 Outputs.chunk11025) (.one 11026 Outputs.chunk11026)))
    (.fork 11029 (.fork 11028 (.one 11028 Outputs.chunk11028) (.one 11029 Outputs.chunk11029)) (.fork 11030
    (.one 11030 Outputs.chunk11030) (.one 11031 Outputs.chunk11031)))) (.fork 11035 (.fork 11033 (.fork 11032
    (.one 11032 Outputs.chunk11032) (.one 11033 Outputs.chunk11033)) (.fork 11034 (.one 11034 Outputs.chunk11034)
    (.one 11035 Outputs.chunk11035))) (.fork 11037 (.fork 11036 (.one 11036 Outputs.chunk11036) (.one 11037
    Outputs.chunk11037)) (.one 11038 Outputs.chunk11038)))))) (.fork 11070 (.fork 11054 (.fork 11046 (.fork 11042
    (.fork 11040 (.fork 11039 (.one 11039 Outputs.chunk11039) (.one 11040 Outputs.chunk11040)) (.fork 11041
    (.one 11041 Outputs.chunk11041) (.one 11042 Outputs.chunk11042))) (.fork 11044 (.fork 11043 (.one 11043
    Outputs.chunk11043) (.one 11044 Outputs.chunk11044)) (.fork 11045 (.one 11045 Outputs.chunk11045) (.one 11046
    Outputs.chunk11046)))) (.fork 11050 (.fork 11048 (.fork 11047 (.one 11047 Outputs.chunk11047) (.one 11048
    Outputs.chunk11048)) (.fork 11049 (.one 11049 Outputs.chunk11049) (.one 11050 Outputs.chunk11050))) (.fork 11052
    (.fork 11051 (.one 11051 Outputs.chunk11051) (.one 11052 Outputs.chunk11052)) (.fork 11053 (.one 11053
    Outputs.chunk11053) (.one 11054 Outputs.chunk11054))))) (.fork 11062 (.fork 11058 (.fork 11056 (.fork 11055
    (.one 11055 Outputs.chunk11055) (.one 11056 Outputs.chunk11056)) (.fork 11057 (.one 11057 Outputs.chunk11057)
    (.one 11058 Outputs.chunk11058))) (.fork 11060 (.fork 11059 (.one 11059 Outputs.chunk11059) (.one 11060
    Outputs.chunk11060)) (.fork 11061 (.one 11061 Outputs.chunk11061) (.one 11062 Outputs.chunk11062)))) (.fork 11066
    (.fork 11064 (.fork 11063 (.one 11063 Outputs.chunk11063) (.one 11064 Outputs.chunk11064)) (.fork 11065
    (.one 11065 Outputs.chunk11065) (.one 11066 Outputs.chunk11066))) (.fork 11068 (.fork 11067 (.one 11067
    Outputs.chunk11067) (.one 11068 Outputs.chunk11068)) (.fork 11069 (.one 11069 Outputs.chunk11069) (.one 11070
    Outputs.chunk11070)))))) (.fork 11086 (.fork 11078 (.fork 11074 (.fork 11072 (.fork 11071 (.one 11071
    Outputs.chunk11071) (.one 11072 Outputs.chunk11072)) (.fork 11073 (.one 11073 Outputs.chunk11073) (.one 11074
    Outputs.chunk11074))) (.fork 11076 (.fork 11075 (.one 11075 Outputs.chunk11075) (.one 11076 Outputs.chunk11076))
    (.fork 11077 (.one 11077 Outputs.chunk11077) (.one 11078 Outputs.chunk11078)))) (.fork 11082 (.fork 11080
    (.fork 11079 (.one 11079 Outputs.chunk11079) (.one 11080 Outputs.chunk11080)) (.fork 11081 (.one 11081
    Outputs.chunk11081) (.one 11082 Outputs.chunk11082))) (.fork 11084 (.fork 11083 (.one 11083 Outputs.chunk11083)
    (.one 11084 Outputs.chunk11084)) (.fork 11085 (.one 11085 Outputs.chunk11085) (.one 11086 Outputs.chunk11086)))))
    (.fork 11094 (.fork 11090 (.fork 11088 (.fork 11087 (.one 11087 Outputs.chunk11087) (.one 11088
    Outputs.chunk11088)) (.fork 11089 (.one 11089 Outputs.chunk11089) (.one 11090 Outputs.chunk11090))) (.fork 11092
    (.fork 11091 (.one 11091 Outputs.chunk11091) (.one 11092 Outputs.chunk11092)) (.fork 11093 (.one 11093
    Outputs.chunk11093) (.one 11094 Outputs.chunk11094)))) (.fork 11098 (.fork 11096 (.fork 11095 (.one 11095
    Outputs.chunk11095) (.one 11096 Outputs.chunk11096)) (.fork 11097 (.one 11097 Outputs.chunk11097) (.one 11098
    Outputs.chunk11098))) (.fork 11100 (.fork 11099 (.one 11099 Outputs.chunk11099) (.one 11100 Outputs.chunk11100))
    (.one 11101 Outputs.chunk11101)))))))
  cstart := ChunkTree.get (.fork 86 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 86 CopyStarts.chunk00086))
    (.fork 104 (.one 104 CopyStarts.chunk00104) (.one 105 CopyStarts.chunk00105)))
  copy := ChunkTree.get (.fork 309 (.fork 302 (.fork 297 (.fork 294 (.fork 293 (.one 293 Copies.chunk00293) (.one 294
    Copies.chunk00294)) (.one 297 Copies.chunk00297)) (.fork 298 (.one 298 Copies.chunk00298) (.one 302
    Copies.chunk00302))) (.fork 307 (.fork 306 (.fork 303 (.one 303 Copies.chunk00303) (.one 306 Copies.chunk00306))
    (.one 307 Copies.chunk00307)) (.fork 308 (.one 308 Copies.chunk00308) (.one 309 Copies.chunk00309)))) (.fork 652
    (.fork 315 (.fork 314 (.fork 313 (.one 313 Copies.chunk00313) (.one 314 Copies.chunk00314)) (.one 315
    Copies.chunk00315)) (.fork 316 (.one 316 Copies.chunk00316) (.one 652 Copies.chunk00652))) (.fork 655 (.fork 654
    (.fork 653 (.one 653 Copies.chunk00653) (.one 654 Copies.chunk00654)) (.one 655 Copies.chunk00655)) (.fork 775
    (.one 775 Copies.chunk00775) (.one 777 Copies.chunk00777)))))
  label := ChunkTree.get (.one 35 Labels.chunk00035)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 214016 to 214023. -/
theorem rows000 : run test 214016 8 = true := by decide +kernel
/-- Rows 214024 to 214031. -/
theorem rows001 : run test 214024 8 = true := by decide +kernel
/-- Rows 214032 to 214039. -/
theorem rows002 : run test 214032 8 = true := by decide +kernel
/-- Rows 214040 to 214047. -/
theorem rows003 : run test 214040 8 = true := by decide +kernel
/-- Rows 214048 to 214055. -/
theorem rows004 : run test 214048 8 = true := by decide +kernel
/-- Rows 214056 to 214063. -/
theorem rows005 : run test 214056 8 = true := by decide +kernel
/-- Rows 214064 to 214071. -/
theorem rows006 : run test 214064 8 = true := by decide +kernel
/-- Rows 214072 to 214079. -/
theorem rows007 : run test 214072 8 = true := by decide +kernel
/-- Rows 214080 to 214087. -/
theorem rows008 : run test 214080 8 = true := by decide +kernel
/-- Rows 214088 to 214095. -/
theorem rows009 : run test 214088 8 = true := by decide +kernel
/-- Rows 214096 to 214103. -/
theorem rows010 : run test 214096 8 = true := by decide +kernel
/-- Rows 214104 to 214111. -/
theorem rows011 : run test 214104 8 = true := by decide +kernel
/-- Rows 214112 to 214119. -/
theorem rows012 : run test 214112 8 = true := by decide +kernel
/-- Rows 214120 to 214127. -/
theorem rows013 : run test 214120 8 = true := by decide +kernel
/-- Rows 214128 to 214135. -/
theorem rows014 : run test 214128 8 = true := by decide +kernel
/-- Rows 214136 to 214143. -/
theorem rows015 : run test 214136 8 = true := by decide +kernel
/-- Rows 214144 to 214151. -/
theorem rows016 : run test 214144 8 = true := by decide +kernel
/-- Rows 214152 to 214159. -/
theorem rows017 : run test 214152 8 = true := by decide +kernel
/-- Rows 214160 to 214167. -/
theorem rows018 : run test 214160 8 = true := by decide +kernel
/-- Rows 214168 to 214175. -/
theorem rows019 : run test 214168 8 = true := by decide +kernel
/-- Rows 214176 to 214183. -/
theorem rows020 : run test 214176 8 = true := by decide +kernel
/-- Rows 214184 to 214191. -/
theorem rows021 : run test 214184 8 = true := by decide +kernel
/-- Rows 214192 to 214199. -/
theorem rows022 : run test 214192 8 = true := by decide +kernel
/-- Rows 214200 to 214207. -/
theorem rows023 : run test 214200 8 = true := by decide +kernel
/-- Rows 214208 to 214215. -/
theorem rows024 : run test 214208 8 = true := by decide +kernel
/-- Rows 214216 to 214223. -/
theorem rows025 : run test 214216 8 = true := by decide +kernel
/-- Rows 214224 to 214231. -/
theorem rows026 : run test 214224 8 = true := by decide +kernel
/-- Rows 214232 to 214239. -/
theorem rows027 : run test 214232 8 = true := by decide +kernel
/-- Rows 214240 to 214247. -/
theorem rows028 : run test 214240 8 = true := by decide +kernel
/-- Rows 214248 to 214255. -/
theorem rows029 : run test 214248 8 = true := by decide +kernel
/-- Rows 214256 to 214263. -/
theorem rows030 : run test 214256 8 = true := by decide +kernel
/-- Rows 214264 to 214271. -/
theorem rows031 : run test 214264 8 = true := by decide +kernel
/-- Rows 214272 to 214279. -/
theorem rows032 : run test 214272 8 = true := by decide +kernel
/-- Rows 214280 to 214287. -/
theorem rows033 : run test 214280 8 = true := by decide +kernel
/-- Rows 214288 to 214295. -/
theorem rows034 : run test 214288 8 = true := by decide +kernel
/-- Rows 214296 to 214303. -/
theorem rows035 : run test 214296 8 = true := by decide +kernel
/-- Rows 214304 to 214311. -/
theorem rows036 : run test 214304 8 = true := by decide +kernel
/-- Rows 214312 to 214319. -/
theorem rows037 : run test 214312 8 = true := by decide +kernel
/-- Rows 214320 to 214327. -/
theorem rows038 : run test 214320 8 = true := by decide +kernel
/-- Rows 214328 to 214335. -/
theorem rows039 : run test 214328 8 = true := by decide +kernel
/-- Rows 214336 to 214343. -/
theorem rows040 : run test 214336 8 = true := by decide +kernel
/-- Rows 214344 to 214351. -/
theorem rows041 : run test 214344 8 = true := by decide +kernel
/-- Rows 214352 to 214359. -/
theorem rows042 : run test 214352 8 = true := by decide +kernel
/-- Rows 214360 to 214367. -/
theorem rows043 : run test 214360 8 = true := by decide +kernel
/-- Rows 214368 to 214375. -/
theorem rows044 : run test 214368 8 = true := by decide +kernel
/-- Rows 214376 to 214383. -/
theorem rows045 : run test 214376 8 = true := by decide +kernel
/-- Rows 214384 to 214391. -/
theorem rows046 : run test 214384 8 = true := by decide +kernel
/-- Rows 214392 to 214399. -/
theorem rows047 : run test 214392 8 = true := by decide +kernel
/-- Rows 214400 to 214407. -/
theorem rows048 : run test 214400 8 = true := by decide +kernel
/-- Rows 214408 to 214415. -/
theorem rows049 : run test 214408 8 = true := by decide +kernel
/-- Rows 214416 to 214423. -/
theorem rows050 : run test 214416 8 = true := by decide +kernel
/-- Rows 214424 to 214431. -/
theorem rows051 : run test 214424 8 = true := by decide +kernel
/-- Rows 214432 to 214439. -/
theorem rows052 : run test 214432 8 = true := by decide +kernel
/-- Rows 214440 to 214447. -/
theorem rows053 : run test 214440 8 = true := by decide +kernel
/-- Rows 214448 to 214455. -/
theorem rows054 : run test 214448 8 = true := by decide +kernel
/-- Rows 214456 to 214463. -/
theorem rows055 : run test 214456 8 = true := by decide +kernel
/-- Rows 214464 to 214471. -/
theorem rows056 : run test 214464 8 = true := by decide +kernel
/-- Rows 214472 to 214479. -/
theorem rows057 : run test 214472 8 = true := by decide +kernel
/-- Rows 214480 to 214487. -/
theorem rows058 : run test 214480 8 = true := by decide +kernel
/-- Rows 214488 to 214495. -/
theorem rows059 : run test 214488 8 = true := by decide +kernel
/-- Rows 214496 to 214503. -/
theorem rows060 : run test 214496 8 = true := by decide +kernel
/-- Rows 214504 to 214511. -/
theorem rows061 : run test 214504 8 = true := by decide +kernel
/-- Rows 214512 to 214519. -/
theorem rows062 : run test 214512 8 = true := by decide +kernel
/-- Rows 214520 to 214527. -/
theorem rows063 : run test 214520 8 = true := by decide +kernel
/-- Rows 214528 to 214535. -/
theorem rows064 : run test 214528 8 = true := by decide +kernel
/-- Rows 214536 to 214543. -/
theorem rows065 : run test 214536 8 = true := by decide +kernel
/-- Rows 214544 to 214551. -/
theorem rows066 : run test 214544 8 = true := by decide +kernel
/-- Rows 214552 to 214559. -/
theorem rows067 : run test 214552 8 = true := by decide +kernel
/-- Rows 214560 to 214567. -/
theorem rows068 : run test 214560 8 = true := by decide +kernel
/-- Rows 214568 to 214575. -/
theorem rows069 : run test 214568 8 = true := by decide +kernel
/-- Rows 214576 to 214583. -/
theorem rows070 : run test 214576 8 = true := by decide +kernel
/-- Rows 214584 to 214591. -/
theorem rows071 : run test 214584 8 = true := by decide +kernel
/-- Rows 214592 to 214599. -/
theorem rows072 : run test 214592 8 = true := by decide +kernel
/-- Rows 214600 to 214607. -/
theorem rows073 : run test 214600 8 = true := by decide +kernel
/-- Rows 214608 to 214615. -/
theorem rows074 : run test 214608 8 = true := by decide +kernel
/-- Rows 214616 to 214623. -/
theorem rows075 : run test 214616 8 = true := by decide +kernel
/-- Rows 214624 to 214631. -/
theorem rows076 : run test 214624 8 = true := by decide +kernel
/-- Rows 214632 to 214639. -/
theorem rows077 : run test 214632 8 = true := by decide +kernel
/-- Rows 214640 to 214647. -/
theorem rows078 : run test 214640 8 = true := by decide +kernel
/-- Rows 214648 to 214655. -/
theorem rows079 : run test 214648 8 = true := by decide +kernel
/-- Rows 214656 to 214663. -/
theorem rows080 : run test 214656 8 = true := by decide +kernel
/-- Rows 214664 to 214671. -/
theorem rows081 : run test 214664 8 = true := by decide +kernel
/-- Rows 214672 to 214679. -/
theorem rows082 : run test 214672 8 = true := by decide +kernel
/-- Rows 214680 to 214687. -/
theorem rows083 : run test 214680 8 = true := by decide +kernel
/-- Rows 214688 to 214695. -/
theorem rows084 : run test 214688 8 = true := by decide +kernel
/-- Rows 214696 to 214703. -/
theorem rows085 : run test 214696 8 = true := by decide +kernel
/-- Rows 214704 to 214711. -/
theorem rows086 : run test 214704 8 = true := by decide +kernel
/-- Rows 214712 to 214719. -/
theorem rows087 : run test 214712 8 = true := by decide +kernel
/-- Rows 214720 to 214727. -/
theorem rows088 : run test 214720 8 = true := by decide +kernel
/-- Rows 214728 to 214735. -/
theorem rows089 : run test 214728 8 = true := by decide +kernel
/-- Rows 214736 to 214743. -/
theorem rows090 : run test 214736 8 = true := by decide +kernel
/-- Rows 214744 to 214751. -/
theorem rows091 : run test 214744 8 = true := by decide +kernel
/-- Rows 214752 to 214759. -/
theorem rows092 : run test 214752 8 = true := by decide +kernel
/-- Rows 214760 to 214767. -/
theorem rows093 : run test 214760 8 = true := by decide +kernel
/-- Rows 214768 to 214775. -/
theorem rows094 : run test 214768 8 = true := by decide +kernel
/-- Rows 214776 to 214783. -/
theorem rows095 : run test 214776 8 = true := by decide +kernel
/-- Rows 214784 to 214791. -/
theorem rows096 : run test 214784 8 = true := by decide +kernel
/-- Rows 214792 to 214799. -/
theorem rows097 : run test 214792 8 = true := by decide +kernel
/-- Rows 214800 to 214807. -/
theorem rows098 : run test 214800 8 = true := by decide +kernel
/-- Rows 214808 to 214815. -/
theorem rows099 : run test 214808 8 = true := by decide +kernel
/-- Rows 214816 to 214823. -/
theorem rows100 : run test 214816 8 = true := by decide +kernel
/-- Rows 214824 to 214831. -/
theorem rows101 : run test 214824 8 = true := by decide +kernel
/-- Rows 214832 to 214839. -/
theorem rows102 : run test 214832 8 = true := by decide +kernel
/-- Rows 214840 to 214847. -/
theorem rows103 : run test 214840 8 = true := by decide +kernel
/-- Rows 214848 to 214855. -/
theorem rows104 : run test 214848 8 = true := by decide +kernel
/-- Rows 214856 to 214863. -/
theorem rows105 : run test 214856 8 = true := by decide +kernel
/-- Rows 214864 to 214871. -/
theorem rows106 : run test 214864 8 = true := by decide +kernel
/-- Rows 214872 to 214879. -/
theorem rows107 : run test 214872 8 = true := by decide +kernel
/-- Rows 214880 to 214887. -/
theorem rows108 : run test 214880 8 = true := by decide +kernel
/-- Rows 214888 to 214895. -/
theorem rows109 : run test 214888 8 = true := by decide +kernel
/-- Rows 214896 to 214903. -/
theorem rows110 : run test 214896 8 = true := by decide +kernel
/-- Rows 214904 to 214911. -/
theorem rows111 : run test 214904 8 = true := by decide +kernel
/-- Rows 214912 to 214919. -/
theorem rows112 : run test 214912 8 = true := by decide +kernel
/-- Rows 214920 to 214927. -/
theorem rows113 : run test 214920 8 = true := by decide +kernel
/-- Rows 214928 to 214935. -/
theorem rows114 : run test 214928 8 = true := by decide +kernel
/-- Rows 214936 to 214943. -/
theorem rows115 : run test 214936 8 = true := by decide +kernel
/-- Rows 214944 to 214951. -/
theorem rows116 : run test 214944 8 = true := by decide +kernel
/-- Rows 214952 to 214959. -/
theorem rows117 : run test 214952 8 = true := by decide +kernel
/-- Rows 214960 to 214967. -/
theorem rows118 : run test 214960 8 = true := by decide +kernel
/-- Rows 214968 to 214975. -/
theorem rows119 : run test 214968 8 = true := by decide +kernel
/-- Rows 214976 to 214983. -/
theorem rows120 : run test 214976 8 = true := by decide +kernel
/-- Rows 214984 to 214991. -/
theorem rows121 : run test 214984 8 = true := by decide +kernel
/-- Rows 214992 to 214999. -/
theorem rows122 : run test 214992 8 = true := by decide +kernel
/-- Rows 215000 to 215007. -/
theorem rows123 : run test 215000 8 = true := by decide +kernel
/-- Rows 215008 to 215015. -/
theorem rows124 : run test 215008 8 = true := by decide +kernel
/-- Rows 215016 to 215023. -/
theorem rows125 : run test 215016 8 = true := by decide +kernel
/-- Rows 215024 to 215031. -/
theorem rows126 : run test 215024 8 = true := by decide +kernel
/-- Rows 215032 to 215039. -/
theorem rows127 : run test 215032 8 = true := by decide +kernel

/-- Rows 214016 to 214143 pass. -/
theorem upto0016 : Upto test 214016 128 :=
  Upto.nil (p := test) (a := 214016) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 214016 to 214271 pass. -/
theorem upto0032 : Upto test 214016 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 214016 to 214399 pass. -/
theorem upto0048 : Upto test 214016 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 214016 to 214527 pass. -/
theorem upto0064 : Upto test 214016 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 214016 to 214655 pass. -/
theorem upto0080 : Upto test 214016 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 214016 to 214783 pass. -/
theorem upto0096 : Upto test 214016 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 214016 to 214911 pass. -/
theorem upto0112 : Upto test 214016 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 214016 to 215039 pass. -/
theorem rows : Upto test 214016 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part209
