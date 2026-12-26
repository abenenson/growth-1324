import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part144

/-! Rows 218112 to 219135 of the row test, window 213 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part213` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part213
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[314,315,316,699,700,851,852,853,854,855],[213],[39,87,106,107],[3638,
    3639,3640,3641,3642,3643,3656,3660,3661,3664,3665,3669,3674,3675,3679,3680,3681,3682,3683,3684,3685,3686,9534,
    9535,9536,9537,9538,9541,9542,9543,9544,9546,9548,9549,9550,9551,9552,9553,9554,9555,9556,9557,11225,11226,11227,
    11228,11229,11232,11233,11234,11235,11236,11237,11238,11239,11240,11241,11242,11243,11244,11245,11246,11247,11248,
    11249,11250,11251,11252,11253,11254,11255,11256,11257,11258,11259,11260,11261,11262,11263,11264,11265,11266,11267,
    11268,11269,11270,11271,11272,11273,11274,11275,11276,11277,11278,11279,11280,11281,11282,11283,11284,11285,11286,
    11287,11288,11289],[39,87,106,107],[349,350,351,353,355,356,357,663,664,665,784],[36],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 700 (.fork 316 (.fork 315 (.fork 314 (.one 314 Edges.chunk00314) (.one 315
    Edges.chunk00315)) (.one 316 Edges.chunk00316)) (.fork 699 (.one 699 Edges.chunk00699) (.one 700
    Edges.chunk00700))) (.fork 853 (.fork 852 (.fork 851 (.one 851 Edges.chunk00851) (.one 852 Edges.chunk00852))
    (.one 853 Edges.chunk00853)) (.fork 854 (.one 854 Edges.chunk00854) (.one 855 Edges.chunk00855))))
  gauge := ChunkTree.get (.one 213 Gauges.chunk00213)
  start := ChunkTree.get (.fork 87 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 87 OutputStarts.chunk00087))
    (.fork 106 (.one 106 OutputStarts.chunk00106) (.one 107 OutputStarts.chunk00107)))
  out := ChunkTree.get (.fork 11237 (.fork 9538 (.fork 3675 (.fork 3656 (.fork 3641 (.fork 3639 (.fork 3638
    (.one 3638 Outputs.chunk03638) (.one 3639 Outputs.chunk03639)) (.fork 3640 (.one 3640 Outputs.chunk03640)
    (.one 3641 Outputs.chunk03641))) (.fork 3643 (.fork 3642 (.one 3642 Outputs.chunk03642) (.one 3643
    Outputs.chunk03643)) (.one 3656 Outputs.chunk03656))) (.fork 3665 (.fork 3661 (.fork 3660 (.one 3660
    Outputs.chunk03660) (.one 3661 Outputs.chunk03661)) (.fork 3664 (.one 3664 Outputs.chunk03664) (.one 3665
    Outputs.chunk03665))) (.fork 3674 (.fork 3669 (.one 3669 Outputs.chunk03669) (.one 3674 Outputs.chunk03674))
    (.one 3675 Outputs.chunk03675)))) (.fork 3685 (.fork 3682 (.fork 3680 (.fork 3679 (.one 3679 Outputs.chunk03679)
    (.one 3680 Outputs.chunk03680)) (.fork 3681 (.one 3681 Outputs.chunk03681) (.one 3682 Outputs.chunk03682)))
    (.fork 3684 (.fork 3683 (.one 3683 Outputs.chunk03683) (.one 3684 Outputs.chunk03684)) (.one 3685
    Outputs.chunk03685))) (.fork 9535 (.fork 9534 (.fork 3686 (.one 3686 Outputs.chunk03686) (.one 9534
    Outputs.chunk09534)) (.one 9535 Outputs.chunk09535)) (.fork 9537 (.fork 9536 (.one 9536 Outputs.chunk09536)
    (.one 9537 Outputs.chunk09537)) (.one 9538 Outputs.chunk09538))))) (.fork 9555 (.fork 9549 (.fork 9544
    (.fork 9542 (.fork 9541 (.one 9541 Outputs.chunk09541) (.one 9542 Outputs.chunk09542)) (.fork 9543 (.one 9543
    Outputs.chunk09543) (.one 9544 Outputs.chunk09544))) (.fork 9548 (.fork 9546 (.one 9546 Outputs.chunk09546)
    (.one 9548 Outputs.chunk09548)) (.one 9549 Outputs.chunk09549))) (.fork 9552 (.fork 9551 (.fork 9550 (.one 9550
    Outputs.chunk09550) (.one 9551 Outputs.chunk09551)) (.one 9552 Outputs.chunk09552)) (.fork 9554 (.fork 9553
    (.one 9553 Outputs.chunk09553) (.one 9554 Outputs.chunk09554)) (.one 9555 Outputs.chunk09555)))) (.fork 11229
    (.fork 11226 (.fork 9557 (.fork 9556 (.one 9556 Outputs.chunk09556) (.one 9557 Outputs.chunk09557)) (.fork 11225
    (.one 11225 Outputs.chunk11225) (.one 11226 Outputs.chunk11226))) (.fork 11228 (.fork 11227 (.one 11227
    Outputs.chunk11227) (.one 11228 Outputs.chunk11228)) (.one 11229 Outputs.chunk11229))) (.fork 11234 (.fork 11233
    (.fork 11232 (.one 11232 Outputs.chunk11232) (.one 11233 Outputs.chunk11233)) (.one 11234 Outputs.chunk11234))
    (.fork 11236 (.fork 11235 (.one 11235 Outputs.chunk11235) (.one 11236 Outputs.chunk11236)) (.one 11237
    Outputs.chunk11237)))))) (.fork 11263 (.fork 11250 (.fork 11244 (.fork 11241 (.fork 11239 (.fork 11238
    (.one 11238 Outputs.chunk11238) (.one 11239 Outputs.chunk11239)) (.fork 11240 (.one 11240 Outputs.chunk11240)
    (.one 11241 Outputs.chunk11241))) (.fork 11243 (.fork 11242 (.one 11242 Outputs.chunk11242) (.one 11243
    Outputs.chunk11243)) (.one 11244 Outputs.chunk11244))) (.fork 11247 (.fork 11246 (.fork 11245 (.one 11245
    Outputs.chunk11245) (.one 11246 Outputs.chunk11246)) (.one 11247 Outputs.chunk11247)) (.fork 11249 (.fork 11248
    (.one 11248 Outputs.chunk11248) (.one 11249 Outputs.chunk11249)) (.one 11250 Outputs.chunk11250)))) (.fork 11257
    (.fork 11254 (.fork 11252 (.fork 11251 (.one 11251 Outputs.chunk11251) (.one 11252 Outputs.chunk11252))
    (.fork 11253 (.one 11253 Outputs.chunk11253) (.one 11254 Outputs.chunk11254))) (.fork 11256 (.fork 11255
    (.one 11255 Outputs.chunk11255) (.one 11256 Outputs.chunk11256)) (.one 11257 Outputs.chunk11257))) (.fork 11260
    (.fork 11259 (.fork 11258 (.one 11258 Outputs.chunk11258) (.one 11259 Outputs.chunk11259)) (.one 11260
    Outputs.chunk11260)) (.fork 11262 (.fork 11261 (.one 11261 Outputs.chunk11261) (.one 11262 Outputs.chunk11262))
    (.one 11263 Outputs.chunk11263))))) (.fork 11276 (.fork 11270 (.fork 11267 (.fork 11265 (.fork 11264 (.one 11264
    Outputs.chunk11264) (.one 11265 Outputs.chunk11265)) (.fork 11266 (.one 11266 Outputs.chunk11266) (.one 11267
    Outputs.chunk11267))) (.fork 11269 (.fork 11268 (.one 11268 Outputs.chunk11268) (.one 11269 Outputs.chunk11269))
    (.one 11270 Outputs.chunk11270))) (.fork 11273 (.fork 11272 (.fork 11271 (.one 11271 Outputs.chunk11271)
    (.one 11272 Outputs.chunk11272)) (.one 11273 Outputs.chunk11273)) (.fork 11275 (.fork 11274 (.one 11274
    Outputs.chunk11274) (.one 11275 Outputs.chunk11275)) (.one 11276 Outputs.chunk11276)))) (.fork 11283 (.fork 11280
    (.fork 11278 (.fork 11277 (.one 11277 Outputs.chunk11277) (.one 11278 Outputs.chunk11278)) (.fork 11279
    (.one 11279 Outputs.chunk11279) (.one 11280 Outputs.chunk11280))) (.fork 11282 (.fork 11281 (.one 11281
    Outputs.chunk11281) (.one 11282 Outputs.chunk11282)) (.one 11283 Outputs.chunk11283))) (.fork 11286 (.fork 11285
    (.fork 11284 (.one 11284 Outputs.chunk11284) (.one 11285 Outputs.chunk11285)) (.one 11286 Outputs.chunk11286))
    (.fork 11288 (.fork 11287 (.one 11287 Outputs.chunk11287) (.one 11288 Outputs.chunk11288)) (.one 11289
    Outputs.chunk11289)))))))
  cstart := ChunkTree.get (.fork 87 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 87 CopyStarts.chunk00087))
    (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 107 CopyStarts.chunk00107)))
  copy := ChunkTree.get (.fork 356 (.fork 351 (.fork 350 (.fork 349 (.one 349 Copies.chunk00349) (.one 350
    Copies.chunk00350)) (.one 351 Copies.chunk00351)) (.fork 355 (.fork 353 (.one 353 Copies.chunk00353) (.one 355
    Copies.chunk00355)) (.one 356 Copies.chunk00356))) (.fork 664 (.fork 663 (.fork 357 (.one 357 Copies.chunk00357)
    (.one 663 Copies.chunk00663)) (.one 664 Copies.chunk00664)) (.fork 665 (.one 665 Copies.chunk00665) (.one 784
    Copies.chunk00784))))
  label := ChunkTree.get (.one 36 Labels.chunk00036)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 218112 to 218119. -/
theorem rows000 : run test 218112 8 = true := by decide +kernel
/-- Rows 218120 to 218127. -/
theorem rows001 : run test 218120 8 = true := by decide +kernel
/-- Rows 218128 to 218135. -/
theorem rows002 : run test 218128 8 = true := by decide +kernel
/-- Rows 218136 to 218143. -/
theorem rows003 : run test 218136 8 = true := by decide +kernel
/-- Rows 218144 to 218151. -/
theorem rows004 : run test 218144 8 = true := by decide +kernel
/-- Rows 218152 to 218159. -/
theorem rows005 : run test 218152 8 = true := by decide +kernel
/-- Rows 218160 to 218167. -/
theorem rows006 : run test 218160 8 = true := by decide +kernel
/-- Rows 218168 to 218175. -/
theorem rows007 : run test 218168 8 = true := by decide +kernel
/-- Rows 218176 to 218183. -/
theorem rows008 : run test 218176 8 = true := by decide +kernel
/-- Rows 218184 to 218191. -/
theorem rows009 : run test 218184 8 = true := by decide +kernel
/-- Rows 218192 to 218199. -/
theorem rows010 : run test 218192 8 = true := by decide +kernel
/-- Rows 218200 to 218207. -/
theorem rows011 : run test 218200 8 = true := by decide +kernel
/-- Rows 218208 to 218215. -/
theorem rows012 : run test 218208 8 = true := by decide +kernel
/-- Rows 218216 to 218223. -/
theorem rows013 : run test 218216 8 = true := by decide +kernel
/-- Rows 218224 to 218231. -/
theorem rows014 : run test 218224 8 = true := by decide +kernel
/-- Rows 218232 to 218239. -/
theorem rows015 : run test 218232 8 = true := by decide +kernel
/-- Rows 218240 to 218247. -/
theorem rows016 : run test 218240 8 = true := by decide +kernel
/-- Rows 218248 to 218255. -/
theorem rows017 : run test 218248 8 = true := by decide +kernel
/-- Rows 218256 to 218263. -/
theorem rows018 : run test 218256 8 = true := by decide +kernel
/-- Rows 218264 to 218271. -/
theorem rows019 : run test 218264 8 = true := by decide +kernel
/-- Rows 218272 to 218279. -/
theorem rows020 : run test 218272 8 = true := by decide +kernel
/-- Rows 218280 to 218287. -/
theorem rows021 : run test 218280 8 = true := by decide +kernel
/-- Rows 218288 to 218295. -/
theorem rows022 : run test 218288 8 = true := by decide +kernel
/-- Rows 218296 to 218303. -/
theorem rows023 : run test 218296 8 = true := by decide +kernel
/-- Rows 218304 to 218311. -/
theorem rows024 : run test 218304 8 = true := by decide +kernel
/-- Rows 218312 to 218319. -/
theorem rows025 : run test 218312 8 = true := by decide +kernel
/-- Rows 218320 to 218327. -/
theorem rows026 : run test 218320 8 = true := by decide +kernel
/-- Rows 218328 to 218335. -/
theorem rows027 : run test 218328 8 = true := by decide +kernel
/-- Rows 218336 to 218343. -/
theorem rows028 : run test 218336 8 = true := by decide +kernel
/-- Rows 218344 to 218351. -/
theorem rows029 : run test 218344 8 = true := by decide +kernel
/-- Rows 218352 to 218359. -/
theorem rows030 : run test 218352 8 = true := by decide +kernel
/-- Rows 218360 to 218367. -/
theorem rows031 : run test 218360 8 = true := by decide +kernel
/-- Rows 218368 to 218375. -/
theorem rows032 : run test 218368 8 = true := by decide +kernel
/-- Rows 218376 to 218383. -/
theorem rows033 : run test 218376 8 = true := by decide +kernel
/-- Rows 218384 to 218391. -/
theorem rows034 : run test 218384 8 = true := by decide +kernel
/-- Rows 218392 to 218399. -/
theorem rows035 : run test 218392 8 = true := by decide +kernel
/-- Rows 218400 to 218407. -/
theorem rows036 : run test 218400 8 = true := by decide +kernel
/-- Rows 218408 to 218415. -/
theorem rows037 : run test 218408 8 = true := by decide +kernel
/-- Rows 218416 to 218423. -/
theorem rows038 : run test 218416 8 = true := by decide +kernel
/-- Rows 218424 to 218431. -/
theorem rows039 : run test 218424 8 = true := by decide +kernel
/-- Rows 218432 to 218439. -/
theorem rows040 : run test 218432 8 = true := by decide +kernel
/-- Rows 218440 to 218447. -/
theorem rows041 : run test 218440 8 = true := by decide +kernel
/-- Rows 218448 to 218455. -/
theorem rows042 : run test 218448 8 = true := by decide +kernel
/-- Rows 218456 to 218463. -/
theorem rows043 : run test 218456 8 = true := by decide +kernel
/-- Rows 218464 to 218471. -/
theorem rows044 : run test 218464 8 = true := by decide +kernel
/-- Rows 218472 to 218479. -/
theorem rows045 : run test 218472 8 = true := by decide +kernel
/-- Rows 218480 to 218487. -/
theorem rows046 : run test 218480 8 = true := by decide +kernel
/-- Rows 218488 to 218495. -/
theorem rows047 : run test 218488 8 = true := by decide +kernel
/-- Rows 218496 to 218503. -/
theorem rows048 : run test 218496 8 = true := by decide +kernel
/-- Rows 218504 to 218511. -/
theorem rows049 : run test 218504 8 = true := by decide +kernel
/-- Rows 218512 to 218519. -/
theorem rows050 : run test 218512 8 = true := by decide +kernel
/-- Rows 218520 to 218527. -/
theorem rows051 : run test 218520 8 = true := by decide +kernel
/-- Rows 218528 to 218535. -/
theorem rows052 : run test 218528 8 = true := by decide +kernel
/-- Rows 218536 to 218543. -/
theorem rows053 : run test 218536 8 = true := by decide +kernel
/-- Rows 218544 to 218551. -/
theorem rows054 : run test 218544 8 = true := by decide +kernel
/-- Rows 218552 to 218559. -/
theorem rows055 : run test 218552 8 = true := by decide +kernel
/-- Rows 218560 to 218567. -/
theorem rows056 : run test 218560 8 = true := by decide +kernel
/-- Rows 218568 to 218575. -/
theorem rows057 : run test 218568 8 = true := by decide +kernel
/-- Rows 218576 to 218583. -/
theorem rows058 : run test 218576 8 = true := by decide +kernel
/-- Rows 218584 to 218591. -/
theorem rows059 : run test 218584 8 = true := by decide +kernel
/-- Rows 218592 to 218599. -/
theorem rows060 : run test 218592 8 = true := by decide +kernel
/-- Rows 218600 to 218607. -/
theorem rows061 : run test 218600 8 = true := by decide +kernel
/-- Rows 218608 to 218615. -/
theorem rows062 : run test 218608 8 = true := by decide +kernel
/-- Rows 218616 to 218623. -/
theorem rows063 : run test 218616 8 = true := by decide +kernel
/-- Rows 218624 to 218631. -/
theorem rows064 : run test 218624 8 = true := by decide +kernel
/-- Rows 218632 to 218639. -/
theorem rows065 : run test 218632 8 = true := by decide +kernel
/-- Rows 218640 to 218647. -/
theorem rows066 : run test 218640 8 = true := by decide +kernel
/-- Rows 218648 to 218655. -/
theorem rows067 : run test 218648 8 = true := by decide +kernel
/-- Rows 218656 to 218663. -/
theorem rows068 : run test 218656 8 = true := by decide +kernel
/-- Rows 218664 to 218671. -/
theorem rows069 : run test 218664 8 = true := by decide +kernel
/-- Rows 218672 to 218679. -/
theorem rows070 : run test 218672 8 = true := by decide +kernel
/-- Rows 218680 to 218687. -/
theorem rows071 : run test 218680 8 = true := by decide +kernel
/-- Rows 218688 to 218695. -/
theorem rows072 : run test 218688 8 = true := by decide +kernel
/-- Rows 218696 to 218703. -/
theorem rows073 : run test 218696 8 = true := by decide +kernel
/-- Rows 218704 to 218711. -/
theorem rows074 : run test 218704 8 = true := by decide +kernel
/-- Rows 218712 to 218719. -/
theorem rows075 : run test 218712 8 = true := by decide +kernel
/-- Rows 218720 to 218727. -/
theorem rows076 : run test 218720 8 = true := by decide +kernel
/-- Rows 218728 to 218735. -/
theorem rows077 : run test 218728 8 = true := by decide +kernel
/-- Rows 218736 to 218743. -/
theorem rows078 : run test 218736 8 = true := by decide +kernel
/-- Rows 218744 to 218751. -/
theorem rows079 : run test 218744 8 = true := by decide +kernel
/-- Rows 218752 to 218759. -/
theorem rows080 : run test 218752 8 = true := by decide +kernel
/-- Rows 218760 to 218767. -/
theorem rows081 : run test 218760 8 = true := by decide +kernel
/-- Rows 218768 to 218775. -/
theorem rows082 : run test 218768 8 = true := by decide +kernel
/-- Rows 218776 to 218783. -/
theorem rows083 : run test 218776 8 = true := by decide +kernel
/-- Rows 218784 to 218791. -/
theorem rows084 : run test 218784 8 = true := by decide +kernel
/-- Rows 218792 to 218799. -/
theorem rows085 : run test 218792 8 = true := by decide +kernel
/-- Rows 218800 to 218807. -/
theorem rows086 : run test 218800 8 = true := by decide +kernel
/-- Rows 218808 to 218815. -/
theorem rows087 : run test 218808 8 = true := by decide +kernel
/-- Rows 218816 to 218823. -/
theorem rows088 : run test 218816 8 = true := by decide +kernel
/-- Rows 218824 to 218831. -/
theorem rows089 : run test 218824 8 = true := by decide +kernel
/-- Rows 218832 to 218839. -/
theorem rows090 : run test 218832 8 = true := by decide +kernel
/-- Rows 218840 to 218847. -/
theorem rows091 : run test 218840 8 = true := by decide +kernel
/-- Rows 218848 to 218855. -/
theorem rows092 : run test 218848 8 = true := by decide +kernel
/-- Rows 218856 to 218863. -/
theorem rows093 : run test 218856 8 = true := by decide +kernel
/-- Rows 218864 to 218871. -/
theorem rows094 : run test 218864 8 = true := by decide +kernel
/-- Rows 218872 to 218879. -/
theorem rows095 : run test 218872 8 = true := by decide +kernel
/-- Rows 218880 to 218887. -/
theorem rows096 : run test 218880 8 = true := by decide +kernel
/-- Rows 218888 to 218895. -/
theorem rows097 : run test 218888 8 = true := by decide +kernel
/-- Rows 218896 to 218903. -/
theorem rows098 : run test 218896 8 = true := by decide +kernel
/-- Rows 218904 to 218911. -/
theorem rows099 : run test 218904 8 = true := by decide +kernel
/-- Rows 218912 to 218919. -/
theorem rows100 : run test 218912 8 = true := by decide +kernel
/-- Rows 218920 to 218927. -/
theorem rows101 : run test 218920 8 = true := by decide +kernel
/-- Rows 218928 to 218935. -/
theorem rows102 : run test 218928 8 = true := by decide +kernel
/-- Rows 218936 to 218943. -/
theorem rows103 : run test 218936 8 = true := by decide +kernel
/-- Rows 218944 to 218951. -/
theorem rows104 : run test 218944 8 = true := by decide +kernel
/-- Rows 218952 to 218959. -/
theorem rows105 : run test 218952 8 = true := by decide +kernel
/-- Rows 218960 to 218967. -/
theorem rows106 : run test 218960 8 = true := by decide +kernel
/-- Rows 218968 to 218975. -/
theorem rows107 : run test 218968 8 = true := by decide +kernel
/-- Rows 218976 to 218983. -/
theorem rows108 : run test 218976 8 = true := by decide +kernel
/-- Rows 218984 to 218991. -/
theorem rows109 : run test 218984 8 = true := by decide +kernel
/-- Rows 218992 to 218999. -/
theorem rows110 : run test 218992 8 = true := by decide +kernel
/-- Rows 219000 to 219007. -/
theorem rows111 : run test 219000 8 = true := by decide +kernel
/-- Rows 219008 to 219015. -/
theorem rows112 : run test 219008 8 = true := by decide +kernel
/-- Rows 219016 to 219023. -/
theorem rows113 : run test 219016 8 = true := by decide +kernel
/-- Rows 219024 to 219031. -/
theorem rows114 : run test 219024 8 = true := by decide +kernel
/-- Rows 219032 to 219039. -/
theorem rows115 : run test 219032 8 = true := by decide +kernel
/-- Rows 219040 to 219047. -/
theorem rows116 : run test 219040 8 = true := by decide +kernel
/-- Rows 219048 to 219055. -/
theorem rows117 : run test 219048 8 = true := by decide +kernel
/-- Rows 219056 to 219063. -/
theorem rows118 : run test 219056 8 = true := by decide +kernel
/-- Rows 219064 to 219071. -/
theorem rows119 : run test 219064 8 = true := by decide +kernel
/-- Rows 219072 to 219079. -/
theorem rows120 : run test 219072 8 = true := by decide +kernel
/-- Rows 219080 to 219087. -/
theorem rows121 : run test 219080 8 = true := by decide +kernel
/-- Rows 219088 to 219095. -/
theorem rows122 : run test 219088 8 = true := by decide +kernel
/-- Rows 219096 to 219103. -/
theorem rows123 : run test 219096 8 = true := by decide +kernel
/-- Rows 219104 to 219111. -/
theorem rows124 : run test 219104 8 = true := by decide +kernel
/-- Rows 219112 to 219119. -/
theorem rows125 : run test 219112 8 = true := by decide +kernel
/-- Rows 219120 to 219127. -/
theorem rows126 : run test 219120 8 = true := by decide +kernel
/-- Rows 219128 to 219135. -/
theorem rows127 : run test 219128 8 = true := by decide +kernel

/-- Rows 218112 to 218239 pass. -/
theorem upto0016 : Upto test 218112 128 :=
  Upto.nil (p := test) (a := 218112) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 218112 to 218367 pass. -/
theorem upto0032 : Upto test 218112 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 218112 to 218495 pass. -/
theorem upto0048 : Upto test 218112 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 218112 to 218623 pass. -/
theorem upto0064 : Upto test 218112 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 218112 to 218751 pass. -/
theorem upto0080 : Upto test 218112 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 218112 to 218879 pass. -/
theorem upto0096 : Upto test 218112 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 218112 to 219007 pass. -/
theorem upto0112 : Upto test 218112 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 218112 to 219135 pass. -/
theorem rows : Upto test 218112 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part213
