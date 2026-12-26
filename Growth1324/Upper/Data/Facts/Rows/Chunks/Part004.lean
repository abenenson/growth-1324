import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part008

/-! Rows 4096 to 5119 of the row test, window 4 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part004` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part004
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,2,3,4,5,6,7,15,16,17,18,19],[4],[0,1,2],[30,31,32,33,34,35,42,43,
    44,45,46,47,54,55,56,57,64,71,78,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,
    109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,
    137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,
    165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,
    193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,221,222,
    223,224,225,229,230,231,232,236,237,238,239,240,241,242,511,512,513,514,515,516,517,518,519,520,521,522,523,524,
    525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,
    553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,
    581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,
    609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,
    637,638,639],[0,2],[17,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 6 (.fork 3 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001))
    (.fork 2 (.one 2 Edges.chunk00002) (.one 3 Edges.chunk00003))) (.fork 5 (.fork 4 (.one 4 Edges.chunk00004)
    (.one 5 Edges.chunk00005)) (.one 6 Edges.chunk00006))) (.fork 16 (.fork 15 (.fork 7 (.one 7 Edges.chunk00007)
    (.one 15 Edges.chunk00015)) (.one 16 Edges.chunk00016)) (.fork 18 (.fork 17 (.one 17 Edges.chunk00017) (.one 18
    Edges.chunk00018)) (.one 19 Edges.chunk00019))))
  gauge := ChunkTree.get (.one 4 Gauges.chunk00004)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001)) (.one 2
    OutputStarts.chunk00002))
  out := ChunkTree.get (.fork 214 (.fork 140 (.fork 103 (.fork 78 (.fork 45 (.fork 34 (.fork 32 (.fork 31 (.fork 30
    (.one 30 Outputs.chunk00030) (.one 31 Outputs.chunk00031)) (.one 32 Outputs.chunk00032)) (.fork 33 (.one 33
    Outputs.chunk00033) (.one 34 Outputs.chunk00034))) (.fork 43 (.fork 42 (.fork 35 (.one 35 Outputs.chunk00035)
    (.one 42 Outputs.chunk00042)) (.one 43 Outputs.chunk00043)) (.fork 44 (.one 44 Outputs.chunk00044) (.one 45
    Outputs.chunk00045)))) (.fork 56 (.fork 54 (.fork 47 (.fork 46 (.one 46 Outputs.chunk00046) (.one 47
    Outputs.chunk00047)) (.one 54 Outputs.chunk00054)) (.fork 55 (.one 55 Outputs.chunk00055) (.one 56
    Outputs.chunk00056))) (.fork 64 (.fork 57 (.one 57 Outputs.chunk00057) (.one 64 Outputs.chunk00064)) (.fork 71
    (.one 71 Outputs.chunk00071) (.one 78 Outputs.chunk00078))))) (.fork 94 (.fork 89 (.fork 87 (.fork 86 (.fork 85
    (.one 85 Outputs.chunk00085) (.one 86 Outputs.chunk00086)) (.one 87 Outputs.chunk00087)) (.fork 88 (.one 88
    Outputs.chunk00088) (.one 89 Outputs.chunk00089))) (.fork 92 (.fork 91 (.fork 90 (.one 90 Outputs.chunk00090)
    (.one 91 Outputs.chunk00091)) (.one 92 Outputs.chunk00092)) (.fork 93 (.one 93 Outputs.chunk00093) (.one 94
    Outputs.chunk00094)))) (.fork 99 (.fork 97 (.fork 96 (.fork 95 (.one 95 Outputs.chunk00095) (.one 96
    Outputs.chunk00096)) (.one 97 Outputs.chunk00097)) (.fork 98 (.one 98 Outputs.chunk00098) (.one 99
    Outputs.chunk00099))) (.fork 101 (.fork 100 (.one 100 Outputs.chunk00100) (.one 101 Outputs.chunk00101))
    (.fork 102 (.one 102 Outputs.chunk00102) (.one 103 Outputs.chunk00103)))))) (.fork 122 (.fork 113 (.fork 108
    (.fork 106 (.fork 105 (.fork 104 (.one 104 Outputs.chunk00104) (.one 105 Outputs.chunk00105)) (.one 106
    Outputs.chunk00106)) (.fork 107 (.one 107 Outputs.chunk00107) (.one 108 Outputs.chunk00108))) (.fork 111
    (.fork 110 (.fork 109 (.one 109 Outputs.chunk00109) (.one 110 Outputs.chunk00110)) (.one 111 Outputs.chunk00111))
    (.fork 112 (.one 112 Outputs.chunk00112) (.one 113 Outputs.chunk00113)))) (.fork 118 (.fork 116 (.fork 115
    (.fork 114 (.one 114 Outputs.chunk00114) (.one 115 Outputs.chunk00115)) (.one 116 Outputs.chunk00116)) (.fork 117
    (.one 117 Outputs.chunk00117) (.one 118 Outputs.chunk00118))) (.fork 120 (.fork 119 (.one 119 Outputs.chunk00119)
    (.one 120 Outputs.chunk00120)) (.fork 121 (.one 121 Outputs.chunk00121) (.one 122 Outputs.chunk00122)))))
    (.fork 131 (.fork 127 (.fork 125 (.fork 124 (.fork 123 (.one 123 Outputs.chunk00123) (.one 124
    Outputs.chunk00124)) (.one 125 Outputs.chunk00125)) (.fork 126 (.one 126 Outputs.chunk00126) (.one 127
    Outputs.chunk00127))) (.fork 129 (.fork 128 (.one 128 Outputs.chunk00128) (.one 129 Outputs.chunk00129))
    (.fork 130 (.one 130 Outputs.chunk00130) (.one 131 Outputs.chunk00131)))) (.fork 136 (.fork 134 (.fork 133
    (.fork 132 (.one 132 Outputs.chunk00132) (.one 133 Outputs.chunk00133)) (.one 134 Outputs.chunk00134)) (.fork 135
    (.one 135 Outputs.chunk00135) (.one 136 Outputs.chunk00136))) (.fork 138 (.fork 137 (.one 137 Outputs.chunk00137)
    (.one 138 Outputs.chunk00138)) (.fork 139 (.one 139 Outputs.chunk00139) (.one 140 Outputs.chunk00140)))))))
    (.fork 177 (.fork 159 (.fork 150 (.fork 145 (.fork 143 (.fork 142 (.fork 141 (.one 141 Outputs.chunk00141)
    (.one 142 Outputs.chunk00142)) (.one 143 Outputs.chunk00143)) (.fork 144 (.one 144 Outputs.chunk00144) (.one 145
    Outputs.chunk00145))) (.fork 148 (.fork 147 (.fork 146 (.one 146 Outputs.chunk00146) (.one 147
    Outputs.chunk00147)) (.one 148 Outputs.chunk00148)) (.fork 149 (.one 149 Outputs.chunk00149) (.one 150
    Outputs.chunk00150)))) (.fork 155 (.fork 153 (.fork 152 (.fork 151 (.one 151 Outputs.chunk00151) (.one 152
    Outputs.chunk00152)) (.one 153 Outputs.chunk00153)) (.fork 154 (.one 154 Outputs.chunk00154) (.one 155
    Outputs.chunk00155))) (.fork 157 (.fork 156 (.one 156 Outputs.chunk00156) (.one 157 Outputs.chunk00157))
    (.fork 158 (.one 158 Outputs.chunk00158) (.one 159 Outputs.chunk00159))))) (.fork 168 (.fork 164 (.fork 162
    (.fork 161 (.fork 160 (.one 160 Outputs.chunk00160) (.one 161 Outputs.chunk00161)) (.one 162 Outputs.chunk00162))
    (.fork 163 (.one 163 Outputs.chunk00163) (.one 164 Outputs.chunk00164))) (.fork 166 (.fork 165 (.one 165
    Outputs.chunk00165) (.one 166 Outputs.chunk00166)) (.fork 167 (.one 167 Outputs.chunk00167) (.one 168
    Outputs.chunk00168)))) (.fork 173 (.fork 171 (.fork 170 (.fork 169 (.one 169 Outputs.chunk00169) (.one 170
    Outputs.chunk00170)) (.one 171 Outputs.chunk00171)) (.fork 172 (.one 172 Outputs.chunk00172) (.one 173
    Outputs.chunk00173))) (.fork 175 (.fork 174 (.one 174 Outputs.chunk00174) (.one 175 Outputs.chunk00175))
    (.fork 176 (.one 176 Outputs.chunk00176) (.one 177 Outputs.chunk00177)))))) (.fork 196 (.fork 187 (.fork 182
    (.fork 180 (.fork 179 (.fork 178 (.one 178 Outputs.chunk00178) (.one 179 Outputs.chunk00179)) (.one 180
    Outputs.chunk00180)) (.fork 181 (.one 181 Outputs.chunk00181) (.one 182 Outputs.chunk00182))) (.fork 185
    (.fork 184 (.fork 183 (.one 183 Outputs.chunk00183) (.one 184 Outputs.chunk00184)) (.one 185 Outputs.chunk00185))
    (.fork 186 (.one 186 Outputs.chunk00186) (.one 187 Outputs.chunk00187)))) (.fork 192 (.fork 190 (.fork 189
    (.fork 188 (.one 188 Outputs.chunk00188) (.one 189 Outputs.chunk00189)) (.one 190 Outputs.chunk00190)) (.fork 191
    (.one 191 Outputs.chunk00191) (.one 192 Outputs.chunk00192))) (.fork 194 (.fork 193 (.one 193 Outputs.chunk00193)
    (.one 194 Outputs.chunk00194)) (.fork 195 (.one 195 Outputs.chunk00195) (.one 196 Outputs.chunk00196)))))
    (.fork 205 (.fork 201 (.fork 199 (.fork 198 (.fork 197 (.one 197 Outputs.chunk00197) (.one 198
    Outputs.chunk00198)) (.one 199 Outputs.chunk00199)) (.fork 200 (.one 200 Outputs.chunk00200) (.one 201
    Outputs.chunk00201))) (.fork 203 (.fork 202 (.one 202 Outputs.chunk00202) (.one 203 Outputs.chunk00203))
    (.fork 204 (.one 204 Outputs.chunk00204) (.one 205 Outputs.chunk00205)))) (.fork 210 (.fork 208 (.fork 207
    (.fork 206 (.one 206 Outputs.chunk00206) (.one 207 Outputs.chunk00207)) (.one 208 Outputs.chunk00208)) (.fork 209
    (.one 209 Outputs.chunk00209) (.one 210 Outputs.chunk00210))) (.fork 212 (.fork 211 (.one 211 Outputs.chunk00211)
    (.one 212 Outputs.chunk00212)) (.fork 213 (.one 213 Outputs.chunk00213) (.one 214 Outputs.chunk00214))))))))
    (.fork 565 (.fork 528 (.fork 241 (.fork 229 (.fork 221 (.fork 217 (.fork 216 (.fork 215 (.one 215
    Outputs.chunk00215) (.one 216 Outputs.chunk00216)) (.one 217 Outputs.chunk00217)) (.fork 218 (.one 218
    Outputs.chunk00218) (.one 221 Outputs.chunk00221))) (.fork 224 (.fork 223 (.fork 222 (.one 222
    Outputs.chunk00222) (.one 223 Outputs.chunk00223)) (.one 224 Outputs.chunk00224)) (.fork 225 (.one 225
    Outputs.chunk00225) (.one 229 Outputs.chunk00229)))) (.fork 237 (.fork 232 (.fork 231 (.fork 230 (.one 230
    Outputs.chunk00230) (.one 231 Outputs.chunk00231)) (.one 232 Outputs.chunk00232)) (.fork 236 (.one 236
    Outputs.chunk00236) (.one 237 Outputs.chunk00237))) (.fork 239 (.fork 238 (.one 238 Outputs.chunk00238) (.one 239
    Outputs.chunk00239)) (.fork 240 (.one 240 Outputs.chunk00240) (.one 241 Outputs.chunk00241))))) (.fork 519
    (.fork 514 (.fork 512 (.fork 511 (.fork 242 (.one 242 Outputs.chunk00242) (.one 511 Outputs.chunk00511))
    (.one 512 Outputs.chunk00512)) (.fork 513 (.one 513 Outputs.chunk00513) (.one 514 Outputs.chunk00514)))
    (.fork 517 (.fork 516 (.fork 515 (.one 515 Outputs.chunk00515) (.one 516 Outputs.chunk00516)) (.one 517
    Outputs.chunk00517)) (.fork 518 (.one 518 Outputs.chunk00518) (.one 519 Outputs.chunk00519)))) (.fork 524
    (.fork 522 (.fork 521 (.fork 520 (.one 520 Outputs.chunk00520) (.one 521 Outputs.chunk00521)) (.one 522
    Outputs.chunk00522)) (.fork 523 (.one 523 Outputs.chunk00523) (.one 524 Outputs.chunk00524))) (.fork 526
    (.fork 525 (.one 525 Outputs.chunk00525) (.one 526 Outputs.chunk00526)) (.fork 527 (.one 527 Outputs.chunk00527)
    (.one 528 Outputs.chunk00528)))))) (.fork 547 (.fork 538 (.fork 533 (.fork 531 (.fork 530 (.fork 529 (.one 529
    Outputs.chunk00529) (.one 530 Outputs.chunk00530)) (.one 531 Outputs.chunk00531)) (.fork 532 (.one 532
    Outputs.chunk00532) (.one 533 Outputs.chunk00533))) (.fork 536 (.fork 535 (.fork 534 (.one 534
    Outputs.chunk00534) (.one 535 Outputs.chunk00535)) (.one 536 Outputs.chunk00536)) (.fork 537 (.one 537
    Outputs.chunk00537) (.one 538 Outputs.chunk00538)))) (.fork 543 (.fork 541 (.fork 540 (.fork 539 (.one 539
    Outputs.chunk00539) (.one 540 Outputs.chunk00540)) (.one 541 Outputs.chunk00541)) (.fork 542 (.one 542
    Outputs.chunk00542) (.one 543 Outputs.chunk00543))) (.fork 545 (.fork 544 (.one 544 Outputs.chunk00544) (.one 545
    Outputs.chunk00545)) (.fork 546 (.one 546 Outputs.chunk00546) (.one 547 Outputs.chunk00547))))) (.fork 556
    (.fork 552 (.fork 550 (.fork 549 (.fork 548 (.one 548 Outputs.chunk00548) (.one 549 Outputs.chunk00549))
    (.one 550 Outputs.chunk00550)) (.fork 551 (.one 551 Outputs.chunk00551) (.one 552 Outputs.chunk00552)))
    (.fork 554 (.fork 553 (.one 553 Outputs.chunk00553) (.one 554 Outputs.chunk00554)) (.fork 555 (.one 555
    Outputs.chunk00555) (.one 556 Outputs.chunk00556)))) (.fork 561 (.fork 559 (.fork 558 (.fork 557 (.one 557
    Outputs.chunk00557) (.one 558 Outputs.chunk00558)) (.one 559 Outputs.chunk00559)) (.fork 560 (.one 560
    Outputs.chunk00560) (.one 561 Outputs.chunk00561))) (.fork 563 (.fork 562 (.one 562 Outputs.chunk00562) (.one 563
    Outputs.chunk00563)) (.fork 564 (.one 564 Outputs.chunk00564) (.one 565 Outputs.chunk00565))))))) (.fork 602
    (.fork 584 (.fork 575 (.fork 570 (.fork 568 (.fork 567 (.fork 566 (.one 566 Outputs.chunk00566) (.one 567
    Outputs.chunk00567)) (.one 568 Outputs.chunk00568)) (.fork 569 (.one 569 Outputs.chunk00569) (.one 570
    Outputs.chunk00570))) (.fork 573 (.fork 572 (.fork 571 (.one 571 Outputs.chunk00571) (.one 572
    Outputs.chunk00572)) (.one 573 Outputs.chunk00573)) (.fork 574 (.one 574 Outputs.chunk00574) (.one 575
    Outputs.chunk00575)))) (.fork 580 (.fork 578 (.fork 577 (.fork 576 (.one 576 Outputs.chunk00576) (.one 577
    Outputs.chunk00577)) (.one 578 Outputs.chunk00578)) (.fork 579 (.one 579 Outputs.chunk00579) (.one 580
    Outputs.chunk00580))) (.fork 582 (.fork 581 (.one 581 Outputs.chunk00581) (.one 582 Outputs.chunk00582))
    (.fork 583 (.one 583 Outputs.chunk00583) (.one 584 Outputs.chunk00584))))) (.fork 593 (.fork 589 (.fork 587
    (.fork 586 (.fork 585 (.one 585 Outputs.chunk00585) (.one 586 Outputs.chunk00586)) (.one 587 Outputs.chunk00587))
    (.fork 588 (.one 588 Outputs.chunk00588) (.one 589 Outputs.chunk00589))) (.fork 591 (.fork 590 (.one 590
    Outputs.chunk00590) (.one 591 Outputs.chunk00591)) (.fork 592 (.one 592 Outputs.chunk00592) (.one 593
    Outputs.chunk00593)))) (.fork 598 (.fork 596 (.fork 595 (.fork 594 (.one 594 Outputs.chunk00594) (.one 595
    Outputs.chunk00595)) (.one 596 Outputs.chunk00596)) (.fork 597 (.one 597 Outputs.chunk00597) (.one 598
    Outputs.chunk00598))) (.fork 600 (.fork 599 (.one 599 Outputs.chunk00599) (.one 600 Outputs.chunk00600))
    (.fork 601 (.one 601 Outputs.chunk00601) (.one 602 Outputs.chunk00602)))))) (.fork 621 (.fork 612 (.fork 607
    (.fork 605 (.fork 604 (.fork 603 (.one 603 Outputs.chunk00603) (.one 604 Outputs.chunk00604)) (.one 605
    Outputs.chunk00605)) (.fork 606 (.one 606 Outputs.chunk00606) (.one 607 Outputs.chunk00607))) (.fork 610
    (.fork 609 (.fork 608 (.one 608 Outputs.chunk00608) (.one 609 Outputs.chunk00609)) (.one 610 Outputs.chunk00610))
    (.fork 611 (.one 611 Outputs.chunk00611) (.one 612 Outputs.chunk00612)))) (.fork 617 (.fork 615 (.fork 614
    (.fork 613 (.one 613 Outputs.chunk00613) (.one 614 Outputs.chunk00614)) (.one 615 Outputs.chunk00615)) (.fork 616
    (.one 616 Outputs.chunk00616) (.one 617 Outputs.chunk00617))) (.fork 619 (.fork 618 (.one 618 Outputs.chunk00618)
    (.one 619 Outputs.chunk00619)) (.fork 620 (.one 620 Outputs.chunk00620) (.one 621 Outputs.chunk00621)))))
    (.fork 630 (.fork 626 (.fork 624 (.fork 623 (.fork 622 (.one 622 Outputs.chunk00622) (.one 623
    Outputs.chunk00623)) (.one 624 Outputs.chunk00624)) (.fork 625 (.one 625 Outputs.chunk00625) (.one 626
    Outputs.chunk00626))) (.fork 628 (.fork 627 (.one 627 Outputs.chunk00627) (.one 628 Outputs.chunk00628))
    (.fork 629 (.one 629 Outputs.chunk00629) (.one 630 Outputs.chunk00630)))) (.fork 635 (.fork 633 (.fork 632
    (.fork 631 (.one 631 Outputs.chunk00631) (.one 632 Outputs.chunk00632)) (.one 633 Outputs.chunk00633)) (.fork 634
    (.one 634 Outputs.chunk00634) (.one 635 Outputs.chunk00635))) (.fork 637 (.fork 636 (.one 636 Outputs.chunk00636)
    (.one 637 Outputs.chunk00637)) (.fork 638 (.one 638 Outputs.chunk00638) (.one 639 Outputs.chunk00639)))))))))
  cstart := ChunkTree.get (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 2 CopyStarts.chunk00002))
  copy := ChunkTree.get (.fork 72 (.fork 68 (.fork 66 (.fork 17 (.one 17 Copies.chunk00017) (.one 66
    Copies.chunk00066)) (.fork 67 (.one 67 Copies.chunk00067) (.one 68 Copies.chunk00068))) (.fork 70 (.fork 69
    (.one 69 Copies.chunk00069) (.one 70 Copies.chunk00070)) (.fork 71 (.one 71 Copies.chunk00071) (.one 72
    Copies.chunk00072)))) (.fork 76 (.fork 74 (.fork 73 (.one 73 Copies.chunk00073) (.one 74 Copies.chunk00074))
    (.fork 75 (.one 75 Copies.chunk00075) (.one 76 Copies.chunk00076))) (.fork 78 (.fork 77 (.one 77
    Copies.chunk00077) (.one 78 Copies.chunk00078)) (.fork 79 (.one 79 Copies.chunk00079) (.one 80
    Copies.chunk00080)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 4096 to 4103. -/
theorem rows000 : run test 4096 8 = true := by decide +kernel
/-- Rows 4104 to 4111. -/
theorem rows001 : run test 4104 8 = true := by decide +kernel
/-- Rows 4112 to 4119. -/
theorem rows002 : run test 4112 8 = true := by decide +kernel
/-- Rows 4120 to 4127. -/
theorem rows003 : run test 4120 8 = true := by decide +kernel
/-- Rows 4128 to 4135. -/
theorem rows004 : run test 4128 8 = true := by decide +kernel
/-- Rows 4136 to 4143. -/
theorem rows005 : run test 4136 8 = true := by decide +kernel
/-- Rows 4144 to 4151. -/
theorem rows006 : run test 4144 8 = true := by decide +kernel
/-- Rows 4152 to 4159. -/
theorem rows007 : run test 4152 8 = true := by decide +kernel
/-- Rows 4160 to 4167. -/
theorem rows008 : run test 4160 8 = true := by decide +kernel
/-- Rows 4168 to 4175. -/
theorem rows009 : run test 4168 8 = true := by decide +kernel
/-- Rows 4176 to 4183. -/
theorem rows010 : run test 4176 8 = true := by decide +kernel
/-- Rows 4184 to 4191. -/
theorem rows011 : run test 4184 8 = true := by decide +kernel
/-- Rows 4192 to 4199. -/
theorem rows012 : run test 4192 8 = true := by decide +kernel
/-- Rows 4200 to 4207. -/
theorem rows013 : run test 4200 8 = true := by decide +kernel
/-- Rows 4208 to 4215. -/
theorem rows014 : run test 4208 8 = true := by decide +kernel
/-- Rows 4216 to 4223. -/
theorem rows015 : run test 4216 8 = true := by decide +kernel
/-- Rows 4224 to 4231. -/
theorem rows016 : run test 4224 8 = true := by decide +kernel
/-- Rows 4232 to 4239. -/
theorem rows017 : run test 4232 8 = true := by decide +kernel
/-- Rows 4240 to 4247. -/
theorem rows018 : run test 4240 8 = true := by decide +kernel
/-- Rows 4248 to 4255. -/
theorem rows019 : run test 4248 8 = true := by decide +kernel
/-- Rows 4256 to 4263. -/
theorem rows020 : run test 4256 8 = true := by decide +kernel
/-- Rows 4264 to 4271. -/
theorem rows021 : run test 4264 8 = true := by decide +kernel
/-- Rows 4272 to 4279. -/
theorem rows022 : run test 4272 8 = true := by decide +kernel
/-- Rows 4280 to 4287. -/
theorem rows023 : run test 4280 8 = true := by decide +kernel
/-- Rows 4288 to 4295. -/
theorem rows024 : run test 4288 8 = true := by decide +kernel
/-- Rows 4296 to 4303. -/
theorem rows025 : run test 4296 8 = true := by decide +kernel
/-- Rows 4304 to 4311. -/
theorem rows026 : run test 4304 8 = true := by decide +kernel
/-- Rows 4312 to 4319. -/
theorem rows027 : run test 4312 8 = true := by decide +kernel
/-- Rows 4320 to 4327. -/
theorem rows028 : run test 4320 8 = true := by decide +kernel
/-- Rows 4328 to 4335. -/
theorem rows029 : run test 4328 8 = true := by decide +kernel
/-- Rows 4336 to 4343. -/
theorem rows030 : run test 4336 8 = true := by decide +kernel
/-- Rows 4344 to 4351. -/
theorem rows031 : run test 4344 8 = true := by decide +kernel
/-- Rows 4352 to 4359. -/
theorem rows032 : run test 4352 8 = true := by decide +kernel
/-- Rows 4360 to 4367. -/
theorem rows033 : run test 4360 8 = true := by decide +kernel
/-- Rows 4368 to 4375. -/
theorem rows034 : run test 4368 8 = true := by decide +kernel
/-- Rows 4376 to 4383. -/
theorem rows035 : run test 4376 8 = true := by decide +kernel
/-- Rows 4384 to 4391. -/
theorem rows036 : run test 4384 8 = true := by decide +kernel
/-- Rows 4392 to 4399. -/
theorem rows037 : run test 4392 8 = true := by decide +kernel
/-- Rows 4400 to 4407. -/
theorem rows038 : run test 4400 8 = true := by decide +kernel
/-- Rows 4408 to 4415. -/
theorem rows039 : run test 4408 8 = true := by decide +kernel
/-- Rows 4416 to 4423. -/
theorem rows040 : run test 4416 8 = true := by decide +kernel
/-- Rows 4424 to 4431. -/
theorem rows041 : run test 4424 8 = true := by decide +kernel
/-- Rows 4432 to 4439. -/
theorem rows042 : run test 4432 8 = true := by decide +kernel
/-- Rows 4440 to 4447. -/
theorem rows043 : run test 4440 8 = true := by decide +kernel
/-- Rows 4448 to 4455. -/
theorem rows044 : run test 4448 8 = true := by decide +kernel
/-- Rows 4456 to 4463. -/
theorem rows045 : run test 4456 8 = true := by decide +kernel
/-- Rows 4464 to 4471. -/
theorem rows046 : run test 4464 8 = true := by decide +kernel
/-- Rows 4472 to 4479. -/
theorem rows047 : run test 4472 8 = true := by decide +kernel
/-- Rows 4480 to 4487. -/
theorem rows048 : run test 4480 8 = true := by decide +kernel
/-- Rows 4488 to 4495. -/
theorem rows049 : run test 4488 8 = true := by decide +kernel
/-- Rows 4496 to 4503. -/
theorem rows050 : run test 4496 8 = true := by decide +kernel
/-- Rows 4504 to 4511. -/
theorem rows051 : run test 4504 8 = true := by decide +kernel
/-- Rows 4512 to 4519. -/
theorem rows052 : run test 4512 8 = true := by decide +kernel
/-- Rows 4520 to 4527. -/
theorem rows053 : run test 4520 8 = true := by decide +kernel
/-- Rows 4528 to 4535. -/
theorem rows054 : run test 4528 8 = true := by decide +kernel
/-- Rows 4536 to 4543. -/
theorem rows055 : run test 4536 8 = true := by decide +kernel
/-- Rows 4544 to 4551. -/
theorem rows056 : run test 4544 8 = true := by decide +kernel
/-- Rows 4552 to 4559. -/
theorem rows057 : run test 4552 8 = true := by decide +kernel
/-- Rows 4560 to 4567. -/
theorem rows058 : run test 4560 8 = true := by decide +kernel
/-- Rows 4568 to 4575. -/
theorem rows059 : run test 4568 8 = true := by decide +kernel
/-- Rows 4576 to 4583. -/
theorem rows060 : run test 4576 8 = true := by decide +kernel
/-- Rows 4584 to 4591. -/
theorem rows061 : run test 4584 8 = true := by decide +kernel
/-- Rows 4592 to 4599. -/
theorem rows062 : run test 4592 8 = true := by decide +kernel
/-- Rows 4600 to 4607. -/
theorem rows063 : run test 4600 8 = true := by decide +kernel
/-- Rows 4608 to 4615. -/
theorem rows064 : run test 4608 8 = true := by decide +kernel
/-- Rows 4616 to 4623. -/
theorem rows065 : run test 4616 8 = true := by decide +kernel
/-- Rows 4624 to 4631. -/
theorem rows066 : run test 4624 8 = true := by decide +kernel
/-- Rows 4632 to 4639. -/
theorem rows067 : run test 4632 8 = true := by decide +kernel
/-- Rows 4640 to 4647. -/
theorem rows068 : run test 4640 8 = true := by decide +kernel
/-- Rows 4648 to 4655. -/
theorem rows069 : run test 4648 8 = true := by decide +kernel
/-- Rows 4656 to 4663. -/
theorem rows070 : run test 4656 8 = true := by decide +kernel
/-- Rows 4664 to 4671. -/
theorem rows071 : run test 4664 8 = true := by decide +kernel
/-- Rows 4672 to 4679. -/
theorem rows072 : run test 4672 8 = true := by decide +kernel
/-- Rows 4680 to 4687. -/
theorem rows073 : run test 4680 8 = true := by decide +kernel
/-- Rows 4688 to 4695. -/
theorem rows074 : run test 4688 8 = true := by decide +kernel
/-- Rows 4696 to 4703. -/
theorem rows075 : run test 4696 8 = true := by decide +kernel
/-- Rows 4704 to 4711. -/
theorem rows076 : run test 4704 8 = true := by decide +kernel
/-- Rows 4712 to 4719. -/
theorem rows077 : run test 4712 8 = true := by decide +kernel
/-- Rows 4720 to 4727. -/
theorem rows078 : run test 4720 8 = true := by decide +kernel
/-- Rows 4728 to 4735. -/
theorem rows079 : run test 4728 8 = true := by decide +kernel
/-- Rows 4736 to 4743. -/
theorem rows080 : run test 4736 8 = true := by decide +kernel
/-- Rows 4744 to 4751. -/
theorem rows081 : run test 4744 8 = true := by decide +kernel
/-- Rows 4752 to 4759. -/
theorem rows082 : run test 4752 8 = true := by decide +kernel
/-- Rows 4760 to 4767. -/
theorem rows083 : run test 4760 8 = true := by decide +kernel
/-- Rows 4768 to 4775. -/
theorem rows084 : run test 4768 8 = true := by decide +kernel
/-- Rows 4776 to 4783. -/
theorem rows085 : run test 4776 8 = true := by decide +kernel
/-- Rows 4784 to 4791. -/
theorem rows086 : run test 4784 8 = true := by decide +kernel
/-- Rows 4792 to 4799. -/
theorem rows087 : run test 4792 8 = true := by decide +kernel
/-- Rows 4800 to 4807. -/
theorem rows088 : run test 4800 8 = true := by decide +kernel
/-- Rows 4808 to 4815. -/
theorem rows089 : run test 4808 8 = true := by decide +kernel
/-- Rows 4816 to 4823. -/
theorem rows090 : run test 4816 8 = true := by decide +kernel
/-- Rows 4824 to 4831. -/
theorem rows091 : run test 4824 8 = true := by decide +kernel
/-- Rows 4832 to 4839. -/
theorem rows092 : run test 4832 8 = true := by decide +kernel
/-- Rows 4840 to 4847. -/
theorem rows093 : run test 4840 8 = true := by decide +kernel
/-- Rows 4848 to 4855. -/
theorem rows094 : run test 4848 8 = true := by decide +kernel
/-- Rows 4856 to 4863. -/
theorem rows095 : run test 4856 8 = true := by decide +kernel
/-- Rows 4864 to 4871. -/
theorem rows096 : run test 4864 8 = true := by decide +kernel
/-- Rows 4872 to 4879. -/
theorem rows097 : run test 4872 8 = true := by decide +kernel
/-- Rows 4880 to 4887. -/
theorem rows098 : run test 4880 8 = true := by decide +kernel
/-- Rows 4888 to 4895. -/
theorem rows099 : run test 4888 8 = true := by decide +kernel
/-- Rows 4896 to 4903. -/
theorem rows100 : run test 4896 8 = true := by decide +kernel
/-- Rows 4904 to 4911. -/
theorem rows101 : run test 4904 8 = true := by decide +kernel
/-- Rows 4912 to 4919. -/
theorem rows102 : run test 4912 8 = true := by decide +kernel
/-- Rows 4920 to 4927. -/
theorem rows103 : run test 4920 8 = true := by decide +kernel
/-- Rows 4928 to 4935. -/
theorem rows104 : run test 4928 8 = true := by decide +kernel
/-- Rows 4936 to 4943. -/
theorem rows105 : run test 4936 8 = true := by decide +kernel
/-- Rows 4944 to 4951. -/
theorem rows106 : run test 4944 8 = true := by decide +kernel
/-- Rows 4952 to 4959. -/
theorem rows107 : run test 4952 8 = true := by decide +kernel
/-- Rows 4960 to 4967. -/
theorem rows108 : run test 4960 8 = true := by decide +kernel
/-- Rows 4968 to 4975. -/
theorem rows109 : run test 4968 8 = true := by decide +kernel
/-- Rows 4976 to 4983. -/
theorem rows110 : run test 4976 8 = true := by decide +kernel
/-- Rows 4984 to 4991. -/
theorem rows111 : run test 4984 8 = true := by decide +kernel
/-- Rows 4992 to 4999. -/
theorem rows112 : run test 4992 8 = true := by decide +kernel
/-- Rows 5000 to 5007. -/
theorem rows113 : run test 5000 8 = true := by decide +kernel
/-- Rows 5008 to 5015. -/
theorem rows114 : run test 5008 8 = true := by decide +kernel
/-- Rows 5016 to 5023. -/
theorem rows115 : run test 5016 8 = true := by decide +kernel
/-- Rows 5024 to 5031. -/
theorem rows116 : run test 5024 8 = true := by decide +kernel
/-- Rows 5032 to 5039. -/
theorem rows117 : run test 5032 8 = true := by decide +kernel
/-- Rows 5040 to 5047. -/
theorem rows118 : run test 5040 8 = true := by decide +kernel
/-- Rows 5048 to 5055. -/
theorem rows119 : run test 5048 8 = true := by decide +kernel
/-- Rows 5056 to 5063. -/
theorem rows120 : run test 5056 8 = true := by decide +kernel
/-- Rows 5064 to 5071. -/
theorem rows121 : run test 5064 8 = true := by decide +kernel
/-- Rows 5072 to 5079. -/
theorem rows122 : run test 5072 8 = true := by decide +kernel
/-- Rows 5080 to 5087. -/
theorem rows123 : run test 5080 8 = true := by decide +kernel
/-- Rows 5088 to 5095. -/
theorem rows124 : run test 5088 8 = true := by decide +kernel
/-- Rows 5096 to 5103. -/
theorem rows125 : run test 5096 8 = true := by decide +kernel
/-- Rows 5104 to 5111. -/
theorem rows126 : run test 5104 8 = true := by decide +kernel
/-- Rows 5112 to 5119. -/
theorem rows127 : run test 5112 8 = true := by decide +kernel

/-- Rows 4096 to 4223 pass. -/
theorem upto0016 : Upto test 4096 128 :=
  Upto.nil (p := test) (a := 4096) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 4096 to 4351 pass. -/
theorem upto0032 : Upto test 4096 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 4096 to 4479 pass. -/
theorem upto0048 : Upto test 4096 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 4096 to 4607 pass. -/
theorem upto0064 : Upto test 4096 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 4096 to 4735 pass. -/
theorem upto0080 : Upto test 4096 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 4096 to 4863 pass. -/
theorem upto0096 : Upto test 4096 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 4096 to 4991 pass. -/
theorem upto0112 : Upto test 4096 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 4096 to 5119 pass. -/
theorem rows : Upto test 4096 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part004
