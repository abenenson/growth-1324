import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part008
import Growth1324.Upper.Data.Rows.Outputs.Part009

/-! Rows 5120 to 6143 of the row test, window 5 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part005` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part005
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,5,6,7,8,9,19,20,21,22,23],[5],[0,1,2,3],[158,159,160,161,162,163,
    164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,
    192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,216,217,218,219,220,221,222,223,224,225,226,
    227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,
    255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,
    283,284,285,289,290,291,292,296,297,298,299,300,301,302,303,304,635,636,637,638,639,640,641,642,643,644,645,646,
    647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,
    675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,
    703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,
    731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,
    759,760,761,762,763,764,765,766,767],[0,1,2,3],[79,80,81,82,83,84,85,86,87,88,89,90,91,92],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 9 (.fork 6 (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5 Edges.chunk00005))
    (.one 6 Edges.chunk00006)) (.fork 8 (.fork 7 (.one 7 Edges.chunk00007) (.one 8 Edges.chunk00008)) (.one 9
    Edges.chunk00009))) (.fork 21 (.fork 20 (.fork 19 (.one 19 Edges.chunk00019) (.one 20 Edges.chunk00020)) (.one 21
    Edges.chunk00021)) (.fork 22 (.one 22 Edges.chunk00022) (.one 23 Edges.chunk00023))))
  gauge := ChunkTree.get (.one 5 Gauges.chunk00005)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 3 OutputStarts.chunk00003)))
  out := ChunkTree.get (.fork 304 (.fork 231 (.fork 191 (.fork 174 (.fork 166 (.fork 162 (.fork 160 (.fork 159
    (.fork 158 (.one 158 Outputs.chunk00158) (.one 159 Outputs.chunk00159)) (.one 160 Outputs.chunk00160)) (.fork 161
    (.one 161 Outputs.chunk00161) (.one 162 Outputs.chunk00162))) (.fork 164 (.fork 163 (.one 163 Outputs.chunk00163)
    (.one 164 Outputs.chunk00164)) (.fork 165 (.one 165 Outputs.chunk00165) (.one 166 Outputs.chunk00166))))
    (.fork 170 (.fork 168 (.fork 167 (.one 167 Outputs.chunk00167) (.one 168 Outputs.chunk00168)) (.fork 169
    (.one 169 Outputs.chunk00169) (.one 170 Outputs.chunk00170))) (.fork 172 (.fork 171 (.one 171 Outputs.chunk00171)
    (.one 172 Outputs.chunk00172)) (.fork 173 (.one 173 Outputs.chunk00173) (.one 174 Outputs.chunk00174)))))
    (.fork 183 (.fork 179 (.fork 177 (.fork 176 (.fork 175 (.one 175 Outputs.chunk00175) (.one 176
    Outputs.chunk00176)) (.one 177 Outputs.chunk00177)) (.fork 178 (.one 178 Outputs.chunk00178) (.one 179
    Outputs.chunk00179))) (.fork 181 (.fork 180 (.one 180 Outputs.chunk00180) (.one 181 Outputs.chunk00181))
    (.fork 182 (.one 182 Outputs.chunk00182) (.one 183 Outputs.chunk00183)))) (.fork 187 (.fork 185 (.fork 184
    (.one 184 Outputs.chunk00184) (.one 185 Outputs.chunk00185)) (.fork 186 (.one 186 Outputs.chunk00186) (.one 187
    Outputs.chunk00187))) (.fork 189 (.fork 188 (.one 188 Outputs.chunk00188) (.one 189 Outputs.chunk00189))
    (.fork 190 (.one 190 Outputs.chunk00190) (.one 191 Outputs.chunk00191)))))) (.fork 208 (.fork 200 (.fork 196
    (.fork 194 (.fork 193 (.fork 192 (.one 192 Outputs.chunk00192) (.one 193 Outputs.chunk00193)) (.one 194
    Outputs.chunk00194)) (.fork 195 (.one 195 Outputs.chunk00195) (.one 196 Outputs.chunk00196))) (.fork 198
    (.fork 197 (.one 197 Outputs.chunk00197) (.one 198 Outputs.chunk00198)) (.fork 199 (.one 199 Outputs.chunk00199)
    (.one 200 Outputs.chunk00200)))) (.fork 204 (.fork 202 (.fork 201 (.one 201 Outputs.chunk00201) (.one 202
    Outputs.chunk00202)) (.fork 203 (.one 203 Outputs.chunk00203) (.one 204 Outputs.chunk00204))) (.fork 206
    (.fork 205 (.one 205 Outputs.chunk00205) (.one 206 Outputs.chunk00206)) (.fork 207 (.one 207 Outputs.chunk00207)
    (.one 208 Outputs.chunk00208))))) (.fork 223 (.fork 219 (.fork 217 (.fork 216 (.one 216 Outputs.chunk00216)
    (.one 217 Outputs.chunk00217)) (.fork 218 (.one 218 Outputs.chunk00218) (.one 219 Outputs.chunk00219)))
    (.fork 221 (.fork 220 (.one 220 Outputs.chunk00220) (.one 221 Outputs.chunk00221)) (.fork 222 (.one 222
    Outputs.chunk00222) (.one 223 Outputs.chunk00223)))) (.fork 227 (.fork 225 (.fork 224 (.one 224
    Outputs.chunk00224) (.one 225 Outputs.chunk00225)) (.fork 226 (.one 226 Outputs.chunk00226) (.one 227
    Outputs.chunk00227))) (.fork 229 (.fork 228 (.one 228 Outputs.chunk00228) (.one 229 Outputs.chunk00229))
    (.fork 230 (.one 230 Outputs.chunk00230) (.one 231 Outputs.chunk00231))))))) (.fork 265 (.fork 248 (.fork 240
    (.fork 236 (.fork 234 (.fork 233 (.fork 232 (.one 232 Outputs.chunk00232) (.one 233 Outputs.chunk00233))
    (.one 234 Outputs.chunk00234)) (.fork 235 (.one 235 Outputs.chunk00235) (.one 236 Outputs.chunk00236)))
    (.fork 238 (.fork 237 (.one 237 Outputs.chunk00237) (.one 238 Outputs.chunk00238)) (.fork 239 (.one 239
    Outputs.chunk00239) (.one 240 Outputs.chunk00240)))) (.fork 244 (.fork 242 (.fork 241 (.one 241
    Outputs.chunk00241) (.one 242 Outputs.chunk00242)) (.fork 243 (.one 243 Outputs.chunk00243) (.one 244
    Outputs.chunk00244))) (.fork 246 (.fork 245 (.one 245 Outputs.chunk00245) (.one 246 Outputs.chunk00246))
    (.fork 247 (.one 247 Outputs.chunk00247) (.one 248 Outputs.chunk00248))))) (.fork 257 (.fork 253 (.fork 251
    (.fork 250 (.fork 249 (.one 249 Outputs.chunk00249) (.one 250 Outputs.chunk00250)) (.one 251 Outputs.chunk00251))
    (.fork 252 (.one 252 Outputs.chunk00252) (.one 253 Outputs.chunk00253))) (.fork 255 (.fork 254 (.one 254
    Outputs.chunk00254) (.one 255 Outputs.chunk00255)) (.fork 256 (.one 256 Outputs.chunk00256) (.one 257
    Outputs.chunk00257)))) (.fork 261 (.fork 259 (.fork 258 (.one 258 Outputs.chunk00258) (.one 259
    Outputs.chunk00259)) (.fork 260 (.one 260 Outputs.chunk00260) (.one 261 Outputs.chunk00261))) (.fork 263
    (.fork 262 (.one 262 Outputs.chunk00262) (.one 263 Outputs.chunk00263)) (.fork 264 (.one 264 Outputs.chunk00264)
    (.one 265 Outputs.chunk00265)))))) (.fork 282 (.fork 274 (.fork 270 (.fork 268 (.fork 267 (.fork 266 (.one 266
    Outputs.chunk00266) (.one 267 Outputs.chunk00267)) (.one 268 Outputs.chunk00268)) (.fork 269 (.one 269
    Outputs.chunk00269) (.one 270 Outputs.chunk00270))) (.fork 272 (.fork 271 (.one 271 Outputs.chunk00271) (.one 272
    Outputs.chunk00272)) (.fork 273 (.one 273 Outputs.chunk00273) (.one 274 Outputs.chunk00274)))) (.fork 278
    (.fork 276 (.fork 275 (.one 275 Outputs.chunk00275) (.one 276 Outputs.chunk00276)) (.fork 277 (.one 277
    Outputs.chunk00277) (.one 278 Outputs.chunk00278))) (.fork 280 (.fork 279 (.one 279 Outputs.chunk00279) (.one 280
    Outputs.chunk00280)) (.fork 281 (.one 281 Outputs.chunk00281) (.one 282 Outputs.chunk00282))))) (.fork 296
    (.fork 289 (.fork 284 (.fork 283 (.one 283 Outputs.chunk00283) (.one 284 Outputs.chunk00284)) (.fork 285
    (.one 285 Outputs.chunk00285) (.one 289 Outputs.chunk00289))) (.fork 291 (.fork 290 (.one 290 Outputs.chunk00290)
    (.one 291 Outputs.chunk00291)) (.fork 292 (.one 292 Outputs.chunk00292) (.one 296 Outputs.chunk00296))))
    (.fork 300 (.fork 298 (.fork 297 (.one 297 Outputs.chunk00297) (.one 298 Outputs.chunk00298)) (.fork 299
    (.one 299 Outputs.chunk00299) (.one 300 Outputs.chunk00300))) (.fork 302 (.fork 301 (.one 301 Outputs.chunk00301)
    (.one 302 Outputs.chunk00302)) (.fork 303 (.one 303 Outputs.chunk00303) (.one 304 Outputs.chunk00304))))))))
    (.fork 701 (.fork 668 (.fork 651 (.fork 643 (.fork 639 (.fork 637 (.fork 636 (.fork 635 (.one 635
    Outputs.chunk00635) (.one 636 Outputs.chunk00636)) (.one 637 Outputs.chunk00637)) (.fork 638 (.one 638
    Outputs.chunk00638) (.one 639 Outputs.chunk00639))) (.fork 641 (.fork 640 (.one 640 Outputs.chunk00640) (.one 641
    Outputs.chunk00641)) (.fork 642 (.one 642 Outputs.chunk00642) (.one 643 Outputs.chunk00643)))) (.fork 647
    (.fork 645 (.fork 644 (.one 644 Outputs.chunk00644) (.one 645 Outputs.chunk00645)) (.fork 646 (.one 646
    Outputs.chunk00646) (.one 647 Outputs.chunk00647))) (.fork 649 (.fork 648 (.one 648 Outputs.chunk00648) (.one 649
    Outputs.chunk00649)) (.fork 650 (.one 650 Outputs.chunk00650) (.one 651 Outputs.chunk00651))))) (.fork 660
    (.fork 656 (.fork 654 (.fork 653 (.fork 652 (.one 652 Outputs.chunk00652) (.one 653 Outputs.chunk00653))
    (.one 654 Outputs.chunk00654)) (.fork 655 (.one 655 Outputs.chunk00655) (.one 656 Outputs.chunk00656)))
    (.fork 658 (.fork 657 (.one 657 Outputs.chunk00657) (.one 658 Outputs.chunk00658)) (.fork 659 (.one 659
    Outputs.chunk00659) (.one 660 Outputs.chunk00660)))) (.fork 664 (.fork 662 (.fork 661 (.one 661
    Outputs.chunk00661) (.one 662 Outputs.chunk00662)) (.fork 663 (.one 663 Outputs.chunk00663) (.one 664
    Outputs.chunk00664))) (.fork 666 (.fork 665 (.one 665 Outputs.chunk00665) (.one 666 Outputs.chunk00666))
    (.fork 667 (.one 667 Outputs.chunk00667) (.one 668 Outputs.chunk00668)))))) (.fork 685 (.fork 677 (.fork 673
    (.fork 671 (.fork 670 (.fork 669 (.one 669 Outputs.chunk00669) (.one 670 Outputs.chunk00670)) (.one 671
    Outputs.chunk00671)) (.fork 672 (.one 672 Outputs.chunk00672) (.one 673 Outputs.chunk00673))) (.fork 675
    (.fork 674 (.one 674 Outputs.chunk00674) (.one 675 Outputs.chunk00675)) (.fork 676 (.one 676 Outputs.chunk00676)
    (.one 677 Outputs.chunk00677)))) (.fork 681 (.fork 679 (.fork 678 (.one 678 Outputs.chunk00678) (.one 679
    Outputs.chunk00679)) (.fork 680 (.one 680 Outputs.chunk00680) (.one 681 Outputs.chunk00681))) (.fork 683
    (.fork 682 (.one 682 Outputs.chunk00682) (.one 683 Outputs.chunk00683)) (.fork 684 (.one 684 Outputs.chunk00684)
    (.one 685 Outputs.chunk00685))))) (.fork 693 (.fork 689 (.fork 687 (.fork 686 (.one 686 Outputs.chunk00686)
    (.one 687 Outputs.chunk00687)) (.fork 688 (.one 688 Outputs.chunk00688) (.one 689 Outputs.chunk00689)))
    (.fork 691 (.fork 690 (.one 690 Outputs.chunk00690) (.one 691 Outputs.chunk00691)) (.fork 692 (.one 692
    Outputs.chunk00692) (.one 693 Outputs.chunk00693)))) (.fork 697 (.fork 695 (.fork 694 (.one 694
    Outputs.chunk00694) (.one 695 Outputs.chunk00695)) (.fork 696 (.one 696 Outputs.chunk00696) (.one 697
    Outputs.chunk00697))) (.fork 699 (.fork 698 (.one 698 Outputs.chunk00698) (.one 699 Outputs.chunk00699))
    (.fork 700 (.one 700 Outputs.chunk00700) (.one 701 Outputs.chunk00701))))))) (.fork 734 (.fork 718 (.fork 710
    (.fork 706 (.fork 704 (.fork 703 (.fork 702 (.one 702 Outputs.chunk00702) (.one 703 Outputs.chunk00703))
    (.one 704 Outputs.chunk00704)) (.fork 705 (.one 705 Outputs.chunk00705) (.one 706 Outputs.chunk00706)))
    (.fork 708 (.fork 707 (.one 707 Outputs.chunk00707) (.one 708 Outputs.chunk00708)) (.fork 709 (.one 709
    Outputs.chunk00709) (.one 710 Outputs.chunk00710)))) (.fork 714 (.fork 712 (.fork 711 (.one 711
    Outputs.chunk00711) (.one 712 Outputs.chunk00712)) (.fork 713 (.one 713 Outputs.chunk00713) (.one 714
    Outputs.chunk00714))) (.fork 716 (.fork 715 (.one 715 Outputs.chunk00715) (.one 716 Outputs.chunk00716))
    (.fork 717 (.one 717 Outputs.chunk00717) (.one 718 Outputs.chunk00718))))) (.fork 726 (.fork 722 (.fork 720
    (.fork 719 (.one 719 Outputs.chunk00719) (.one 720 Outputs.chunk00720)) (.fork 721 (.one 721 Outputs.chunk00721)
    (.one 722 Outputs.chunk00722))) (.fork 724 (.fork 723 (.one 723 Outputs.chunk00723) (.one 724
    Outputs.chunk00724)) (.fork 725 (.one 725 Outputs.chunk00725) (.one 726 Outputs.chunk00726)))) (.fork 730
    (.fork 728 (.fork 727 (.one 727 Outputs.chunk00727) (.one 728 Outputs.chunk00728)) (.fork 729 (.one 729
    Outputs.chunk00729) (.one 730 Outputs.chunk00730))) (.fork 732 (.fork 731 (.one 731 Outputs.chunk00731) (.one 732
    Outputs.chunk00732)) (.fork 733 (.one 733 Outputs.chunk00733) (.one 734 Outputs.chunk00734)))))) (.fork 751
    (.fork 743 (.fork 739 (.fork 737 (.fork 736 (.fork 735 (.one 735 Outputs.chunk00735) (.one 736
    Outputs.chunk00736)) (.one 737 Outputs.chunk00737)) (.fork 738 (.one 738 Outputs.chunk00738) (.one 739
    Outputs.chunk00739))) (.fork 741 (.fork 740 (.one 740 Outputs.chunk00740) (.one 741 Outputs.chunk00741))
    (.fork 742 (.one 742 Outputs.chunk00742) (.one 743 Outputs.chunk00743)))) (.fork 747 (.fork 745 (.fork 744
    (.one 744 Outputs.chunk00744) (.one 745 Outputs.chunk00745)) (.fork 746 (.one 746 Outputs.chunk00746) (.one 747
    Outputs.chunk00747))) (.fork 749 (.fork 748 (.one 748 Outputs.chunk00748) (.one 749 Outputs.chunk00749))
    (.fork 750 (.one 750 Outputs.chunk00750) (.one 751 Outputs.chunk00751))))) (.fork 759 (.fork 755 (.fork 753
    (.fork 752 (.one 752 Outputs.chunk00752) (.one 753 Outputs.chunk00753)) (.fork 754 (.one 754 Outputs.chunk00754)
    (.one 755 Outputs.chunk00755))) (.fork 757 (.fork 756 (.one 756 Outputs.chunk00756) (.one 757
    Outputs.chunk00757)) (.fork 758 (.one 758 Outputs.chunk00758) (.one 759 Outputs.chunk00759)))) (.fork 763
    (.fork 761 (.fork 760 (.one 760 Outputs.chunk00760) (.one 761 Outputs.chunk00761)) (.fork 762 (.one 762
    Outputs.chunk00762) (.one 763 Outputs.chunk00763))) (.fork 765 (.fork 764 (.one 764 Outputs.chunk00764) (.one 765
    Outputs.chunk00765)) (.fork 766 (.one 766 Outputs.chunk00766) (.one 767 Outputs.chunk00767)))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.fork 2
    (.one 2 CopyStarts.chunk00002) (.one 3 CopyStarts.chunk00003)))
  copy := ChunkTree.get (.fork 85 (.fork 82 (.fork 80 (.fork 79 (.one 79 Copies.chunk00079) (.one 80
    Copies.chunk00080)) (.fork 81 (.one 81 Copies.chunk00081) (.one 82 Copies.chunk00082))) (.fork 84 (.fork 83
    (.one 83 Copies.chunk00083) (.one 84 Copies.chunk00084)) (.one 85 Copies.chunk00085))) (.fork 89 (.fork 87
    (.fork 86 (.one 86 Copies.chunk00086) (.one 87 Copies.chunk00087)) (.fork 88 (.one 88 Copies.chunk00088) (.one 89
    Copies.chunk00089))) (.fork 91 (.fork 90 (.one 90 Copies.chunk00090) (.one 91 Copies.chunk00091)) (.one 92
    Copies.chunk00092))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 5120 to 5127. -/
theorem rows000 : run test 5120 8 = true := by decide +kernel
/-- Rows 5128 to 5135. -/
theorem rows001 : run test 5128 8 = true := by decide +kernel
/-- Rows 5136 to 5143. -/
theorem rows002 : run test 5136 8 = true := by decide +kernel
/-- Rows 5144 to 5151. -/
theorem rows003 : run test 5144 8 = true := by decide +kernel
/-- Rows 5152 to 5159. -/
theorem rows004 : run test 5152 8 = true := by decide +kernel
/-- Rows 5160 to 5167. -/
theorem rows005 : run test 5160 8 = true := by decide +kernel
/-- Rows 5168 to 5175. -/
theorem rows006 : run test 5168 8 = true := by decide +kernel
/-- Rows 5176 to 5183. -/
theorem rows007 : run test 5176 8 = true := by decide +kernel
/-- Rows 5184 to 5191. -/
theorem rows008 : run test 5184 8 = true := by decide +kernel
/-- Rows 5192 to 5199. -/
theorem rows009 : run test 5192 8 = true := by decide +kernel
/-- Rows 5200 to 5207. -/
theorem rows010 : run test 5200 8 = true := by decide +kernel
/-- Rows 5208 to 5215. -/
theorem rows011 : run test 5208 8 = true := by decide +kernel
/-- Rows 5216 to 5223. -/
theorem rows012 : run test 5216 8 = true := by decide +kernel
/-- Rows 5224 to 5231. -/
theorem rows013 : run test 5224 8 = true := by decide +kernel
/-- Rows 5232 to 5239. -/
theorem rows014 : run test 5232 8 = true := by decide +kernel
/-- Rows 5240 to 5247. -/
theorem rows015 : run test 5240 8 = true := by decide +kernel
/-- Rows 5248 to 5255. -/
theorem rows016 : run test 5248 8 = true := by decide +kernel
/-- Rows 5256 to 5263. -/
theorem rows017 : run test 5256 8 = true := by decide +kernel
/-- Rows 5264 to 5271. -/
theorem rows018 : run test 5264 8 = true := by decide +kernel
/-- Rows 5272 to 5279. -/
theorem rows019 : run test 5272 8 = true := by decide +kernel
/-- Rows 5280 to 5287. -/
theorem rows020 : run test 5280 8 = true := by decide +kernel
/-- Rows 5288 to 5295. -/
theorem rows021 : run test 5288 8 = true := by decide +kernel
/-- Rows 5296 to 5303. -/
theorem rows022 : run test 5296 8 = true := by decide +kernel
/-- Rows 5304 to 5311. -/
theorem rows023 : run test 5304 8 = true := by decide +kernel
/-- Rows 5312 to 5319. -/
theorem rows024 : run test 5312 8 = true := by decide +kernel
/-- Rows 5320 to 5327. -/
theorem rows025 : run test 5320 8 = true := by decide +kernel
/-- Rows 5328 to 5335. -/
theorem rows026 : run test 5328 8 = true := by decide +kernel
/-- Rows 5336 to 5343. -/
theorem rows027 : run test 5336 8 = true := by decide +kernel
/-- Rows 5344 to 5351. -/
theorem rows028 : run test 5344 8 = true := by decide +kernel
/-- Rows 5352 to 5359. -/
theorem rows029 : run test 5352 8 = true := by decide +kernel
/-- Rows 5360 to 5367. -/
theorem rows030 : run test 5360 8 = true := by decide +kernel
/-- Rows 5368 to 5375. -/
theorem rows031 : run test 5368 8 = true := by decide +kernel
/-- Rows 5376 to 5383. -/
theorem rows032 : run test 5376 8 = true := by decide +kernel
/-- Rows 5384 to 5391. -/
theorem rows033 : run test 5384 8 = true := by decide +kernel
/-- Rows 5392 to 5399. -/
theorem rows034 : run test 5392 8 = true := by decide +kernel
/-- Rows 5400 to 5407. -/
theorem rows035 : run test 5400 8 = true := by decide +kernel
/-- Rows 5408 to 5415. -/
theorem rows036 : run test 5408 8 = true := by decide +kernel
/-- Rows 5416 to 5423. -/
theorem rows037 : run test 5416 8 = true := by decide +kernel
/-- Rows 5424 to 5431. -/
theorem rows038 : run test 5424 8 = true := by decide +kernel
/-- Rows 5432 to 5439. -/
theorem rows039 : run test 5432 8 = true := by decide +kernel
/-- Rows 5440 to 5447. -/
theorem rows040 : run test 5440 8 = true := by decide +kernel
/-- Rows 5448 to 5455. -/
theorem rows041 : run test 5448 8 = true := by decide +kernel
/-- Rows 5456 to 5463. -/
theorem rows042 : run test 5456 8 = true := by decide +kernel
/-- Rows 5464 to 5471. -/
theorem rows043 : run test 5464 8 = true := by decide +kernel
/-- Rows 5472 to 5479. -/
theorem rows044 : run test 5472 8 = true := by decide +kernel
/-- Rows 5480 to 5487. -/
theorem rows045 : run test 5480 8 = true := by decide +kernel
/-- Rows 5488 to 5495. -/
theorem rows046 : run test 5488 8 = true := by decide +kernel
/-- Rows 5496 to 5503. -/
theorem rows047 : run test 5496 8 = true := by decide +kernel
/-- Rows 5504 to 5511. -/
theorem rows048 : run test 5504 8 = true := by decide +kernel
/-- Rows 5512 to 5519. -/
theorem rows049 : run test 5512 8 = true := by decide +kernel
/-- Rows 5520 to 5527. -/
theorem rows050 : run test 5520 8 = true := by decide +kernel
/-- Rows 5528 to 5535. -/
theorem rows051 : run test 5528 8 = true := by decide +kernel
/-- Rows 5536 to 5543. -/
theorem rows052 : run test 5536 8 = true := by decide +kernel
/-- Rows 5544 to 5551. -/
theorem rows053 : run test 5544 8 = true := by decide +kernel
/-- Rows 5552 to 5559. -/
theorem rows054 : run test 5552 8 = true := by decide +kernel
/-- Rows 5560 to 5567. -/
theorem rows055 : run test 5560 8 = true := by decide +kernel
/-- Rows 5568 to 5575. -/
theorem rows056 : run test 5568 8 = true := by decide +kernel
/-- Rows 5576 to 5583. -/
theorem rows057 : run test 5576 8 = true := by decide +kernel
/-- Rows 5584 to 5591. -/
theorem rows058 : run test 5584 8 = true := by decide +kernel
/-- Rows 5592 to 5599. -/
theorem rows059 : run test 5592 8 = true := by decide +kernel
/-- Rows 5600 to 5607. -/
theorem rows060 : run test 5600 8 = true := by decide +kernel
/-- Rows 5608 to 5615. -/
theorem rows061 : run test 5608 8 = true := by decide +kernel
/-- Rows 5616 to 5623. -/
theorem rows062 : run test 5616 8 = true := by decide +kernel
/-- Rows 5624 to 5631. -/
theorem rows063 : run test 5624 8 = true := by decide +kernel
/-- Rows 5632 to 5639. -/
theorem rows064 : run test 5632 8 = true := by decide +kernel
/-- Rows 5640 to 5647. -/
theorem rows065 : run test 5640 8 = true := by decide +kernel
/-- Rows 5648 to 5655. -/
theorem rows066 : run test 5648 8 = true := by decide +kernel
/-- Rows 5656 to 5663. -/
theorem rows067 : run test 5656 8 = true := by decide +kernel
/-- Rows 5664 to 5671. -/
theorem rows068 : run test 5664 8 = true := by decide +kernel
/-- Rows 5672 to 5679. -/
theorem rows069 : run test 5672 8 = true := by decide +kernel
/-- Rows 5680 to 5687. -/
theorem rows070 : run test 5680 8 = true := by decide +kernel
/-- Rows 5688 to 5695. -/
theorem rows071 : run test 5688 8 = true := by decide +kernel
/-- Rows 5696 to 5703. -/
theorem rows072 : run test 5696 8 = true := by decide +kernel
/-- Rows 5704 to 5711. -/
theorem rows073 : run test 5704 8 = true := by decide +kernel
/-- Rows 5712 to 5719. -/
theorem rows074 : run test 5712 8 = true := by decide +kernel
/-- Rows 5720 to 5727. -/
theorem rows075 : run test 5720 8 = true := by decide +kernel
/-- Rows 5728 to 5735. -/
theorem rows076 : run test 5728 8 = true := by decide +kernel
/-- Rows 5736 to 5743. -/
theorem rows077 : run test 5736 8 = true := by decide +kernel
/-- Rows 5744 to 5751. -/
theorem rows078 : run test 5744 8 = true := by decide +kernel
/-- Rows 5752 to 5759. -/
theorem rows079 : run test 5752 8 = true := by decide +kernel
/-- Rows 5760 to 5767. -/
theorem rows080 : run test 5760 8 = true := by decide +kernel
/-- Rows 5768 to 5775. -/
theorem rows081 : run test 5768 8 = true := by decide +kernel
/-- Rows 5776 to 5783. -/
theorem rows082 : run test 5776 8 = true := by decide +kernel
/-- Rows 5784 to 5791. -/
theorem rows083 : run test 5784 8 = true := by decide +kernel
/-- Rows 5792 to 5799. -/
theorem rows084 : run test 5792 8 = true := by decide +kernel
/-- Rows 5800 to 5807. -/
theorem rows085 : run test 5800 8 = true := by decide +kernel
/-- Rows 5808 to 5815. -/
theorem rows086 : run test 5808 8 = true := by decide +kernel
/-- Rows 5816 to 5823. -/
theorem rows087 : run test 5816 8 = true := by decide +kernel
/-- Rows 5824 to 5831. -/
theorem rows088 : run test 5824 8 = true := by decide +kernel
/-- Rows 5832 to 5839. -/
theorem rows089 : run test 5832 8 = true := by decide +kernel
/-- Rows 5840 to 5847. -/
theorem rows090 : run test 5840 8 = true := by decide +kernel
/-- Rows 5848 to 5855. -/
theorem rows091 : run test 5848 8 = true := by decide +kernel
/-- Rows 5856 to 5863. -/
theorem rows092 : run test 5856 8 = true := by decide +kernel
/-- Rows 5864 to 5871. -/
theorem rows093 : run test 5864 8 = true := by decide +kernel
/-- Rows 5872 to 5879. -/
theorem rows094 : run test 5872 8 = true := by decide +kernel
/-- Rows 5880 to 5887. -/
theorem rows095 : run test 5880 8 = true := by decide +kernel
/-- Rows 5888 to 5895. -/
theorem rows096 : run test 5888 8 = true := by decide +kernel
/-- Rows 5896 to 5903. -/
theorem rows097 : run test 5896 8 = true := by decide +kernel
/-- Rows 5904 to 5911. -/
theorem rows098 : run test 5904 8 = true := by decide +kernel
/-- Rows 5912 to 5919. -/
theorem rows099 : run test 5912 8 = true := by decide +kernel
/-- Rows 5920 to 5927. -/
theorem rows100 : run test 5920 8 = true := by decide +kernel
/-- Rows 5928 to 5935. -/
theorem rows101 : run test 5928 8 = true := by decide +kernel
/-- Rows 5936 to 5943. -/
theorem rows102 : run test 5936 8 = true := by decide +kernel
/-- Rows 5944 to 5951. -/
theorem rows103 : run test 5944 8 = true := by decide +kernel
/-- Rows 5952 to 5959. -/
theorem rows104 : run test 5952 8 = true := by decide +kernel
/-- Rows 5960 to 5967. -/
theorem rows105 : run test 5960 8 = true := by decide +kernel
/-- Rows 5968 to 5975. -/
theorem rows106 : run test 5968 8 = true := by decide +kernel
/-- Rows 5976 to 5983. -/
theorem rows107 : run test 5976 8 = true := by decide +kernel
/-- Rows 5984 to 5991. -/
theorem rows108 : run test 5984 8 = true := by decide +kernel
/-- Rows 5992 to 5999. -/
theorem rows109 : run test 5992 8 = true := by decide +kernel
/-- Rows 6000 to 6007. -/
theorem rows110 : run test 6000 8 = true := by decide +kernel
/-- Rows 6008 to 6015. -/
theorem rows111 : run test 6008 8 = true := by decide +kernel
/-- Rows 6016 to 6023. -/
theorem rows112 : run test 6016 8 = true := by decide +kernel
/-- Rows 6024 to 6031. -/
theorem rows113 : run test 6024 8 = true := by decide +kernel
/-- Rows 6032 to 6039. -/
theorem rows114 : run test 6032 8 = true := by decide +kernel
/-- Rows 6040 to 6047. -/
theorem rows115 : run test 6040 8 = true := by decide +kernel
/-- Rows 6048 to 6055. -/
theorem rows116 : run test 6048 8 = true := by decide +kernel
/-- Rows 6056 to 6063. -/
theorem rows117 : run test 6056 8 = true := by decide +kernel
/-- Rows 6064 to 6071. -/
theorem rows118 : run test 6064 8 = true := by decide +kernel
/-- Rows 6072 to 6079. -/
theorem rows119 : run test 6072 8 = true := by decide +kernel
/-- Rows 6080 to 6087. -/
theorem rows120 : run test 6080 8 = true := by decide +kernel
/-- Rows 6088 to 6095. -/
theorem rows121 : run test 6088 8 = true := by decide +kernel
/-- Rows 6096 to 6103. -/
theorem rows122 : run test 6096 8 = true := by decide +kernel
/-- Rows 6104 to 6111. -/
theorem rows123 : run test 6104 8 = true := by decide +kernel
/-- Rows 6112 to 6119. -/
theorem rows124 : run test 6112 8 = true := by decide +kernel
/-- Rows 6120 to 6127. -/
theorem rows125 : run test 6120 8 = true := by decide +kernel
/-- Rows 6128 to 6135. -/
theorem rows126 : run test 6128 8 = true := by decide +kernel
/-- Rows 6136 to 6143. -/
theorem rows127 : run test 6136 8 = true := by decide +kernel

/-- Rows 5120 to 5247 pass. -/
theorem upto0016 : Upto test 5120 128 :=
  Upto.nil (p := test) (a := 5120) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 5120 to 5375 pass. -/
theorem upto0032 : Upto test 5120 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 5120 to 5503 pass. -/
theorem upto0048 : Upto test 5120 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 5120 to 5631 pass. -/
theorem upto0064 : Upto test 5120 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 5120 to 5759 pass. -/
theorem upto0080 : Upto test 5120 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 5120 to 5887 pass. -/
theorem upto0096 : Upto test 5120 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 5120 to 6015 pass. -/
theorem upto0112 : Upto test 5120 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 5120 to 6143 pass. -/
theorem rows : Upto test 5120 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part005
