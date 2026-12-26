import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part140

/-! Rows 211968 to 212991 of the row test, window 207 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part207` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part207
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,688,689,690,691,815,816,817,818,819,820,821,822,823,824,
    825,827,828,829,830,831],[207],[36,86,101,102,103,104],[3129,3130,3135,3147,3148,3159,3160,3163,3168,3169,3173,
    3174,3175,9351,9352,9355,9358,9359,9361,9362,9365,9366,9369,9372,9373,9375,9376,9379,9380,9382,9383,9388,9389,
    9391,9392,9393,9394,9395,9396,9398,9399,9400,9401,9402,9403,10824,10825,10826,10827,10828,10829,10830,10831,10832,
    10834,10835,10836,10838,10840,10842,10843,10845,10846,10847,10849,10850,10851,10852,10855,10856,10858,10859,10860,
    10861,10862,10864,10865,10866,10867,10868,10869,10871,10873,10877,10878,10879,10880,10881,10882,10884,10885,10886,
    10903,10904,10905,10906,10907,10908,10909,10910,10911,10912,10913,10914,10915,10916,10917,10918,10919,10920,10921,
    10922,10923,10924,10925,10926,10927,10928,10929,10930,10931,10932,10933,10934,10935,10936,10937,10938,10939,10940,
    10941,10942,10943,10944,10945,10946,10947,10948,10949,10950,10951,10952,10953,10954,10955,10956,10957,10958,10959,
    10960,10961,10962,10963,10964,10965,10966,10967,10968,10969,10970,10971,10972,10973,10974,10975,10976,10977,10978,
    10979,10980],[36,86,102,103,104],[251,252,255,256,263,264,267,268,269,270,271,632,634,635,636,637,638,639,640,642,
    643,644,645,646,647,648,755,756,757,758,759,760,763,764,765,766,767,768,769,770,771],[34],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 819 (.fork 690 (.fork 295 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.one 295 Edges.chunk00295)) (.fork 689 (.fork 688 (.one 688 Edges.chunk00688) (.one 689
    Edges.chunk00689)) (.one 690 Edges.chunk00690))) (.fork 816 (.fork 815 (.fork 691 (.one 691 Edges.chunk00691)
    (.one 815 Edges.chunk00815)) (.one 816 Edges.chunk00816)) (.fork 818 (.fork 817 (.one 817 Edges.chunk00817)
    (.one 818 Edges.chunk00818)) (.one 819 Edges.chunk00819)))) (.fork 825 (.fork 822 (.fork 821 (.fork 820 (.one 820
    Edges.chunk00820) (.one 821 Edges.chunk00821)) (.one 822 Edges.chunk00822)) (.fork 824 (.fork 823 (.one 823
    Edges.chunk00823) (.one 824 Edges.chunk00824)) (.one 825 Edges.chunk00825))) (.fork 829 (.fork 828 (.fork 827
    (.one 827 Edges.chunk00827) (.one 828 Edges.chunk00828)) (.one 829 Edges.chunk00829)) (.fork 830 (.one 830
    Edges.chunk00830) (.one 831 Edges.chunk00831)))))
  gauge := ChunkTree.get (.one 207 Gauges.chunk00207)
  start := ChunkTree.get (.fork 101 (.fork 86 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 86
    OutputStarts.chunk00086)) (.one 101 OutputStarts.chunk00101)) (.fork 103 (.fork 102 (.one 102
    OutputStarts.chunk00102) (.one 103 OutputStarts.chunk00103)) (.one 104 OutputStarts.chunk00104)))
  out := ChunkTree.get (.fork 10878 (.fork 9401 (.fork 9366 (.fork 3173 (.fork 3159 (.fork 3135 (.fork 3130
    (.fork 3129 (.one 3129 Outputs.chunk03129) (.one 3130 Outputs.chunk03130)) (.one 3135 Outputs.chunk03135))
    (.fork 3148 (.fork 3147 (.one 3147 Outputs.chunk03147) (.one 3148 Outputs.chunk03148)) (.one 3159
    Outputs.chunk03159))) (.fork 3168 (.fork 3163 (.fork 3160 (.one 3160 Outputs.chunk03160) (.one 3163
    Outputs.chunk03163)) (.one 3168 Outputs.chunk03168)) (.fork 3169 (.one 3169 Outputs.chunk03169) (.one 3173
    Outputs.chunk03173)))) (.fork 9358 (.fork 9351 (.fork 3175 (.fork 3174 (.one 3174 Outputs.chunk03174) (.one 3175
    Outputs.chunk03175)) (.one 9351 Outputs.chunk09351)) (.fork 9355 (.fork 9352 (.one 9352 Outputs.chunk09352)
    (.one 9355 Outputs.chunk09355)) (.one 9358 Outputs.chunk09358))) (.fork 9362 (.fork 9361 (.fork 9359 (.one 9359
    Outputs.chunk09359) (.one 9361 Outputs.chunk09361)) (.one 9362 Outputs.chunk09362)) (.fork 9365 (.one 9365
    Outputs.chunk09365) (.one 9366 Outputs.chunk09366))))) (.fork 9389 (.fork 9379 (.fork 9373 (.fork 9372
    (.fork 9369 (.one 9369 Outputs.chunk09369) (.one 9372 Outputs.chunk09372)) (.one 9373 Outputs.chunk09373))
    (.fork 9376 (.fork 9375 (.one 9375 Outputs.chunk09375) (.one 9376 Outputs.chunk09376)) (.one 9379
    Outputs.chunk09379))) (.fork 9383 (.fork 9382 (.fork 9380 (.one 9380 Outputs.chunk09380) (.one 9382
    Outputs.chunk09382)) (.one 9383 Outputs.chunk09383)) (.fork 9388 (.one 9388 Outputs.chunk09388) (.one 9389
    Outputs.chunk09389)))) (.fork 9395 (.fork 9393 (.fork 9392 (.fork 9391 (.one 9391 Outputs.chunk09391) (.one 9392
    Outputs.chunk09392)) (.one 9393 Outputs.chunk09393)) (.fork 9394 (.one 9394 Outputs.chunk09394) (.one 9395
    Outputs.chunk09395))) (.fork 9399 (.fork 9398 (.fork 9396 (.one 9396 Outputs.chunk09396) (.one 9398
    Outputs.chunk09398)) (.one 9399 Outputs.chunk09399)) (.fork 9400 (.one 9400 Outputs.chunk09400) (.one 9401
    Outputs.chunk09401)))))) (.fork 10847 (.fork 10832 (.fork 10827 (.fork 10824 (.fork 9403 (.fork 9402 (.one 9402
    Outputs.chunk09402) (.one 9403 Outputs.chunk09403)) (.one 10824 Outputs.chunk10824)) (.fork 10826 (.fork 10825
    (.one 10825 Outputs.chunk10825) (.one 10826 Outputs.chunk10826)) (.one 10827 Outputs.chunk10827))) (.fork 10830
    (.fork 10829 (.fork 10828 (.one 10828 Outputs.chunk10828) (.one 10829 Outputs.chunk10829)) (.one 10830
    Outputs.chunk10830)) (.fork 10831 (.one 10831 Outputs.chunk10831) (.one 10832 Outputs.chunk10832)))) (.fork 10840
    (.fork 10836 (.fork 10835 (.fork 10834 (.one 10834 Outputs.chunk10834) (.one 10835 Outputs.chunk10835))
    (.one 10836 Outputs.chunk10836)) (.fork 10838 (.one 10838 Outputs.chunk10838) (.one 10840 Outputs.chunk10840)))
    (.fork 10845 (.fork 10843 (.fork 10842 (.one 10842 Outputs.chunk10842) (.one 10843 Outputs.chunk10843))
    (.one 10845 Outputs.chunk10845)) (.fork 10846 (.one 10846 Outputs.chunk10846) (.one 10847 Outputs.chunk10847)))))
    (.fork 10862 (.fork 10856 (.fork 10851 (.fork 10850 (.fork 10849 (.one 10849 Outputs.chunk10849) (.one 10850
    Outputs.chunk10850)) (.one 10851 Outputs.chunk10851)) (.fork 10855 (.fork 10852 (.one 10852 Outputs.chunk10852)
    (.one 10855 Outputs.chunk10855)) (.one 10856 Outputs.chunk10856))) (.fork 10860 (.fork 10859 (.fork 10858
    (.one 10858 Outputs.chunk10858) (.one 10859 Outputs.chunk10859)) (.one 10860 Outputs.chunk10860)) (.fork 10861
    (.one 10861 Outputs.chunk10861) (.one 10862 Outputs.chunk10862)))) (.fork 10868 (.fork 10866 (.fork 10865
    (.fork 10864 (.one 10864 Outputs.chunk10864) (.one 10865 Outputs.chunk10865)) (.one 10866 Outputs.chunk10866))
    (.fork 10867 (.one 10867 Outputs.chunk10867) (.one 10868 Outputs.chunk10868))) (.fork 10873 (.fork 10871
    (.fork 10869 (.one 10869 Outputs.chunk10869) (.one 10871 Outputs.chunk10871)) (.one 10873 Outputs.chunk10873))
    (.fork 10877 (.one 10877 Outputs.chunk10877) (.one 10878 Outputs.chunk10878))))))) (.fork 10938 (.fork 10917
    (.fork 10906 (.fork 10885 (.fork 10881 (.fork 10880 (.fork 10879 (.one 10879 Outputs.chunk10879) (.one 10880
    Outputs.chunk10880)) (.one 10881 Outputs.chunk10881)) (.fork 10884 (.fork 10882 (.one 10882 Outputs.chunk10882)
    (.one 10884 Outputs.chunk10884)) (.one 10885 Outputs.chunk10885))) (.fork 10904 (.fork 10903 (.fork 10886
    (.one 10886 Outputs.chunk10886) (.one 10903 Outputs.chunk10903)) (.one 10904 Outputs.chunk10904)) (.fork 10905
    (.one 10905 Outputs.chunk10905) (.one 10906 Outputs.chunk10906)))) (.fork 10912 (.fork 10909 (.fork 10908
    (.fork 10907 (.one 10907 Outputs.chunk10907) (.one 10908 Outputs.chunk10908)) (.one 10909 Outputs.chunk10909))
    (.fork 10911 (.fork 10910 (.one 10910 Outputs.chunk10910) (.one 10911 Outputs.chunk10911)) (.one 10912
    Outputs.chunk10912))) (.fork 10915 (.fork 10914 (.fork 10913 (.one 10913 Outputs.chunk10913) (.one 10914
    Outputs.chunk10914)) (.one 10915 Outputs.chunk10915)) (.fork 10916 (.one 10916 Outputs.chunk10916) (.one 10917
    Outputs.chunk10917))))) (.fork 10928 (.fork 10923 (.fork 10920 (.fork 10919 (.fork 10918 (.one 10918
    Outputs.chunk10918) (.one 10919 Outputs.chunk10919)) (.one 10920 Outputs.chunk10920)) (.fork 10922 (.fork 10921
    (.one 10921 Outputs.chunk10921) (.one 10922 Outputs.chunk10922)) (.one 10923 Outputs.chunk10923))) (.fork 10926
    (.fork 10925 (.fork 10924 (.one 10924 Outputs.chunk10924) (.one 10925 Outputs.chunk10925)) (.one 10926
    Outputs.chunk10926)) (.fork 10927 (.one 10927 Outputs.chunk10927) (.one 10928 Outputs.chunk10928)))) (.fork 10933
    (.fork 10931 (.fork 10930 (.fork 10929 (.one 10929 Outputs.chunk10929) (.one 10930 Outputs.chunk10930))
    (.one 10931 Outputs.chunk10931)) (.fork 10932 (.one 10932 Outputs.chunk10932) (.one 10933 Outputs.chunk10933)))
    (.fork 10936 (.fork 10935 (.fork 10934 (.one 10934 Outputs.chunk10934) (.one 10935 Outputs.chunk10935))
    (.one 10936 Outputs.chunk10936)) (.fork 10937 (.one 10937 Outputs.chunk10937) (.one 10938
    Outputs.chunk10938)))))) (.fork 10959 (.fork 10949 (.fork 10944 (.fork 10941 (.fork 10940 (.fork 10939
    (.one 10939 Outputs.chunk10939) (.one 10940 Outputs.chunk10940)) (.one 10941 Outputs.chunk10941)) (.fork 10943
    (.fork 10942 (.one 10942 Outputs.chunk10942) (.one 10943 Outputs.chunk10943)) (.one 10944 Outputs.chunk10944)))
    (.fork 10947 (.fork 10946 (.fork 10945 (.one 10945 Outputs.chunk10945) (.one 10946 Outputs.chunk10946))
    (.one 10947 Outputs.chunk10947)) (.fork 10948 (.one 10948 Outputs.chunk10948) (.one 10949 Outputs.chunk10949))))
    (.fork 10954 (.fork 10952 (.fork 10951 (.fork 10950 (.one 10950 Outputs.chunk10950) (.one 10951
    Outputs.chunk10951)) (.one 10952 Outputs.chunk10952)) (.fork 10953 (.one 10953 Outputs.chunk10953) (.one 10954
    Outputs.chunk10954))) (.fork 10957 (.fork 10956 (.fork 10955 (.one 10955 Outputs.chunk10955) (.one 10956
    Outputs.chunk10956)) (.one 10957 Outputs.chunk10957)) (.fork 10958 (.one 10958 Outputs.chunk10958) (.one 10959
    Outputs.chunk10959))))) (.fork 10970 (.fork 10965 (.fork 10962 (.fork 10961 (.fork 10960 (.one 10960
    Outputs.chunk10960) (.one 10961 Outputs.chunk10961)) (.one 10962 Outputs.chunk10962)) (.fork 10964 (.fork 10963
    (.one 10963 Outputs.chunk10963) (.one 10964 Outputs.chunk10964)) (.one 10965 Outputs.chunk10965))) (.fork 10968
    (.fork 10967 (.fork 10966 (.one 10966 Outputs.chunk10966) (.one 10967 Outputs.chunk10967)) (.one 10968
    Outputs.chunk10968)) (.fork 10969 (.one 10969 Outputs.chunk10969) (.one 10970 Outputs.chunk10970)))) (.fork 10975
    (.fork 10973 (.fork 10972 (.fork 10971 (.one 10971 Outputs.chunk10971) (.one 10972 Outputs.chunk10972))
    (.one 10973 Outputs.chunk10973)) (.fork 10974 (.one 10974 Outputs.chunk10974) (.one 10975 Outputs.chunk10975)))
    (.fork 10978 (.fork 10977 (.fork 10976 (.one 10976 Outputs.chunk10976) (.one 10977 Outputs.chunk10977))
    (.one 10978 Outputs.chunk10978)) (.fork 10979 (.one 10979 Outputs.chunk10979) (.one 10980
    Outputs.chunk10980))))))))
  cstart := ChunkTree.get (.fork 102 (.fork 86 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 86
    CopyStarts.chunk00086)) (.one 102 CopyStarts.chunk00102)) (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 104
    CopyStarts.chunk00104)))
  copy := ChunkTree.get (.fork 643 (.fork 271 (.fork 264 (.fork 255 (.fork 252 (.fork 251 (.one 251
    Copies.chunk00251) (.one 252 Copies.chunk00252)) (.one 255 Copies.chunk00255)) (.fork 263 (.fork 256 (.one 256
    Copies.chunk00256) (.one 263 Copies.chunk00263)) (.one 264 Copies.chunk00264))) (.fork 269 (.fork 268 (.fork 267
    (.one 267 Copies.chunk00267) (.one 268 Copies.chunk00268)) (.one 269 Copies.chunk00269)) (.fork 270 (.one 270
    Copies.chunk00270) (.one 271 Copies.chunk00271)))) (.fork 637 (.fork 635 (.fork 634 (.fork 632 (.one 632
    Copies.chunk00632) (.one 634 Copies.chunk00634)) (.one 635 Copies.chunk00635)) (.fork 636 (.one 636
    Copies.chunk00636) (.one 637 Copies.chunk00637))) (.fork 640 (.fork 639 (.fork 638 (.one 638 Copies.chunk00638)
    (.one 639 Copies.chunk00639)) (.one 640 Copies.chunk00640)) (.fork 642 (.one 642 Copies.chunk00642) (.one 643
    Copies.chunk00643))))) (.fork 759 (.fork 648 (.fork 646 (.fork 645 (.fork 644 (.one 644 Copies.chunk00644)
    (.one 645 Copies.chunk00645)) (.one 646 Copies.chunk00646)) (.fork 647 (.one 647 Copies.chunk00647) (.one 648
    Copies.chunk00648))) (.fork 757 (.fork 756 (.fork 755 (.one 755 Copies.chunk00755) (.one 756 Copies.chunk00756))
    (.one 757 Copies.chunk00757)) (.fork 758 (.one 758 Copies.chunk00758) (.one 759 Copies.chunk00759)))) (.fork 766
    (.fork 764 (.fork 763 (.fork 760 (.one 760 Copies.chunk00760) (.one 763 Copies.chunk00763)) (.one 764
    Copies.chunk00764)) (.fork 765 (.one 765 Copies.chunk00765) (.one 766 Copies.chunk00766))) (.fork 769 (.fork 768
    (.fork 767 (.one 767 Copies.chunk00767) (.one 768 Copies.chunk00768)) (.one 769 Copies.chunk00769)) (.fork 770
    (.one 770 Copies.chunk00770) (.one 771 Copies.chunk00771))))))
  label := ChunkTree.get (.one 34 Labels.chunk00034)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 211968 to 211975. -/
theorem rows000 : run test 211968 8 = true := by decide +kernel
/-- Rows 211976 to 211983. -/
theorem rows001 : run test 211976 8 = true := by decide +kernel
/-- Rows 211984 to 211991. -/
theorem rows002 : run test 211984 8 = true := by decide +kernel
/-- Rows 211992 to 211999. -/
theorem rows003 : run test 211992 8 = true := by decide +kernel
/-- Rows 212000 to 212007. -/
theorem rows004 : run test 212000 8 = true := by decide +kernel
/-- Rows 212008 to 212015. -/
theorem rows005 : run test 212008 8 = true := by decide +kernel
/-- Rows 212016 to 212023. -/
theorem rows006 : run test 212016 8 = true := by decide +kernel
/-- Rows 212024 to 212031. -/
theorem rows007 : run test 212024 8 = true := by decide +kernel
/-- Rows 212032 to 212039. -/
theorem rows008 : run test 212032 8 = true := by decide +kernel
/-- Rows 212040 to 212047. -/
theorem rows009 : run test 212040 8 = true := by decide +kernel
/-- Rows 212048 to 212055. -/
theorem rows010 : run test 212048 8 = true := by decide +kernel
/-- Rows 212056 to 212063. -/
theorem rows011 : run test 212056 8 = true := by decide +kernel
/-- Rows 212064 to 212071. -/
theorem rows012 : run test 212064 8 = true := by decide +kernel
/-- Rows 212072 to 212079. -/
theorem rows013 : run test 212072 8 = true := by decide +kernel
/-- Rows 212080 to 212087. -/
theorem rows014 : run test 212080 8 = true := by decide +kernel
/-- Rows 212088 to 212095. -/
theorem rows015 : run test 212088 8 = true := by decide +kernel
/-- Rows 212096 to 212103. -/
theorem rows016 : run test 212096 8 = true := by decide +kernel
/-- Rows 212104 to 212111. -/
theorem rows017 : run test 212104 8 = true := by decide +kernel
/-- Rows 212112 to 212119. -/
theorem rows018 : run test 212112 8 = true := by decide +kernel
/-- Rows 212120 to 212127. -/
theorem rows019 : run test 212120 8 = true := by decide +kernel
/-- Rows 212128 to 212135. -/
theorem rows020 : run test 212128 8 = true := by decide +kernel
/-- Rows 212136 to 212143. -/
theorem rows021 : run test 212136 8 = true := by decide +kernel
/-- Rows 212144 to 212151. -/
theorem rows022 : run test 212144 8 = true := by decide +kernel
/-- Rows 212152 to 212159. -/
theorem rows023 : run test 212152 8 = true := by decide +kernel
/-- Rows 212160 to 212167. -/
theorem rows024 : run test 212160 8 = true := by decide +kernel
/-- Rows 212168 to 212175. -/
theorem rows025 : run test 212168 8 = true := by decide +kernel
/-- Rows 212176 to 212183. -/
theorem rows026 : run test 212176 8 = true := by decide +kernel
/-- Rows 212184 to 212191. -/
theorem rows027 : run test 212184 8 = true := by decide +kernel
/-- Rows 212192 to 212199. -/
theorem rows028 : run test 212192 8 = true := by decide +kernel
/-- Rows 212200 to 212207. -/
theorem rows029 : run test 212200 8 = true := by decide +kernel
/-- Rows 212208 to 212215. -/
theorem rows030 : run test 212208 8 = true := by decide +kernel
/-- Rows 212216 to 212223. -/
theorem rows031 : run test 212216 8 = true := by decide +kernel
/-- Rows 212224 to 212231. -/
theorem rows032 : run test 212224 8 = true := by decide +kernel
/-- Rows 212232 to 212239. -/
theorem rows033 : run test 212232 8 = true := by decide +kernel
/-- Rows 212240 to 212247. -/
theorem rows034 : run test 212240 8 = true := by decide +kernel
/-- Rows 212248 to 212255. -/
theorem rows035 : run test 212248 8 = true := by decide +kernel
/-- Rows 212256 to 212263. -/
theorem rows036 : run test 212256 8 = true := by decide +kernel
/-- Rows 212264 to 212271. -/
theorem rows037 : run test 212264 8 = true := by decide +kernel
/-- Rows 212272 to 212279. -/
theorem rows038 : run test 212272 8 = true := by decide +kernel
/-- Rows 212280 to 212287. -/
theorem rows039 : run test 212280 8 = true := by decide +kernel
/-- Rows 212288 to 212295. -/
theorem rows040 : run test 212288 8 = true := by decide +kernel
/-- Rows 212296 to 212303. -/
theorem rows041 : run test 212296 8 = true := by decide +kernel
/-- Rows 212304 to 212311. -/
theorem rows042 : run test 212304 8 = true := by decide +kernel
/-- Rows 212312 to 212319. -/
theorem rows043 : run test 212312 8 = true := by decide +kernel
/-- Rows 212320 to 212327. -/
theorem rows044 : run test 212320 8 = true := by decide +kernel
/-- Rows 212328 to 212335. -/
theorem rows045 : run test 212328 8 = true := by decide +kernel
/-- Rows 212336 to 212343. -/
theorem rows046 : run test 212336 8 = true := by decide +kernel
/-- Rows 212344 to 212351. -/
theorem rows047 : run test 212344 8 = true := by decide +kernel
/-- Rows 212352 to 212359. -/
theorem rows048 : run test 212352 8 = true := by decide +kernel
/-- Rows 212360 to 212367. -/
theorem rows049 : run test 212360 8 = true := by decide +kernel
/-- Rows 212368 to 212375. -/
theorem rows050 : run test 212368 8 = true := by decide +kernel
/-- Rows 212376 to 212383. -/
theorem rows051 : run test 212376 8 = true := by decide +kernel
/-- Rows 212384 to 212391. -/
theorem rows052 : run test 212384 8 = true := by decide +kernel
/-- Rows 212392 to 212399. -/
theorem rows053 : run test 212392 8 = true := by decide +kernel
/-- Rows 212400 to 212407. -/
theorem rows054 : run test 212400 8 = true := by decide +kernel
/-- Rows 212408 to 212415. -/
theorem rows055 : run test 212408 8 = true := by decide +kernel
/-- Rows 212416 to 212423. -/
theorem rows056 : run test 212416 8 = true := by decide +kernel
/-- Rows 212424 to 212431. -/
theorem rows057 : run test 212424 8 = true := by decide +kernel
/-- Rows 212432 to 212439. -/
theorem rows058 : run test 212432 8 = true := by decide +kernel
/-- Rows 212440 to 212447. -/
theorem rows059 : run test 212440 8 = true := by decide +kernel
/-- Rows 212448 to 212455. -/
theorem rows060 : run test 212448 8 = true := by decide +kernel
/-- Rows 212456 to 212463. -/
theorem rows061 : run test 212456 8 = true := by decide +kernel
/-- Rows 212464 to 212471. -/
theorem rows062 : run test 212464 8 = true := by decide +kernel
/-- Rows 212472 to 212479. -/
theorem rows063 : run test 212472 8 = true := by decide +kernel
/-- Rows 212480 to 212487. -/
theorem rows064 : run test 212480 8 = true := by decide +kernel
/-- Rows 212488 to 212495. -/
theorem rows065 : run test 212488 8 = true := by decide +kernel
/-- Rows 212496 to 212503. -/
theorem rows066 : run test 212496 8 = true := by decide +kernel
/-- Rows 212504 to 212511. -/
theorem rows067 : run test 212504 8 = true := by decide +kernel
/-- Rows 212512 to 212519. -/
theorem rows068 : run test 212512 8 = true := by decide +kernel
/-- Rows 212520 to 212527. -/
theorem rows069 : run test 212520 8 = true := by decide +kernel
/-- Rows 212528 to 212535. -/
theorem rows070 : run test 212528 8 = true := by decide +kernel
/-- Rows 212536 to 212543. -/
theorem rows071 : run test 212536 8 = true := by decide +kernel
/-- Rows 212544 to 212551. -/
theorem rows072 : run test 212544 8 = true := by decide +kernel
/-- Rows 212552 to 212559. -/
theorem rows073 : run test 212552 8 = true := by decide +kernel
/-- Rows 212560 to 212567. -/
theorem rows074 : run test 212560 8 = true := by decide +kernel
/-- Rows 212568 to 212575. -/
theorem rows075 : run test 212568 8 = true := by decide +kernel
/-- Rows 212576 to 212583. -/
theorem rows076 : run test 212576 8 = true := by decide +kernel
/-- Rows 212584 to 212591. -/
theorem rows077 : run test 212584 8 = true := by decide +kernel
/-- Rows 212592 to 212599. -/
theorem rows078 : run test 212592 8 = true := by decide +kernel
/-- Rows 212600 to 212607. -/
theorem rows079 : run test 212600 8 = true := by decide +kernel
/-- Rows 212608 to 212615. -/
theorem rows080 : run test 212608 8 = true := by decide +kernel
/-- Rows 212616 to 212623. -/
theorem rows081 : run test 212616 8 = true := by decide +kernel
/-- Rows 212624 to 212631. -/
theorem rows082 : run test 212624 8 = true := by decide +kernel
/-- Rows 212632 to 212639. -/
theorem rows083 : run test 212632 8 = true := by decide +kernel
/-- Rows 212640 to 212647. -/
theorem rows084 : run test 212640 8 = true := by decide +kernel
/-- Rows 212648 to 212655. -/
theorem rows085 : run test 212648 8 = true := by decide +kernel
/-- Rows 212656 to 212663. -/
theorem rows086 : run test 212656 8 = true := by decide +kernel
/-- Rows 212664 to 212671. -/
theorem rows087 : run test 212664 8 = true := by decide +kernel
/-- Rows 212672 to 212679. -/
theorem rows088 : run test 212672 8 = true := by decide +kernel
/-- Rows 212680 to 212687. -/
theorem rows089 : run test 212680 8 = true := by decide +kernel
/-- Rows 212688 to 212695. -/
theorem rows090 : run test 212688 8 = true := by decide +kernel
/-- Rows 212696 to 212703. -/
theorem rows091 : run test 212696 8 = true := by decide +kernel
/-- Rows 212704 to 212711. -/
theorem rows092 : run test 212704 8 = true := by decide +kernel
/-- Rows 212712 to 212719. -/
theorem rows093 : run test 212712 8 = true := by decide +kernel
/-- Rows 212720 to 212727. -/
theorem rows094 : run test 212720 8 = true := by decide +kernel
/-- Rows 212728 to 212735. -/
theorem rows095 : run test 212728 8 = true := by decide +kernel
/-- Rows 212736 to 212743. -/
theorem rows096 : run test 212736 8 = true := by decide +kernel
/-- Rows 212744 to 212751. -/
theorem rows097 : run test 212744 8 = true := by decide +kernel
/-- Rows 212752 to 212759. -/
theorem rows098 : run test 212752 8 = true := by decide +kernel
/-- Rows 212760 to 212767. -/
theorem rows099 : run test 212760 8 = true := by decide +kernel
/-- Rows 212768 to 212775. -/
theorem rows100 : run test 212768 8 = true := by decide +kernel
/-- Rows 212776 to 212783. -/
theorem rows101 : run test 212776 8 = true := by decide +kernel
/-- Rows 212784 to 212791. -/
theorem rows102 : run test 212784 8 = true := by decide +kernel
/-- Rows 212792 to 212799. -/
theorem rows103 : run test 212792 8 = true := by decide +kernel
/-- Rows 212800 to 212807. -/
theorem rows104 : run test 212800 8 = true := by decide +kernel
/-- Rows 212808 to 212815. -/
theorem rows105 : run test 212808 8 = true := by decide +kernel
/-- Rows 212816 to 212823. -/
theorem rows106 : run test 212816 8 = true := by decide +kernel
/-- Rows 212824 to 212831. -/
theorem rows107 : run test 212824 8 = true := by decide +kernel
/-- Rows 212832 to 212839. -/
theorem rows108 : run test 212832 8 = true := by decide +kernel
/-- Rows 212840 to 212847. -/
theorem rows109 : run test 212840 8 = true := by decide +kernel
/-- Rows 212848 to 212855. -/
theorem rows110 : run test 212848 8 = true := by decide +kernel
/-- Rows 212856 to 212863. -/
theorem rows111 : run test 212856 8 = true := by decide +kernel
/-- Rows 212864 to 212871. -/
theorem rows112 : run test 212864 8 = true := by decide +kernel
/-- Rows 212872 to 212879. -/
theorem rows113 : run test 212872 8 = true := by decide +kernel
/-- Rows 212880 to 212887. -/
theorem rows114 : run test 212880 8 = true := by decide +kernel
/-- Rows 212888 to 212895. -/
theorem rows115 : run test 212888 8 = true := by decide +kernel
/-- Rows 212896 to 212903. -/
theorem rows116 : run test 212896 8 = true := by decide +kernel
/-- Rows 212904 to 212911. -/
theorem rows117 : run test 212904 8 = true := by decide +kernel
/-- Rows 212912 to 212919. -/
theorem rows118 : run test 212912 8 = true := by decide +kernel
/-- Rows 212920 to 212927. -/
theorem rows119 : run test 212920 8 = true := by decide +kernel
/-- Rows 212928 to 212935. -/
theorem rows120 : run test 212928 8 = true := by decide +kernel
/-- Rows 212936 to 212943. -/
theorem rows121 : run test 212936 8 = true := by decide +kernel
/-- Rows 212944 to 212951. -/
theorem rows122 : run test 212944 8 = true := by decide +kernel
/-- Rows 212952 to 212959. -/
theorem rows123 : run test 212952 8 = true := by decide +kernel
/-- Rows 212960 to 212967. -/
theorem rows124 : run test 212960 8 = true := by decide +kernel
/-- Rows 212968 to 212975. -/
theorem rows125 : run test 212968 8 = true := by decide +kernel
/-- Rows 212976 to 212983. -/
theorem rows126 : run test 212976 8 = true := by decide +kernel
/-- Rows 212984 to 212991. -/
theorem rows127 : run test 212984 8 = true := by decide +kernel

/-- Rows 211968 to 212095 pass. -/
theorem upto0016 : Upto test 211968 128 :=
  Upto.nil (p := test) (a := 211968) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 211968 to 212223 pass. -/
theorem upto0032 : Upto test 211968 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 211968 to 212351 pass. -/
theorem upto0048 : Upto test 211968 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 211968 to 212479 pass. -/
theorem upto0064 : Upto test 211968 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 211968 to 212607 pass. -/
theorem upto0080 : Upto test 211968 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 211968 to 212735 pass. -/
theorem upto0096 : Upto test 211968 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 211968 to 212863 pass. -/
theorem upto0112 : Upto test 211968 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 211968 to 212991 pass. -/
theorem rows : Upto test 211968 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part207
