import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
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
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part042
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088

/-! Rows 121856 to 122879 of the row test, window 119 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part119` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part119
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[299,300,301,302,303,406,407,476,477,478,479],[119],[37,50,59,60],
    [3257,3263,3268,3274,3279,3280,3289,3290,3291,3292,3293,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,
    3306,3307,3308,3309,3310,3311,3312,3313,3314,3315,3316,3317,3318,3319,3320,3321,3322,3323,3324,3325,3326,3327,
    3328,3329,3330,3331,3332,3333,3334,3335,3358,3359,3364,3369,3370,3371,3372,3373,5533,5534,5536,5537,5539,5540,
    5541,5542,5543,5544,5545,5546,5547,5559,5560,5562,5563,5564,5565,5566,6768,6769,6770,6771,6772,6773,6774,6775,
    6776,6777,6778,6779,6780,6781,6782,6783,6784,6785,6786,6787,6788,6789,6790,6791,6792,6793,6794,6795,6796,6797,
    6798,6799,6800,6801,6802,6803,6804,6805,6806,6807,6808,6809,6810,6811,6812,6813,6814,6815,6816,6817,6818,6819,
    6820,6821,6822,6823,6824,6825,6826,6827,6828,6829,6830,6831,6832,6833,6834,6835,6836,6837,6838,6839,6840,6841,
    6842,6843,6844,6845,6846,6847,6848,6849,6850,6851,6852,6853,6854,6855,6856,6857,6858,6859,6860,6861,6862,6863,
    6864,6865,6866,6867,6868,6869,6870,6871,6872,6873,6874,6875,6876,6877,6878,6879,6880,6881,6882,6883,6884],[37,50,
    59,60],[295,296,297,300,301,302,304,305,306,307,310,311,312,313,314,315,469,470,471,473,474,550,551,552,553],[15,
    16],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 406 (.fork 301 (.fork 300 (.fork 299 (.one 299 Edges.chunk00299) (.one 300
    Edges.chunk00300)) (.one 301 Edges.chunk00301)) (.fork 303 (.fork 302 (.one 302 Edges.chunk00302) (.one 303
    Edges.chunk00303)) (.one 406 Edges.chunk00406))) (.fork 477 (.fork 476 (.fork 407 (.one 407 Edges.chunk00407)
    (.one 476 Edges.chunk00476)) (.one 477 Edges.chunk00477)) (.fork 478 (.one 478 Edges.chunk00478) (.one 479
    Edges.chunk00479))))
  gauge := ChunkTree.get (.one 119 Gauges.chunk00119)
  start := ChunkTree.get (.fork 50 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 50 OutputStarts.chunk00050))
    (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60 OutputStarts.chunk00060)))
  out := ChunkTree.get (.fork 6786 (.fork 3333 (.fork 3308 (.fork 3296 (.fork 3289 (.fork 3274 (.fork 3263
    (.fork 3257 (.one 3257 Outputs.chunk03257) (.one 3263 Outputs.chunk03263)) (.fork 3268 (.one 3268
    Outputs.chunk03268) (.one 3274 Outputs.chunk03274))) (.fork 3280 (.fork 3279 (.one 3279 Outputs.chunk03279)
    (.one 3280 Outputs.chunk03280)) (.one 3289 Outputs.chunk03289))) (.fork 3292 (.fork 3291 (.fork 3290 (.one 3290
    Outputs.chunk03290) (.one 3291 Outputs.chunk03291)) (.one 3292 Outputs.chunk03292)) (.fork 3295 (.fork 3293
    (.one 3293 Outputs.chunk03293) (.one 3295 Outputs.chunk03295)) (.one 3296 Outputs.chunk03296)))) (.fork 3302
    (.fork 3299 (.fork 3298 (.fork 3297 (.one 3297 Outputs.chunk03297) (.one 3298 Outputs.chunk03298)) (.one 3299
    Outputs.chunk03299)) (.fork 3301 (.fork 3300 (.one 3300 Outputs.chunk03300) (.one 3301 Outputs.chunk03301))
    (.one 3302 Outputs.chunk03302))) (.fork 3305 (.fork 3304 (.fork 3303 (.one 3303 Outputs.chunk03303) (.one 3304
    Outputs.chunk03304)) (.one 3305 Outputs.chunk03305)) (.fork 3307 (.fork 3306 (.one 3306 Outputs.chunk03306)
    (.one 3307 Outputs.chunk03307)) (.one 3308 Outputs.chunk03308))))) (.fork 3321 (.fork 3315 (.fork 3312
    (.fork 3310 (.fork 3309 (.one 3309 Outputs.chunk03309) (.one 3310 Outputs.chunk03310)) (.fork 3311 (.one 3311
    Outputs.chunk03311) (.one 3312 Outputs.chunk03312))) (.fork 3314 (.fork 3313 (.one 3313 Outputs.chunk03313)
    (.one 3314 Outputs.chunk03314)) (.one 3315 Outputs.chunk03315))) (.fork 3318 (.fork 3317 (.fork 3316 (.one 3316
    Outputs.chunk03316) (.one 3317 Outputs.chunk03317)) (.one 3318 Outputs.chunk03318)) (.fork 3320 (.fork 3319
    (.one 3319 Outputs.chunk03319) (.one 3320 Outputs.chunk03320)) (.one 3321 Outputs.chunk03321)))) (.fork 3327
    (.fork 3324 (.fork 3323 (.fork 3322 (.one 3322 Outputs.chunk03322) (.one 3323 Outputs.chunk03323)) (.one 3324
    Outputs.chunk03324)) (.fork 3326 (.fork 3325 (.one 3325 Outputs.chunk03325) (.one 3326 Outputs.chunk03326))
    (.one 3327 Outputs.chunk03327))) (.fork 3330 (.fork 3329 (.fork 3328 (.one 3328 Outputs.chunk03328) (.one 3329
    Outputs.chunk03329)) (.one 3330 Outputs.chunk03330)) (.fork 3332 (.fork 3331 (.one 3331 Outputs.chunk03331)
    (.one 3332 Outputs.chunk03332)) (.one 3333 Outputs.chunk03333)))))) (.fork 5560 (.fork 5536 (.fork 3370
    (.fork 3359 (.fork 3335 (.fork 3334 (.one 3334 Outputs.chunk03334) (.one 3335 Outputs.chunk03335)) (.fork 3358
    (.one 3358 Outputs.chunk03358) (.one 3359 Outputs.chunk03359))) (.fork 3369 (.fork 3364 (.one 3364
    Outputs.chunk03364) (.one 3369 Outputs.chunk03369)) (.one 3370 Outputs.chunk03370))) (.fork 3373 (.fork 3372
    (.fork 3371 (.one 3371 Outputs.chunk03371) (.one 3372 Outputs.chunk03372)) (.one 3373 Outputs.chunk03373))
    (.fork 5534 (.fork 5533 (.one 5533 Outputs.chunk05533) (.one 5534 Outputs.chunk05534)) (.one 5536
    Outputs.chunk05536)))) (.fork 5543 (.fork 5540 (.fork 5539 (.fork 5537 (.one 5537 Outputs.chunk05537) (.one 5539
    Outputs.chunk05539)) (.one 5540 Outputs.chunk05540)) (.fork 5542 (.fork 5541 (.one 5541 Outputs.chunk05541)
    (.one 5542 Outputs.chunk05542)) (.one 5543 Outputs.chunk05543))) (.fork 5546 (.fork 5545 (.fork 5544 (.one 5544
    Outputs.chunk05544) (.one 5545 Outputs.chunk05545)) (.one 5546 Outputs.chunk05546)) (.fork 5559 (.fork 5547
    (.one 5547 Outputs.chunk05547) (.one 5559 Outputs.chunk05559)) (.one 5560 Outputs.chunk05560))))) (.fork 6774
    (.fork 6768 (.fork 5564 (.fork 5563 (.fork 5562 (.one 5562 Outputs.chunk05562) (.one 5563 Outputs.chunk05563))
    (.one 5564 Outputs.chunk05564)) (.fork 5566 (.fork 5565 (.one 5565 Outputs.chunk05565) (.one 5566
    Outputs.chunk05566)) (.one 6768 Outputs.chunk06768))) (.fork 6771 (.fork 6770 (.fork 6769 (.one 6769
    Outputs.chunk06769) (.one 6770 Outputs.chunk06770)) (.one 6771 Outputs.chunk06771)) (.fork 6773 (.fork 6772
    (.one 6772 Outputs.chunk06772) (.one 6773 Outputs.chunk06773)) (.one 6774 Outputs.chunk06774)))) (.fork 6780
    (.fork 6777 (.fork 6776 (.fork 6775 (.one 6775 Outputs.chunk06775) (.one 6776 Outputs.chunk06776)) (.one 6777
    Outputs.chunk06777)) (.fork 6779 (.fork 6778 (.one 6778 Outputs.chunk06778) (.one 6779 Outputs.chunk06779))
    (.one 6780 Outputs.chunk06780))) (.fork 6783 (.fork 6782 (.fork 6781 (.one 6781 Outputs.chunk06781) (.one 6782
    Outputs.chunk06782)) (.one 6783 Outputs.chunk06783)) (.fork 6785 (.fork 6784 (.one 6784 Outputs.chunk06784)
    (.one 6785 Outputs.chunk06785)) (.one 6786 Outputs.chunk06786))))))) (.fork 6835 (.fork 6811 (.fork 6799
    (.fork 6793 (.fork 6790 (.fork 6788 (.fork 6787 (.one 6787 Outputs.chunk06787) (.one 6788 Outputs.chunk06788))
    (.fork 6789 (.one 6789 Outputs.chunk06789) (.one 6790 Outputs.chunk06790))) (.fork 6792 (.fork 6791 (.one 6791
    Outputs.chunk06791) (.one 6792 Outputs.chunk06792)) (.one 6793 Outputs.chunk06793))) (.fork 6796 (.fork 6795
    (.fork 6794 (.one 6794 Outputs.chunk06794) (.one 6795 Outputs.chunk06795)) (.one 6796 Outputs.chunk06796))
    (.fork 6798 (.fork 6797 (.one 6797 Outputs.chunk06797) (.one 6798 Outputs.chunk06798)) (.one 6799
    Outputs.chunk06799)))) (.fork 6805 (.fork 6802 (.fork 6801 (.fork 6800 (.one 6800 Outputs.chunk06800) (.one 6801
    Outputs.chunk06801)) (.one 6802 Outputs.chunk06802)) (.fork 6804 (.fork 6803 (.one 6803 Outputs.chunk06803)
    (.one 6804 Outputs.chunk06804)) (.one 6805 Outputs.chunk06805))) (.fork 6808 (.fork 6807 (.fork 6806 (.one 6806
    Outputs.chunk06806) (.one 6807 Outputs.chunk06807)) (.one 6808 Outputs.chunk06808)) (.fork 6810 (.fork 6809
    (.one 6809 Outputs.chunk06809) (.one 6810 Outputs.chunk06810)) (.one 6811 Outputs.chunk06811))))) (.fork 6823
    (.fork 6817 (.fork 6814 (.fork 6813 (.fork 6812 (.one 6812 Outputs.chunk06812) (.one 6813 Outputs.chunk06813))
    (.one 6814 Outputs.chunk06814)) (.fork 6816 (.fork 6815 (.one 6815 Outputs.chunk06815) (.one 6816
    Outputs.chunk06816)) (.one 6817 Outputs.chunk06817))) (.fork 6820 (.fork 6819 (.fork 6818 (.one 6818
    Outputs.chunk06818) (.one 6819 Outputs.chunk06819)) (.one 6820 Outputs.chunk06820)) (.fork 6822 (.fork 6821
    (.one 6821 Outputs.chunk06821) (.one 6822 Outputs.chunk06822)) (.one 6823 Outputs.chunk06823)))) (.fork 6829
    (.fork 6826 (.fork 6825 (.fork 6824 (.one 6824 Outputs.chunk06824) (.one 6825 Outputs.chunk06825)) (.one 6826
    Outputs.chunk06826)) (.fork 6828 (.fork 6827 (.one 6827 Outputs.chunk06827) (.one 6828 Outputs.chunk06828))
    (.one 6829 Outputs.chunk06829))) (.fork 6832 (.fork 6831 (.fork 6830 (.one 6830 Outputs.chunk06830) (.one 6831
    Outputs.chunk06831)) (.one 6832 Outputs.chunk06832)) (.fork 6834 (.fork 6833 (.one 6833 Outputs.chunk06833)
    (.one 6834 Outputs.chunk06834)) (.one 6835 Outputs.chunk06835)))))) (.fork 6860 (.fork 6848 (.fork 6842
    (.fork 6839 (.fork 6837 (.fork 6836 (.one 6836 Outputs.chunk06836) (.one 6837 Outputs.chunk06837)) (.fork 6838
    (.one 6838 Outputs.chunk06838) (.one 6839 Outputs.chunk06839))) (.fork 6841 (.fork 6840 (.one 6840
    Outputs.chunk06840) (.one 6841 Outputs.chunk06841)) (.one 6842 Outputs.chunk06842))) (.fork 6845 (.fork 6844
    (.fork 6843 (.one 6843 Outputs.chunk06843) (.one 6844 Outputs.chunk06844)) (.one 6845 Outputs.chunk06845))
    (.fork 6847 (.fork 6846 (.one 6846 Outputs.chunk06846) (.one 6847 Outputs.chunk06847)) (.one 6848
    Outputs.chunk06848)))) (.fork 6854 (.fork 6851 (.fork 6850 (.fork 6849 (.one 6849 Outputs.chunk06849) (.one 6850
    Outputs.chunk06850)) (.one 6851 Outputs.chunk06851)) (.fork 6853 (.fork 6852 (.one 6852 Outputs.chunk06852)
    (.one 6853 Outputs.chunk06853)) (.one 6854 Outputs.chunk06854))) (.fork 6857 (.fork 6856 (.fork 6855 (.one 6855
    Outputs.chunk06855) (.one 6856 Outputs.chunk06856)) (.one 6857 Outputs.chunk06857)) (.fork 6859 (.fork 6858
    (.one 6858 Outputs.chunk06858) (.one 6859 Outputs.chunk06859)) (.one 6860 Outputs.chunk06860))))) (.fork 6872
    (.fork 6866 (.fork 6863 (.fork 6862 (.fork 6861 (.one 6861 Outputs.chunk06861) (.one 6862 Outputs.chunk06862))
    (.one 6863 Outputs.chunk06863)) (.fork 6865 (.fork 6864 (.one 6864 Outputs.chunk06864) (.one 6865
    Outputs.chunk06865)) (.one 6866 Outputs.chunk06866))) (.fork 6869 (.fork 6868 (.fork 6867 (.one 6867
    Outputs.chunk06867) (.one 6868 Outputs.chunk06868)) (.one 6869 Outputs.chunk06869)) (.fork 6871 (.fork 6870
    (.one 6870 Outputs.chunk06870) (.one 6871 Outputs.chunk06871)) (.one 6872 Outputs.chunk06872)))) (.fork 6878
    (.fork 6875 (.fork 6874 (.fork 6873 (.one 6873 Outputs.chunk06873) (.one 6874 Outputs.chunk06874)) (.one 6875
    Outputs.chunk06875)) (.fork 6877 (.fork 6876 (.one 6876 Outputs.chunk06876) (.one 6877 Outputs.chunk06877))
    (.one 6878 Outputs.chunk06878))) (.fork 6881 (.fork 6880 (.fork 6879 (.one 6879 Outputs.chunk06879) (.one 6880
    Outputs.chunk06880)) (.one 6881 Outputs.chunk06881)) (.fork 6883 (.fork 6882 (.one 6882 Outputs.chunk06882)
    (.one 6883 Outputs.chunk06883)) (.one 6884 Outputs.chunk06884))))))))
  cstart := ChunkTree.get (.fork 50 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 50 CopyStarts.chunk00050))
    (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 60 CopyStarts.chunk00060)))
  copy := ChunkTree.get (.fork 312 (.fork 304 (.fork 300 (.fork 296 (.fork 295 (.one 295 Copies.chunk00295) (.one 296
    Copies.chunk00296)) (.fork 297 (.one 297 Copies.chunk00297) (.one 300 Copies.chunk00300))) (.fork 302 (.fork 301
    (.one 301 Copies.chunk00301) (.one 302 Copies.chunk00302)) (.one 304 Copies.chunk00304))) (.fork 307 (.fork 306
    (.fork 305 (.one 305 Copies.chunk00305) (.one 306 Copies.chunk00306)) (.one 307 Copies.chunk00307)) (.fork 311
    (.fork 310 (.one 310 Copies.chunk00310) (.one 311 Copies.chunk00311)) (.one 312 Copies.chunk00312)))) (.fork 471
    (.fork 315 (.fork 314 (.fork 313 (.one 313 Copies.chunk00313) (.one 314 Copies.chunk00314)) (.one 315
    Copies.chunk00315)) (.fork 470 (.fork 469 (.one 469 Copies.chunk00469) (.one 470 Copies.chunk00470)) (.one 471
    Copies.chunk00471))) (.fork 550 (.fork 474 (.fork 473 (.one 473 Copies.chunk00473) (.one 474 Copies.chunk00474))
    (.one 550 Copies.chunk00550)) (.fork 552 (.fork 551 (.one 551 Copies.chunk00551) (.one 552 Copies.chunk00552))
    (.one 553 Copies.chunk00553)))))
  label := ChunkTree.get (.fork 15 (.one 15 Labels.chunk00015) (.one 16 Labels.chunk00016))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 121856 to 121863. -/
theorem rows000 : run test 121856 8 = true := by decide +kernel
/-- Rows 121864 to 121871. -/
theorem rows001 : run test 121864 8 = true := by decide +kernel
/-- Rows 121872 to 121879. -/
theorem rows002 : run test 121872 8 = true := by decide +kernel
/-- Rows 121880 to 121887. -/
theorem rows003 : run test 121880 8 = true := by decide +kernel
/-- Rows 121888 to 121895. -/
theorem rows004 : run test 121888 8 = true := by decide +kernel
/-- Rows 121896 to 121903. -/
theorem rows005 : run test 121896 8 = true := by decide +kernel
/-- Rows 121904 to 121911. -/
theorem rows006 : run test 121904 8 = true := by decide +kernel
/-- Rows 121912 to 121919. -/
theorem rows007 : run test 121912 8 = true := by decide +kernel
/-- Rows 121920 to 121927. -/
theorem rows008 : run test 121920 8 = true := by decide +kernel
/-- Rows 121928 to 121935. -/
theorem rows009 : run test 121928 8 = true := by decide +kernel
/-- Rows 121936 to 121943. -/
theorem rows010 : run test 121936 8 = true := by decide +kernel
/-- Rows 121944 to 121951. -/
theorem rows011 : run test 121944 8 = true := by decide +kernel
/-- Rows 121952 to 121959. -/
theorem rows012 : run test 121952 8 = true := by decide +kernel
/-- Rows 121960 to 121967. -/
theorem rows013 : run test 121960 8 = true := by decide +kernel
/-- Rows 121968 to 121975. -/
theorem rows014 : run test 121968 8 = true := by decide +kernel
/-- Rows 121976 to 121983. -/
theorem rows015 : run test 121976 8 = true := by decide +kernel
/-- Rows 121984 to 121991. -/
theorem rows016 : run test 121984 8 = true := by decide +kernel
/-- Rows 121992 to 121999. -/
theorem rows017 : run test 121992 8 = true := by decide +kernel
/-- Rows 122000 to 122007. -/
theorem rows018 : run test 122000 8 = true := by decide +kernel
/-- Rows 122008 to 122015. -/
theorem rows019 : run test 122008 8 = true := by decide +kernel
/-- Rows 122016 to 122023. -/
theorem rows020 : run test 122016 8 = true := by decide +kernel
/-- Rows 122024 to 122031. -/
theorem rows021 : run test 122024 8 = true := by decide +kernel
/-- Rows 122032 to 122039. -/
theorem rows022 : run test 122032 8 = true := by decide +kernel
/-- Rows 122040 to 122047. -/
theorem rows023 : run test 122040 8 = true := by decide +kernel
/-- Rows 122048 to 122055. -/
theorem rows024 : run test 122048 8 = true := by decide +kernel
/-- Rows 122056 to 122063. -/
theorem rows025 : run test 122056 8 = true := by decide +kernel
/-- Rows 122064 to 122071. -/
theorem rows026 : run test 122064 8 = true := by decide +kernel
/-- Rows 122072 to 122079. -/
theorem rows027 : run test 122072 8 = true := by decide +kernel
/-- Rows 122080 to 122087. -/
theorem rows028 : run test 122080 8 = true := by decide +kernel
/-- Rows 122088 to 122095. -/
theorem rows029 : run test 122088 8 = true := by decide +kernel
/-- Rows 122096 to 122103. -/
theorem rows030 : run test 122096 8 = true := by decide +kernel
/-- Rows 122104 to 122111. -/
theorem rows031 : run test 122104 8 = true := by decide +kernel
/-- Rows 122112 to 122119. -/
theorem rows032 : run test 122112 8 = true := by decide +kernel
/-- Rows 122120 to 122127. -/
theorem rows033 : run test 122120 8 = true := by decide +kernel
/-- Rows 122128 to 122135. -/
theorem rows034 : run test 122128 8 = true := by decide +kernel
/-- Rows 122136 to 122143. -/
theorem rows035 : run test 122136 8 = true := by decide +kernel
/-- Rows 122144 to 122151. -/
theorem rows036 : run test 122144 8 = true := by decide +kernel
/-- Rows 122152 to 122159. -/
theorem rows037 : run test 122152 8 = true := by decide +kernel
/-- Rows 122160 to 122167. -/
theorem rows038 : run test 122160 8 = true := by decide +kernel
/-- Rows 122168 to 122175. -/
theorem rows039 : run test 122168 8 = true := by decide +kernel
/-- Rows 122176 to 122183. -/
theorem rows040 : run test 122176 8 = true := by decide +kernel
/-- Rows 122184 to 122191. -/
theorem rows041 : run test 122184 8 = true := by decide +kernel
/-- Rows 122192 to 122199. -/
theorem rows042 : run test 122192 8 = true := by decide +kernel
/-- Rows 122200 to 122207. -/
theorem rows043 : run test 122200 8 = true := by decide +kernel
/-- Rows 122208 to 122215. -/
theorem rows044 : run test 122208 8 = true := by decide +kernel
/-- Rows 122216 to 122223. -/
theorem rows045 : run test 122216 8 = true := by decide +kernel
/-- Rows 122224 to 122231. -/
theorem rows046 : run test 122224 8 = true := by decide +kernel
/-- Rows 122232 to 122239. -/
theorem rows047 : run test 122232 8 = true := by decide +kernel
/-- Rows 122240 to 122247. -/
theorem rows048 : run test 122240 8 = true := by decide +kernel
/-- Rows 122248 to 122255. -/
theorem rows049 : run test 122248 8 = true := by decide +kernel
/-- Rows 122256 to 122263. -/
theorem rows050 : run test 122256 8 = true := by decide +kernel
/-- Rows 122264 to 122271. -/
theorem rows051 : run test 122264 8 = true := by decide +kernel
/-- Rows 122272 to 122279. -/
theorem rows052 : run test 122272 8 = true := by decide +kernel
/-- Rows 122280 to 122287. -/
theorem rows053 : run test 122280 8 = true := by decide +kernel
/-- Rows 122288 to 122295. -/
theorem rows054 : run test 122288 8 = true := by decide +kernel
/-- Rows 122296 to 122303. -/
theorem rows055 : run test 122296 8 = true := by decide +kernel
/-- Rows 122304 to 122311. -/
theorem rows056 : run test 122304 8 = true := by decide +kernel
/-- Rows 122312 to 122319. -/
theorem rows057 : run test 122312 8 = true := by decide +kernel
/-- Rows 122320 to 122327. -/
theorem rows058 : run test 122320 8 = true := by decide +kernel
/-- Rows 122328 to 122335. -/
theorem rows059 : run test 122328 8 = true := by decide +kernel
/-- Rows 122336 to 122343. -/
theorem rows060 : run test 122336 8 = true := by decide +kernel
/-- Rows 122344 to 122351. -/
theorem rows061 : run test 122344 8 = true := by decide +kernel
/-- Rows 122352 to 122359. -/
theorem rows062 : run test 122352 8 = true := by decide +kernel
/-- Rows 122360 to 122367. -/
theorem rows063 : run test 122360 8 = true := by decide +kernel
/-- Rows 122368 to 122375. -/
theorem rows064 : run test 122368 8 = true := by decide +kernel
/-- Rows 122376 to 122383. -/
theorem rows065 : run test 122376 8 = true := by decide +kernel
/-- Rows 122384 to 122391. -/
theorem rows066 : run test 122384 8 = true := by decide +kernel
/-- Rows 122392 to 122399. -/
theorem rows067 : run test 122392 8 = true := by decide +kernel
/-- Rows 122400 to 122407. -/
theorem rows068 : run test 122400 8 = true := by decide +kernel
/-- Rows 122408 to 122415. -/
theorem rows069 : run test 122408 8 = true := by decide +kernel
/-- Rows 122416 to 122423. -/
theorem rows070 : run test 122416 8 = true := by decide +kernel
/-- Rows 122424 to 122431. -/
theorem rows071 : run test 122424 8 = true := by decide +kernel
/-- Rows 122432 to 122439. -/
theorem rows072 : run test 122432 8 = true := by decide +kernel
/-- Rows 122440 to 122447. -/
theorem rows073 : run test 122440 8 = true := by decide +kernel
/-- Rows 122448 to 122455. -/
theorem rows074 : run test 122448 8 = true := by decide +kernel
/-- Rows 122456 to 122463. -/
theorem rows075 : run test 122456 8 = true := by decide +kernel
/-- Rows 122464 to 122471. -/
theorem rows076 : run test 122464 8 = true := by decide +kernel
/-- Rows 122472 to 122479. -/
theorem rows077 : run test 122472 8 = true := by decide +kernel
/-- Rows 122480 to 122487. -/
theorem rows078 : run test 122480 8 = true := by decide +kernel
/-- Rows 122488 to 122495. -/
theorem rows079 : run test 122488 8 = true := by decide +kernel
/-- Rows 122496 to 122503. -/
theorem rows080 : run test 122496 8 = true := by decide +kernel
/-- Rows 122504 to 122511. -/
theorem rows081 : run test 122504 8 = true := by decide +kernel
/-- Rows 122512 to 122519. -/
theorem rows082 : run test 122512 8 = true := by decide +kernel
/-- Rows 122520 to 122527. -/
theorem rows083 : run test 122520 8 = true := by decide +kernel
/-- Rows 122528 to 122535. -/
theorem rows084 : run test 122528 8 = true := by decide +kernel
/-- Rows 122536 to 122543. -/
theorem rows085 : run test 122536 8 = true := by decide +kernel
/-- Rows 122544 to 122551. -/
theorem rows086 : run test 122544 8 = true := by decide +kernel
/-- Rows 122552 to 122559. -/
theorem rows087 : run test 122552 8 = true := by decide +kernel
/-- Rows 122560 to 122567. -/
theorem rows088 : run test 122560 8 = true := by decide +kernel
/-- Rows 122568 to 122575. -/
theorem rows089 : run test 122568 8 = true := by decide +kernel
/-- Rows 122576 to 122583. -/
theorem rows090 : run test 122576 8 = true := by decide +kernel
/-- Rows 122584 to 122591. -/
theorem rows091 : run test 122584 8 = true := by decide +kernel
/-- Rows 122592 to 122599. -/
theorem rows092 : run test 122592 8 = true := by decide +kernel
/-- Rows 122600 to 122607. -/
theorem rows093 : run test 122600 8 = true := by decide +kernel
/-- Rows 122608 to 122615. -/
theorem rows094 : run test 122608 8 = true := by decide +kernel
/-- Rows 122616 to 122623. -/
theorem rows095 : run test 122616 8 = true := by decide +kernel
/-- Rows 122624 to 122631. -/
theorem rows096 : run test 122624 8 = true := by decide +kernel
/-- Rows 122632 to 122639. -/
theorem rows097 : run test 122632 8 = true := by decide +kernel
/-- Rows 122640 to 122647. -/
theorem rows098 : run test 122640 8 = true := by decide +kernel
/-- Rows 122648 to 122655. -/
theorem rows099 : run test 122648 8 = true := by decide +kernel
/-- Rows 122656 to 122663. -/
theorem rows100 : run test 122656 8 = true := by decide +kernel
/-- Rows 122664 to 122671. -/
theorem rows101 : run test 122664 8 = true := by decide +kernel
/-- Rows 122672 to 122679. -/
theorem rows102 : run test 122672 8 = true := by decide +kernel
/-- Rows 122680 to 122687. -/
theorem rows103 : run test 122680 8 = true := by decide +kernel
/-- Rows 122688 to 122695. -/
theorem rows104 : run test 122688 8 = true := by decide +kernel
/-- Rows 122696 to 122703. -/
theorem rows105 : run test 122696 8 = true := by decide +kernel
/-- Rows 122704 to 122711. -/
theorem rows106 : run test 122704 8 = true := by decide +kernel
/-- Rows 122712 to 122719. -/
theorem rows107 : run test 122712 8 = true := by decide +kernel
/-- Rows 122720 to 122727. -/
theorem rows108 : run test 122720 8 = true := by decide +kernel
/-- Rows 122728 to 122735. -/
theorem rows109 : run test 122728 8 = true := by decide +kernel
/-- Rows 122736 to 122743. -/
theorem rows110 : run test 122736 8 = true := by decide +kernel
/-- Rows 122744 to 122751. -/
theorem rows111 : run test 122744 8 = true := by decide +kernel
/-- Rows 122752 to 122759. -/
theorem rows112 : run test 122752 8 = true := by decide +kernel
/-- Rows 122760 to 122767. -/
theorem rows113 : run test 122760 8 = true := by decide +kernel
/-- Rows 122768 to 122775. -/
theorem rows114 : run test 122768 8 = true := by decide +kernel
/-- Rows 122776 to 122783. -/
theorem rows115 : run test 122776 8 = true := by decide +kernel
/-- Rows 122784 to 122791. -/
theorem rows116 : run test 122784 8 = true := by decide +kernel
/-- Rows 122792 to 122799. -/
theorem rows117 : run test 122792 8 = true := by decide +kernel
/-- Rows 122800 to 122807. -/
theorem rows118 : run test 122800 8 = true := by decide +kernel
/-- Rows 122808 to 122815. -/
theorem rows119 : run test 122808 8 = true := by decide +kernel
/-- Rows 122816 to 122823. -/
theorem rows120 : run test 122816 8 = true := by decide +kernel
/-- Rows 122824 to 122831. -/
theorem rows121 : run test 122824 8 = true := by decide +kernel
/-- Rows 122832 to 122839. -/
theorem rows122 : run test 122832 8 = true := by decide +kernel
/-- Rows 122840 to 122847. -/
theorem rows123 : run test 122840 8 = true := by decide +kernel
/-- Rows 122848 to 122855. -/
theorem rows124 : run test 122848 8 = true := by decide +kernel
/-- Rows 122856 to 122863. -/
theorem rows125 : run test 122856 8 = true := by decide +kernel
/-- Rows 122864 to 122871. -/
theorem rows126 : run test 122864 8 = true := by decide +kernel
/-- Rows 122872 to 122879. -/
theorem rows127 : run test 122872 8 = true := by decide +kernel

/-- Rows 121856 to 121983 pass. -/
theorem upto0016 : Upto test 121856 128 :=
  Upto.nil (p := test) (a := 121856) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 121856 to 122111 pass. -/
theorem upto0032 : Upto test 121856 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 121856 to 122239 pass. -/
theorem upto0048 : Upto test 121856 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 121856 to 122367 pass. -/
theorem upto0064 : Upto test 121856 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 121856 to 122495 pass. -/
theorem upto0080 : Upto test 121856 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 121856 to 122623 pass. -/
theorem upto0096 : Upto test 121856 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 121856 to 122751 pass. -/
theorem upto0112 : Upto test 121856 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 121856 to 122879 pass. -/
theorem rows : Upto test 121856 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part119
