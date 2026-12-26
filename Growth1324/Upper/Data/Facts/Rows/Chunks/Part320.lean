import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part090
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part187
import Growth1324.Upper.Data.Rows.Outputs.Part188

/-! Rows 327680 to 328703 of the row test, window 320 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part320` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part320
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[476,478,479,480,481,495,498,499,500,501,502,505,1127,1128,1129,1130,
    1279,1280,1281,1282,1283],[320],[59,60,61,62,63,140,141,159,160],[6772,6773,6774,6775,6776,6779,6783,6784,6785,
    6786,6791,6792,6793,6794,6847,6851,6852,6853,6854,6859,6860,6861,6862,6863,6919,7069,7070,7071,7129,7133,7134,
    7135,7136,7138,7142,7143,7144,7145,7148,7151,7152,7153,7154,7155,7157,7160,7161,7162,7163,7164,7166,7167,7169,
    7170,7171,7172,7173,7174,7180,7181,7182,7235,7239,7240,7241,7242,7244,7247,7248,7249,7250,7251,7254,7258,7259,
    7260,7261,7322,13575,13576,13577,13578,13579,13580,13581,13583,13584,13585,13587,13588,13589,13590,13591,13592,
    13593,13594,13595,13596,13597,13598,13599,13602,14648,14649,14650,14651,14652,14653,14654,14655,14656,14657,14658,
    14659,14660,14661,14662,14663,14664,14665,14666,14667,14668,14669,14670,14671,14672,14673,14674],[59,60,61,62,63,
    140,141,160],[550,551,552,553,554,555,556,558,559,560,561,562,563,564,565,566,567,568,570,930,931,932,933],[72],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 502 (.fork 495 (.fork 479 (.fork 478 (.fork 476 (.one 476 Edges.chunk00476) (.one 478
    Edges.chunk00478)) (.one 479 Edges.chunk00479)) (.fork 481 (.fork 480 (.one 480 Edges.chunk00480) (.one 481
    Edges.chunk00481)) (.one 495 Edges.chunk00495))) (.fork 500 (.fork 499 (.fork 498 (.one 498 Edges.chunk00498)
    (.one 499 Edges.chunk00499)) (.one 500 Edges.chunk00500)) (.fork 501 (.one 501 Edges.chunk00501) (.one 502
    Edges.chunk00502)))) (.fork 1130 (.fork 1128 (.fork 1127 (.fork 505 (.one 505 Edges.chunk00505) (.one 1127
    Edges.chunk01127)) (.one 1128 Edges.chunk01128)) (.fork 1129 (.one 1129 Edges.chunk01129) (.one 1130
    Edges.chunk01130))) (.fork 1281 (.fork 1280 (.fork 1279 (.one 1279 Edges.chunk01279) (.one 1280
    Edges.chunk01280)) (.one 1281 Edges.chunk01281)) (.fork 1282 (.one 1282 Edges.chunk01282) (.one 1283
    Edges.chunk01283)))))
  gauge := ChunkTree.get (.one 320 Gauges.chunk00320)
  start := ChunkTree.get (.fork 63 (.fork 61 (.fork 60 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60
    OutputStarts.chunk00060)) (.one 61 OutputStarts.chunk00061)) (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63
    OutputStarts.chunk00063))) (.fork 141 (.fork 140 (.one 140 OutputStarts.chunk00140) (.one 141
    OutputStarts.chunk00141)) (.fork 159 (.one 159 OutputStarts.chunk00159) (.one 160 OutputStarts.chunk00160))))
  out := ChunkTree.get (.fork 7241 (.fork 7136 (.fork 6852 (.fork 6785 (.fork 6776 (.fork 6774 (.fork 6773
    (.fork 6772 (.one 6772 Outputs.chunk06772) (.one 6773 Outputs.chunk06773)) (.one 6774 Outputs.chunk06774))
    (.fork 6775 (.one 6775 Outputs.chunk06775) (.one 6776 Outputs.chunk06776))) (.fork 6783 (.fork 6779 (.one 6779
    Outputs.chunk06779) (.one 6783 Outputs.chunk06783)) (.fork 6784 (.one 6784 Outputs.chunk06784) (.one 6785
    Outputs.chunk06785)))) (.fork 6793 (.fork 6791 (.fork 6786 (.one 6786 Outputs.chunk06786) (.one 6791
    Outputs.chunk06791)) (.fork 6792 (.one 6792 Outputs.chunk06792) (.one 6793 Outputs.chunk06793))) (.fork 6847
    (.fork 6794 (.one 6794 Outputs.chunk06794) (.one 6847 Outputs.chunk06847)) (.fork 6851 (.one 6851
    Outputs.chunk06851) (.one 6852 Outputs.chunk06852))))) (.fork 6919 (.fork 6860 (.fork 6854 (.fork 6853 (.one 6853
    Outputs.chunk06853) (.one 6854 Outputs.chunk06854)) (.fork 6859 (.one 6859 Outputs.chunk06859) (.one 6860
    Outputs.chunk06860))) (.fork 6862 (.fork 6861 (.one 6861 Outputs.chunk06861) (.one 6862 Outputs.chunk06862))
    (.fork 6863 (.one 6863 Outputs.chunk06863) (.one 6919 Outputs.chunk06919)))) (.fork 7129 (.fork 7070 (.fork 7069
    (.one 7069 Outputs.chunk07069) (.one 7070 Outputs.chunk07070)) (.fork 7071 (.one 7071 Outputs.chunk07071)
    (.one 7129 Outputs.chunk07129))) (.fork 7134 (.fork 7133 (.one 7133 Outputs.chunk07133) (.one 7134
    Outputs.chunk07134)) (.fork 7135 (.one 7135 Outputs.chunk07135) (.one 7136 Outputs.chunk07136)))))) (.fork 7163
    (.fork 7152 (.fork 7144 (.fork 7142 (.fork 7138 (.one 7138 Outputs.chunk07138) (.one 7142 Outputs.chunk07142))
    (.fork 7143 (.one 7143 Outputs.chunk07143) (.one 7144 Outputs.chunk07144))) (.fork 7148 (.fork 7145 (.one 7145
    Outputs.chunk07145) (.one 7148 Outputs.chunk07148)) (.fork 7151 (.one 7151 Outputs.chunk07151) (.one 7152
    Outputs.chunk07152)))) (.fork 7157 (.fork 7154 (.fork 7153 (.one 7153 Outputs.chunk07153) (.one 7154
    Outputs.chunk07154)) (.fork 7155 (.one 7155 Outputs.chunk07155) (.one 7157 Outputs.chunk07157))) (.fork 7161
    (.fork 7160 (.one 7160 Outputs.chunk07160) (.one 7161 Outputs.chunk07161)) (.fork 7162 (.one 7162
    Outputs.chunk07162) (.one 7163 Outputs.chunk07163))))) (.fork 7173 (.fork 7169 (.fork 7166 (.fork 7164 (.one 7164
    Outputs.chunk07164) (.one 7166 Outputs.chunk07166)) (.fork 7167 (.one 7167 Outputs.chunk07167) (.one 7169
    Outputs.chunk07169))) (.fork 7171 (.fork 7170 (.one 7170 Outputs.chunk07170) (.one 7171 Outputs.chunk07171))
    (.fork 7172 (.one 7172 Outputs.chunk07172) (.one 7173 Outputs.chunk07173)))) (.fork 7182 (.fork 7180 (.fork 7174
    (.one 7174 Outputs.chunk07174) (.one 7180 Outputs.chunk07180)) (.fork 7181 (.one 7181 Outputs.chunk07181)
    (.one 7182 Outputs.chunk07182))) (.fork 7239 (.fork 7235 (.one 7235 Outputs.chunk07235) (.one 7239
    Outputs.chunk07239)) (.fork 7240 (.one 7240 Outputs.chunk07240) (.one 7241 Outputs.chunk07241))))))) (.fork 13595
    (.fork 13577 (.fork 7254 (.fork 7248 (.fork 7244 (.fork 7242 (.one 7242 Outputs.chunk07242) (.one 7244
    Outputs.chunk07244)) (.fork 7247 (.one 7247 Outputs.chunk07247) (.one 7248 Outputs.chunk07248))) (.fork 7250
    (.fork 7249 (.one 7249 Outputs.chunk07249) (.one 7250 Outputs.chunk07250)) (.fork 7251 (.one 7251
    Outputs.chunk07251) (.one 7254 Outputs.chunk07254)))) (.fork 7261 (.fork 7259 (.fork 7258 (.one 7258
    Outputs.chunk07258) (.one 7259 Outputs.chunk07259)) (.fork 7260 (.one 7260 Outputs.chunk07260) (.one 7261
    Outputs.chunk07261))) (.fork 13575 (.fork 7322 (.one 7322 Outputs.chunk07322) (.one 13575 Outputs.chunk13575))
    (.fork 13576 (.one 13576 Outputs.chunk13576) (.one 13577 Outputs.chunk13577))))) (.fork 13587 (.fork 13581
    (.fork 13579 (.fork 13578 (.one 13578 Outputs.chunk13578) (.one 13579 Outputs.chunk13579)) (.fork 13580
    (.one 13580 Outputs.chunk13580) (.one 13581 Outputs.chunk13581))) (.fork 13584 (.fork 13583 (.one 13583
    Outputs.chunk13583) (.one 13584 Outputs.chunk13584)) (.fork 13585 (.one 13585 Outputs.chunk13585) (.one 13587
    Outputs.chunk13587)))) (.fork 13591 (.fork 13589 (.fork 13588 (.one 13588 Outputs.chunk13588) (.one 13589
    Outputs.chunk13589)) (.fork 13590 (.one 13590 Outputs.chunk13590) (.one 13591 Outputs.chunk13591))) (.fork 13593
    (.fork 13592 (.one 13592 Outputs.chunk13592) (.one 13593 Outputs.chunk13593)) (.fork 13594 (.one 13594
    Outputs.chunk13594) (.one 13595 Outputs.chunk13595)))))) (.fork 14658 (.fork 14650 (.fork 13599 (.fork 13597
    (.fork 13596 (.one 13596 Outputs.chunk13596) (.one 13597 Outputs.chunk13597)) (.fork 13598 (.one 13598
    Outputs.chunk13598) (.one 13599 Outputs.chunk13599))) (.fork 14648 (.fork 13602 (.one 13602 Outputs.chunk13602)
    (.one 14648 Outputs.chunk14648)) (.fork 14649 (.one 14649 Outputs.chunk14649) (.one 14650 Outputs.chunk14650))))
    (.fork 14654 (.fork 14652 (.fork 14651 (.one 14651 Outputs.chunk14651) (.one 14652 Outputs.chunk14652))
    (.fork 14653 (.one 14653 Outputs.chunk14653) (.one 14654 Outputs.chunk14654))) (.fork 14656 (.fork 14655
    (.one 14655 Outputs.chunk14655) (.one 14656 Outputs.chunk14656)) (.fork 14657 (.one 14657 Outputs.chunk14657)
    (.one 14658 Outputs.chunk14658))))) (.fork 14666 (.fork 14662 (.fork 14660 (.fork 14659 (.one 14659
    Outputs.chunk14659) (.one 14660 Outputs.chunk14660)) (.fork 14661 (.one 14661 Outputs.chunk14661) (.one 14662
    Outputs.chunk14662))) (.fork 14664 (.fork 14663 (.one 14663 Outputs.chunk14663) (.one 14664 Outputs.chunk14664))
    (.fork 14665 (.one 14665 Outputs.chunk14665) (.one 14666 Outputs.chunk14666)))) (.fork 14670 (.fork 14668
    (.fork 14667 (.one 14667 Outputs.chunk14667) (.one 14668 Outputs.chunk14668)) (.fork 14669 (.one 14669
    Outputs.chunk14669) (.one 14670 Outputs.chunk14670))) (.fork 14672 (.fork 14671 (.one 14671 Outputs.chunk14671)
    (.one 14672 Outputs.chunk14672)) (.fork 14673 (.one 14673 Outputs.chunk14673) (.one 14674
    Outputs.chunk14674))))))))
  cstart := ChunkTree.get (.fork 62 (.fork 60 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 60
    CopyStarts.chunk00060)) (.fork 61 (.one 61 CopyStarts.chunk00061) (.one 62 CopyStarts.chunk00062))) (.fork 140
    (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 140 CopyStarts.chunk00140)) (.fork 141 (.one 141
    CopyStarts.chunk00141) (.one 160 CopyStarts.chunk00160))))
  copy := ChunkTree.get (.fork 562 (.fork 555 (.fork 552 (.fork 551 (.fork 550 (.one 550 Copies.chunk00550) (.one 551
    Copies.chunk00551)) (.one 552 Copies.chunk00552)) (.fork 554 (.fork 553 (.one 553 Copies.chunk00553) (.one 554
    Copies.chunk00554)) (.one 555 Copies.chunk00555))) (.fork 559 (.fork 558 (.fork 556 (.one 556 Copies.chunk00556)
    (.one 558 Copies.chunk00558)) (.one 559 Copies.chunk00559)) (.fork 561 (.fork 560 (.one 560 Copies.chunk00560)
    (.one 561 Copies.chunk00561)) (.one 562 Copies.chunk00562)))) (.fork 568 (.fork 565 (.fork 564 (.fork 563
    (.one 563 Copies.chunk00563) (.one 564 Copies.chunk00564)) (.one 565 Copies.chunk00565)) (.fork 567 (.fork 566
    (.one 566 Copies.chunk00566) (.one 567 Copies.chunk00567)) (.one 568 Copies.chunk00568))) (.fork 931 (.fork 930
    (.fork 570 (.one 570 Copies.chunk00570) (.one 930 Copies.chunk00930)) (.one 931 Copies.chunk00931)) (.fork 932
    (.one 932 Copies.chunk00932) (.one 933 Copies.chunk00933)))))
  label := ChunkTree.get (.one 72 Labels.chunk00072)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 327680 to 327687. -/
theorem rows000 : run test 327680 8 = true := by decide +kernel
/-- Rows 327688 to 327695. -/
theorem rows001 : run test 327688 8 = true := by decide +kernel
/-- Rows 327696 to 327703. -/
theorem rows002 : run test 327696 8 = true := by decide +kernel
/-- Rows 327704 to 327711. -/
theorem rows003 : run test 327704 8 = true := by decide +kernel
/-- Rows 327712 to 327719. -/
theorem rows004 : run test 327712 8 = true := by decide +kernel
/-- Rows 327720 to 327727. -/
theorem rows005 : run test 327720 8 = true := by decide +kernel
/-- Rows 327728 to 327735. -/
theorem rows006 : run test 327728 8 = true := by decide +kernel
/-- Rows 327736 to 327743. -/
theorem rows007 : run test 327736 8 = true := by decide +kernel
/-- Rows 327744 to 327751. -/
theorem rows008 : run test 327744 8 = true := by decide +kernel
/-- Rows 327752 to 327759. -/
theorem rows009 : run test 327752 8 = true := by decide +kernel
/-- Rows 327760 to 327767. -/
theorem rows010 : run test 327760 8 = true := by decide +kernel
/-- Rows 327768 to 327775. -/
theorem rows011 : run test 327768 8 = true := by decide +kernel
/-- Rows 327776 to 327783. -/
theorem rows012 : run test 327776 8 = true := by decide +kernel
/-- Rows 327784 to 327791. -/
theorem rows013 : run test 327784 8 = true := by decide +kernel
/-- Rows 327792 to 327799. -/
theorem rows014 : run test 327792 8 = true := by decide +kernel
/-- Rows 327800 to 327807. -/
theorem rows015 : run test 327800 8 = true := by decide +kernel
/-- Rows 327808 to 327815. -/
theorem rows016 : run test 327808 8 = true := by decide +kernel
/-- Rows 327816 to 327823. -/
theorem rows017 : run test 327816 8 = true := by decide +kernel
/-- Rows 327824 to 327831. -/
theorem rows018 : run test 327824 8 = true := by decide +kernel
/-- Rows 327832 to 327839. -/
theorem rows019 : run test 327832 8 = true := by decide +kernel
/-- Rows 327840 to 327847. -/
theorem rows020 : run test 327840 8 = true := by decide +kernel
/-- Rows 327848 to 327855. -/
theorem rows021 : run test 327848 8 = true := by decide +kernel
/-- Rows 327856 to 327863. -/
theorem rows022 : run test 327856 8 = true := by decide +kernel
/-- Rows 327864 to 327871. -/
theorem rows023 : run test 327864 8 = true := by decide +kernel
/-- Rows 327872 to 327879. -/
theorem rows024 : run test 327872 8 = true := by decide +kernel
/-- Rows 327880 to 327887. -/
theorem rows025 : run test 327880 8 = true := by decide +kernel
/-- Rows 327888 to 327895. -/
theorem rows026 : run test 327888 8 = true := by decide +kernel
/-- Rows 327896 to 327903. -/
theorem rows027 : run test 327896 8 = true := by decide +kernel
/-- Rows 327904 to 327911. -/
theorem rows028 : run test 327904 8 = true := by decide +kernel
/-- Rows 327912 to 327919. -/
theorem rows029 : run test 327912 8 = true := by decide +kernel
/-- Rows 327920 to 327927. -/
theorem rows030 : run test 327920 8 = true := by decide +kernel
/-- Rows 327928 to 327935. -/
theorem rows031 : run test 327928 8 = true := by decide +kernel
/-- Rows 327936 to 327943. -/
theorem rows032 : run test 327936 8 = true := by decide +kernel
/-- Rows 327944 to 327951. -/
theorem rows033 : run test 327944 8 = true := by decide +kernel
/-- Rows 327952 to 327959. -/
theorem rows034 : run test 327952 8 = true := by decide +kernel
/-- Rows 327960 to 327967. -/
theorem rows035 : run test 327960 8 = true := by decide +kernel
/-- Rows 327968 to 327975. -/
theorem rows036 : run test 327968 8 = true := by decide +kernel
/-- Rows 327976 to 327983. -/
theorem rows037 : run test 327976 8 = true := by decide +kernel
/-- Rows 327984 to 327991. -/
theorem rows038 : run test 327984 8 = true := by decide +kernel
/-- Rows 327992 to 327999. -/
theorem rows039 : run test 327992 8 = true := by decide +kernel
/-- Rows 328000 to 328007. -/
theorem rows040 : run test 328000 8 = true := by decide +kernel
/-- Rows 328008 to 328015. -/
theorem rows041 : run test 328008 8 = true := by decide +kernel
/-- Rows 328016 to 328023. -/
theorem rows042 : run test 328016 8 = true := by decide +kernel
/-- Rows 328024 to 328031. -/
theorem rows043 : run test 328024 8 = true := by decide +kernel
/-- Rows 328032 to 328039. -/
theorem rows044 : run test 328032 8 = true := by decide +kernel
/-- Rows 328040 to 328047. -/
theorem rows045 : run test 328040 8 = true := by decide +kernel
/-- Rows 328048 to 328055. -/
theorem rows046 : run test 328048 8 = true := by decide +kernel
/-- Rows 328056 to 328063. -/
theorem rows047 : run test 328056 8 = true := by decide +kernel
/-- Rows 328064 to 328071. -/
theorem rows048 : run test 328064 8 = true := by decide +kernel
/-- Rows 328072 to 328079. -/
theorem rows049 : run test 328072 8 = true := by decide +kernel
/-- Rows 328080 to 328087. -/
theorem rows050 : run test 328080 8 = true := by decide +kernel
/-- Rows 328088 to 328095. -/
theorem rows051 : run test 328088 8 = true := by decide +kernel
/-- Rows 328096 to 328103. -/
theorem rows052 : run test 328096 8 = true := by decide +kernel
/-- Rows 328104 to 328111. -/
theorem rows053 : run test 328104 8 = true := by decide +kernel
/-- Rows 328112 to 328119. -/
theorem rows054 : run test 328112 8 = true := by decide +kernel
/-- Rows 328120 to 328127. -/
theorem rows055 : run test 328120 8 = true := by decide +kernel
/-- Rows 328128 to 328135. -/
theorem rows056 : run test 328128 8 = true := by decide +kernel
/-- Rows 328136 to 328143. -/
theorem rows057 : run test 328136 8 = true := by decide +kernel
/-- Rows 328144 to 328151. -/
theorem rows058 : run test 328144 8 = true := by decide +kernel
/-- Rows 328152 to 328159. -/
theorem rows059 : run test 328152 8 = true := by decide +kernel
/-- Rows 328160 to 328167. -/
theorem rows060 : run test 328160 8 = true := by decide +kernel
/-- Rows 328168 to 328175. -/
theorem rows061 : run test 328168 8 = true := by decide +kernel
/-- Rows 328176 to 328183. -/
theorem rows062 : run test 328176 8 = true := by decide +kernel
/-- Rows 328184 to 328191. -/
theorem rows063 : run test 328184 8 = true := by decide +kernel
/-- Rows 328192 to 328199. -/
theorem rows064 : run test 328192 8 = true := by decide +kernel
/-- Rows 328200 to 328207. -/
theorem rows065 : run test 328200 8 = true := by decide +kernel
/-- Rows 328208 to 328215. -/
theorem rows066 : run test 328208 8 = true := by decide +kernel
/-- Rows 328216 to 328223. -/
theorem rows067 : run test 328216 8 = true := by decide +kernel
/-- Rows 328224 to 328231. -/
theorem rows068 : run test 328224 8 = true := by decide +kernel
/-- Rows 328232 to 328239. -/
theorem rows069 : run test 328232 8 = true := by decide +kernel
/-- Rows 328240 to 328247. -/
theorem rows070 : run test 328240 8 = true := by decide +kernel
/-- Rows 328248 to 328255. -/
theorem rows071 : run test 328248 8 = true := by decide +kernel
/-- Rows 328256 to 328263. -/
theorem rows072 : run test 328256 8 = true := by decide +kernel
/-- Rows 328264 to 328271. -/
theorem rows073 : run test 328264 8 = true := by decide +kernel
/-- Rows 328272 to 328279. -/
theorem rows074 : run test 328272 8 = true := by decide +kernel
/-- Rows 328280 to 328287. -/
theorem rows075 : run test 328280 8 = true := by decide +kernel
/-- Rows 328288 to 328295. -/
theorem rows076 : run test 328288 8 = true := by decide +kernel
/-- Rows 328296 to 328303. -/
theorem rows077 : run test 328296 8 = true := by decide +kernel
/-- Rows 328304 to 328311. -/
theorem rows078 : run test 328304 8 = true := by decide +kernel
/-- Rows 328312 to 328319. -/
theorem rows079 : run test 328312 8 = true := by decide +kernel
/-- Rows 328320 to 328327. -/
theorem rows080 : run test 328320 8 = true := by decide +kernel
/-- Rows 328328 to 328335. -/
theorem rows081 : run test 328328 8 = true := by decide +kernel
/-- Rows 328336 to 328343. -/
theorem rows082 : run test 328336 8 = true := by decide +kernel
/-- Rows 328344 to 328351. -/
theorem rows083 : run test 328344 8 = true := by decide +kernel
/-- Rows 328352 to 328359. -/
theorem rows084 : run test 328352 8 = true := by decide +kernel
/-- Rows 328360 to 328367. -/
theorem rows085 : run test 328360 8 = true := by decide +kernel
/-- Rows 328368 to 328375. -/
theorem rows086 : run test 328368 8 = true := by decide +kernel
/-- Rows 328376 to 328383. -/
theorem rows087 : run test 328376 8 = true := by decide +kernel
/-- Rows 328384 to 328391. -/
theorem rows088 : run test 328384 8 = true := by decide +kernel
/-- Rows 328392 to 328399. -/
theorem rows089 : run test 328392 8 = true := by decide +kernel
/-- Rows 328400 to 328407. -/
theorem rows090 : run test 328400 8 = true := by decide +kernel
/-- Rows 328408 to 328415. -/
theorem rows091 : run test 328408 8 = true := by decide +kernel
/-- Rows 328416 to 328423. -/
theorem rows092 : run test 328416 8 = true := by decide +kernel
/-- Rows 328424 to 328431. -/
theorem rows093 : run test 328424 8 = true := by decide +kernel
/-- Rows 328432 to 328439. -/
theorem rows094 : run test 328432 8 = true := by decide +kernel
/-- Rows 328440 to 328447. -/
theorem rows095 : run test 328440 8 = true := by decide +kernel
/-- Rows 328448 to 328455. -/
theorem rows096 : run test 328448 8 = true := by decide +kernel
/-- Rows 328456 to 328463. -/
theorem rows097 : run test 328456 8 = true := by decide +kernel
/-- Rows 328464 to 328471. -/
theorem rows098 : run test 328464 8 = true := by decide +kernel
/-- Rows 328472 to 328479. -/
theorem rows099 : run test 328472 8 = true := by decide +kernel
/-- Rows 328480 to 328487. -/
theorem rows100 : run test 328480 8 = true := by decide +kernel
/-- Rows 328488 to 328495. -/
theorem rows101 : run test 328488 8 = true := by decide +kernel
/-- Rows 328496 to 328503. -/
theorem rows102 : run test 328496 8 = true := by decide +kernel
/-- Rows 328504 to 328511. -/
theorem rows103 : run test 328504 8 = true := by decide +kernel
/-- Rows 328512 to 328519. -/
theorem rows104 : run test 328512 8 = true := by decide +kernel
/-- Rows 328520 to 328527. -/
theorem rows105 : run test 328520 8 = true := by decide +kernel
/-- Rows 328528 to 328535. -/
theorem rows106 : run test 328528 8 = true := by decide +kernel
/-- Rows 328536 to 328543. -/
theorem rows107 : run test 328536 8 = true := by decide +kernel
/-- Rows 328544 to 328551. -/
theorem rows108 : run test 328544 8 = true := by decide +kernel
/-- Rows 328552 to 328559. -/
theorem rows109 : run test 328552 8 = true := by decide +kernel
/-- Rows 328560 to 328567. -/
theorem rows110 : run test 328560 8 = true := by decide +kernel
/-- Rows 328568 to 328575. -/
theorem rows111 : run test 328568 8 = true := by decide +kernel
/-- Rows 328576 to 328583. -/
theorem rows112 : run test 328576 8 = true := by decide +kernel
/-- Rows 328584 to 328591. -/
theorem rows113 : run test 328584 8 = true := by decide +kernel
/-- Rows 328592 to 328599. -/
theorem rows114 : run test 328592 8 = true := by decide +kernel
/-- Rows 328600 to 328607. -/
theorem rows115 : run test 328600 8 = true := by decide +kernel
/-- Rows 328608 to 328615. -/
theorem rows116 : run test 328608 8 = true := by decide +kernel
/-- Rows 328616 to 328623. -/
theorem rows117 : run test 328616 8 = true := by decide +kernel
/-- Rows 328624 to 328631. -/
theorem rows118 : run test 328624 8 = true := by decide +kernel
/-- Rows 328632 to 328639. -/
theorem rows119 : run test 328632 8 = true := by decide +kernel
/-- Rows 328640 to 328647. -/
theorem rows120 : run test 328640 8 = true := by decide +kernel
/-- Rows 328648 to 328655. -/
theorem rows121 : run test 328648 8 = true := by decide +kernel
/-- Rows 328656 to 328663. -/
theorem rows122 : run test 328656 8 = true := by decide +kernel
/-- Rows 328664 to 328671. -/
theorem rows123 : run test 328664 8 = true := by decide +kernel
/-- Rows 328672 to 328679. -/
theorem rows124 : run test 328672 8 = true := by decide +kernel
/-- Rows 328680 to 328687. -/
theorem rows125 : run test 328680 8 = true := by decide +kernel
/-- Rows 328688 to 328695. -/
theorem rows126 : run test 328688 8 = true := by decide +kernel
/-- Rows 328696 to 328703. -/
theorem rows127 : run test 328696 8 = true := by decide +kernel

/-- Rows 327680 to 327807 pass. -/
theorem upto0016 : Upto test 327680 128 :=
  Upto.nil (p := test) (a := 327680) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 327680 to 327935 pass. -/
theorem upto0032 : Upto test 327680 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 327680 to 328063 pass. -/
theorem upto0048 : Upto test 327680 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 327680 to 328191 pass. -/
theorem upto0064 : Upto test 327680 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 327680 to 328319 pass. -/
theorem upto0080 : Upto test 327680 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 327680 to 328447 pass. -/
theorem upto0096 : Upto test 327680 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 327680 to 328575 pass. -/
theorem upto0112 : Upto test 327680 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 327680 to 328703 pass. -/
theorem rows : Upto test 327680 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part320
