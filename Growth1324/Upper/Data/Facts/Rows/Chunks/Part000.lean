import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001

/-! Rows 0 to 1023 of the row test, window 0 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part000` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part000
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,2,3],[0],[0],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
    20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,
    58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,
    96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,
    125,126,127],[0],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001)) (.fork 2 (.one 2
    Edges.chunk00002) (.one 3 Edges.chunk00003)))
  gauge := ChunkTree.get (.one 0 Gauges.chunk00000)
  start := ChunkTree.get (.one 0 OutputStarts.chunk00000)
  out := ChunkTree.get (.fork 63 (.fork 31 (.fork 15 (.fork 7 (.fork 3 (.fork 1 (.fork 0 (.one 0 Outputs.chunk00000)
    (.one 1 Outputs.chunk00001)) (.fork 2 (.one 2 Outputs.chunk00002) (.one 3 Outputs.chunk00003))) (.fork 5 (.fork 4
    (.one 4 Outputs.chunk00004) (.one 5 Outputs.chunk00005)) (.fork 6 (.one 6 Outputs.chunk00006) (.one 7
    Outputs.chunk00007)))) (.fork 11 (.fork 9 (.fork 8 (.one 8 Outputs.chunk00008) (.one 9 Outputs.chunk00009))
    (.fork 10 (.one 10 Outputs.chunk00010) (.one 11 Outputs.chunk00011))) (.fork 13 (.fork 12 (.one 12
    Outputs.chunk00012) (.one 13 Outputs.chunk00013)) (.fork 14 (.one 14 Outputs.chunk00014) (.one 15
    Outputs.chunk00015))))) (.fork 23 (.fork 19 (.fork 17 (.fork 16 (.one 16 Outputs.chunk00016) (.one 17
    Outputs.chunk00017)) (.fork 18 (.one 18 Outputs.chunk00018) (.one 19 Outputs.chunk00019))) (.fork 21 (.fork 20
    (.one 20 Outputs.chunk00020) (.one 21 Outputs.chunk00021)) (.fork 22 (.one 22 Outputs.chunk00022) (.one 23
    Outputs.chunk00023)))) (.fork 27 (.fork 25 (.fork 24 (.one 24 Outputs.chunk00024) (.one 25 Outputs.chunk00025))
    (.fork 26 (.one 26 Outputs.chunk00026) (.one 27 Outputs.chunk00027))) (.fork 29 (.fork 28 (.one 28
    Outputs.chunk00028) (.one 29 Outputs.chunk00029)) (.fork 30 (.one 30 Outputs.chunk00030) (.one 31
    Outputs.chunk00031)))))) (.fork 47 (.fork 39 (.fork 35 (.fork 33 (.fork 32 (.one 32 Outputs.chunk00032) (.one 33
    Outputs.chunk00033)) (.fork 34 (.one 34 Outputs.chunk00034) (.one 35 Outputs.chunk00035))) (.fork 37 (.fork 36
    (.one 36 Outputs.chunk00036) (.one 37 Outputs.chunk00037)) (.fork 38 (.one 38 Outputs.chunk00038) (.one 39
    Outputs.chunk00039)))) (.fork 43 (.fork 41 (.fork 40 (.one 40 Outputs.chunk00040) (.one 41 Outputs.chunk00041))
    (.fork 42 (.one 42 Outputs.chunk00042) (.one 43 Outputs.chunk00043))) (.fork 45 (.fork 44 (.one 44
    Outputs.chunk00044) (.one 45 Outputs.chunk00045)) (.fork 46 (.one 46 Outputs.chunk00046) (.one 47
    Outputs.chunk00047))))) (.fork 55 (.fork 51 (.fork 49 (.fork 48 (.one 48 Outputs.chunk00048) (.one 49
    Outputs.chunk00049)) (.fork 50 (.one 50 Outputs.chunk00050) (.one 51 Outputs.chunk00051))) (.fork 53 (.fork 52
    (.one 52 Outputs.chunk00052) (.one 53 Outputs.chunk00053)) (.fork 54 (.one 54 Outputs.chunk00054) (.one 55
    Outputs.chunk00055)))) (.fork 59 (.fork 57 (.fork 56 (.one 56 Outputs.chunk00056) (.one 57 Outputs.chunk00057))
    (.fork 58 (.one 58 Outputs.chunk00058) (.one 59 Outputs.chunk00059))) (.fork 61 (.fork 60 (.one 60
    Outputs.chunk00060) (.one 61 Outputs.chunk00061)) (.fork 62 (.one 62 Outputs.chunk00062) (.one 63
    Outputs.chunk00063))))))) (.fork 95 (.fork 79 (.fork 71 (.fork 67 (.fork 65 (.fork 64 (.one 64
    Outputs.chunk00064) (.one 65 Outputs.chunk00065)) (.fork 66 (.one 66 Outputs.chunk00066) (.one 67
    Outputs.chunk00067))) (.fork 69 (.fork 68 (.one 68 Outputs.chunk00068) (.one 69 Outputs.chunk00069)) (.fork 70
    (.one 70 Outputs.chunk00070) (.one 71 Outputs.chunk00071)))) (.fork 75 (.fork 73 (.fork 72 (.one 72
    Outputs.chunk00072) (.one 73 Outputs.chunk00073)) (.fork 74 (.one 74 Outputs.chunk00074) (.one 75
    Outputs.chunk00075))) (.fork 77 (.fork 76 (.one 76 Outputs.chunk00076) (.one 77 Outputs.chunk00077)) (.fork 78
    (.one 78 Outputs.chunk00078) (.one 79 Outputs.chunk00079))))) (.fork 87 (.fork 83 (.fork 81 (.fork 80 (.one 80
    Outputs.chunk00080) (.one 81 Outputs.chunk00081)) (.fork 82 (.one 82 Outputs.chunk00082) (.one 83
    Outputs.chunk00083))) (.fork 85 (.fork 84 (.one 84 Outputs.chunk00084) (.one 85 Outputs.chunk00085)) (.fork 86
    (.one 86 Outputs.chunk00086) (.one 87 Outputs.chunk00087)))) (.fork 91 (.fork 89 (.fork 88 (.one 88
    Outputs.chunk00088) (.one 89 Outputs.chunk00089)) (.fork 90 (.one 90 Outputs.chunk00090) (.one 91
    Outputs.chunk00091))) (.fork 93 (.fork 92 (.one 92 Outputs.chunk00092) (.one 93 Outputs.chunk00093)) (.fork 94
    (.one 94 Outputs.chunk00094) (.one 95 Outputs.chunk00095)))))) (.fork 111 (.fork 103 (.fork 99 (.fork 97
    (.fork 96 (.one 96 Outputs.chunk00096) (.one 97 Outputs.chunk00097)) (.fork 98 (.one 98 Outputs.chunk00098)
    (.one 99 Outputs.chunk00099))) (.fork 101 (.fork 100 (.one 100 Outputs.chunk00100) (.one 101 Outputs.chunk00101))
    (.fork 102 (.one 102 Outputs.chunk00102) (.one 103 Outputs.chunk00103)))) (.fork 107 (.fork 105 (.fork 104
    (.one 104 Outputs.chunk00104) (.one 105 Outputs.chunk00105)) (.fork 106 (.one 106 Outputs.chunk00106) (.one 107
    Outputs.chunk00107))) (.fork 109 (.fork 108 (.one 108 Outputs.chunk00108) (.one 109 Outputs.chunk00109))
    (.fork 110 (.one 110 Outputs.chunk00110) (.one 111 Outputs.chunk00111))))) (.fork 119 (.fork 115 (.fork 113
    (.fork 112 (.one 112 Outputs.chunk00112) (.one 113 Outputs.chunk00113)) (.fork 114 (.one 114 Outputs.chunk00114)
    (.one 115 Outputs.chunk00115))) (.fork 117 (.fork 116 (.one 116 Outputs.chunk00116) (.one 117
    Outputs.chunk00117)) (.fork 118 (.one 118 Outputs.chunk00118) (.one 119 Outputs.chunk00119)))) (.fork 123
    (.fork 121 (.fork 120 (.one 120 Outputs.chunk00120) (.one 121 Outputs.chunk00121)) (.fork 122 (.one 122
    Outputs.chunk00122) (.one 123 Outputs.chunk00123))) (.fork 125 (.fork 124 (.one 124 Outputs.chunk00124) (.one 125
    Outputs.chunk00125)) (.fork 126 (.one 126 Outputs.chunk00126) (.one 127 Outputs.chunk00127))))))))
  cstart := ChunkTree.get (.one 0 CopyStarts.chunk00000)
  copy := ChunkTree.get (.fork 9 (.fork 4 (.fork 2 (.fork 1 (.fork 0 (.one 0 Copies.chunk00000) (.one 1
    Copies.chunk00001)) (.one 2 Copies.chunk00002)) (.fork 3 (.one 3 Copies.chunk00003) (.one 4 Copies.chunk00004)))
    (.fork 7 (.fork 6 (.fork 5 (.one 5 Copies.chunk00005) (.one 6 Copies.chunk00006)) (.one 7 Copies.chunk00007))
    (.fork 8 (.one 8 Copies.chunk00008) (.one 9 Copies.chunk00009)))) (.fork 14 (.fork 12 (.fork 11 (.fork 10
    (.one 10 Copies.chunk00010) (.one 11 Copies.chunk00011)) (.one 12 Copies.chunk00012)) (.fork 13 (.one 13
    Copies.chunk00013) (.one 14 Copies.chunk00014))) (.fork 16 (.fork 15 (.one 15 Copies.chunk00015) (.one 16
    Copies.chunk00016)) (.fork 17 (.one 17 Copies.chunk00017) (.one 18 Copies.chunk00018)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 0 to 7. -/
theorem rows000 : run test 0 8 = true := by decide +kernel
/-- Rows 8 to 15. -/
theorem rows001 : run test 8 8 = true := by decide +kernel
/-- Rows 16 to 23. -/
theorem rows002 : run test 16 8 = true := by decide +kernel
/-- Rows 24 to 31. -/
theorem rows003 : run test 24 8 = true := by decide +kernel
/-- Rows 32 to 39. -/
theorem rows004 : run test 32 8 = true := by decide +kernel
/-- Rows 40 to 47. -/
theorem rows005 : run test 40 8 = true := by decide +kernel
/-- Rows 48 to 55. -/
theorem rows006 : run test 48 8 = true := by decide +kernel
/-- Rows 56 to 63. -/
theorem rows007 : run test 56 8 = true := by decide +kernel
/-- Rows 64 to 71. -/
theorem rows008 : run test 64 8 = true := by decide +kernel
/-- Rows 72 to 79. -/
theorem rows009 : run test 72 8 = true := by decide +kernel
/-- Rows 80 to 87. -/
theorem rows010 : run test 80 8 = true := by decide +kernel
/-- Rows 88 to 95. -/
theorem rows011 : run test 88 8 = true := by decide +kernel
/-- Rows 96 to 103. -/
theorem rows012 : run test 96 8 = true := by decide +kernel
/-- Rows 104 to 111. -/
theorem rows013 : run test 104 8 = true := by decide +kernel
/-- Rows 112 to 119. -/
theorem rows014 : run test 112 8 = true := by decide +kernel
/-- Rows 120 to 127. -/
theorem rows015 : run test 120 8 = true := by decide +kernel
/-- Rows 128 to 135. -/
theorem rows016 : run test 128 8 = true := by decide +kernel
/-- Rows 136 to 143. -/
theorem rows017 : run test 136 8 = true := by decide +kernel
/-- Rows 144 to 151. -/
theorem rows018 : run test 144 8 = true := by decide +kernel
/-- Rows 152 to 159. -/
theorem rows019 : run test 152 8 = true := by decide +kernel
/-- Rows 160 to 167. -/
theorem rows020 : run test 160 8 = true := by decide +kernel
/-- Rows 168 to 175. -/
theorem rows021 : run test 168 8 = true := by decide +kernel
/-- Rows 176 to 183. -/
theorem rows022 : run test 176 8 = true := by decide +kernel
/-- Rows 184 to 191. -/
theorem rows023 : run test 184 8 = true := by decide +kernel
/-- Rows 192 to 199. -/
theorem rows024 : run test 192 8 = true := by decide +kernel
/-- Rows 200 to 207. -/
theorem rows025 : run test 200 8 = true := by decide +kernel
/-- Rows 208 to 215. -/
theorem rows026 : run test 208 8 = true := by decide +kernel
/-- Rows 216 to 223. -/
theorem rows027 : run test 216 8 = true := by decide +kernel
/-- Rows 224 to 231. -/
theorem rows028 : run test 224 8 = true := by decide +kernel
/-- Rows 232 to 239. -/
theorem rows029 : run test 232 8 = true := by decide +kernel
/-- Rows 240 to 247. -/
theorem rows030 : run test 240 8 = true := by decide +kernel
/-- Rows 248 to 255. -/
theorem rows031 : run test 248 8 = true := by decide +kernel
/-- Rows 256 to 263. -/
theorem rows032 : run test 256 8 = true := by decide +kernel
/-- Rows 264 to 271. -/
theorem rows033 : run test 264 8 = true := by decide +kernel
/-- Rows 272 to 279. -/
theorem rows034 : run test 272 8 = true := by decide +kernel
/-- Rows 280 to 287. -/
theorem rows035 : run test 280 8 = true := by decide +kernel
/-- Rows 288 to 295. -/
theorem rows036 : run test 288 8 = true := by decide +kernel
/-- Rows 296 to 303. -/
theorem rows037 : run test 296 8 = true := by decide +kernel
/-- Rows 304 to 311. -/
theorem rows038 : run test 304 8 = true := by decide +kernel
/-- Rows 312 to 319. -/
theorem rows039 : run test 312 8 = true := by decide +kernel
/-- Rows 320 to 327. -/
theorem rows040 : run test 320 8 = true := by decide +kernel
/-- Rows 328 to 335. -/
theorem rows041 : run test 328 8 = true := by decide +kernel
/-- Rows 336 to 343. -/
theorem rows042 : run test 336 8 = true := by decide +kernel
/-- Rows 344 to 351. -/
theorem rows043 : run test 344 8 = true := by decide +kernel
/-- Rows 352 to 359. -/
theorem rows044 : run test 352 8 = true := by decide +kernel
/-- Rows 360 to 367. -/
theorem rows045 : run test 360 8 = true := by decide +kernel
/-- Rows 368 to 375. -/
theorem rows046 : run test 368 8 = true := by decide +kernel
/-- Rows 376 to 383. -/
theorem rows047 : run test 376 8 = true := by decide +kernel
/-- Rows 384 to 391. -/
theorem rows048 : run test 384 8 = true := by decide +kernel
/-- Rows 392 to 399. -/
theorem rows049 : run test 392 8 = true := by decide +kernel
/-- Rows 400 to 407. -/
theorem rows050 : run test 400 8 = true := by decide +kernel
/-- Rows 408 to 415. -/
theorem rows051 : run test 408 8 = true := by decide +kernel
/-- Rows 416 to 423. -/
theorem rows052 : run test 416 8 = true := by decide +kernel
/-- Rows 424 to 431. -/
theorem rows053 : run test 424 8 = true := by decide +kernel
/-- Rows 432 to 439. -/
theorem rows054 : run test 432 8 = true := by decide +kernel
/-- Rows 440 to 447. -/
theorem rows055 : run test 440 8 = true := by decide +kernel
/-- Rows 448 to 455. -/
theorem rows056 : run test 448 8 = true := by decide +kernel
/-- Rows 456 to 463. -/
theorem rows057 : run test 456 8 = true := by decide +kernel
/-- Rows 464 to 471. -/
theorem rows058 : run test 464 8 = true := by decide +kernel
/-- Rows 472 to 479. -/
theorem rows059 : run test 472 8 = true := by decide +kernel
/-- Rows 480 to 487. -/
theorem rows060 : run test 480 8 = true := by decide +kernel
/-- Rows 488 to 495. -/
theorem rows061 : run test 488 8 = true := by decide +kernel
/-- Rows 496 to 503. -/
theorem rows062 : run test 496 8 = true := by decide +kernel
/-- Rows 504 to 511. -/
theorem rows063 : run test 504 8 = true := by decide +kernel
/-- Rows 512 to 519. -/
theorem rows064 : run test 512 8 = true := by decide +kernel
/-- Rows 520 to 527. -/
theorem rows065 : run test 520 8 = true := by decide +kernel
/-- Rows 528 to 535. -/
theorem rows066 : run test 528 8 = true := by decide +kernel
/-- Rows 536 to 543. -/
theorem rows067 : run test 536 8 = true := by decide +kernel
/-- Rows 544 to 551. -/
theorem rows068 : run test 544 8 = true := by decide +kernel
/-- Rows 552 to 559. -/
theorem rows069 : run test 552 8 = true := by decide +kernel
/-- Rows 560 to 567. -/
theorem rows070 : run test 560 8 = true := by decide +kernel
/-- Rows 568 to 575. -/
theorem rows071 : run test 568 8 = true := by decide +kernel
/-- Rows 576 to 583. -/
theorem rows072 : run test 576 8 = true := by decide +kernel
/-- Rows 584 to 591. -/
theorem rows073 : run test 584 8 = true := by decide +kernel
/-- Rows 592 to 599. -/
theorem rows074 : run test 592 8 = true := by decide +kernel
/-- Rows 600 to 607. -/
theorem rows075 : run test 600 8 = true := by decide +kernel
/-- Rows 608 to 615. -/
theorem rows076 : run test 608 8 = true := by decide +kernel
/-- Rows 616 to 623. -/
theorem rows077 : run test 616 8 = true := by decide +kernel
/-- Rows 624 to 631. -/
theorem rows078 : run test 624 8 = true := by decide +kernel
/-- Rows 632 to 639. -/
theorem rows079 : run test 632 8 = true := by decide +kernel
/-- Rows 640 to 647. -/
theorem rows080 : run test 640 8 = true := by decide +kernel
/-- Rows 648 to 655. -/
theorem rows081 : run test 648 8 = true := by decide +kernel
/-- Rows 656 to 663. -/
theorem rows082 : run test 656 8 = true := by decide +kernel
/-- Rows 664 to 671. -/
theorem rows083 : run test 664 8 = true := by decide +kernel
/-- Rows 672 to 679. -/
theorem rows084 : run test 672 8 = true := by decide +kernel
/-- Rows 680 to 687. -/
theorem rows085 : run test 680 8 = true := by decide +kernel
/-- Rows 688 to 695. -/
theorem rows086 : run test 688 8 = true := by decide +kernel
/-- Rows 696 to 703. -/
theorem rows087 : run test 696 8 = true := by decide +kernel
/-- Rows 704 to 711. -/
theorem rows088 : run test 704 8 = true := by decide +kernel
/-- Rows 712 to 719. -/
theorem rows089 : run test 712 8 = true := by decide +kernel
/-- Rows 720 to 727. -/
theorem rows090 : run test 720 8 = true := by decide +kernel
/-- Rows 728 to 735. -/
theorem rows091 : run test 728 8 = true := by decide +kernel
/-- Rows 736 to 743. -/
theorem rows092 : run test 736 8 = true := by decide +kernel
/-- Rows 744 to 751. -/
theorem rows093 : run test 744 8 = true := by decide +kernel
/-- Rows 752 to 759. -/
theorem rows094 : run test 752 8 = true := by decide +kernel
/-- Rows 760 to 767. -/
theorem rows095 : run test 760 8 = true := by decide +kernel
/-- Rows 768 to 775. -/
theorem rows096 : run test 768 8 = true := by decide +kernel
/-- Rows 776 to 783. -/
theorem rows097 : run test 776 8 = true := by decide +kernel
/-- Rows 784 to 791. -/
theorem rows098 : run test 784 8 = true := by decide +kernel
/-- Rows 792 to 799. -/
theorem rows099 : run test 792 8 = true := by decide +kernel
/-- Rows 800 to 807. -/
theorem rows100 : run test 800 8 = true := by decide +kernel
/-- Rows 808 to 815. -/
theorem rows101 : run test 808 8 = true := by decide +kernel
/-- Rows 816 to 823. -/
theorem rows102 : run test 816 8 = true := by decide +kernel
/-- Rows 824 to 831. -/
theorem rows103 : run test 824 8 = true := by decide +kernel
/-- Rows 832 to 839. -/
theorem rows104 : run test 832 8 = true := by decide +kernel
/-- Rows 840 to 847. -/
theorem rows105 : run test 840 8 = true := by decide +kernel
/-- Rows 848 to 855. -/
theorem rows106 : run test 848 8 = true := by decide +kernel
/-- Rows 856 to 863. -/
theorem rows107 : run test 856 8 = true := by decide +kernel
/-- Rows 864 to 871. -/
theorem rows108 : run test 864 8 = true := by decide +kernel
/-- Rows 872 to 879. -/
theorem rows109 : run test 872 8 = true := by decide +kernel
/-- Rows 880 to 887. -/
theorem rows110 : run test 880 8 = true := by decide +kernel
/-- Rows 888 to 895. -/
theorem rows111 : run test 888 8 = true := by decide +kernel
/-- Rows 896 to 903. -/
theorem rows112 : run test 896 8 = true := by decide +kernel
/-- Rows 904 to 911. -/
theorem rows113 : run test 904 8 = true := by decide +kernel
/-- Rows 912 to 919. -/
theorem rows114 : run test 912 8 = true := by decide +kernel
/-- Rows 920 to 927. -/
theorem rows115 : run test 920 8 = true := by decide +kernel
/-- Rows 928 to 935. -/
theorem rows116 : run test 928 8 = true := by decide +kernel
/-- Rows 936 to 943. -/
theorem rows117 : run test 936 8 = true := by decide +kernel
/-- Rows 944 to 951. -/
theorem rows118 : run test 944 8 = true := by decide +kernel
/-- Rows 952 to 959. -/
theorem rows119 : run test 952 8 = true := by decide +kernel
/-- Rows 960 to 967. -/
theorem rows120 : run test 960 8 = true := by decide +kernel
/-- Rows 968 to 975. -/
theorem rows121 : run test 968 8 = true := by decide +kernel
/-- Rows 976 to 983. -/
theorem rows122 : run test 976 8 = true := by decide +kernel
/-- Rows 984 to 991. -/
theorem rows123 : run test 984 8 = true := by decide +kernel
/-- Rows 992 to 999. -/
theorem rows124 : run test 992 8 = true := by decide +kernel
/-- Rows 1000 to 1007. -/
theorem rows125 : run test 1000 8 = true := by decide +kernel
/-- Rows 1008 to 1015. -/
theorem rows126 : run test 1008 8 = true := by decide +kernel
/-- Rows 1016 to 1023. -/
theorem rows127 : run test 1016 8 = true := by decide +kernel

/-- Rows 0 to 127 pass. -/
theorem upto0016 : Upto test 0 128 :=
  Upto.nil (p := test) (a := 0) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 0 to 255 pass. -/
theorem upto0032 : Upto test 0 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 0 to 383 pass. -/
theorem upto0048 : Upto test 0 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 0 to 511 pass. -/
theorem upto0064 : Upto test 0 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 0 to 639 pass. -/
theorem upto0080 : Upto test 0 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 0 to 767 pass. -/
theorem upto0096 : Upto test 0 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 0 to 895 pass. -/
theorem upto0112 : Upto test 0 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 0 to 1023 pass. -/
theorem rows : Upto test 0 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part000
