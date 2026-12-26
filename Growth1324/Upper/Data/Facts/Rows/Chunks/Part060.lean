import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part037

/-! Rows 61440 to 62463 of the row test, window 60 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part060` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part060
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[14,15,62,66,67,239,240,241,242,243],[60],[1,7,8,29,30],[465,466,467,
    468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001,
    2002,2003,2004,2005,2006,2007,2008,2009,2010,2133,2134,2135,2137,2138,2139,2140,2141,2167,2168,2170,2174,2908,
    2909,2910,2911,2912,2913,2914,2915,2916,2917,2918,2919,2920,2921,2922,2923,2924,2925],[1,7,8,30],[131,132,133,134,
    135,136,137,138,139,140,141,210,211,212,213,230,235,236],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 67 (.fork 62 (.fork 15 (.fork 14 (.one 14 Edges.chunk00014) (.one 15
    Edges.chunk00015)) (.one 62 Edges.chunk00062)) (.fork 66 (.one 66 Edges.chunk00066) (.one 67 Edges.chunk00067)))
    (.fork 241 (.fork 240 (.fork 239 (.one 239 Edges.chunk00239) (.one 240 Edges.chunk00240)) (.one 241
    Edges.chunk00241)) (.fork 242 (.one 242 Edges.chunk00242) (.one 243 Edges.chunk00243))))
  gauge := ChunkTree.get (.one 60 Gauges.chunk00060)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 29 (.one 29 OutputStarts.chunk00029) (.one 30
    OutputStarts.chunk00030)))
  out := ChunkTree.get (.fork 2006 (.fork 481 (.fork 473 (.fork 469 (.fork 467 (.fork 466 (.fork 465 (.one 465
    Outputs.chunk00465) (.one 466 Outputs.chunk00466)) (.one 467 Outputs.chunk00467)) (.fork 468 (.one 468
    Outputs.chunk00468) (.one 469 Outputs.chunk00469))) (.fork 471 (.fork 470 (.one 470 Outputs.chunk00470) (.one 471
    Outputs.chunk00471)) (.fork 472 (.one 472 Outputs.chunk00472) (.one 473 Outputs.chunk00473)))) (.fork 477
    (.fork 475 (.fork 474 (.one 474 Outputs.chunk00474) (.one 475 Outputs.chunk00475)) (.fork 476 (.one 476
    Outputs.chunk00476) (.one 477 Outputs.chunk00477))) (.fork 479 (.fork 478 (.one 478 Outputs.chunk00478) (.one 479
    Outputs.chunk00479)) (.fork 480 (.one 480 Outputs.chunk00480) (.one 481 Outputs.chunk00481))))) (.fork 1998
    (.fork 1994 (.fork 1992 (.fork 483 (.fork 482 (.one 482 Outputs.chunk00482) (.one 483 Outputs.chunk00483))
    (.one 1992 Outputs.chunk01992)) (.fork 1993 (.one 1993 Outputs.chunk01993) (.one 1994 Outputs.chunk01994)))
    (.fork 1996 (.fork 1995 (.one 1995 Outputs.chunk01995) (.one 1996 Outputs.chunk01996)) (.fork 1997 (.one 1997
    Outputs.chunk01997) (.one 1998 Outputs.chunk01998)))) (.fork 2002 (.fork 2000 (.fork 1999 (.one 1999
    Outputs.chunk01999) (.one 2000 Outputs.chunk02000)) (.fork 2001 (.one 2001 Outputs.chunk02001) (.one 2002
    Outputs.chunk02002))) (.fork 2004 (.fork 2003 (.one 2003 Outputs.chunk02003) (.one 2004 Outputs.chunk02004))
    (.fork 2005 (.one 2005 Outputs.chunk02005) (.one 2006 Outputs.chunk02006)))))) (.fork 2908 (.fork 2138
    (.fork 2133 (.fork 2009 (.fork 2008 (.fork 2007 (.one 2007 Outputs.chunk02007) (.one 2008 Outputs.chunk02008))
    (.one 2009 Outputs.chunk02009)) (.fork 2010 (.one 2010 Outputs.chunk02010) (.one 2133 Outputs.chunk02133)))
    (.fork 2135 (.fork 2134 (.one 2134 Outputs.chunk02134) (.one 2135 Outputs.chunk02135)) (.fork 2137 (.one 2137
    Outputs.chunk02137) (.one 2138 Outputs.chunk02138)))) (.fork 2167 (.fork 2140 (.fork 2139 (.one 2139
    Outputs.chunk02139) (.one 2140 Outputs.chunk02140)) (.fork 2141 (.one 2141 Outputs.chunk02141) (.one 2167
    Outputs.chunk02167))) (.fork 2170 (.fork 2168 (.one 2168 Outputs.chunk02168) (.one 2170 Outputs.chunk02170))
    (.fork 2174 (.one 2174 Outputs.chunk02174) (.one 2908 Outputs.chunk02908))))) (.fork 2917 (.fork 2913 (.fork 2911
    (.fork 2910 (.fork 2909 (.one 2909 Outputs.chunk02909) (.one 2910 Outputs.chunk02910)) (.one 2911
    Outputs.chunk02911)) (.fork 2912 (.one 2912 Outputs.chunk02912) (.one 2913 Outputs.chunk02913))) (.fork 2915
    (.fork 2914 (.one 2914 Outputs.chunk02914) (.one 2915 Outputs.chunk02915)) (.fork 2916 (.one 2916
    Outputs.chunk02916) (.one 2917 Outputs.chunk02917)))) (.fork 2921 (.fork 2919 (.fork 2918 (.one 2918
    Outputs.chunk02918) (.one 2919 Outputs.chunk02919)) (.fork 2920 (.one 2920 Outputs.chunk02920) (.one 2921
    Outputs.chunk02921))) (.fork 2923 (.fork 2922 (.one 2922 Outputs.chunk02922) (.one 2923 Outputs.chunk02923))
    (.fork 2924 (.one 2924 Outputs.chunk02924) (.one 2925 Outputs.chunk02925)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 30 CopyStarts.chunk00030)))
  copy := ChunkTree.get (.fork 139 (.fork 135 (.fork 133 (.fork 132 (.fork 131 (.one 131 Copies.chunk00131) (.one 132
    Copies.chunk00132)) (.one 133 Copies.chunk00133)) (.fork 134 (.one 134 Copies.chunk00134) (.one 135
    Copies.chunk00135))) (.fork 137 (.fork 136 (.one 136 Copies.chunk00136) (.one 137 Copies.chunk00137)) (.fork 138
    (.one 138 Copies.chunk00138) (.one 139 Copies.chunk00139)))) (.fork 212 (.fork 210 (.fork 141 (.fork 140
    (.one 140 Copies.chunk00140) (.one 141 Copies.chunk00141)) (.one 210 Copies.chunk00210)) (.fork 211 (.one 211
    Copies.chunk00211) (.one 212 Copies.chunk00212))) (.fork 230 (.fork 213 (.one 213 Copies.chunk00213) (.one 230
    Copies.chunk00230)) (.fork 235 (.one 235 Copies.chunk00235) (.one 236 Copies.chunk00236)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 61440 to 61447. -/
theorem rows000 : run test 61440 8 = true := by decide +kernel
/-- Rows 61448 to 61455. -/
theorem rows001 : run test 61448 8 = true := by decide +kernel
/-- Rows 61456 to 61463. -/
theorem rows002 : run test 61456 8 = true := by decide +kernel
/-- Rows 61464 to 61471. -/
theorem rows003 : run test 61464 8 = true := by decide +kernel
/-- Rows 61472 to 61479. -/
theorem rows004 : run test 61472 8 = true := by decide +kernel
/-- Rows 61480 to 61487. -/
theorem rows005 : run test 61480 8 = true := by decide +kernel
/-- Rows 61488 to 61495. -/
theorem rows006 : run test 61488 8 = true := by decide +kernel
/-- Rows 61496 to 61503. -/
theorem rows007 : run test 61496 8 = true := by decide +kernel
/-- Rows 61504 to 61511. -/
theorem rows008 : run test 61504 8 = true := by decide +kernel
/-- Rows 61512 to 61519. -/
theorem rows009 : run test 61512 8 = true := by decide +kernel
/-- Rows 61520 to 61527. -/
theorem rows010 : run test 61520 8 = true := by decide +kernel
/-- Rows 61528 to 61535. -/
theorem rows011 : run test 61528 8 = true := by decide +kernel
/-- Rows 61536 to 61543. -/
theorem rows012 : run test 61536 8 = true := by decide +kernel
/-- Rows 61544 to 61551. -/
theorem rows013 : run test 61544 8 = true := by decide +kernel
/-- Rows 61552 to 61559. -/
theorem rows014 : run test 61552 8 = true := by decide +kernel
/-- Rows 61560 to 61567. -/
theorem rows015 : run test 61560 8 = true := by decide +kernel
/-- Rows 61568 to 61575. -/
theorem rows016 : run test 61568 8 = true := by decide +kernel
/-- Rows 61576 to 61583. -/
theorem rows017 : run test 61576 8 = true := by decide +kernel
/-- Rows 61584 to 61591. -/
theorem rows018 : run test 61584 8 = true := by decide +kernel
/-- Rows 61592 to 61599. -/
theorem rows019 : run test 61592 8 = true := by decide +kernel
/-- Rows 61600 to 61607. -/
theorem rows020 : run test 61600 8 = true := by decide +kernel
/-- Rows 61608 to 61615. -/
theorem rows021 : run test 61608 8 = true := by decide +kernel
/-- Rows 61616 to 61623. -/
theorem rows022 : run test 61616 8 = true := by decide +kernel
/-- Rows 61624 to 61631. -/
theorem rows023 : run test 61624 8 = true := by decide +kernel
/-- Rows 61632 to 61639. -/
theorem rows024 : run test 61632 8 = true := by decide +kernel
/-- Rows 61640 to 61647. -/
theorem rows025 : run test 61640 8 = true := by decide +kernel
/-- Rows 61648 to 61655. -/
theorem rows026 : run test 61648 8 = true := by decide +kernel
/-- Rows 61656 to 61663. -/
theorem rows027 : run test 61656 8 = true := by decide +kernel
/-- Rows 61664 to 61671. -/
theorem rows028 : run test 61664 8 = true := by decide +kernel
/-- Rows 61672 to 61679. -/
theorem rows029 : run test 61672 8 = true := by decide +kernel
/-- Rows 61680 to 61687. -/
theorem rows030 : run test 61680 8 = true := by decide +kernel
/-- Rows 61688 to 61695. -/
theorem rows031 : run test 61688 8 = true := by decide +kernel
/-- Rows 61696 to 61703. -/
theorem rows032 : run test 61696 8 = true := by decide +kernel
/-- Rows 61704 to 61711. -/
theorem rows033 : run test 61704 8 = true := by decide +kernel
/-- Rows 61712 to 61719. -/
theorem rows034 : run test 61712 8 = true := by decide +kernel
/-- Rows 61720 to 61727. -/
theorem rows035 : run test 61720 8 = true := by decide +kernel
/-- Rows 61728 to 61735. -/
theorem rows036 : run test 61728 8 = true := by decide +kernel
/-- Rows 61736 to 61743. -/
theorem rows037 : run test 61736 8 = true := by decide +kernel
/-- Rows 61744 to 61751. -/
theorem rows038 : run test 61744 8 = true := by decide +kernel
/-- Rows 61752 to 61759. -/
theorem rows039 : run test 61752 8 = true := by decide +kernel
/-- Rows 61760 to 61767. -/
theorem rows040 : run test 61760 8 = true := by decide +kernel
/-- Rows 61768 to 61775. -/
theorem rows041 : run test 61768 8 = true := by decide +kernel
/-- Rows 61776 to 61783. -/
theorem rows042 : run test 61776 8 = true := by decide +kernel
/-- Rows 61784 to 61791. -/
theorem rows043 : run test 61784 8 = true := by decide +kernel
/-- Rows 61792 to 61799. -/
theorem rows044 : run test 61792 8 = true := by decide +kernel
/-- Rows 61800 to 61807. -/
theorem rows045 : run test 61800 8 = true := by decide +kernel
/-- Rows 61808 to 61815. -/
theorem rows046 : run test 61808 8 = true := by decide +kernel
/-- Rows 61816 to 61823. -/
theorem rows047 : run test 61816 8 = true := by decide +kernel
/-- Rows 61824 to 61831. -/
theorem rows048 : run test 61824 8 = true := by decide +kernel
/-- Rows 61832 to 61839. -/
theorem rows049 : run test 61832 8 = true := by decide +kernel
/-- Rows 61840 to 61847. -/
theorem rows050 : run test 61840 8 = true := by decide +kernel
/-- Rows 61848 to 61855. -/
theorem rows051 : run test 61848 8 = true := by decide +kernel
/-- Rows 61856 to 61863. -/
theorem rows052 : run test 61856 8 = true := by decide +kernel
/-- Rows 61864 to 61871. -/
theorem rows053 : run test 61864 8 = true := by decide +kernel
/-- Rows 61872 to 61879. -/
theorem rows054 : run test 61872 8 = true := by decide +kernel
/-- Rows 61880 to 61887. -/
theorem rows055 : run test 61880 8 = true := by decide +kernel
/-- Rows 61888 to 61895. -/
theorem rows056 : run test 61888 8 = true := by decide +kernel
/-- Rows 61896 to 61903. -/
theorem rows057 : run test 61896 8 = true := by decide +kernel
/-- Rows 61904 to 61911. -/
theorem rows058 : run test 61904 8 = true := by decide +kernel
/-- Rows 61912 to 61919. -/
theorem rows059 : run test 61912 8 = true := by decide +kernel
/-- Rows 61920 to 61927. -/
theorem rows060 : run test 61920 8 = true := by decide +kernel
/-- Rows 61928 to 61935. -/
theorem rows061 : run test 61928 8 = true := by decide +kernel
/-- Rows 61936 to 61943. -/
theorem rows062 : run test 61936 8 = true := by decide +kernel
/-- Rows 61944 to 61951. -/
theorem rows063 : run test 61944 8 = true := by decide +kernel
/-- Rows 61952 to 61959. -/
theorem rows064 : run test 61952 8 = true := by decide +kernel
/-- Rows 61960 to 61967. -/
theorem rows065 : run test 61960 8 = true := by decide +kernel
/-- Rows 61968 to 61975. -/
theorem rows066 : run test 61968 8 = true := by decide +kernel
/-- Rows 61976 to 61983. -/
theorem rows067 : run test 61976 8 = true := by decide +kernel
/-- Rows 61984 to 61991. -/
theorem rows068 : run test 61984 8 = true := by decide +kernel
/-- Rows 61992 to 61999. -/
theorem rows069 : run test 61992 8 = true := by decide +kernel
/-- Rows 62000 to 62007. -/
theorem rows070 : run test 62000 8 = true := by decide +kernel
/-- Rows 62008 to 62015. -/
theorem rows071 : run test 62008 8 = true := by decide +kernel
/-- Rows 62016 to 62023. -/
theorem rows072 : run test 62016 8 = true := by decide +kernel
/-- Rows 62024 to 62031. -/
theorem rows073 : run test 62024 8 = true := by decide +kernel
/-- Rows 62032 to 62039. -/
theorem rows074 : run test 62032 8 = true := by decide +kernel
/-- Rows 62040 to 62047. -/
theorem rows075 : run test 62040 8 = true := by decide +kernel
/-- Rows 62048 to 62055. -/
theorem rows076 : run test 62048 8 = true := by decide +kernel
/-- Rows 62056 to 62063. -/
theorem rows077 : run test 62056 8 = true := by decide +kernel
/-- Rows 62064 to 62071. -/
theorem rows078 : run test 62064 8 = true := by decide +kernel
/-- Rows 62072 to 62079. -/
theorem rows079 : run test 62072 8 = true := by decide +kernel
/-- Rows 62080 to 62087. -/
theorem rows080 : run test 62080 8 = true := by decide +kernel
/-- Rows 62088 to 62095. -/
theorem rows081 : run test 62088 8 = true := by decide +kernel
/-- Rows 62096 to 62103. -/
theorem rows082 : run test 62096 8 = true := by decide +kernel
/-- Rows 62104 to 62111. -/
theorem rows083 : run test 62104 8 = true := by decide +kernel
/-- Rows 62112 to 62119. -/
theorem rows084 : run test 62112 8 = true := by decide +kernel
/-- Rows 62120 to 62127. -/
theorem rows085 : run test 62120 8 = true := by decide +kernel
/-- Rows 62128 to 62135. -/
theorem rows086 : run test 62128 8 = true := by decide +kernel
/-- Rows 62136 to 62143. -/
theorem rows087 : run test 62136 8 = true := by decide +kernel
/-- Rows 62144 to 62151. -/
theorem rows088 : run test 62144 8 = true := by decide +kernel
/-- Rows 62152 to 62159. -/
theorem rows089 : run test 62152 8 = true := by decide +kernel
/-- Rows 62160 to 62167. -/
theorem rows090 : run test 62160 8 = true := by decide +kernel
/-- Rows 62168 to 62175. -/
theorem rows091 : run test 62168 8 = true := by decide +kernel
/-- Rows 62176 to 62183. -/
theorem rows092 : run test 62176 8 = true := by decide +kernel
/-- Rows 62184 to 62191. -/
theorem rows093 : run test 62184 8 = true := by decide +kernel
/-- Rows 62192 to 62199. -/
theorem rows094 : run test 62192 8 = true := by decide +kernel
/-- Rows 62200 to 62207. -/
theorem rows095 : run test 62200 8 = true := by decide +kernel
/-- Rows 62208 to 62215. -/
theorem rows096 : run test 62208 8 = true := by decide +kernel
/-- Rows 62216 to 62223. -/
theorem rows097 : run test 62216 8 = true := by decide +kernel
/-- Rows 62224 to 62231. -/
theorem rows098 : run test 62224 8 = true := by decide +kernel
/-- Rows 62232 to 62239. -/
theorem rows099 : run test 62232 8 = true := by decide +kernel
/-- Rows 62240 to 62247. -/
theorem rows100 : run test 62240 8 = true := by decide +kernel
/-- Rows 62248 to 62255. -/
theorem rows101 : run test 62248 8 = true := by decide +kernel
/-- Rows 62256 to 62263. -/
theorem rows102 : run test 62256 8 = true := by decide +kernel
/-- Rows 62264 to 62271. -/
theorem rows103 : run test 62264 8 = true := by decide +kernel
/-- Rows 62272 to 62279. -/
theorem rows104 : run test 62272 8 = true := by decide +kernel
/-- Rows 62280 to 62287. -/
theorem rows105 : run test 62280 8 = true := by decide +kernel
/-- Rows 62288 to 62295. -/
theorem rows106 : run test 62288 8 = true := by decide +kernel
/-- Rows 62296 to 62303. -/
theorem rows107 : run test 62296 8 = true := by decide +kernel
/-- Rows 62304 to 62311. -/
theorem rows108 : run test 62304 8 = true := by decide +kernel
/-- Rows 62312 to 62319. -/
theorem rows109 : run test 62312 8 = true := by decide +kernel
/-- Rows 62320 to 62327. -/
theorem rows110 : run test 62320 8 = true := by decide +kernel
/-- Rows 62328 to 62335. -/
theorem rows111 : run test 62328 8 = true := by decide +kernel
/-- Rows 62336 to 62343. -/
theorem rows112 : run test 62336 8 = true := by decide +kernel
/-- Rows 62344 to 62351. -/
theorem rows113 : run test 62344 8 = true := by decide +kernel
/-- Rows 62352 to 62359. -/
theorem rows114 : run test 62352 8 = true := by decide +kernel
/-- Rows 62360 to 62367. -/
theorem rows115 : run test 62360 8 = true := by decide +kernel
/-- Rows 62368 to 62375. -/
theorem rows116 : run test 62368 8 = true := by decide +kernel
/-- Rows 62376 to 62383. -/
theorem rows117 : run test 62376 8 = true := by decide +kernel
/-- Rows 62384 to 62391. -/
theorem rows118 : run test 62384 8 = true := by decide +kernel
/-- Rows 62392 to 62399. -/
theorem rows119 : run test 62392 8 = true := by decide +kernel
/-- Rows 62400 to 62407. -/
theorem rows120 : run test 62400 8 = true := by decide +kernel
/-- Rows 62408 to 62415. -/
theorem rows121 : run test 62408 8 = true := by decide +kernel
/-- Rows 62416 to 62423. -/
theorem rows122 : run test 62416 8 = true := by decide +kernel
/-- Rows 62424 to 62431. -/
theorem rows123 : run test 62424 8 = true := by decide +kernel
/-- Rows 62432 to 62439. -/
theorem rows124 : run test 62432 8 = true := by decide +kernel
/-- Rows 62440 to 62447. -/
theorem rows125 : run test 62440 8 = true := by decide +kernel
/-- Rows 62448 to 62455. -/
theorem rows126 : run test 62448 8 = true := by decide +kernel
/-- Rows 62456 to 62463. -/
theorem rows127 : run test 62456 8 = true := by decide +kernel

/-- Rows 61440 to 61567 pass. -/
theorem upto0016 : Upto test 61440 128 :=
  Upto.nil (p := test) (a := 61440) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 61440 to 61695 pass. -/
theorem upto0032 : Upto test 61440 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 61440 to 61823 pass. -/
theorem upto0048 : Upto test 61440 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 61440 to 61951 pass. -/
theorem upto0064 : Upto test 61440 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 61440 to 62079 pass. -/
theorem upto0080 : Upto test 61440 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 61440 to 62207 pass. -/
theorem upto0096 : Upto test 61440 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 61440 to 62335 pass. -/
theorem upto0112 : Upto test 61440 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 61440 to 62463 pass. -/
theorem rows : Upto test 61440 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part060
