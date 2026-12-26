import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part039

/-! Rows 70656 to 71679 of the row test, window 69 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part069` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part069
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,6,7,8,9,10,11,12,13,68,275,276,277,278,279],[69],[0,8,34,35],[244,
    2179,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,3053,3054,3055,3056,3057,
    3058,3059,3060,3061,3062,3063,3064,3065,3066,3067,3068,3069],[0,1,8,34,35],[73,74,75,76,77,78,79,80,81,82,83,84,
    85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,237,238,239,240],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 12 (.fork 8 (.fork 6 (.fork 4 (.one 4 Edges.chunk00004) (.one 6 Edges.chunk00006))
    (.fork 7 (.one 7 Edges.chunk00007) (.one 8 Edges.chunk00008))) (.fork 10 (.fork 9 (.one 9 Edges.chunk00009)
    (.one 10 Edges.chunk00010)) (.fork 11 (.one 11 Edges.chunk00011) (.one 12 Edges.chunk00012)))) (.fork 276
    (.fork 68 (.fork 13 (.one 13 Edges.chunk00013) (.one 68 Edges.chunk00068)) (.fork 275 (.one 275 Edges.chunk00275)
    (.one 276 Edges.chunk00276))) (.fork 278 (.fork 277 (.one 277 Edges.chunk00277) (.one 278 Edges.chunk00278))
    (.one 279 Edges.chunk00279))))
  gauge := ChunkTree.get (.one 69 Gauges.chunk00069)
  start := ChunkTree.get (.fork 8 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 8 OutputStarts.chunk00008))
    (.fork 34 (.one 34 OutputStarts.chunk00034) (.one 35 OutputStarts.chunk00035)))
  out := ChunkTree.get (.fork 2195 (.fork 2186 (.fork 2182 (.fork 2180 (.fork 2179 (.fork 244 (.one 244
    Outputs.chunk00244) (.one 2179 Outputs.chunk02179)) (.one 2180 Outputs.chunk02180)) (.fork 2181 (.one 2181
    Outputs.chunk02181) (.one 2182 Outputs.chunk02182))) (.fork 2184 (.fork 2183 (.one 2183 Outputs.chunk02183)
    (.one 2184 Outputs.chunk02184)) (.fork 2185 (.one 2185 Outputs.chunk02185) (.one 2186 Outputs.chunk02186))))
    (.fork 2191 (.fork 2189 (.fork 2188 (.fork 2187 (.one 2187 Outputs.chunk02187) (.one 2188 Outputs.chunk02188))
    (.one 2189 Outputs.chunk02189)) (.fork 2190 (.one 2190 Outputs.chunk02190) (.one 2191 Outputs.chunk02191)))
    (.fork 2193 (.fork 2192 (.one 2192 Outputs.chunk02192) (.one 2193 Outputs.chunk02193)) (.fork 2194 (.one 2194
    Outputs.chunk02194) (.one 2195 Outputs.chunk02195))))) (.fork 3061 (.fork 3057 (.fork 3055 (.fork 3054
    (.fork 3053 (.one 3053 Outputs.chunk03053) (.one 3054 Outputs.chunk03054)) (.one 3055 Outputs.chunk03055))
    (.fork 3056 (.one 3056 Outputs.chunk03056) (.one 3057 Outputs.chunk03057))) (.fork 3059 (.fork 3058 (.one 3058
    Outputs.chunk03058) (.one 3059 Outputs.chunk03059)) (.fork 3060 (.one 3060 Outputs.chunk03060) (.one 3061
    Outputs.chunk03061)))) (.fork 3065 (.fork 3063 (.fork 3062 (.one 3062 Outputs.chunk03062) (.one 3063
    Outputs.chunk03063)) (.fork 3064 (.one 3064 Outputs.chunk03064) (.one 3065 Outputs.chunk03065))) (.fork 3067
    (.fork 3066 (.one 3066 Outputs.chunk03066) (.one 3067 Outputs.chunk03067)) (.fork 3068 (.one 3068
    Outputs.chunk03068) (.one 3069 Outputs.chunk03069))))))
  cstart := ChunkTree.get (.fork 8 (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
    (.one 8 CopyStarts.chunk00008)) (.fork 34 (.one 34 CopyStarts.chunk00034) (.one 35 CopyStarts.chunk00035)))
  copy := ChunkTree.get (.fork 93 (.fork 83 (.fork 78 (.fork 75 (.fork 74 (.fork 73 (.one 73 Copies.chunk00073)
    (.one 74 Copies.chunk00074)) (.one 75 Copies.chunk00075)) (.fork 77 (.fork 76 (.one 76 Copies.chunk00076)
    (.one 77 Copies.chunk00077)) (.one 78 Copies.chunk00078))) (.fork 81 (.fork 80 (.fork 79 (.one 79
    Copies.chunk00079) (.one 80 Copies.chunk00080)) (.one 81 Copies.chunk00081)) (.fork 82 (.one 82
    Copies.chunk00082) (.one 83 Copies.chunk00083)))) (.fork 88 (.fork 86 (.fork 85 (.fork 84 (.one 84
    Copies.chunk00084) (.one 85 Copies.chunk00085)) (.one 86 Copies.chunk00086)) (.fork 87 (.one 87
    Copies.chunk00087) (.one 88 Copies.chunk00088))) (.fork 91 (.fork 90 (.fork 89 (.one 89 Copies.chunk00089)
    (.one 90 Copies.chunk00090)) (.one 91 Copies.chunk00091)) (.fork 92 (.one 92 Copies.chunk00092) (.one 93
    Copies.chunk00093))))) (.fork 103 (.fork 98 (.fork 96 (.fork 95 (.fork 94 (.one 94 Copies.chunk00094) (.one 95
    Copies.chunk00095)) (.one 96 Copies.chunk00096)) (.fork 97 (.one 97 Copies.chunk00097) (.one 98
    Copies.chunk00098))) (.fork 101 (.fork 100 (.fork 99 (.one 99 Copies.chunk00099) (.one 100 Copies.chunk00100))
    (.one 101 Copies.chunk00101)) (.fork 102 (.one 102 Copies.chunk00102) (.one 103 Copies.chunk00103)))) (.fork 108
    (.fork 106 (.fork 105 (.fork 104 (.one 104 Copies.chunk00104) (.one 105 Copies.chunk00105)) (.one 106
    Copies.chunk00106)) (.fork 107 (.one 107 Copies.chunk00107) (.one 108 Copies.chunk00108))) (.fork 238 (.fork 237
    (.fork 109 (.one 109 Copies.chunk00109) (.one 237 Copies.chunk00237)) (.one 238 Copies.chunk00238)) (.fork 239
    (.one 239 Copies.chunk00239) (.one 240 Copies.chunk00240))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 70656 to 70663. -/
theorem rows000 : run test 70656 8 = true := by decide +kernel
/-- Rows 70664 to 70671. -/
theorem rows001 : run test 70664 8 = true := by decide +kernel
/-- Rows 70672 to 70679. -/
theorem rows002 : run test 70672 8 = true := by decide +kernel
/-- Rows 70680 to 70687. -/
theorem rows003 : run test 70680 8 = true := by decide +kernel
/-- Rows 70688 to 70695. -/
theorem rows004 : run test 70688 8 = true := by decide +kernel
/-- Rows 70696 to 70703. -/
theorem rows005 : run test 70696 8 = true := by decide +kernel
/-- Rows 70704 to 70711. -/
theorem rows006 : run test 70704 8 = true := by decide +kernel
/-- Rows 70712 to 70719. -/
theorem rows007 : run test 70712 8 = true := by decide +kernel
/-- Rows 70720 to 70727. -/
theorem rows008 : run test 70720 8 = true := by decide +kernel
/-- Rows 70728 to 70735. -/
theorem rows009 : run test 70728 8 = true := by decide +kernel
/-- Rows 70736 to 70743. -/
theorem rows010 : run test 70736 8 = true := by decide +kernel
/-- Rows 70744 to 70751. -/
theorem rows011 : run test 70744 8 = true := by decide +kernel
/-- Rows 70752 to 70759. -/
theorem rows012 : run test 70752 8 = true := by decide +kernel
/-- Rows 70760 to 70767. -/
theorem rows013 : run test 70760 8 = true := by decide +kernel
/-- Rows 70768 to 70775. -/
theorem rows014 : run test 70768 8 = true := by decide +kernel
/-- Rows 70776 to 70783. -/
theorem rows015 : run test 70776 8 = true := by decide +kernel
/-- Rows 70784 to 70791. -/
theorem rows016 : run test 70784 8 = true := by decide +kernel
/-- Rows 70792 to 70799. -/
theorem rows017 : run test 70792 8 = true := by decide +kernel
/-- Rows 70800 to 70807. -/
theorem rows018 : run test 70800 8 = true := by decide +kernel
/-- Rows 70808 to 70815. -/
theorem rows019 : run test 70808 8 = true := by decide +kernel
/-- Rows 70816 to 70823. -/
theorem rows020 : run test 70816 8 = true := by decide +kernel
/-- Rows 70824 to 70831. -/
theorem rows021 : run test 70824 8 = true := by decide +kernel
/-- Rows 70832 to 70839. -/
theorem rows022 : run test 70832 8 = true := by decide +kernel
/-- Rows 70840 to 70847. -/
theorem rows023 : run test 70840 8 = true := by decide +kernel
/-- Rows 70848 to 70855. -/
theorem rows024 : run test 70848 8 = true := by decide +kernel
/-- Rows 70856 to 70863. -/
theorem rows025 : run test 70856 8 = true := by decide +kernel
/-- Rows 70864 to 70871. -/
theorem rows026 : run test 70864 8 = true := by decide +kernel
/-- Rows 70872 to 70879. -/
theorem rows027 : run test 70872 8 = true := by decide +kernel
/-- Rows 70880 to 70887. -/
theorem rows028 : run test 70880 8 = true := by decide +kernel
/-- Rows 70888 to 70895. -/
theorem rows029 : run test 70888 8 = true := by decide +kernel
/-- Rows 70896 to 70903. -/
theorem rows030 : run test 70896 8 = true := by decide +kernel
/-- Rows 70904 to 70911. -/
theorem rows031 : run test 70904 8 = true := by decide +kernel
/-- Rows 70912 to 70919. -/
theorem rows032 : run test 70912 8 = true := by decide +kernel
/-- Rows 70920 to 70927. -/
theorem rows033 : run test 70920 8 = true := by decide +kernel
/-- Rows 70928 to 70935. -/
theorem rows034 : run test 70928 8 = true := by decide +kernel
/-- Rows 70936 to 70943. -/
theorem rows035 : run test 70936 8 = true := by decide +kernel
/-- Rows 70944 to 70951. -/
theorem rows036 : run test 70944 8 = true := by decide +kernel
/-- Rows 70952 to 70959. -/
theorem rows037 : run test 70952 8 = true := by decide +kernel
/-- Rows 70960 to 70967. -/
theorem rows038 : run test 70960 8 = true := by decide +kernel
/-- Rows 70968 to 70975. -/
theorem rows039 : run test 70968 8 = true := by decide +kernel
/-- Rows 70976 to 70983. -/
theorem rows040 : run test 70976 8 = true := by decide +kernel
/-- Rows 70984 to 70991. -/
theorem rows041 : run test 70984 8 = true := by decide +kernel
/-- Rows 70992 to 70999. -/
theorem rows042 : run test 70992 8 = true := by decide +kernel
/-- Rows 71000 to 71007. -/
theorem rows043 : run test 71000 8 = true := by decide +kernel
/-- Rows 71008 to 71015. -/
theorem rows044 : run test 71008 8 = true := by decide +kernel
/-- Rows 71016 to 71023. -/
theorem rows045 : run test 71016 8 = true := by decide +kernel
/-- Rows 71024 to 71031. -/
theorem rows046 : run test 71024 8 = true := by decide +kernel
/-- Rows 71032 to 71039. -/
theorem rows047 : run test 71032 8 = true := by decide +kernel
/-- Rows 71040 to 71047. -/
theorem rows048 : run test 71040 8 = true := by decide +kernel
/-- Rows 71048 to 71055. -/
theorem rows049 : run test 71048 8 = true := by decide +kernel
/-- Rows 71056 to 71063. -/
theorem rows050 : run test 71056 8 = true := by decide +kernel
/-- Rows 71064 to 71071. -/
theorem rows051 : run test 71064 8 = true := by decide +kernel
/-- Rows 71072 to 71079. -/
theorem rows052 : run test 71072 8 = true := by decide +kernel
/-- Rows 71080 to 71087. -/
theorem rows053 : run test 71080 8 = true := by decide +kernel
/-- Rows 71088 to 71095. -/
theorem rows054 : run test 71088 8 = true := by decide +kernel
/-- Rows 71096 to 71103. -/
theorem rows055 : run test 71096 8 = true := by decide +kernel
/-- Rows 71104 to 71111. -/
theorem rows056 : run test 71104 8 = true := by decide +kernel
/-- Rows 71112 to 71119. -/
theorem rows057 : run test 71112 8 = true := by decide +kernel
/-- Rows 71120 to 71127. -/
theorem rows058 : run test 71120 8 = true := by decide +kernel
/-- Rows 71128 to 71135. -/
theorem rows059 : run test 71128 8 = true := by decide +kernel
/-- Rows 71136 to 71143. -/
theorem rows060 : run test 71136 8 = true := by decide +kernel
/-- Rows 71144 to 71151. -/
theorem rows061 : run test 71144 8 = true := by decide +kernel
/-- Rows 71152 to 71159. -/
theorem rows062 : run test 71152 8 = true := by decide +kernel
/-- Rows 71160 to 71167. -/
theorem rows063 : run test 71160 8 = true := by decide +kernel
/-- Rows 71168 to 71175. -/
theorem rows064 : run test 71168 8 = true := by decide +kernel
/-- Rows 71176 to 71183. -/
theorem rows065 : run test 71176 8 = true := by decide +kernel
/-- Rows 71184 to 71191. -/
theorem rows066 : run test 71184 8 = true := by decide +kernel
/-- Rows 71192 to 71199. -/
theorem rows067 : run test 71192 8 = true := by decide +kernel
/-- Rows 71200 to 71207. -/
theorem rows068 : run test 71200 8 = true := by decide +kernel
/-- Rows 71208 to 71215. -/
theorem rows069 : run test 71208 8 = true := by decide +kernel
/-- Rows 71216 to 71223. -/
theorem rows070 : run test 71216 8 = true := by decide +kernel
/-- Rows 71224 to 71231. -/
theorem rows071 : run test 71224 8 = true := by decide +kernel
/-- Rows 71232 to 71239. -/
theorem rows072 : run test 71232 8 = true := by decide +kernel
/-- Rows 71240 to 71247. -/
theorem rows073 : run test 71240 8 = true := by decide +kernel
/-- Rows 71248 to 71255. -/
theorem rows074 : run test 71248 8 = true := by decide +kernel
/-- Rows 71256 to 71263. -/
theorem rows075 : run test 71256 8 = true := by decide +kernel
/-- Rows 71264 to 71271. -/
theorem rows076 : run test 71264 8 = true := by decide +kernel
/-- Rows 71272 to 71279. -/
theorem rows077 : run test 71272 8 = true := by decide +kernel
/-- Rows 71280 to 71287. -/
theorem rows078 : run test 71280 8 = true := by decide +kernel
/-- Rows 71288 to 71295. -/
theorem rows079 : run test 71288 8 = true := by decide +kernel
/-- Rows 71296 to 71303. -/
theorem rows080 : run test 71296 8 = true := by decide +kernel
/-- Rows 71304 to 71311. -/
theorem rows081 : run test 71304 8 = true := by decide +kernel
/-- Rows 71312 to 71319. -/
theorem rows082 : run test 71312 8 = true := by decide +kernel
/-- Rows 71320 to 71327. -/
theorem rows083 : run test 71320 8 = true := by decide +kernel
/-- Rows 71328 to 71335. -/
theorem rows084 : run test 71328 8 = true := by decide +kernel
/-- Rows 71336 to 71343. -/
theorem rows085 : run test 71336 8 = true := by decide +kernel
/-- Rows 71344 to 71351. -/
theorem rows086 : run test 71344 8 = true := by decide +kernel
/-- Rows 71352 to 71359. -/
theorem rows087 : run test 71352 8 = true := by decide +kernel
/-- Rows 71360 to 71367. -/
theorem rows088 : run test 71360 8 = true := by decide +kernel
/-- Rows 71368 to 71375. -/
theorem rows089 : run test 71368 8 = true := by decide +kernel
/-- Rows 71376 to 71383. -/
theorem rows090 : run test 71376 8 = true := by decide +kernel
/-- Rows 71384 to 71391. -/
theorem rows091 : run test 71384 8 = true := by decide +kernel
/-- Rows 71392 to 71399. -/
theorem rows092 : run test 71392 8 = true := by decide +kernel
/-- Rows 71400 to 71407. -/
theorem rows093 : run test 71400 8 = true := by decide +kernel
/-- Rows 71408 to 71415. -/
theorem rows094 : run test 71408 8 = true := by decide +kernel
/-- Rows 71416 to 71423. -/
theorem rows095 : run test 71416 8 = true := by decide +kernel
/-- Rows 71424 to 71431. -/
theorem rows096 : run test 71424 8 = true := by decide +kernel
/-- Rows 71432 to 71439. -/
theorem rows097 : run test 71432 8 = true := by decide +kernel
/-- Rows 71440 to 71447. -/
theorem rows098 : run test 71440 8 = true := by decide +kernel
/-- Rows 71448 to 71455. -/
theorem rows099 : run test 71448 8 = true := by decide +kernel
/-- Rows 71456 to 71463. -/
theorem rows100 : run test 71456 8 = true := by decide +kernel
/-- Rows 71464 to 71471. -/
theorem rows101 : run test 71464 8 = true := by decide +kernel
/-- Rows 71472 to 71479. -/
theorem rows102 : run test 71472 8 = true := by decide +kernel
/-- Rows 71480 to 71487. -/
theorem rows103 : run test 71480 8 = true := by decide +kernel
/-- Rows 71488 to 71495. -/
theorem rows104 : run test 71488 8 = true := by decide +kernel
/-- Rows 71496 to 71503. -/
theorem rows105 : run test 71496 8 = true := by decide +kernel
/-- Rows 71504 to 71511. -/
theorem rows106 : run test 71504 8 = true := by decide +kernel
/-- Rows 71512 to 71519. -/
theorem rows107 : run test 71512 8 = true := by decide +kernel
/-- Rows 71520 to 71527. -/
theorem rows108 : run test 71520 8 = true := by decide +kernel
/-- Rows 71528 to 71535. -/
theorem rows109 : run test 71528 8 = true := by decide +kernel
/-- Rows 71536 to 71543. -/
theorem rows110 : run test 71536 8 = true := by decide +kernel
/-- Rows 71544 to 71551. -/
theorem rows111 : run test 71544 8 = true := by decide +kernel
/-- Rows 71552 to 71559. -/
theorem rows112 : run test 71552 8 = true := by decide +kernel
/-- Rows 71560 to 71567. -/
theorem rows113 : run test 71560 8 = true := by decide +kernel
/-- Rows 71568 to 71575. -/
theorem rows114 : run test 71568 8 = true := by decide +kernel
/-- Rows 71576 to 71583. -/
theorem rows115 : run test 71576 8 = true := by decide +kernel
/-- Rows 71584 to 71591. -/
theorem rows116 : run test 71584 8 = true := by decide +kernel
/-- Rows 71592 to 71599. -/
theorem rows117 : run test 71592 8 = true := by decide +kernel
/-- Rows 71600 to 71607. -/
theorem rows118 : run test 71600 8 = true := by decide +kernel
/-- Rows 71608 to 71615. -/
theorem rows119 : run test 71608 8 = true := by decide +kernel
/-- Rows 71616 to 71623. -/
theorem rows120 : run test 71616 8 = true := by decide +kernel
/-- Rows 71624 to 71631. -/
theorem rows121 : run test 71624 8 = true := by decide +kernel
/-- Rows 71632 to 71639. -/
theorem rows122 : run test 71632 8 = true := by decide +kernel
/-- Rows 71640 to 71647. -/
theorem rows123 : run test 71640 8 = true := by decide +kernel
/-- Rows 71648 to 71655. -/
theorem rows124 : run test 71648 8 = true := by decide +kernel
/-- Rows 71656 to 71663. -/
theorem rows125 : run test 71656 8 = true := by decide +kernel
/-- Rows 71664 to 71671. -/
theorem rows126 : run test 71664 8 = true := by decide +kernel
/-- Rows 71672 to 71679. -/
theorem rows127 : run test 71672 8 = true := by decide +kernel

/-- Rows 70656 to 70783 pass. -/
theorem upto0016 : Upto test 70656 128 :=
  Upto.nil (p := test) (a := 70656) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 70656 to 70911 pass. -/
theorem upto0032 : Upto test 70656 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 70656 to 71039 pass. -/
theorem upto0048 : Upto test 70656 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 70656 to 71167 pass. -/
theorem upto0064 : Upto test 70656 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 70656 to 71295 pass. -/
theorem upto0080 : Upto test 70656 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 70656 to 71423 pass. -/
theorem upto0096 : Upto test 70656 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 70656 to 71551 pass. -/
theorem upto0112 : Upto test 70656 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 70656 to 71679 pass. -/
theorem rows : Upto test 70656 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part069
