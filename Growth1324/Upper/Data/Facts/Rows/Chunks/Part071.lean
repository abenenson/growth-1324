import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part039

/-! Rows 72704 to 73727 of the row test, window 71 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part071` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part071
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[16,69,283,284,285,286,287],[71],[2,8,35,36],[515,526,527,530,2211,
    2212,2213,2214,2215,2216,2217,2218,2219,2220,2221,2222,2223,2224,2225,2226,2227,3085,3086,3087,3088,3089,3090,
    3091,3092,3093,3094,3095,3096,3097,3098,3099,3100,3101],[2,8,35,36],[157,158,159,160,161,162,163,164,165,166,167,
    168,169,170,171,172,243,244,245,246,247,248,249],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 284 (.fork 69 (.fork 16 (.one 16 Edges.chunk00016) (.one 69 Edges.chunk00069))
    (.fork 283 (.one 283 Edges.chunk00283) (.one 284 Edges.chunk00284))) (.fork 286 (.fork 285 (.one 285
    Edges.chunk00285) (.one 286 Edges.chunk00286)) (.one 287 Edges.chunk00287)))
  gauge := ChunkTree.get (.one 71 Gauges.chunk00071)
  start := ChunkTree.get (.fork 8 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 8 OutputStarts.chunk00008))
    (.fork 35 (.one 35 OutputStarts.chunk00035) (.one 36 OutputStarts.chunk00036)))
  out := ChunkTree.get (.fork 2225 (.fork 2216 (.fork 2211 (.fork 527 (.fork 526 (.fork 515 (.one 515
    Outputs.chunk00515) (.one 526 Outputs.chunk00526)) (.one 527 Outputs.chunk00527)) (.fork 530 (.one 530
    Outputs.chunk00530) (.one 2211 Outputs.chunk02211))) (.fork 2214 (.fork 2213 (.fork 2212 (.one 2212
    Outputs.chunk02212) (.one 2213 Outputs.chunk02213)) (.one 2214 Outputs.chunk02214)) (.fork 2215 (.one 2215
    Outputs.chunk02215) (.one 2216 Outputs.chunk02216)))) (.fork 2221 (.fork 2219 (.fork 2218 (.fork 2217 (.one 2217
    Outputs.chunk02217) (.one 2218 Outputs.chunk02218)) (.one 2219 Outputs.chunk02219)) (.fork 2220 (.one 2220
    Outputs.chunk02220) (.one 2221 Outputs.chunk02221))) (.fork 2223 (.fork 2222 (.one 2222 Outputs.chunk02222)
    (.one 2223 Outputs.chunk02223)) (.fork 2224 (.one 2224 Outputs.chunk02224) (.one 2225 Outputs.chunk02225)))))
    (.fork 3092 (.fork 3087 (.fork 3085 (.fork 2227 (.fork 2226 (.one 2226 Outputs.chunk02226) (.one 2227
    Outputs.chunk02227)) (.one 3085 Outputs.chunk03085)) (.fork 3086 (.one 3086 Outputs.chunk03086) (.one 3087
    Outputs.chunk03087))) (.fork 3090 (.fork 3089 (.fork 3088 (.one 3088 Outputs.chunk03088) (.one 3089
    Outputs.chunk03089)) (.one 3090 Outputs.chunk03090)) (.fork 3091 (.one 3091 Outputs.chunk03091) (.one 3092
    Outputs.chunk03092)))) (.fork 3097 (.fork 3095 (.fork 3094 (.fork 3093 (.one 3093 Outputs.chunk03093) (.one 3094
    Outputs.chunk03094)) (.one 3095 Outputs.chunk03095)) (.fork 3096 (.one 3096 Outputs.chunk03096) (.one 3097
    Outputs.chunk03097))) (.fork 3099 (.fork 3098 (.one 3098 Outputs.chunk03098) (.one 3099 Outputs.chunk03099))
    (.fork 3100 (.one 3100 Outputs.chunk03100) (.one 3101 Outputs.chunk03101))))))
  cstart := ChunkTree.get (.fork 8 (.fork 2 (.one 2 CopyStarts.chunk00002) (.one 8 CopyStarts.chunk00008)) (.fork 35
    (.one 35 CopyStarts.chunk00035) (.one 36 CopyStarts.chunk00036)))
  copy := ChunkTree.get (.fork 168 (.fork 162 (.fork 159 (.fork 158 (.fork 157 (.one 157 Copies.chunk00157) (.one 158
    Copies.chunk00158)) (.one 159 Copies.chunk00159)) (.fork 161 (.fork 160 (.one 160 Copies.chunk00160) (.one 161
    Copies.chunk00161)) (.one 162 Copies.chunk00162))) (.fork 165 (.fork 164 (.fork 163 (.one 163 Copies.chunk00163)
    (.one 164 Copies.chunk00164)) (.one 165 Copies.chunk00165)) (.fork 167 (.fork 166 (.one 166 Copies.chunk00166)
    (.one 167 Copies.chunk00167)) (.one 168 Copies.chunk00168)))) (.fork 244 (.fork 171 (.fork 170 (.fork 169
    (.one 169 Copies.chunk00169) (.one 170 Copies.chunk00170)) (.one 171 Copies.chunk00171)) (.fork 243 (.fork 172
    (.one 172 Copies.chunk00172) (.one 243 Copies.chunk00243)) (.one 244 Copies.chunk00244))) (.fork 247 (.fork 246
    (.fork 245 (.one 245 Copies.chunk00245) (.one 246 Copies.chunk00246)) (.one 247 Copies.chunk00247)) (.fork 248
    (.one 248 Copies.chunk00248) (.one 249 Copies.chunk00249)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 72704 to 72711. -/
theorem rows000 : run test 72704 8 = true := by decide +kernel
/-- Rows 72712 to 72719. -/
theorem rows001 : run test 72712 8 = true := by decide +kernel
/-- Rows 72720 to 72727. -/
theorem rows002 : run test 72720 8 = true := by decide +kernel
/-- Rows 72728 to 72735. -/
theorem rows003 : run test 72728 8 = true := by decide +kernel
/-- Rows 72736 to 72743. -/
theorem rows004 : run test 72736 8 = true := by decide +kernel
/-- Rows 72744 to 72751. -/
theorem rows005 : run test 72744 8 = true := by decide +kernel
/-- Rows 72752 to 72759. -/
theorem rows006 : run test 72752 8 = true := by decide +kernel
/-- Rows 72760 to 72767. -/
theorem rows007 : run test 72760 8 = true := by decide +kernel
/-- Rows 72768 to 72775. -/
theorem rows008 : run test 72768 8 = true := by decide +kernel
/-- Rows 72776 to 72783. -/
theorem rows009 : run test 72776 8 = true := by decide +kernel
/-- Rows 72784 to 72791. -/
theorem rows010 : run test 72784 8 = true := by decide +kernel
/-- Rows 72792 to 72799. -/
theorem rows011 : run test 72792 8 = true := by decide +kernel
/-- Rows 72800 to 72807. -/
theorem rows012 : run test 72800 8 = true := by decide +kernel
/-- Rows 72808 to 72815. -/
theorem rows013 : run test 72808 8 = true := by decide +kernel
/-- Rows 72816 to 72823. -/
theorem rows014 : run test 72816 8 = true := by decide +kernel
/-- Rows 72824 to 72831. -/
theorem rows015 : run test 72824 8 = true := by decide +kernel
/-- Rows 72832 to 72839. -/
theorem rows016 : run test 72832 8 = true := by decide +kernel
/-- Rows 72840 to 72847. -/
theorem rows017 : run test 72840 8 = true := by decide +kernel
/-- Rows 72848 to 72855. -/
theorem rows018 : run test 72848 8 = true := by decide +kernel
/-- Rows 72856 to 72863. -/
theorem rows019 : run test 72856 8 = true := by decide +kernel
/-- Rows 72864 to 72871. -/
theorem rows020 : run test 72864 8 = true := by decide +kernel
/-- Rows 72872 to 72879. -/
theorem rows021 : run test 72872 8 = true := by decide +kernel
/-- Rows 72880 to 72887. -/
theorem rows022 : run test 72880 8 = true := by decide +kernel
/-- Rows 72888 to 72895. -/
theorem rows023 : run test 72888 8 = true := by decide +kernel
/-- Rows 72896 to 72903. -/
theorem rows024 : run test 72896 8 = true := by decide +kernel
/-- Rows 72904 to 72911. -/
theorem rows025 : run test 72904 8 = true := by decide +kernel
/-- Rows 72912 to 72919. -/
theorem rows026 : run test 72912 8 = true := by decide +kernel
/-- Rows 72920 to 72927. -/
theorem rows027 : run test 72920 8 = true := by decide +kernel
/-- Rows 72928 to 72935. -/
theorem rows028 : run test 72928 8 = true := by decide +kernel
/-- Rows 72936 to 72943. -/
theorem rows029 : run test 72936 8 = true := by decide +kernel
/-- Rows 72944 to 72951. -/
theorem rows030 : run test 72944 8 = true := by decide +kernel
/-- Rows 72952 to 72959. -/
theorem rows031 : run test 72952 8 = true := by decide +kernel
/-- Rows 72960 to 72967. -/
theorem rows032 : run test 72960 8 = true := by decide +kernel
/-- Rows 72968 to 72975. -/
theorem rows033 : run test 72968 8 = true := by decide +kernel
/-- Rows 72976 to 72983. -/
theorem rows034 : run test 72976 8 = true := by decide +kernel
/-- Rows 72984 to 72991. -/
theorem rows035 : run test 72984 8 = true := by decide +kernel
/-- Rows 72992 to 72999. -/
theorem rows036 : run test 72992 8 = true := by decide +kernel
/-- Rows 73000 to 73007. -/
theorem rows037 : run test 73000 8 = true := by decide +kernel
/-- Rows 73008 to 73015. -/
theorem rows038 : run test 73008 8 = true := by decide +kernel
/-- Rows 73016 to 73023. -/
theorem rows039 : run test 73016 8 = true := by decide +kernel
/-- Rows 73024 to 73031. -/
theorem rows040 : run test 73024 8 = true := by decide +kernel
/-- Rows 73032 to 73039. -/
theorem rows041 : run test 73032 8 = true := by decide +kernel
/-- Rows 73040 to 73047. -/
theorem rows042 : run test 73040 8 = true := by decide +kernel
/-- Rows 73048 to 73055. -/
theorem rows043 : run test 73048 8 = true := by decide +kernel
/-- Rows 73056 to 73063. -/
theorem rows044 : run test 73056 8 = true := by decide +kernel
/-- Rows 73064 to 73071. -/
theorem rows045 : run test 73064 8 = true := by decide +kernel
/-- Rows 73072 to 73079. -/
theorem rows046 : run test 73072 8 = true := by decide +kernel
/-- Rows 73080 to 73087. -/
theorem rows047 : run test 73080 8 = true := by decide +kernel
/-- Rows 73088 to 73095. -/
theorem rows048 : run test 73088 8 = true := by decide +kernel
/-- Rows 73096 to 73103. -/
theorem rows049 : run test 73096 8 = true := by decide +kernel
/-- Rows 73104 to 73111. -/
theorem rows050 : run test 73104 8 = true := by decide +kernel
/-- Rows 73112 to 73119. -/
theorem rows051 : run test 73112 8 = true := by decide +kernel
/-- Rows 73120 to 73127. -/
theorem rows052 : run test 73120 8 = true := by decide +kernel
/-- Rows 73128 to 73135. -/
theorem rows053 : run test 73128 8 = true := by decide +kernel
/-- Rows 73136 to 73143. -/
theorem rows054 : run test 73136 8 = true := by decide +kernel
/-- Rows 73144 to 73151. -/
theorem rows055 : run test 73144 8 = true := by decide +kernel
/-- Rows 73152 to 73159. -/
theorem rows056 : run test 73152 8 = true := by decide +kernel
/-- Rows 73160 to 73167. -/
theorem rows057 : run test 73160 8 = true := by decide +kernel
/-- Rows 73168 to 73175. -/
theorem rows058 : run test 73168 8 = true := by decide +kernel
/-- Rows 73176 to 73183. -/
theorem rows059 : run test 73176 8 = true := by decide +kernel
/-- Rows 73184 to 73191. -/
theorem rows060 : run test 73184 8 = true := by decide +kernel
/-- Rows 73192 to 73199. -/
theorem rows061 : run test 73192 8 = true := by decide +kernel
/-- Rows 73200 to 73207. -/
theorem rows062 : run test 73200 8 = true := by decide +kernel
/-- Rows 73208 to 73215. -/
theorem rows063 : run test 73208 8 = true := by decide +kernel
/-- Rows 73216 to 73223. -/
theorem rows064 : run test 73216 8 = true := by decide +kernel
/-- Rows 73224 to 73231. -/
theorem rows065 : run test 73224 8 = true := by decide +kernel
/-- Rows 73232 to 73239. -/
theorem rows066 : run test 73232 8 = true := by decide +kernel
/-- Rows 73240 to 73247. -/
theorem rows067 : run test 73240 8 = true := by decide +kernel
/-- Rows 73248 to 73255. -/
theorem rows068 : run test 73248 8 = true := by decide +kernel
/-- Rows 73256 to 73263. -/
theorem rows069 : run test 73256 8 = true := by decide +kernel
/-- Rows 73264 to 73271. -/
theorem rows070 : run test 73264 8 = true := by decide +kernel
/-- Rows 73272 to 73279. -/
theorem rows071 : run test 73272 8 = true := by decide +kernel
/-- Rows 73280 to 73287. -/
theorem rows072 : run test 73280 8 = true := by decide +kernel
/-- Rows 73288 to 73295. -/
theorem rows073 : run test 73288 8 = true := by decide +kernel
/-- Rows 73296 to 73303. -/
theorem rows074 : run test 73296 8 = true := by decide +kernel
/-- Rows 73304 to 73311. -/
theorem rows075 : run test 73304 8 = true := by decide +kernel
/-- Rows 73312 to 73319. -/
theorem rows076 : run test 73312 8 = true := by decide +kernel
/-- Rows 73320 to 73327. -/
theorem rows077 : run test 73320 8 = true := by decide +kernel
/-- Rows 73328 to 73335. -/
theorem rows078 : run test 73328 8 = true := by decide +kernel
/-- Rows 73336 to 73343. -/
theorem rows079 : run test 73336 8 = true := by decide +kernel
/-- Rows 73344 to 73351. -/
theorem rows080 : run test 73344 8 = true := by decide +kernel
/-- Rows 73352 to 73359. -/
theorem rows081 : run test 73352 8 = true := by decide +kernel
/-- Rows 73360 to 73367. -/
theorem rows082 : run test 73360 8 = true := by decide +kernel
/-- Rows 73368 to 73375. -/
theorem rows083 : run test 73368 8 = true := by decide +kernel
/-- Rows 73376 to 73383. -/
theorem rows084 : run test 73376 8 = true := by decide +kernel
/-- Rows 73384 to 73391. -/
theorem rows085 : run test 73384 8 = true := by decide +kernel
/-- Rows 73392 to 73399. -/
theorem rows086 : run test 73392 8 = true := by decide +kernel
/-- Rows 73400 to 73407. -/
theorem rows087 : run test 73400 8 = true := by decide +kernel
/-- Rows 73408 to 73415. -/
theorem rows088 : run test 73408 8 = true := by decide +kernel
/-- Rows 73416 to 73423. -/
theorem rows089 : run test 73416 8 = true := by decide +kernel
/-- Rows 73424 to 73431. -/
theorem rows090 : run test 73424 8 = true := by decide +kernel
/-- Rows 73432 to 73439. -/
theorem rows091 : run test 73432 8 = true := by decide +kernel
/-- Rows 73440 to 73447. -/
theorem rows092 : run test 73440 8 = true := by decide +kernel
/-- Rows 73448 to 73455. -/
theorem rows093 : run test 73448 8 = true := by decide +kernel
/-- Rows 73456 to 73463. -/
theorem rows094 : run test 73456 8 = true := by decide +kernel
/-- Rows 73464 to 73471. -/
theorem rows095 : run test 73464 8 = true := by decide +kernel
/-- Rows 73472 to 73479. -/
theorem rows096 : run test 73472 8 = true := by decide +kernel
/-- Rows 73480 to 73487. -/
theorem rows097 : run test 73480 8 = true := by decide +kernel
/-- Rows 73488 to 73495. -/
theorem rows098 : run test 73488 8 = true := by decide +kernel
/-- Rows 73496 to 73503. -/
theorem rows099 : run test 73496 8 = true := by decide +kernel
/-- Rows 73504 to 73511. -/
theorem rows100 : run test 73504 8 = true := by decide +kernel
/-- Rows 73512 to 73519. -/
theorem rows101 : run test 73512 8 = true := by decide +kernel
/-- Rows 73520 to 73527. -/
theorem rows102 : run test 73520 8 = true := by decide +kernel
/-- Rows 73528 to 73535. -/
theorem rows103 : run test 73528 8 = true := by decide +kernel
/-- Rows 73536 to 73543. -/
theorem rows104 : run test 73536 8 = true := by decide +kernel
/-- Rows 73544 to 73551. -/
theorem rows105 : run test 73544 8 = true := by decide +kernel
/-- Rows 73552 to 73559. -/
theorem rows106 : run test 73552 8 = true := by decide +kernel
/-- Rows 73560 to 73567. -/
theorem rows107 : run test 73560 8 = true := by decide +kernel
/-- Rows 73568 to 73575. -/
theorem rows108 : run test 73568 8 = true := by decide +kernel
/-- Rows 73576 to 73583. -/
theorem rows109 : run test 73576 8 = true := by decide +kernel
/-- Rows 73584 to 73591. -/
theorem rows110 : run test 73584 8 = true := by decide +kernel
/-- Rows 73592 to 73599. -/
theorem rows111 : run test 73592 8 = true := by decide +kernel
/-- Rows 73600 to 73607. -/
theorem rows112 : run test 73600 8 = true := by decide +kernel
/-- Rows 73608 to 73615. -/
theorem rows113 : run test 73608 8 = true := by decide +kernel
/-- Rows 73616 to 73623. -/
theorem rows114 : run test 73616 8 = true := by decide +kernel
/-- Rows 73624 to 73631. -/
theorem rows115 : run test 73624 8 = true := by decide +kernel
/-- Rows 73632 to 73639. -/
theorem rows116 : run test 73632 8 = true := by decide +kernel
/-- Rows 73640 to 73647. -/
theorem rows117 : run test 73640 8 = true := by decide +kernel
/-- Rows 73648 to 73655. -/
theorem rows118 : run test 73648 8 = true := by decide +kernel
/-- Rows 73656 to 73663. -/
theorem rows119 : run test 73656 8 = true := by decide +kernel
/-- Rows 73664 to 73671. -/
theorem rows120 : run test 73664 8 = true := by decide +kernel
/-- Rows 73672 to 73679. -/
theorem rows121 : run test 73672 8 = true := by decide +kernel
/-- Rows 73680 to 73687. -/
theorem rows122 : run test 73680 8 = true := by decide +kernel
/-- Rows 73688 to 73695. -/
theorem rows123 : run test 73688 8 = true := by decide +kernel
/-- Rows 73696 to 73703. -/
theorem rows124 : run test 73696 8 = true := by decide +kernel
/-- Rows 73704 to 73711. -/
theorem rows125 : run test 73704 8 = true := by decide +kernel
/-- Rows 73712 to 73719. -/
theorem rows126 : run test 73712 8 = true := by decide +kernel
/-- Rows 73720 to 73727. -/
theorem rows127 : run test 73720 8 = true := by decide +kernel

/-- Rows 72704 to 72831 pass. -/
theorem upto0016 : Upto test 72704 128 :=
  Upto.nil (p := test) (a := 72704) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 72704 to 72959 pass. -/
theorem upto0032 : Upto test 72704 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 72704 to 73087 pass. -/
theorem upto0048 : Upto test 72704 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 72704 to 73215 pass. -/
theorem upto0064 : Upto test 72704 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 72704 to 73343 pass. -/
theorem upto0080 : Upto test 72704 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 72704 to 73471 pass. -/
theorem upto0096 : Upto test 72704 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 72704 to 73599 pass. -/
theorem upto0112 : Upto test 72704 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 72704 to 73727 pass. -/
theorem rows : Upto test 72704 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part071
