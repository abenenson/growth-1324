import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part106
import Growth1324.Upper.Data.Rows.Outputs.Part107

/-! Rows 147456 to 148479 of the row test, window 144 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part144` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part144
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[337,338,433,507,547,575,576,577,578,579],[144],[42,54,63,68,71,72],
    [4213,4214,4215,4216,4217,4218,4219,4220,4221,4222,4223,4224,4225,4226,4227,4228,4229,4230,4231,6146,6147,6148,
    6149,6150,6151,6152,6153,6154,6155,6156,6157,6158,6159,6160,6161,6162,6163,6164,7394,7396,7397,7398,7399,7400,
    7401,7402,7403,7404,7405,7406,7407,8009,8312,8319,8320,8321,8322,8323,8324,8325,8326,8327,8328,8329,8330,8331,
    8332,8333,8334,8335,8336,8337,8338,8339,8340,8341,8342,8343,8344,8345,8346,8347,8348,8349,8350,8351,8352,8353,
    8354,8355,8356,8357,8358,8359,8360,8361,8362,8363,8364,8365,8366],[42,63,68,72],[407,408,573,584],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 547 (.fork 433 (.fork 338 (.fork 337 (.one 337 Edges.chunk00337) (.one 338
    Edges.chunk00338)) (.one 433 Edges.chunk00433)) (.fork 507 (.one 507 Edges.chunk00507) (.one 547
    Edges.chunk00547))) (.fork 577 (.fork 576 (.fork 575 (.one 575 Edges.chunk00575) (.one 576 Edges.chunk00576))
    (.one 577 Edges.chunk00577)) (.fork 578 (.one 578 Edges.chunk00578) (.one 579 Edges.chunk00579))))
  gauge := ChunkTree.get (.one 144 Gauges.chunk00144)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.one 63 OutputStarts.chunk00063)) (.fork 71 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 71 OutputStarts.chunk00071)) (.one 72 OutputStarts.chunk00072)))
  out := ChunkTree.get (.fork 7407 (.fork 6152 (.fork 4225 (.fork 4219 (.fork 4216 (.fork 4214 (.fork 4213 (.one 4213
    Outputs.chunk04213) (.one 4214 Outputs.chunk04214)) (.fork 4215 (.one 4215 Outputs.chunk04215) (.one 4216
    Outputs.chunk04216))) (.fork 4218 (.fork 4217 (.one 4217 Outputs.chunk04217) (.one 4218 Outputs.chunk04218))
    (.one 4219 Outputs.chunk04219))) (.fork 4222 (.fork 4221 (.fork 4220 (.one 4220 Outputs.chunk04220) (.one 4221
    Outputs.chunk04221)) (.one 4222 Outputs.chunk04222)) (.fork 4224 (.fork 4223 (.one 4223 Outputs.chunk04223)
    (.one 4224 Outputs.chunk04224)) (.one 4225 Outputs.chunk04225)))) (.fork 6146 (.fork 4229 (.fork 4227 (.fork 4226
    (.one 4226 Outputs.chunk04226) (.one 4227 Outputs.chunk04227)) (.fork 4228 (.one 4228 Outputs.chunk04228)
    (.one 4229 Outputs.chunk04229))) (.fork 4231 (.fork 4230 (.one 4230 Outputs.chunk04230) (.one 4231
    Outputs.chunk04231)) (.one 6146 Outputs.chunk06146))) (.fork 6149 (.fork 6148 (.fork 6147 (.one 6147
    Outputs.chunk06147) (.one 6148 Outputs.chunk06148)) (.one 6149 Outputs.chunk06149)) (.fork 6151 (.fork 6150
    (.one 6150 Outputs.chunk06150) (.one 6151 Outputs.chunk06151)) (.one 6152 Outputs.chunk06152))))) (.fork 7394
    (.fork 6159 (.fork 6156 (.fork 6154 (.fork 6153 (.one 6153 Outputs.chunk06153) (.one 6154 Outputs.chunk06154))
    (.fork 6155 (.one 6155 Outputs.chunk06155) (.one 6156 Outputs.chunk06156))) (.fork 6158 (.fork 6157 (.one 6157
    Outputs.chunk06157) (.one 6158 Outputs.chunk06158)) (.one 6159 Outputs.chunk06159))) (.fork 6162 (.fork 6161
    (.fork 6160 (.one 6160 Outputs.chunk06160) (.one 6161 Outputs.chunk06161)) (.one 6162 Outputs.chunk06162))
    (.fork 6164 (.fork 6163 (.one 6163 Outputs.chunk06163) (.one 6164 Outputs.chunk06164)) (.one 7394
    Outputs.chunk07394)))) (.fork 7401 (.fork 7398 (.fork 7397 (.fork 7396 (.one 7396 Outputs.chunk07396) (.one 7397
    Outputs.chunk07397)) (.one 7398 Outputs.chunk07398)) (.fork 7400 (.fork 7399 (.one 7399 Outputs.chunk07399)
    (.one 7400 Outputs.chunk07400)) (.one 7401 Outputs.chunk07401))) (.fork 7404 (.fork 7403 (.fork 7402 (.one 7402
    Outputs.chunk07402) (.one 7403 Outputs.chunk07403)) (.one 7404 Outputs.chunk07404)) (.fork 7406 (.fork 7405
    (.one 7405 Outputs.chunk07405) (.one 7406 Outputs.chunk07406)) (.one 7407 Outputs.chunk07407)))))) (.fork 8341
    (.fork 8329 (.fork 8323 (.fork 8320 (.fork 8312 (.fork 8009 (.one 8009 Outputs.chunk08009) (.one 8312
    Outputs.chunk08312)) (.fork 8319 (.one 8319 Outputs.chunk08319) (.one 8320 Outputs.chunk08320))) (.fork 8322
    (.fork 8321 (.one 8321 Outputs.chunk08321) (.one 8322 Outputs.chunk08322)) (.one 8323 Outputs.chunk08323)))
    (.fork 8326 (.fork 8325 (.fork 8324 (.one 8324 Outputs.chunk08324) (.one 8325 Outputs.chunk08325)) (.one 8326
    Outputs.chunk08326)) (.fork 8328 (.fork 8327 (.one 8327 Outputs.chunk08327) (.one 8328 Outputs.chunk08328))
    (.one 8329 Outputs.chunk08329)))) (.fork 8335 (.fork 8332 (.fork 8331 (.fork 8330 (.one 8330 Outputs.chunk08330)
    (.one 8331 Outputs.chunk08331)) (.one 8332 Outputs.chunk08332)) (.fork 8334 (.fork 8333 (.one 8333
    Outputs.chunk08333) (.one 8334 Outputs.chunk08334)) (.one 8335 Outputs.chunk08335))) (.fork 8338 (.fork 8337
    (.fork 8336 (.one 8336 Outputs.chunk08336) (.one 8337 Outputs.chunk08337)) (.one 8338 Outputs.chunk08338))
    (.fork 8340 (.fork 8339 (.one 8339 Outputs.chunk08339) (.one 8340 Outputs.chunk08340)) (.one 8341
    Outputs.chunk08341))))) (.fork 8354 (.fork 8348 (.fork 8345 (.fork 8343 (.fork 8342 (.one 8342
    Outputs.chunk08342) (.one 8343 Outputs.chunk08343)) (.fork 8344 (.one 8344 Outputs.chunk08344) (.one 8345
    Outputs.chunk08345))) (.fork 8347 (.fork 8346 (.one 8346 Outputs.chunk08346) (.one 8347 Outputs.chunk08347))
    (.one 8348 Outputs.chunk08348))) (.fork 8351 (.fork 8350 (.fork 8349 (.one 8349 Outputs.chunk08349) (.one 8350
    Outputs.chunk08350)) (.one 8351 Outputs.chunk08351)) (.fork 8353 (.fork 8352 (.one 8352 Outputs.chunk08352)
    (.one 8353 Outputs.chunk08353)) (.one 8354 Outputs.chunk08354)))) (.fork 8360 (.fork 8357 (.fork 8356 (.fork 8355
    (.one 8355 Outputs.chunk08355) (.one 8356 Outputs.chunk08356)) (.one 8357 Outputs.chunk08357)) (.fork 8359
    (.fork 8358 (.one 8358 Outputs.chunk08358) (.one 8359 Outputs.chunk08359)) (.one 8360 Outputs.chunk08360)))
    (.fork 8363 (.fork 8362 (.fork 8361 (.one 8361 Outputs.chunk08361) (.one 8362 Outputs.chunk08362)) (.one 8363
    Outputs.chunk08363)) (.fork 8365 (.fork 8364 (.one 8364 Outputs.chunk08364) (.one 8365 Outputs.chunk08365))
    (.one 8366 Outputs.chunk08366)))))))
  cstart := ChunkTree.get (.fork 63 (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 63 CopyStarts.chunk00063))
    (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 72 CopyStarts.chunk00072)))
  copy := ChunkTree.get (.fork 408 (.fork 407 (.one 407 Copies.chunk00407) (.one 408 Copies.chunk00408)) (.fork 573
    (.one 573 Copies.chunk00573) (.one 584 Copies.chunk00584)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 147456 to 147463. -/
theorem rows000 : run test 147456 8 = true := by decide +kernel
/-- Rows 147464 to 147471. -/
theorem rows001 : run test 147464 8 = true := by decide +kernel
/-- Rows 147472 to 147479. -/
theorem rows002 : run test 147472 8 = true := by decide +kernel
/-- Rows 147480 to 147487. -/
theorem rows003 : run test 147480 8 = true := by decide +kernel
/-- Rows 147488 to 147495. -/
theorem rows004 : run test 147488 8 = true := by decide +kernel
/-- Rows 147496 to 147503. -/
theorem rows005 : run test 147496 8 = true := by decide +kernel
/-- Rows 147504 to 147511. -/
theorem rows006 : run test 147504 8 = true := by decide +kernel
/-- Rows 147512 to 147519. -/
theorem rows007 : run test 147512 8 = true := by decide +kernel
/-- Rows 147520 to 147527. -/
theorem rows008 : run test 147520 8 = true := by decide +kernel
/-- Rows 147528 to 147535. -/
theorem rows009 : run test 147528 8 = true := by decide +kernel
/-- Rows 147536 to 147543. -/
theorem rows010 : run test 147536 8 = true := by decide +kernel
/-- Rows 147544 to 147551. -/
theorem rows011 : run test 147544 8 = true := by decide +kernel
/-- Rows 147552 to 147559. -/
theorem rows012 : run test 147552 8 = true := by decide +kernel
/-- Rows 147560 to 147567. -/
theorem rows013 : run test 147560 8 = true := by decide +kernel
/-- Rows 147568 to 147575. -/
theorem rows014 : run test 147568 8 = true := by decide +kernel
/-- Rows 147576 to 147583. -/
theorem rows015 : run test 147576 8 = true := by decide +kernel
/-- Rows 147584 to 147591. -/
theorem rows016 : run test 147584 8 = true := by decide +kernel
/-- Rows 147592 to 147599. -/
theorem rows017 : run test 147592 8 = true := by decide +kernel
/-- Rows 147600 to 147607. -/
theorem rows018 : run test 147600 8 = true := by decide +kernel
/-- Rows 147608 to 147615. -/
theorem rows019 : run test 147608 8 = true := by decide +kernel
/-- Rows 147616 to 147623. -/
theorem rows020 : run test 147616 8 = true := by decide +kernel
/-- Rows 147624 to 147631. -/
theorem rows021 : run test 147624 8 = true := by decide +kernel
/-- Rows 147632 to 147639. -/
theorem rows022 : run test 147632 8 = true := by decide +kernel
/-- Rows 147640 to 147647. -/
theorem rows023 : run test 147640 8 = true := by decide +kernel
/-- Rows 147648 to 147655. -/
theorem rows024 : run test 147648 8 = true := by decide +kernel
/-- Rows 147656 to 147663. -/
theorem rows025 : run test 147656 8 = true := by decide +kernel
/-- Rows 147664 to 147671. -/
theorem rows026 : run test 147664 8 = true := by decide +kernel
/-- Rows 147672 to 147679. -/
theorem rows027 : run test 147672 8 = true := by decide +kernel
/-- Rows 147680 to 147687. -/
theorem rows028 : run test 147680 8 = true := by decide +kernel
/-- Rows 147688 to 147695. -/
theorem rows029 : run test 147688 8 = true := by decide +kernel
/-- Rows 147696 to 147703. -/
theorem rows030 : run test 147696 8 = true := by decide +kernel
/-- Rows 147704 to 147711. -/
theorem rows031 : run test 147704 8 = true := by decide +kernel
/-- Rows 147712 to 147719. -/
theorem rows032 : run test 147712 8 = true := by decide +kernel
/-- Rows 147720 to 147727. -/
theorem rows033 : run test 147720 8 = true := by decide +kernel
/-- Rows 147728 to 147735. -/
theorem rows034 : run test 147728 8 = true := by decide +kernel
/-- Rows 147736 to 147743. -/
theorem rows035 : run test 147736 8 = true := by decide +kernel
/-- Rows 147744 to 147751. -/
theorem rows036 : run test 147744 8 = true := by decide +kernel
/-- Rows 147752 to 147759. -/
theorem rows037 : run test 147752 8 = true := by decide +kernel
/-- Rows 147760 to 147767. -/
theorem rows038 : run test 147760 8 = true := by decide +kernel
/-- Rows 147768 to 147775. -/
theorem rows039 : run test 147768 8 = true := by decide +kernel
/-- Rows 147776 to 147783. -/
theorem rows040 : run test 147776 8 = true := by decide +kernel
/-- Rows 147784 to 147791. -/
theorem rows041 : run test 147784 8 = true := by decide +kernel
/-- Rows 147792 to 147799. -/
theorem rows042 : run test 147792 8 = true := by decide +kernel
/-- Rows 147800 to 147807. -/
theorem rows043 : run test 147800 8 = true := by decide +kernel
/-- Rows 147808 to 147815. -/
theorem rows044 : run test 147808 8 = true := by decide +kernel
/-- Rows 147816 to 147823. -/
theorem rows045 : run test 147816 8 = true := by decide +kernel
/-- Rows 147824 to 147831. -/
theorem rows046 : run test 147824 8 = true := by decide +kernel
/-- Rows 147832 to 147839. -/
theorem rows047 : run test 147832 8 = true := by decide +kernel
/-- Rows 147840 to 147847. -/
theorem rows048 : run test 147840 8 = true := by decide +kernel
/-- Rows 147848 to 147855. -/
theorem rows049 : run test 147848 8 = true := by decide +kernel
/-- Rows 147856 to 147863. -/
theorem rows050 : run test 147856 8 = true := by decide +kernel
/-- Rows 147864 to 147871. -/
theorem rows051 : run test 147864 8 = true := by decide +kernel
/-- Rows 147872 to 147879. -/
theorem rows052 : run test 147872 8 = true := by decide +kernel
/-- Rows 147880 to 147887. -/
theorem rows053 : run test 147880 8 = true := by decide +kernel
/-- Rows 147888 to 147895. -/
theorem rows054 : run test 147888 8 = true := by decide +kernel
/-- Rows 147896 to 147903. -/
theorem rows055 : run test 147896 8 = true := by decide +kernel
/-- Rows 147904 to 147911. -/
theorem rows056 : run test 147904 8 = true := by decide +kernel
/-- Rows 147912 to 147919. -/
theorem rows057 : run test 147912 8 = true := by decide +kernel
/-- Rows 147920 to 147927. -/
theorem rows058 : run test 147920 8 = true := by decide +kernel
/-- Rows 147928 to 147935. -/
theorem rows059 : run test 147928 8 = true := by decide +kernel
/-- Rows 147936 to 147943. -/
theorem rows060 : run test 147936 8 = true := by decide +kernel
/-- Rows 147944 to 147951. -/
theorem rows061 : run test 147944 8 = true := by decide +kernel
/-- Rows 147952 to 147959. -/
theorem rows062 : run test 147952 8 = true := by decide +kernel
/-- Rows 147960 to 147967. -/
theorem rows063 : run test 147960 8 = true := by decide +kernel
/-- Rows 147968 to 147975. -/
theorem rows064 : run test 147968 8 = true := by decide +kernel
/-- Rows 147976 to 147983. -/
theorem rows065 : run test 147976 8 = true := by decide +kernel
/-- Rows 147984 to 147991. -/
theorem rows066 : run test 147984 8 = true := by decide +kernel
/-- Rows 147992 to 147999. -/
theorem rows067 : run test 147992 8 = true := by decide +kernel
/-- Rows 148000 to 148007. -/
theorem rows068 : run test 148000 8 = true := by decide +kernel
/-- Rows 148008 to 148015. -/
theorem rows069 : run test 148008 8 = true := by decide +kernel
/-- Rows 148016 to 148023. -/
theorem rows070 : run test 148016 8 = true := by decide +kernel
/-- Rows 148024 to 148031. -/
theorem rows071 : run test 148024 8 = true := by decide +kernel
/-- Rows 148032 to 148039. -/
theorem rows072 : run test 148032 8 = true := by decide +kernel
/-- Rows 148040 to 148047. -/
theorem rows073 : run test 148040 8 = true := by decide +kernel
/-- Rows 148048 to 148055. -/
theorem rows074 : run test 148048 8 = true := by decide +kernel
/-- Rows 148056 to 148063. -/
theorem rows075 : run test 148056 8 = true := by decide +kernel
/-- Rows 148064 to 148071. -/
theorem rows076 : run test 148064 8 = true := by decide +kernel
/-- Rows 148072 to 148079. -/
theorem rows077 : run test 148072 8 = true := by decide +kernel
/-- Rows 148080 to 148087. -/
theorem rows078 : run test 148080 8 = true := by decide +kernel
/-- Rows 148088 to 148095. -/
theorem rows079 : run test 148088 8 = true := by decide +kernel
/-- Rows 148096 to 148103. -/
theorem rows080 : run test 148096 8 = true := by decide +kernel
/-- Rows 148104 to 148111. -/
theorem rows081 : run test 148104 8 = true := by decide +kernel
/-- Rows 148112 to 148119. -/
theorem rows082 : run test 148112 8 = true := by decide +kernel
/-- Rows 148120 to 148127. -/
theorem rows083 : run test 148120 8 = true := by decide +kernel
/-- Rows 148128 to 148135. -/
theorem rows084 : run test 148128 8 = true := by decide +kernel
/-- Rows 148136 to 148143. -/
theorem rows085 : run test 148136 8 = true := by decide +kernel
/-- Rows 148144 to 148151. -/
theorem rows086 : run test 148144 8 = true := by decide +kernel
/-- Rows 148152 to 148159. -/
theorem rows087 : run test 148152 8 = true := by decide +kernel
/-- Rows 148160 to 148167. -/
theorem rows088 : run test 148160 8 = true := by decide +kernel
/-- Rows 148168 to 148175. -/
theorem rows089 : run test 148168 8 = true := by decide +kernel
/-- Rows 148176 to 148183. -/
theorem rows090 : run test 148176 8 = true := by decide +kernel
/-- Rows 148184 to 148191. -/
theorem rows091 : run test 148184 8 = true := by decide +kernel
/-- Rows 148192 to 148199. -/
theorem rows092 : run test 148192 8 = true := by decide +kernel
/-- Rows 148200 to 148207. -/
theorem rows093 : run test 148200 8 = true := by decide +kernel
/-- Rows 148208 to 148215. -/
theorem rows094 : run test 148208 8 = true := by decide +kernel
/-- Rows 148216 to 148223. -/
theorem rows095 : run test 148216 8 = true := by decide +kernel
/-- Rows 148224 to 148231. -/
theorem rows096 : run test 148224 8 = true := by decide +kernel
/-- Rows 148232 to 148239. -/
theorem rows097 : run test 148232 8 = true := by decide +kernel
/-- Rows 148240 to 148247. -/
theorem rows098 : run test 148240 8 = true := by decide +kernel
/-- Rows 148248 to 148255. -/
theorem rows099 : run test 148248 8 = true := by decide +kernel
/-- Rows 148256 to 148263. -/
theorem rows100 : run test 148256 8 = true := by decide +kernel
/-- Rows 148264 to 148271. -/
theorem rows101 : run test 148264 8 = true := by decide +kernel
/-- Rows 148272 to 148279. -/
theorem rows102 : run test 148272 8 = true := by decide +kernel
/-- Rows 148280 to 148287. -/
theorem rows103 : run test 148280 8 = true := by decide +kernel
/-- Rows 148288 to 148295. -/
theorem rows104 : run test 148288 8 = true := by decide +kernel
/-- Rows 148296 to 148303. -/
theorem rows105 : run test 148296 8 = true := by decide +kernel
/-- Rows 148304 to 148311. -/
theorem rows106 : run test 148304 8 = true := by decide +kernel
/-- Rows 148312 to 148319. -/
theorem rows107 : run test 148312 8 = true := by decide +kernel
/-- Rows 148320 to 148327. -/
theorem rows108 : run test 148320 8 = true := by decide +kernel
/-- Rows 148328 to 148335. -/
theorem rows109 : run test 148328 8 = true := by decide +kernel
/-- Rows 148336 to 148343. -/
theorem rows110 : run test 148336 8 = true := by decide +kernel
/-- Rows 148344 to 148351. -/
theorem rows111 : run test 148344 8 = true := by decide +kernel
/-- Rows 148352 to 148359. -/
theorem rows112 : run test 148352 8 = true := by decide +kernel
/-- Rows 148360 to 148367. -/
theorem rows113 : run test 148360 8 = true := by decide +kernel
/-- Rows 148368 to 148375. -/
theorem rows114 : run test 148368 8 = true := by decide +kernel
/-- Rows 148376 to 148383. -/
theorem rows115 : run test 148376 8 = true := by decide +kernel
/-- Rows 148384 to 148391. -/
theorem rows116 : run test 148384 8 = true := by decide +kernel
/-- Rows 148392 to 148399. -/
theorem rows117 : run test 148392 8 = true := by decide +kernel
/-- Rows 148400 to 148407. -/
theorem rows118 : run test 148400 8 = true := by decide +kernel
/-- Rows 148408 to 148415. -/
theorem rows119 : run test 148408 8 = true := by decide +kernel
/-- Rows 148416 to 148423. -/
theorem rows120 : run test 148416 8 = true := by decide +kernel
/-- Rows 148424 to 148431. -/
theorem rows121 : run test 148424 8 = true := by decide +kernel
/-- Rows 148432 to 148439. -/
theorem rows122 : run test 148432 8 = true := by decide +kernel
/-- Rows 148440 to 148447. -/
theorem rows123 : run test 148440 8 = true := by decide +kernel
/-- Rows 148448 to 148455. -/
theorem rows124 : run test 148448 8 = true := by decide +kernel
/-- Rows 148456 to 148463. -/
theorem rows125 : run test 148456 8 = true := by decide +kernel
/-- Rows 148464 to 148471. -/
theorem rows126 : run test 148464 8 = true := by decide +kernel
/-- Rows 148472 to 148479. -/
theorem rows127 : run test 148472 8 = true := by decide +kernel

/-- Rows 147456 to 147583 pass. -/
theorem upto0016 : Upto test 147456 128 :=
  Upto.nil (p := test) (a := 147456) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 147456 to 147711 pass. -/
theorem upto0032 : Upto test 147456 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 147456 to 147839 pass. -/
theorem upto0048 : Upto test 147456 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 147456 to 147967 pass. -/
theorem upto0064 : Upto test 147456 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 147456 to 148095 pass. -/
theorem upto0080 : Upto test 147456 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 147456 to 148223 pass. -/
theorem upto0096 : Upto test 147456 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 147456 to 148351 pass. -/
theorem upto0112 : Upto test 147456 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 147456 to 148479 pass. -/
theorem rows : Upto test 147456 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part144
