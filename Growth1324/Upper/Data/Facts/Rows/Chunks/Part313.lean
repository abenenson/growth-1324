import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part061
import Growth1324.Upper.Data.Rows.Outputs.Part062
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part185

/-! Rows 320512 to 321535 of the row test, window 313 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part313` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part313
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[359,360,361,362,363,365,367,381,384,402,1106,1107,1108,1112,1251,
    1252,1253,1254,1255],[313],[44,45,47,48,50,138,139,156,157],[4801,4802,4803,4806,4809,4810,4811,4812,4813,4815,
    4818,4819,4820,4821,4822,4827,4828,4829,4830,4883,4886,4887,4888,4889,4890,4893,4896,4897,4898,4899,4900,4902,
    4906,4907,4908,4909,4914,4915,4916,4917,4918,4971,4975,4976,4977,4978,4983,4984,4985,4986,5041,5042,5192,5193,
    5194,5252,5256,5257,5258,5259,5262,5266,5267,5268,5269,5443,5444,5447,5448,5451,5452,13383,13384,13385,13386,
    13387,13389,13390,13391,13392,13393,13395,13396,13397,13398,13399,13400,13401,13403,13404,13405,13427,13428,13429,
    13430,14474,14475,14476,14477,14478,14479,14480,14481,14482,14483,14484,14485,14486,14487,14488,14489,14490,14491,
    14492,14493,14494,14495,14496,14497,14498,14499,14500],[44,45,47,48,50,138,139,156,157],[421,422,423,424,425,426,
    427,428,429,430,431,432,433,434,435,445,446,447,448,450,910,911,912,914],[69],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 402 (.fork 363 (.fork 361 (.fork 360 (.fork 359 (.one 359 Edges.chunk00359) (.one 360
    Edges.chunk00360)) (.one 361 Edges.chunk00361)) (.fork 362 (.one 362 Edges.chunk00362) (.one 363
    Edges.chunk00363))) (.fork 381 (.fork 367 (.fork 365 (.one 365 Edges.chunk00365) (.one 367 Edges.chunk00367))
    (.one 381 Edges.chunk00381)) (.fork 384 (.one 384 Edges.chunk00384) (.one 402 Edges.chunk00402)))) (.fork 1251
    (.fork 1108 (.fork 1107 (.fork 1106 (.one 1106 Edges.chunk01106) (.one 1107 Edges.chunk01107)) (.one 1108
    Edges.chunk01108)) (.fork 1112 (.one 1112 Edges.chunk01112) (.one 1251 Edges.chunk01251))) (.fork 1253
    (.fork 1252 (.one 1252 Edges.chunk01252) (.one 1253 Edges.chunk01253)) (.fork 1254 (.one 1254 Edges.chunk01254)
    (.one 1255 Edges.chunk01255)))))
  gauge := ChunkTree.get (.one 313 Gauges.chunk00313)
  start := ChunkTree.get (.fork 50 (.fork 47 (.fork 45 (.fork 44 (.one 44 OutputStarts.chunk00044) (.one 45
    OutputStarts.chunk00045)) (.one 47 OutputStarts.chunk00047)) (.fork 48 (.one 48 OutputStarts.chunk00048) (.one 50
    OutputStarts.chunk00050))) (.fork 139 (.fork 138 (.one 138 OutputStarts.chunk00138) (.one 139
    OutputStarts.chunk00139)) (.fork 156 (.one 156 OutputStarts.chunk00156) (.one 157 OutputStarts.chunk00157))))
  out := ChunkTree.get (.fork 5262 (.fork 4900 (.fork 4827 (.fork 4812 (.fork 4806 (.fork 4802 (.fork 4801 (.one 4801
    Outputs.chunk04801) (.one 4802 Outputs.chunk04802)) (.fork 4803 (.one 4803 Outputs.chunk04803) (.one 4806
    Outputs.chunk04806))) (.fork 4810 (.fork 4809 (.one 4809 Outputs.chunk04809) (.one 4810 Outputs.chunk04810))
    (.fork 4811 (.one 4811 Outputs.chunk04811) (.one 4812 Outputs.chunk04812)))) (.fork 4819 (.fork 4815 (.fork 4813
    (.one 4813 Outputs.chunk04813) (.one 4815 Outputs.chunk04815)) (.fork 4818 (.one 4818 Outputs.chunk04818)
    (.one 4819 Outputs.chunk04819))) (.fork 4821 (.fork 4820 (.one 4820 Outputs.chunk04820) (.one 4821
    Outputs.chunk04821)) (.fork 4822 (.one 4822 Outputs.chunk04822) (.one 4827 Outputs.chunk04827))))) (.fork 4889
    (.fork 4883 (.fork 4829 (.fork 4828 (.one 4828 Outputs.chunk04828) (.one 4829 Outputs.chunk04829)) (.fork 4830
    (.one 4830 Outputs.chunk04830) (.one 4883 Outputs.chunk04883))) (.fork 4887 (.fork 4886 (.one 4886
    Outputs.chunk04886) (.one 4887 Outputs.chunk04887)) (.fork 4888 (.one 4888 Outputs.chunk04888) (.one 4889
    Outputs.chunk04889)))) (.fork 4897 (.fork 4893 (.fork 4890 (.one 4890 Outputs.chunk04890) (.one 4893
    Outputs.chunk04893)) (.fork 4896 (.one 4896 Outputs.chunk04896) (.one 4897 Outputs.chunk04897))) (.fork 4899
    (.fork 4898 (.one 4898 Outputs.chunk04898) (.one 4899 Outputs.chunk04899)) (.one 4900 Outputs.chunk04900)))))
    (.fork 4978 (.fork 4916 (.fork 4908 (.fork 4906 (.fork 4902 (.one 4902 Outputs.chunk04902) (.one 4906
    Outputs.chunk04906)) (.fork 4907 (.one 4907 Outputs.chunk04907) (.one 4908 Outputs.chunk04908))) (.fork 4914
    (.fork 4909 (.one 4909 Outputs.chunk04909) (.one 4914 Outputs.chunk04914)) (.fork 4915 (.one 4915
    Outputs.chunk04915) (.one 4916 Outputs.chunk04916)))) (.fork 4975 (.fork 4918 (.fork 4917 (.one 4917
    Outputs.chunk04917) (.one 4918 Outputs.chunk04918)) (.fork 4971 (.one 4971 Outputs.chunk04971) (.one 4975
    Outputs.chunk04975))) (.fork 4977 (.fork 4976 (.one 4976 Outputs.chunk04976) (.one 4977 Outputs.chunk04977))
    (.one 4978 Outputs.chunk04978)))) (.fork 5193 (.fork 4986 (.fork 4984 (.fork 4983 (.one 4983 Outputs.chunk04983)
    (.one 4984 Outputs.chunk04984)) (.fork 4985 (.one 4985 Outputs.chunk04985) (.one 4986 Outputs.chunk04986)))
    (.fork 5042 (.fork 5041 (.one 5041 Outputs.chunk05041) (.one 5042 Outputs.chunk05042)) (.fork 5192 (.one 5192
    Outputs.chunk05192) (.one 5193 Outputs.chunk05193)))) (.fork 5257 (.fork 5252 (.fork 5194 (.one 5194
    Outputs.chunk05194) (.one 5252 Outputs.chunk05252)) (.fork 5256 (.one 5256 Outputs.chunk05256) (.one 5257
    Outputs.chunk05257))) (.fork 5259 (.fork 5258 (.one 5258 Outputs.chunk05258) (.one 5259 Outputs.chunk05259))
    (.one 5262 Outputs.chunk05262)))))) (.fork 13427 (.fork 13389 (.fork 5448 (.fork 5269 (.fork 5267 (.fork 5266
    (.one 5266 Outputs.chunk05266) (.one 5267 Outputs.chunk05267)) (.fork 5268 (.one 5268 Outputs.chunk05268)
    (.one 5269 Outputs.chunk05269))) (.fork 5444 (.fork 5443 (.one 5443 Outputs.chunk05443) (.one 5444
    Outputs.chunk05444)) (.fork 5447 (.one 5447 Outputs.chunk05447) (.one 5448 Outputs.chunk05448)))) (.fork 13384
    (.fork 5452 (.fork 5451 (.one 5451 Outputs.chunk05451) (.one 5452 Outputs.chunk05452)) (.fork 13383 (.one 13383
    Outputs.chunk13383) (.one 13384 Outputs.chunk13384))) (.fork 13386 (.fork 13385 (.one 13385 Outputs.chunk13385)
    (.one 13386 Outputs.chunk13386)) (.fork 13387 (.one 13387 Outputs.chunk13387) (.one 13389 Outputs.chunk13389)))))
    (.fork 13398 (.fork 13393 (.fork 13391 (.fork 13390 (.one 13390 Outputs.chunk13390) (.one 13391
    Outputs.chunk13391)) (.fork 13392 (.one 13392 Outputs.chunk13392) (.one 13393 Outputs.chunk13393))) (.fork 13396
    (.fork 13395 (.one 13395 Outputs.chunk13395) (.one 13396 Outputs.chunk13396)) (.fork 13397 (.one 13397
    Outputs.chunk13397) (.one 13398 Outputs.chunk13398)))) (.fork 13403 (.fork 13400 (.fork 13399 (.one 13399
    Outputs.chunk13399) (.one 13400 Outputs.chunk13400)) (.fork 13401 (.one 13401 Outputs.chunk13401) (.one 13403
    Outputs.chunk13403))) (.fork 13405 (.fork 13404 (.one 13404 Outputs.chunk13404) (.one 13405 Outputs.chunk13405))
    (.one 13427 Outputs.chunk13427))))) (.fork 14485 (.fork 14478 (.fork 14474 (.fork 13429 (.fork 13428 (.one 13428
    Outputs.chunk13428) (.one 13429 Outputs.chunk13429)) (.fork 13430 (.one 13430 Outputs.chunk13430) (.one 14474
    Outputs.chunk14474))) (.fork 14476 (.fork 14475 (.one 14475 Outputs.chunk14475) (.one 14476 Outputs.chunk14476))
    (.fork 14477 (.one 14477 Outputs.chunk14477) (.one 14478 Outputs.chunk14478)))) (.fork 14482 (.fork 14480
    (.fork 14479 (.one 14479 Outputs.chunk14479) (.one 14480 Outputs.chunk14480)) (.fork 14481 (.one 14481
    Outputs.chunk14481) (.one 14482 Outputs.chunk14482))) (.fork 14484 (.fork 14483 (.one 14483 Outputs.chunk14483)
    (.one 14484 Outputs.chunk14484)) (.one 14485 Outputs.chunk14485)))) (.fork 14493 (.fork 14489 (.fork 14487
    (.fork 14486 (.one 14486 Outputs.chunk14486) (.one 14487 Outputs.chunk14487)) (.fork 14488 (.one 14488
    Outputs.chunk14488) (.one 14489 Outputs.chunk14489))) (.fork 14491 (.fork 14490 (.one 14490 Outputs.chunk14490)
    (.one 14491 Outputs.chunk14491)) (.fork 14492 (.one 14492 Outputs.chunk14492) (.one 14493 Outputs.chunk14493))))
    (.fork 14497 (.fork 14495 (.fork 14494 (.one 14494 Outputs.chunk14494) (.one 14495 Outputs.chunk14495))
    (.fork 14496 (.one 14496 Outputs.chunk14496) (.one 14497 Outputs.chunk14497))) (.fork 14499 (.fork 14498
    (.one 14498 Outputs.chunk14498) (.one 14499 Outputs.chunk14499)) (.one 14500 Outputs.chunk14500)))))))
  cstart := ChunkTree.get (.fork 50 (.fork 47 (.fork 45 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 45
    CopyStarts.chunk00045)) (.one 47 CopyStarts.chunk00047)) (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 50
    CopyStarts.chunk00050))) (.fork 139 (.fork 138 (.one 138 CopyStarts.chunk00138) (.one 139 CopyStarts.chunk00139))
    (.fork 156 (.one 156 CopyStarts.chunk00156) (.one 157 CopyStarts.chunk00157))))
  copy := ChunkTree.get (.fork 432 (.fork 426 (.fork 423 (.fork 422 (.fork 421 (.one 421 Copies.chunk00421) (.one 422
    Copies.chunk00422)) (.one 423 Copies.chunk00423)) (.fork 425 (.fork 424 (.one 424 Copies.chunk00424) (.one 425
    Copies.chunk00425)) (.one 426 Copies.chunk00426))) (.fork 429 (.fork 428 (.fork 427 (.one 427 Copies.chunk00427)
    (.one 428 Copies.chunk00428)) (.one 429 Copies.chunk00429)) (.fork 431 (.fork 430 (.one 430 Copies.chunk00430)
    (.one 431 Copies.chunk00431)) (.one 432 Copies.chunk00432)))) (.fork 447 (.fork 435 (.fork 434 (.fork 433
    (.one 433 Copies.chunk00433) (.one 434 Copies.chunk00434)) (.one 435 Copies.chunk00435)) (.fork 446 (.fork 445
    (.one 445 Copies.chunk00445) (.one 446 Copies.chunk00446)) (.one 447 Copies.chunk00447))) (.fork 910 (.fork 450
    (.fork 448 (.one 448 Copies.chunk00448) (.one 450 Copies.chunk00450)) (.one 910 Copies.chunk00910)) (.fork 912
    (.fork 911 (.one 911 Copies.chunk00911) (.one 912 Copies.chunk00912)) (.one 914 Copies.chunk00914)))))
  label := ChunkTree.get (.one 69 Labels.chunk00069)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 320512 to 320519. -/
theorem rows000 : run test 320512 8 = true := by decide +kernel
/-- Rows 320520 to 320527. -/
theorem rows001 : run test 320520 8 = true := by decide +kernel
/-- Rows 320528 to 320535. -/
theorem rows002 : run test 320528 8 = true := by decide +kernel
/-- Rows 320536 to 320543. -/
theorem rows003 : run test 320536 8 = true := by decide +kernel
/-- Rows 320544 to 320551. -/
theorem rows004 : run test 320544 8 = true := by decide +kernel
/-- Rows 320552 to 320559. -/
theorem rows005 : run test 320552 8 = true := by decide +kernel
/-- Rows 320560 to 320567. -/
theorem rows006 : run test 320560 8 = true := by decide +kernel
/-- Rows 320568 to 320575. -/
theorem rows007 : run test 320568 8 = true := by decide +kernel
/-- Rows 320576 to 320583. -/
theorem rows008 : run test 320576 8 = true := by decide +kernel
/-- Rows 320584 to 320591. -/
theorem rows009 : run test 320584 8 = true := by decide +kernel
/-- Rows 320592 to 320599. -/
theorem rows010 : run test 320592 8 = true := by decide +kernel
/-- Rows 320600 to 320607. -/
theorem rows011 : run test 320600 8 = true := by decide +kernel
/-- Rows 320608 to 320615. -/
theorem rows012 : run test 320608 8 = true := by decide +kernel
/-- Rows 320616 to 320623. -/
theorem rows013 : run test 320616 8 = true := by decide +kernel
/-- Rows 320624 to 320631. -/
theorem rows014 : run test 320624 8 = true := by decide +kernel
/-- Rows 320632 to 320639. -/
theorem rows015 : run test 320632 8 = true := by decide +kernel
/-- Rows 320640 to 320647. -/
theorem rows016 : run test 320640 8 = true := by decide +kernel
/-- Rows 320648 to 320655. -/
theorem rows017 : run test 320648 8 = true := by decide +kernel
/-- Rows 320656 to 320663. -/
theorem rows018 : run test 320656 8 = true := by decide +kernel
/-- Rows 320664 to 320671. -/
theorem rows019 : run test 320664 8 = true := by decide +kernel
/-- Rows 320672 to 320679. -/
theorem rows020 : run test 320672 8 = true := by decide +kernel
/-- Rows 320680 to 320687. -/
theorem rows021 : run test 320680 8 = true := by decide +kernel
/-- Rows 320688 to 320695. -/
theorem rows022 : run test 320688 8 = true := by decide +kernel
/-- Rows 320696 to 320703. -/
theorem rows023 : run test 320696 8 = true := by decide +kernel
/-- Rows 320704 to 320711. -/
theorem rows024 : run test 320704 8 = true := by decide +kernel
/-- Rows 320712 to 320719. -/
theorem rows025 : run test 320712 8 = true := by decide +kernel
/-- Rows 320720 to 320727. -/
theorem rows026 : run test 320720 8 = true := by decide +kernel
/-- Rows 320728 to 320735. -/
theorem rows027 : run test 320728 8 = true := by decide +kernel
/-- Rows 320736 to 320743. -/
theorem rows028 : run test 320736 8 = true := by decide +kernel
/-- Rows 320744 to 320751. -/
theorem rows029 : run test 320744 8 = true := by decide +kernel
/-- Rows 320752 to 320759. -/
theorem rows030 : run test 320752 8 = true := by decide +kernel
/-- Rows 320760 to 320767. -/
theorem rows031 : run test 320760 8 = true := by decide +kernel
/-- Rows 320768 to 320775. -/
theorem rows032 : run test 320768 8 = true := by decide +kernel
/-- Rows 320776 to 320783. -/
theorem rows033 : run test 320776 8 = true := by decide +kernel
/-- Rows 320784 to 320791. -/
theorem rows034 : run test 320784 8 = true := by decide +kernel
/-- Rows 320792 to 320799. -/
theorem rows035 : run test 320792 8 = true := by decide +kernel
/-- Rows 320800 to 320807. -/
theorem rows036 : run test 320800 8 = true := by decide +kernel
/-- Rows 320808 to 320815. -/
theorem rows037 : run test 320808 8 = true := by decide +kernel
/-- Rows 320816 to 320823. -/
theorem rows038 : run test 320816 8 = true := by decide +kernel
/-- Rows 320824 to 320831. -/
theorem rows039 : run test 320824 8 = true := by decide +kernel
/-- Rows 320832 to 320839. -/
theorem rows040 : run test 320832 8 = true := by decide +kernel
/-- Rows 320840 to 320847. -/
theorem rows041 : run test 320840 8 = true := by decide +kernel
/-- Rows 320848 to 320855. -/
theorem rows042 : run test 320848 8 = true := by decide +kernel
/-- Rows 320856 to 320863. -/
theorem rows043 : run test 320856 8 = true := by decide +kernel
/-- Rows 320864 to 320871. -/
theorem rows044 : run test 320864 8 = true := by decide +kernel
/-- Rows 320872 to 320879. -/
theorem rows045 : run test 320872 8 = true := by decide +kernel
/-- Rows 320880 to 320887. -/
theorem rows046 : run test 320880 8 = true := by decide +kernel
/-- Rows 320888 to 320895. -/
theorem rows047 : run test 320888 8 = true := by decide +kernel
/-- Rows 320896 to 320903. -/
theorem rows048 : run test 320896 8 = true := by decide +kernel
/-- Rows 320904 to 320911. -/
theorem rows049 : run test 320904 8 = true := by decide +kernel
/-- Rows 320912 to 320919. -/
theorem rows050 : run test 320912 8 = true := by decide +kernel
/-- Rows 320920 to 320927. -/
theorem rows051 : run test 320920 8 = true := by decide +kernel
/-- Rows 320928 to 320935. -/
theorem rows052 : run test 320928 8 = true := by decide +kernel
/-- Rows 320936 to 320943. -/
theorem rows053 : run test 320936 8 = true := by decide +kernel
/-- Rows 320944 to 320951. -/
theorem rows054 : run test 320944 8 = true := by decide +kernel
/-- Rows 320952 to 320959. -/
theorem rows055 : run test 320952 8 = true := by decide +kernel
/-- Rows 320960 to 320967. -/
theorem rows056 : run test 320960 8 = true := by decide +kernel
/-- Rows 320968 to 320975. -/
theorem rows057 : run test 320968 8 = true := by decide +kernel
/-- Rows 320976 to 320983. -/
theorem rows058 : run test 320976 8 = true := by decide +kernel
/-- Rows 320984 to 320991. -/
theorem rows059 : run test 320984 8 = true := by decide +kernel
/-- Rows 320992 to 320999. -/
theorem rows060 : run test 320992 8 = true := by decide +kernel
/-- Rows 321000 to 321007. -/
theorem rows061 : run test 321000 8 = true := by decide +kernel
/-- Rows 321008 to 321015. -/
theorem rows062 : run test 321008 8 = true := by decide +kernel
/-- Rows 321016 to 321023. -/
theorem rows063 : run test 321016 8 = true := by decide +kernel
/-- Rows 321024 to 321031. -/
theorem rows064 : run test 321024 8 = true := by decide +kernel
/-- Rows 321032 to 321039. -/
theorem rows065 : run test 321032 8 = true := by decide +kernel
/-- Rows 321040 to 321047. -/
theorem rows066 : run test 321040 8 = true := by decide +kernel
/-- Rows 321048 to 321055. -/
theorem rows067 : run test 321048 8 = true := by decide +kernel
/-- Rows 321056 to 321063. -/
theorem rows068 : run test 321056 8 = true := by decide +kernel
/-- Rows 321064 to 321071. -/
theorem rows069 : run test 321064 8 = true := by decide +kernel
/-- Rows 321072 to 321079. -/
theorem rows070 : run test 321072 8 = true := by decide +kernel
/-- Rows 321080 to 321087. -/
theorem rows071 : run test 321080 8 = true := by decide +kernel
/-- Rows 321088 to 321095. -/
theorem rows072 : run test 321088 8 = true := by decide +kernel
/-- Rows 321096 to 321103. -/
theorem rows073 : run test 321096 8 = true := by decide +kernel
/-- Rows 321104 to 321111. -/
theorem rows074 : run test 321104 8 = true := by decide +kernel
/-- Rows 321112 to 321119. -/
theorem rows075 : run test 321112 8 = true := by decide +kernel
/-- Rows 321120 to 321127. -/
theorem rows076 : run test 321120 8 = true := by decide +kernel
/-- Rows 321128 to 321135. -/
theorem rows077 : run test 321128 8 = true := by decide +kernel
/-- Rows 321136 to 321143. -/
theorem rows078 : run test 321136 8 = true := by decide +kernel
/-- Rows 321144 to 321151. -/
theorem rows079 : run test 321144 8 = true := by decide +kernel
/-- Rows 321152 to 321159. -/
theorem rows080 : run test 321152 8 = true := by decide +kernel
/-- Rows 321160 to 321167. -/
theorem rows081 : run test 321160 8 = true := by decide +kernel
/-- Rows 321168 to 321175. -/
theorem rows082 : run test 321168 8 = true := by decide +kernel
/-- Rows 321176 to 321183. -/
theorem rows083 : run test 321176 8 = true := by decide +kernel
/-- Rows 321184 to 321191. -/
theorem rows084 : run test 321184 8 = true := by decide +kernel
/-- Rows 321192 to 321199. -/
theorem rows085 : run test 321192 8 = true := by decide +kernel
/-- Rows 321200 to 321207. -/
theorem rows086 : run test 321200 8 = true := by decide +kernel
/-- Rows 321208 to 321215. -/
theorem rows087 : run test 321208 8 = true := by decide +kernel
/-- Rows 321216 to 321223. -/
theorem rows088 : run test 321216 8 = true := by decide +kernel
/-- Rows 321224 to 321231. -/
theorem rows089 : run test 321224 8 = true := by decide +kernel
/-- Rows 321232 to 321239. -/
theorem rows090 : run test 321232 8 = true := by decide +kernel
/-- Rows 321240 to 321247. -/
theorem rows091 : run test 321240 8 = true := by decide +kernel
/-- Rows 321248 to 321255. -/
theorem rows092 : run test 321248 8 = true := by decide +kernel
/-- Rows 321256 to 321263. -/
theorem rows093 : run test 321256 8 = true := by decide +kernel
/-- Rows 321264 to 321271. -/
theorem rows094 : run test 321264 8 = true := by decide +kernel
/-- Rows 321272 to 321279. -/
theorem rows095 : run test 321272 8 = true := by decide +kernel
/-- Rows 321280 to 321287. -/
theorem rows096 : run test 321280 8 = true := by decide +kernel
/-- Rows 321288 to 321295. -/
theorem rows097 : run test 321288 8 = true := by decide +kernel
/-- Rows 321296 to 321303. -/
theorem rows098 : run test 321296 8 = true := by decide +kernel
/-- Rows 321304 to 321311. -/
theorem rows099 : run test 321304 8 = true := by decide +kernel
/-- Rows 321312 to 321319. -/
theorem rows100 : run test 321312 8 = true := by decide +kernel
/-- Rows 321320 to 321327. -/
theorem rows101 : run test 321320 8 = true := by decide +kernel
/-- Rows 321328 to 321335. -/
theorem rows102 : run test 321328 8 = true := by decide +kernel
/-- Rows 321336 to 321343. -/
theorem rows103 : run test 321336 8 = true := by decide +kernel
/-- Rows 321344 to 321351. -/
theorem rows104 : run test 321344 8 = true := by decide +kernel
/-- Rows 321352 to 321359. -/
theorem rows105 : run test 321352 8 = true := by decide +kernel
/-- Rows 321360 to 321367. -/
theorem rows106 : run test 321360 8 = true := by decide +kernel
/-- Rows 321368 to 321375. -/
theorem rows107 : run test 321368 8 = true := by decide +kernel
/-- Rows 321376 to 321383. -/
theorem rows108 : run test 321376 8 = true := by decide +kernel
/-- Rows 321384 to 321391. -/
theorem rows109 : run test 321384 8 = true := by decide +kernel
/-- Rows 321392 to 321399. -/
theorem rows110 : run test 321392 8 = true := by decide +kernel
/-- Rows 321400 to 321407. -/
theorem rows111 : run test 321400 8 = true := by decide +kernel
/-- Rows 321408 to 321415. -/
theorem rows112 : run test 321408 8 = true := by decide +kernel
/-- Rows 321416 to 321423. -/
theorem rows113 : run test 321416 8 = true := by decide +kernel
/-- Rows 321424 to 321431. -/
theorem rows114 : run test 321424 8 = true := by decide +kernel
/-- Rows 321432 to 321439. -/
theorem rows115 : run test 321432 8 = true := by decide +kernel
/-- Rows 321440 to 321447. -/
theorem rows116 : run test 321440 8 = true := by decide +kernel
/-- Rows 321448 to 321455. -/
theorem rows117 : run test 321448 8 = true := by decide +kernel
/-- Rows 321456 to 321463. -/
theorem rows118 : run test 321456 8 = true := by decide +kernel
/-- Rows 321464 to 321471. -/
theorem rows119 : run test 321464 8 = true := by decide +kernel
/-- Rows 321472 to 321479. -/
theorem rows120 : run test 321472 8 = true := by decide +kernel
/-- Rows 321480 to 321487. -/
theorem rows121 : run test 321480 8 = true := by decide +kernel
/-- Rows 321488 to 321495. -/
theorem rows122 : run test 321488 8 = true := by decide +kernel
/-- Rows 321496 to 321503. -/
theorem rows123 : run test 321496 8 = true := by decide +kernel
/-- Rows 321504 to 321511. -/
theorem rows124 : run test 321504 8 = true := by decide +kernel
/-- Rows 321512 to 321519. -/
theorem rows125 : run test 321512 8 = true := by decide +kernel
/-- Rows 321520 to 321527. -/
theorem rows126 : run test 321520 8 = true := by decide +kernel
/-- Rows 321528 to 321535. -/
theorem rows127 : run test 321528 8 = true := by decide +kernel

/-- Rows 320512 to 320639 pass. -/
theorem upto0016 : Upto test 320512 128 :=
  Upto.nil (p := test) (a := 320512) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 320512 to 320767 pass. -/
theorem upto0032 : Upto test 320512 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 320512 to 320895 pass. -/
theorem upto0048 : Upto test 320512 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 320512 to 321023 pass. -/
theorem upto0064 : Upto test 320512 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 320512 to 321151 pass. -/
theorem upto0080 : Upto test 320512 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 320512 to 321279 pass. -/
theorem upto0096 : Upto test 320512 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 320512 to 321407 pass. -/
theorem upto0112 : Upto test 320512 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 320512 to 321535 pass. -/
theorem rows : Upto test 320512 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part313
