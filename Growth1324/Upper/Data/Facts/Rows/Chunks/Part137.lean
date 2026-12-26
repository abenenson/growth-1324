import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part104

/-! Rows 140288 to 141311 of the row test, window 137 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part137` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part137
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[332,333,428,429,502,503,547,548,549,550,551],[137],[41,53,62,68,69],
    [4068,4069,4070,4071,4074,4075,4076,4077,4078,4079,4080,4081,4082,4083,4084,4085,4086,4087,4088,6014,6015,6016,
    6017,6019,6020,6021,6022,6023,6024,6025,6026,6027,6028,6029,6030,6031,6032,6033,7259,7260,7261,7263,7267,7268,
    7270,7271,7272,7273,7274,7275,7276,8009,8016,8024,8031,8038,8039,8040,8041,8042,8043,8044,8045,8046,8047,8048,
    8049,8050,8051,8052,8053,8054,8055,8056,8057,8058,8059,8060,8061,8062,8063,8064,8065,8066,8067,8068,8069,8070,
    8071,8072,8073,8074,8075,8076,8077,8078,8079,8080,8081,8082,8083,8084,8085,8086,8087,8088,8089,8090,8091,8092,
    8093,8094,8095,8096,8097,8098,8099,8100,8101,8102,8103,8104,8105,8106,8107,8108,8109,8110,8111,8112,8113,8114,
    8115,8116,8117],[41,53,62,68,69],[397,398,399,513,568,569,584],[18],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 503 (.fork 428 (.fork 333 (.fork 332 (.one 332 Edges.chunk00332) (.one 333
    Edges.chunk00333)) (.one 428 Edges.chunk00428)) (.fork 502 (.fork 429 (.one 429 Edges.chunk00429) (.one 502
    Edges.chunk00502)) (.one 503 Edges.chunk00503))) (.fork 549 (.fork 548 (.fork 547 (.one 547 Edges.chunk00547)
    (.one 548 Edges.chunk00548)) (.one 549 Edges.chunk00549)) (.fork 550 (.one 550 Edges.chunk00550) (.one 551
    Edges.chunk00551))))
  gauge := ChunkTree.get (.one 137 Gauges.chunk00137)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 69
    OutputStarts.chunk00069)))
  out := ChunkTree.get (.fork 8050 (.fork 6029 (.fork 4086 (.fork 4078 (.fork 4074 (.fork 4070 (.fork 4069
    (.fork 4068 (.one 4068 Outputs.chunk04068) (.one 4069 Outputs.chunk04069)) (.one 4070 Outputs.chunk04070))
    (.fork 4071 (.one 4071 Outputs.chunk04071) (.one 4074 Outputs.chunk04074))) (.fork 4076 (.fork 4075 (.one 4075
    Outputs.chunk04075) (.one 4076 Outputs.chunk04076)) (.fork 4077 (.one 4077 Outputs.chunk04077) (.one 4078
    Outputs.chunk04078)))) (.fork 4082 (.fork 4080 (.fork 4079 (.one 4079 Outputs.chunk04079) (.one 4080
    Outputs.chunk04080)) (.fork 4081 (.one 4081 Outputs.chunk04081) (.one 4082 Outputs.chunk04082))) (.fork 4084
    (.fork 4083 (.one 4083 Outputs.chunk04083) (.one 4084 Outputs.chunk04084)) (.fork 4085 (.one 4085
    Outputs.chunk04085) (.one 4086 Outputs.chunk04086))))) (.fork 6021 (.fork 6016 (.fork 6014 (.fork 4088
    (.fork 4087 (.one 4087 Outputs.chunk04087) (.one 4088 Outputs.chunk04088)) (.one 6014 Outputs.chunk06014))
    (.fork 6015 (.one 6015 Outputs.chunk06015) (.one 6016 Outputs.chunk06016))) (.fork 6019 (.fork 6017 (.one 6017
    Outputs.chunk06017) (.one 6019 Outputs.chunk06019)) (.fork 6020 (.one 6020 Outputs.chunk06020) (.one 6021
    Outputs.chunk06021)))) (.fork 6025 (.fork 6023 (.fork 6022 (.one 6022 Outputs.chunk06022) (.one 6023
    Outputs.chunk06023)) (.fork 6024 (.one 6024 Outputs.chunk06024) (.one 6025 Outputs.chunk06025))) (.fork 6027
    (.fork 6026 (.one 6026 Outputs.chunk06026) (.one 6027 Outputs.chunk06027)) (.fork 6028 (.one 6028
    Outputs.chunk06028) (.one 6029 Outputs.chunk06029)))))) (.fork 7276 (.fork 7267 (.fork 7259 (.fork 6032
    (.fork 6031 (.fork 6030 (.one 6030 Outputs.chunk06030) (.one 6031 Outputs.chunk06031)) (.one 6032
    Outputs.chunk06032)) (.fork 6033 (.one 6033 Outputs.chunk06033) (.one 7259 Outputs.chunk07259))) (.fork 7261
    (.fork 7260 (.one 7260 Outputs.chunk07260) (.one 7261 Outputs.chunk07261)) (.fork 7263 (.one 7263
    Outputs.chunk07263) (.one 7267 Outputs.chunk07267)))) (.fork 7272 (.fork 7270 (.fork 7268 (.one 7268
    Outputs.chunk07268) (.one 7270 Outputs.chunk07270)) (.fork 7271 (.one 7271 Outputs.chunk07271) (.one 7272
    Outputs.chunk07272))) (.fork 7274 (.fork 7273 (.one 7273 Outputs.chunk07273) (.one 7274 Outputs.chunk07274))
    (.fork 7275 (.one 7275 Outputs.chunk07275) (.one 7276 Outputs.chunk07276))))) (.fork 8042 (.fork 8038 (.fork 8024
    (.fork 8016 (.fork 8009 (.one 8009 Outputs.chunk08009) (.one 8016 Outputs.chunk08016)) (.one 8024
    Outputs.chunk08024)) (.fork 8031 (.one 8031 Outputs.chunk08031) (.one 8038 Outputs.chunk08038))) (.fork 8040
    (.fork 8039 (.one 8039 Outputs.chunk08039) (.one 8040 Outputs.chunk08040)) (.fork 8041 (.one 8041
    Outputs.chunk08041) (.one 8042 Outputs.chunk08042)))) (.fork 8046 (.fork 8044 (.fork 8043 (.one 8043
    Outputs.chunk08043) (.one 8044 Outputs.chunk08044)) (.fork 8045 (.one 8045 Outputs.chunk08045) (.one 8046
    Outputs.chunk08046))) (.fork 8048 (.fork 8047 (.one 8047 Outputs.chunk08047) (.one 8048 Outputs.chunk08048))
    (.fork 8049 (.one 8049 Outputs.chunk08049) (.one 8050 Outputs.chunk08050))))))) (.fork 8084 (.fork 8067
    (.fork 8059 (.fork 8055 (.fork 8053 (.fork 8052 (.fork 8051 (.one 8051 Outputs.chunk08051) (.one 8052
    Outputs.chunk08052)) (.one 8053 Outputs.chunk08053)) (.fork 8054 (.one 8054 Outputs.chunk08054) (.one 8055
    Outputs.chunk08055))) (.fork 8057 (.fork 8056 (.one 8056 Outputs.chunk08056) (.one 8057 Outputs.chunk08057))
    (.fork 8058 (.one 8058 Outputs.chunk08058) (.one 8059 Outputs.chunk08059)))) (.fork 8063 (.fork 8061 (.fork 8060
    (.one 8060 Outputs.chunk08060) (.one 8061 Outputs.chunk08061)) (.fork 8062 (.one 8062 Outputs.chunk08062)
    (.one 8063 Outputs.chunk08063))) (.fork 8065 (.fork 8064 (.one 8064 Outputs.chunk08064) (.one 8065
    Outputs.chunk08065)) (.fork 8066 (.one 8066 Outputs.chunk08066) (.one 8067 Outputs.chunk08067))))) (.fork 8076
    (.fork 8072 (.fork 8070 (.fork 8069 (.fork 8068 (.one 8068 Outputs.chunk08068) (.one 8069 Outputs.chunk08069))
    (.one 8070 Outputs.chunk08070)) (.fork 8071 (.one 8071 Outputs.chunk08071) (.one 8072 Outputs.chunk08072)))
    (.fork 8074 (.fork 8073 (.one 8073 Outputs.chunk08073) (.one 8074 Outputs.chunk08074)) (.fork 8075 (.one 8075
    Outputs.chunk08075) (.one 8076 Outputs.chunk08076)))) (.fork 8080 (.fork 8078 (.fork 8077 (.one 8077
    Outputs.chunk08077) (.one 8078 Outputs.chunk08078)) (.fork 8079 (.one 8079 Outputs.chunk08079) (.one 8080
    Outputs.chunk08080))) (.fork 8082 (.fork 8081 (.one 8081 Outputs.chunk08081) (.one 8082 Outputs.chunk08082))
    (.fork 8083 (.one 8083 Outputs.chunk08083) (.one 8084 Outputs.chunk08084)))))) (.fork 8101 (.fork 8093
    (.fork 8089 (.fork 8087 (.fork 8086 (.fork 8085 (.one 8085 Outputs.chunk08085) (.one 8086 Outputs.chunk08086))
    (.one 8087 Outputs.chunk08087)) (.fork 8088 (.one 8088 Outputs.chunk08088) (.one 8089 Outputs.chunk08089)))
    (.fork 8091 (.fork 8090 (.one 8090 Outputs.chunk08090) (.one 8091 Outputs.chunk08091)) (.fork 8092 (.one 8092
    Outputs.chunk08092) (.one 8093 Outputs.chunk08093)))) (.fork 8097 (.fork 8095 (.fork 8094 (.one 8094
    Outputs.chunk08094) (.one 8095 Outputs.chunk08095)) (.fork 8096 (.one 8096 Outputs.chunk08096) (.one 8097
    Outputs.chunk08097))) (.fork 8099 (.fork 8098 (.one 8098 Outputs.chunk08098) (.one 8099 Outputs.chunk08099))
    (.fork 8100 (.one 8100 Outputs.chunk08100) (.one 8101 Outputs.chunk08101))))) (.fork 8109 (.fork 8105 (.fork 8103
    (.fork 8102 (.one 8102 Outputs.chunk08102) (.one 8103 Outputs.chunk08103)) (.fork 8104 (.one 8104
    Outputs.chunk08104) (.one 8105 Outputs.chunk08105))) (.fork 8107 (.fork 8106 (.one 8106 Outputs.chunk08106)
    (.one 8107 Outputs.chunk08107)) (.fork 8108 (.one 8108 Outputs.chunk08108) (.one 8109 Outputs.chunk08109))))
    (.fork 8113 (.fork 8111 (.fork 8110 (.one 8110 Outputs.chunk08110) (.one 8111 Outputs.chunk08111)) (.fork 8112
    (.one 8112 Outputs.chunk08112) (.one 8113 Outputs.chunk08113))) (.fork 8115 (.fork 8114 (.one 8114
    Outputs.chunk08114) (.one 8115 Outputs.chunk08115)) (.fork 8116 (.one 8116 Outputs.chunk08116) (.one 8117
    Outputs.chunk08117))))))))
  cstart := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 53
    CopyStarts.chunk00053)) (.one 62 CopyStarts.chunk00062)) (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 69
    CopyStarts.chunk00069)))
  copy := ChunkTree.get (.fork 513 (.fork 398 (.fork 397 (.one 397 Copies.chunk00397) (.one 398 Copies.chunk00398))
    (.fork 399 (.one 399 Copies.chunk00399) (.one 513 Copies.chunk00513))) (.fork 569 (.fork 568 (.one 568
    Copies.chunk00568) (.one 569 Copies.chunk00569)) (.one 584 Copies.chunk00584)))
  label := ChunkTree.get (.one 18 Labels.chunk00018)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 140288 to 140295. -/
theorem rows000 : run test 140288 8 = true := by decide +kernel
/-- Rows 140296 to 140303. -/
theorem rows001 : run test 140296 8 = true := by decide +kernel
/-- Rows 140304 to 140311. -/
theorem rows002 : run test 140304 8 = true := by decide +kernel
/-- Rows 140312 to 140319. -/
theorem rows003 : run test 140312 8 = true := by decide +kernel
/-- Rows 140320 to 140327. -/
theorem rows004 : run test 140320 8 = true := by decide +kernel
/-- Rows 140328 to 140335. -/
theorem rows005 : run test 140328 8 = true := by decide +kernel
/-- Rows 140336 to 140343. -/
theorem rows006 : run test 140336 8 = true := by decide +kernel
/-- Rows 140344 to 140351. -/
theorem rows007 : run test 140344 8 = true := by decide +kernel
/-- Rows 140352 to 140359. -/
theorem rows008 : run test 140352 8 = true := by decide +kernel
/-- Rows 140360 to 140367. -/
theorem rows009 : run test 140360 8 = true := by decide +kernel
/-- Rows 140368 to 140375. -/
theorem rows010 : run test 140368 8 = true := by decide +kernel
/-- Rows 140376 to 140383. -/
theorem rows011 : run test 140376 8 = true := by decide +kernel
/-- Rows 140384 to 140391. -/
theorem rows012 : run test 140384 8 = true := by decide +kernel
/-- Rows 140392 to 140399. -/
theorem rows013 : run test 140392 8 = true := by decide +kernel
/-- Rows 140400 to 140407. -/
theorem rows014 : run test 140400 8 = true := by decide +kernel
/-- Rows 140408 to 140415. -/
theorem rows015 : run test 140408 8 = true := by decide +kernel
/-- Rows 140416 to 140423. -/
theorem rows016 : run test 140416 8 = true := by decide +kernel
/-- Rows 140424 to 140431. -/
theorem rows017 : run test 140424 8 = true := by decide +kernel
/-- Rows 140432 to 140439. -/
theorem rows018 : run test 140432 8 = true := by decide +kernel
/-- Rows 140440 to 140447. -/
theorem rows019 : run test 140440 8 = true := by decide +kernel
/-- Rows 140448 to 140455. -/
theorem rows020 : run test 140448 8 = true := by decide +kernel
/-- Rows 140456 to 140463. -/
theorem rows021 : run test 140456 8 = true := by decide +kernel
/-- Rows 140464 to 140471. -/
theorem rows022 : run test 140464 8 = true := by decide +kernel
/-- Rows 140472 to 140479. -/
theorem rows023 : run test 140472 8 = true := by decide +kernel
/-- Rows 140480 to 140487. -/
theorem rows024 : run test 140480 8 = true := by decide +kernel
/-- Rows 140488 to 140495. -/
theorem rows025 : run test 140488 8 = true := by decide +kernel
/-- Rows 140496 to 140503. -/
theorem rows026 : run test 140496 8 = true := by decide +kernel
/-- Rows 140504 to 140511. -/
theorem rows027 : run test 140504 8 = true := by decide +kernel
/-- Rows 140512 to 140519. -/
theorem rows028 : run test 140512 8 = true := by decide +kernel
/-- Rows 140520 to 140527. -/
theorem rows029 : run test 140520 8 = true := by decide +kernel
/-- Rows 140528 to 140535. -/
theorem rows030 : run test 140528 8 = true := by decide +kernel
/-- Rows 140536 to 140543. -/
theorem rows031 : run test 140536 8 = true := by decide +kernel
/-- Rows 140544 to 140551. -/
theorem rows032 : run test 140544 8 = true := by decide +kernel
/-- Rows 140552 to 140559. -/
theorem rows033 : run test 140552 8 = true := by decide +kernel
/-- Rows 140560 to 140567. -/
theorem rows034 : run test 140560 8 = true := by decide +kernel
/-- Rows 140568 to 140575. -/
theorem rows035 : run test 140568 8 = true := by decide +kernel
/-- Rows 140576 to 140583. -/
theorem rows036 : run test 140576 8 = true := by decide +kernel
/-- Rows 140584 to 140591. -/
theorem rows037 : run test 140584 8 = true := by decide +kernel
/-- Rows 140592 to 140599. -/
theorem rows038 : run test 140592 8 = true := by decide +kernel
/-- Rows 140600 to 140607. -/
theorem rows039 : run test 140600 8 = true := by decide +kernel
/-- Rows 140608 to 140615. -/
theorem rows040 : run test 140608 8 = true := by decide +kernel
/-- Rows 140616 to 140623. -/
theorem rows041 : run test 140616 8 = true := by decide +kernel
/-- Rows 140624 to 140631. -/
theorem rows042 : run test 140624 8 = true := by decide +kernel
/-- Rows 140632 to 140639. -/
theorem rows043 : run test 140632 8 = true := by decide +kernel
/-- Rows 140640 to 140647. -/
theorem rows044 : run test 140640 8 = true := by decide +kernel
/-- Rows 140648 to 140655. -/
theorem rows045 : run test 140648 8 = true := by decide +kernel
/-- Rows 140656 to 140663. -/
theorem rows046 : run test 140656 8 = true := by decide +kernel
/-- Rows 140664 to 140671. -/
theorem rows047 : run test 140664 8 = true := by decide +kernel
/-- Rows 140672 to 140679. -/
theorem rows048 : run test 140672 8 = true := by decide +kernel
/-- Rows 140680 to 140687. -/
theorem rows049 : run test 140680 8 = true := by decide +kernel
/-- Rows 140688 to 140695. -/
theorem rows050 : run test 140688 8 = true := by decide +kernel
/-- Rows 140696 to 140703. -/
theorem rows051 : run test 140696 8 = true := by decide +kernel
/-- Rows 140704 to 140711. -/
theorem rows052 : run test 140704 8 = true := by decide +kernel
/-- Rows 140712 to 140719. -/
theorem rows053 : run test 140712 8 = true := by decide +kernel
/-- Rows 140720 to 140727. -/
theorem rows054 : run test 140720 8 = true := by decide +kernel
/-- Rows 140728 to 140735. -/
theorem rows055 : run test 140728 8 = true := by decide +kernel
/-- Rows 140736 to 140743. -/
theorem rows056 : run test 140736 8 = true := by decide +kernel
/-- Rows 140744 to 140751. -/
theorem rows057 : run test 140744 8 = true := by decide +kernel
/-- Rows 140752 to 140759. -/
theorem rows058 : run test 140752 8 = true := by decide +kernel
/-- Rows 140760 to 140767. -/
theorem rows059 : run test 140760 8 = true := by decide +kernel
/-- Rows 140768 to 140775. -/
theorem rows060 : run test 140768 8 = true := by decide +kernel
/-- Rows 140776 to 140783. -/
theorem rows061 : run test 140776 8 = true := by decide +kernel
/-- Rows 140784 to 140791. -/
theorem rows062 : run test 140784 8 = true := by decide +kernel
/-- Rows 140792 to 140799. -/
theorem rows063 : run test 140792 8 = true := by decide +kernel
/-- Rows 140800 to 140807. -/
theorem rows064 : run test 140800 8 = true := by decide +kernel
/-- Rows 140808 to 140815. -/
theorem rows065 : run test 140808 8 = true := by decide +kernel
/-- Rows 140816 to 140823. -/
theorem rows066 : run test 140816 8 = true := by decide +kernel
/-- Rows 140824 to 140831. -/
theorem rows067 : run test 140824 8 = true := by decide +kernel
/-- Rows 140832 to 140839. -/
theorem rows068 : run test 140832 8 = true := by decide +kernel
/-- Rows 140840 to 140847. -/
theorem rows069 : run test 140840 8 = true := by decide +kernel
/-- Rows 140848 to 140855. -/
theorem rows070 : run test 140848 8 = true := by decide +kernel
/-- Rows 140856 to 140863. -/
theorem rows071 : run test 140856 8 = true := by decide +kernel
/-- Rows 140864 to 140871. -/
theorem rows072 : run test 140864 8 = true := by decide +kernel
/-- Rows 140872 to 140879. -/
theorem rows073 : run test 140872 8 = true := by decide +kernel
/-- Rows 140880 to 140887. -/
theorem rows074 : run test 140880 8 = true := by decide +kernel
/-- Rows 140888 to 140895. -/
theorem rows075 : run test 140888 8 = true := by decide +kernel
/-- Rows 140896 to 140903. -/
theorem rows076 : run test 140896 8 = true := by decide +kernel
/-- Rows 140904 to 140911. -/
theorem rows077 : run test 140904 8 = true := by decide +kernel
/-- Rows 140912 to 140919. -/
theorem rows078 : run test 140912 8 = true := by decide +kernel
/-- Rows 140920 to 140927. -/
theorem rows079 : run test 140920 8 = true := by decide +kernel
/-- Rows 140928 to 140935. -/
theorem rows080 : run test 140928 8 = true := by decide +kernel
/-- Rows 140936 to 140943. -/
theorem rows081 : run test 140936 8 = true := by decide +kernel
/-- Rows 140944 to 140951. -/
theorem rows082 : run test 140944 8 = true := by decide +kernel
/-- Rows 140952 to 140959. -/
theorem rows083 : run test 140952 8 = true := by decide +kernel
/-- Rows 140960 to 140967. -/
theorem rows084 : run test 140960 8 = true := by decide +kernel
/-- Rows 140968 to 140975. -/
theorem rows085 : run test 140968 8 = true := by decide +kernel
/-- Rows 140976 to 140983. -/
theorem rows086 : run test 140976 8 = true := by decide +kernel
/-- Rows 140984 to 140991. -/
theorem rows087 : run test 140984 8 = true := by decide +kernel
/-- Rows 140992 to 140999. -/
theorem rows088 : run test 140992 8 = true := by decide +kernel
/-- Rows 141000 to 141007. -/
theorem rows089 : run test 141000 8 = true := by decide +kernel
/-- Rows 141008 to 141015. -/
theorem rows090 : run test 141008 8 = true := by decide +kernel
/-- Rows 141016 to 141023. -/
theorem rows091 : run test 141016 8 = true := by decide +kernel
/-- Rows 141024 to 141031. -/
theorem rows092 : run test 141024 8 = true := by decide +kernel
/-- Rows 141032 to 141039. -/
theorem rows093 : run test 141032 8 = true := by decide +kernel
/-- Rows 141040 to 141047. -/
theorem rows094 : run test 141040 8 = true := by decide +kernel
/-- Rows 141048 to 141055. -/
theorem rows095 : run test 141048 8 = true := by decide +kernel
/-- Rows 141056 to 141063. -/
theorem rows096 : run test 141056 8 = true := by decide +kernel
/-- Rows 141064 to 141071. -/
theorem rows097 : run test 141064 8 = true := by decide +kernel
/-- Rows 141072 to 141079. -/
theorem rows098 : run test 141072 8 = true := by decide +kernel
/-- Rows 141080 to 141087. -/
theorem rows099 : run test 141080 8 = true := by decide +kernel
/-- Rows 141088 to 141095. -/
theorem rows100 : run test 141088 8 = true := by decide +kernel
/-- Rows 141096 to 141103. -/
theorem rows101 : run test 141096 8 = true := by decide +kernel
/-- Rows 141104 to 141111. -/
theorem rows102 : run test 141104 8 = true := by decide +kernel
/-- Rows 141112 to 141119. -/
theorem rows103 : run test 141112 8 = true := by decide +kernel
/-- Rows 141120 to 141127. -/
theorem rows104 : run test 141120 8 = true := by decide +kernel
/-- Rows 141128 to 141135. -/
theorem rows105 : run test 141128 8 = true := by decide +kernel
/-- Rows 141136 to 141143. -/
theorem rows106 : run test 141136 8 = true := by decide +kernel
/-- Rows 141144 to 141151. -/
theorem rows107 : run test 141144 8 = true := by decide +kernel
/-- Rows 141152 to 141159. -/
theorem rows108 : run test 141152 8 = true := by decide +kernel
/-- Rows 141160 to 141167. -/
theorem rows109 : run test 141160 8 = true := by decide +kernel
/-- Rows 141168 to 141175. -/
theorem rows110 : run test 141168 8 = true := by decide +kernel
/-- Rows 141176 to 141183. -/
theorem rows111 : run test 141176 8 = true := by decide +kernel
/-- Rows 141184 to 141191. -/
theorem rows112 : run test 141184 8 = true := by decide +kernel
/-- Rows 141192 to 141199. -/
theorem rows113 : run test 141192 8 = true := by decide +kernel
/-- Rows 141200 to 141207. -/
theorem rows114 : run test 141200 8 = true := by decide +kernel
/-- Rows 141208 to 141215. -/
theorem rows115 : run test 141208 8 = true := by decide +kernel
/-- Rows 141216 to 141223. -/
theorem rows116 : run test 141216 8 = true := by decide +kernel
/-- Rows 141224 to 141231. -/
theorem rows117 : run test 141224 8 = true := by decide +kernel
/-- Rows 141232 to 141239. -/
theorem rows118 : run test 141232 8 = true := by decide +kernel
/-- Rows 141240 to 141247. -/
theorem rows119 : run test 141240 8 = true := by decide +kernel
/-- Rows 141248 to 141255. -/
theorem rows120 : run test 141248 8 = true := by decide +kernel
/-- Rows 141256 to 141263. -/
theorem rows121 : run test 141256 8 = true := by decide +kernel
/-- Rows 141264 to 141271. -/
theorem rows122 : run test 141264 8 = true := by decide +kernel
/-- Rows 141272 to 141279. -/
theorem rows123 : run test 141272 8 = true := by decide +kernel
/-- Rows 141280 to 141287. -/
theorem rows124 : run test 141280 8 = true := by decide +kernel
/-- Rows 141288 to 141295. -/
theorem rows125 : run test 141288 8 = true := by decide +kernel
/-- Rows 141296 to 141303. -/
theorem rows126 : run test 141296 8 = true := by decide +kernel
/-- Rows 141304 to 141311. -/
theorem rows127 : run test 141304 8 = true := by decide +kernel

/-- Rows 140288 to 140415 pass. -/
theorem upto0016 : Upto test 140288 128 :=
  Upto.nil (p := test) (a := 140288) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 140288 to 140543 pass. -/
theorem upto0032 : Upto test 140288 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 140288 to 140671 pass. -/
theorem upto0048 : Upto test 140288 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 140288 to 140799 pass. -/
theorem upto0064 : Upto test 140288 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 140288 to 140927 pass. -/
theorem upto0080 : Upto test 140288 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 140288 to 141055 pass. -/
theorem upto0096 : Upto test 140288 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 140288 to 141183 pass. -/
theorem upto0112 : Upto test 140288 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 140288 to 141311 pass. -/
theorem rows : Upto test 140288 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part137
