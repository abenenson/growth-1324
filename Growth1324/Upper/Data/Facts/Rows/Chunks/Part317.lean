import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part186
import Growth1324.Upper.Data.Rows.Outputs.Part187

/-! Rows 324608 to 325631 of the row test, window 317 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part317` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part317
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[416,417,418,420,421,423,424,425,427,428,1117,1118,1119,1120,1267,
    1268,1269,1270,1271],[317],[52,53,139,140,158,159],[5751,5765,5768,5769,5770,5771,5772,5774,5778,5779,5780,5781,
    5787,5788,5789,5790,5843,5847,5848,5849,5850,5852,5860,5882,5897,5898,5901,5904,5907,5908,5909,5910,5911,5913,
    5914,5916,5917,5918,5919,5920,5921,5923,5926,5927,5928,5929,5930,5935,5936,5937,5938,5991,5994,5995,5996,5997,
    5998,6001,6004,6005,6006,6007,6008,6010,13488,13489,13492,13493,13494,13495,13496,13497,13498,13500,13501,13502,
    13504,13505,13506,13507,13508,13509,13510,13511,13512,13513,13514,13515,13516,14572,14575,14576,14577,14578,14579,
    14580,14581,14582,14583,14584,14585,14586,14587,14588,14589,14590,14591,14592,14593,14594,14595,14596,14597,14598,
    14599,14600,14601],[52,53,139,140,158,159],[493,494,496,497,498,499,500,501,503,504,505,506,507,508,509,510,511,
    512,513,921,922,923],[71],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 428 (.fork 421 (.fork 418 (.fork 417 (.fork 416 (.one 416 Edges.chunk00416) (.one 417
    Edges.chunk00417)) (.one 418 Edges.chunk00418)) (.fork 420 (.one 420 Edges.chunk00420) (.one 421
    Edges.chunk00421))) (.fork 425 (.fork 424 (.fork 423 (.one 423 Edges.chunk00423) (.one 424 Edges.chunk00424))
    (.one 425 Edges.chunk00425)) (.fork 427 (.one 427 Edges.chunk00427) (.one 428 Edges.chunk00428)))) (.fork 1267
    (.fork 1119 (.fork 1118 (.fork 1117 (.one 1117 Edges.chunk01117) (.one 1118 Edges.chunk01118)) (.one 1119
    Edges.chunk01119)) (.fork 1120 (.one 1120 Edges.chunk01120) (.one 1267 Edges.chunk01267))) (.fork 1269
    (.fork 1268 (.one 1268 Edges.chunk01268) (.one 1269 Edges.chunk01269)) (.fork 1270 (.one 1270 Edges.chunk01270)
    (.one 1271 Edges.chunk01271)))))
  gauge := ChunkTree.get (.one 317 Gauges.chunk00317)
  start := ChunkTree.get (.fork 139 (.fork 53 (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 53
    OutputStarts.chunk00053)) (.one 139 OutputStarts.chunk00139)) (.fork 158 (.fork 140 (.one 140
    OutputStarts.chunk00140) (.one 158 OutputStarts.chunk00158)) (.one 159 OutputStarts.chunk00159)))
  out := ChunkTree.get (.fork 6004 (.fork 5908 (.fork 5789 (.fork 5774 (.fork 5769 (.fork 5765 (.fork 5751 (.one 5751
    Outputs.chunk05751) (.one 5765 Outputs.chunk05765)) (.fork 5768 (.one 5768 Outputs.chunk05768) (.one 5769
    Outputs.chunk05769))) (.fork 5771 (.fork 5770 (.one 5770 Outputs.chunk05770) (.one 5771 Outputs.chunk05771))
    (.fork 5772 (.one 5772 Outputs.chunk05772) (.one 5774 Outputs.chunk05774)))) (.fork 5781 (.fork 5779 (.fork 5778
    (.one 5778 Outputs.chunk05778) (.one 5779 Outputs.chunk05779)) (.fork 5780 (.one 5780 Outputs.chunk05780)
    (.one 5781 Outputs.chunk05781))) (.fork 5788 (.fork 5787 (.one 5787 Outputs.chunk05787) (.one 5788
    Outputs.chunk05788)) (.one 5789 Outputs.chunk05789)))) (.fork 5860 (.fork 5848 (.fork 5843 (.fork 5790 (.one 5790
    Outputs.chunk05790) (.one 5843 Outputs.chunk05843)) (.fork 5847 (.one 5847 Outputs.chunk05847) (.one 5848
    Outputs.chunk05848))) (.fork 5850 (.fork 5849 (.one 5849 Outputs.chunk05849) (.one 5850 Outputs.chunk05850))
    (.fork 5852 (.one 5852 Outputs.chunk05852) (.one 5860 Outputs.chunk05860)))) (.fork 5901 (.fork 5897 (.fork 5882
    (.one 5882 Outputs.chunk05882) (.one 5897 Outputs.chunk05897)) (.fork 5898 (.one 5898 Outputs.chunk05898)
    (.one 5901 Outputs.chunk05901))) (.fork 5907 (.fork 5904 (.one 5904 Outputs.chunk05904) (.one 5907
    Outputs.chunk05907)) (.one 5908 Outputs.chunk05908))))) (.fork 5928 (.fork 5918 (.fork 5913 (.fork 5910
    (.fork 5909 (.one 5909 Outputs.chunk05909) (.one 5910 Outputs.chunk05910)) (.fork 5911 (.one 5911
    Outputs.chunk05911) (.one 5913 Outputs.chunk05913))) (.fork 5916 (.fork 5914 (.one 5914 Outputs.chunk05914)
    (.one 5916 Outputs.chunk05916)) (.fork 5917 (.one 5917 Outputs.chunk05917) (.one 5918 Outputs.chunk05918))))
    (.fork 5923 (.fork 5920 (.fork 5919 (.one 5919 Outputs.chunk05919) (.one 5920 Outputs.chunk05920)) (.fork 5921
    (.one 5921 Outputs.chunk05921) (.one 5923 Outputs.chunk05923))) (.fork 5927 (.fork 5926 (.one 5926
    Outputs.chunk05926) (.one 5927 Outputs.chunk05927)) (.one 5928 Outputs.chunk05928)))) (.fork 5991 (.fork 5936
    (.fork 5930 (.fork 5929 (.one 5929 Outputs.chunk05929) (.one 5930 Outputs.chunk05930)) (.fork 5935 (.one 5935
    Outputs.chunk05935) (.one 5936 Outputs.chunk05936))) (.fork 5938 (.fork 5937 (.one 5937 Outputs.chunk05937)
    (.one 5938 Outputs.chunk05938)) (.one 5991 Outputs.chunk05991))) (.fork 5997 (.fork 5995 (.fork 5994 (.one 5994
    Outputs.chunk05994) (.one 5995 Outputs.chunk05995)) (.fork 5996 (.one 5996 Outputs.chunk05996) (.one 5997
    Outputs.chunk05997))) (.fork 6001 (.fork 5998 (.one 5998 Outputs.chunk05998) (.one 6001 Outputs.chunk06001))
    (.one 6004 Outputs.chunk06004)))))) (.fork 13515 (.fork 13500 (.fork 13492 (.fork 6008 (.fork 6006 (.fork 6005
    (.one 6005 Outputs.chunk06005) (.one 6006 Outputs.chunk06006)) (.fork 6007 (.one 6007 Outputs.chunk06007)
    (.one 6008 Outputs.chunk06008))) (.fork 13488 (.fork 6010 (.one 6010 Outputs.chunk06010) (.one 13488
    Outputs.chunk13488)) (.fork 13489 (.one 13489 Outputs.chunk13489) (.one 13492 Outputs.chunk13492)))) (.fork 13496
    (.fork 13494 (.fork 13493 (.one 13493 Outputs.chunk13493) (.one 13494 Outputs.chunk13494)) (.fork 13495
    (.one 13495 Outputs.chunk13495) (.one 13496 Outputs.chunk13496))) (.fork 13498 (.fork 13497 (.one 13497
    Outputs.chunk13497) (.one 13498 Outputs.chunk13498)) (.one 13500 Outputs.chunk13500)))) (.fork 13508 (.fork 13505
    (.fork 13502 (.fork 13501 (.one 13501 Outputs.chunk13501) (.one 13502 Outputs.chunk13502)) (.fork 13504
    (.one 13504 Outputs.chunk13504) (.one 13505 Outputs.chunk13505))) (.fork 13507 (.fork 13506 (.one 13506
    Outputs.chunk13506) (.one 13507 Outputs.chunk13507)) (.one 13508 Outputs.chunk13508))) (.fork 13512 (.fork 13510
    (.fork 13509 (.one 13509 Outputs.chunk13509) (.one 13510 Outputs.chunk13510)) (.fork 13511 (.one 13511
    Outputs.chunk13511) (.one 13512 Outputs.chunk13512))) (.fork 13514 (.fork 13513 (.one 13513 Outputs.chunk13513)
    (.one 13514 Outputs.chunk13514)) (.one 13515 Outputs.chunk13515))))) (.fork 14587 (.fork 14580 (.fork 14576
    (.fork 14572 (.fork 13516 (.one 13516 Outputs.chunk13516) (.one 14572 Outputs.chunk14572)) (.fork 14575
    (.one 14575 Outputs.chunk14575) (.one 14576 Outputs.chunk14576))) (.fork 14578 (.fork 14577 (.one 14577
    Outputs.chunk14577) (.one 14578 Outputs.chunk14578)) (.fork 14579 (.one 14579 Outputs.chunk14579) (.one 14580
    Outputs.chunk14580)))) (.fork 14584 (.fork 14582 (.fork 14581 (.one 14581 Outputs.chunk14581) (.one 14582
    Outputs.chunk14582)) (.fork 14583 (.one 14583 Outputs.chunk14583) (.one 14584 Outputs.chunk14584))) (.fork 14586
    (.fork 14585 (.one 14585 Outputs.chunk14585) (.one 14586 Outputs.chunk14586)) (.one 14587 Outputs.chunk14587))))
    (.fork 14594 (.fork 14591 (.fork 14589 (.fork 14588 (.one 14588 Outputs.chunk14588) (.one 14589
    Outputs.chunk14589)) (.fork 14590 (.one 14590 Outputs.chunk14590) (.one 14591 Outputs.chunk14591))) (.fork 14593
    (.fork 14592 (.one 14592 Outputs.chunk14592) (.one 14593 Outputs.chunk14593)) (.one 14594 Outputs.chunk14594)))
    (.fork 14598 (.fork 14596 (.fork 14595 (.one 14595 Outputs.chunk14595) (.one 14596 Outputs.chunk14596))
    (.fork 14597 (.one 14597 Outputs.chunk14597) (.one 14598 Outputs.chunk14598))) (.fork 14600 (.fork 14599
    (.one 14599 Outputs.chunk14599) (.one 14600 Outputs.chunk14600)) (.one 14601 Outputs.chunk14601)))))))
  cstart := ChunkTree.get (.fork 139 (.fork 53 (.fork 52 (.one 52 CopyStarts.chunk00052) (.one 53
    CopyStarts.chunk00053)) (.one 139 CopyStarts.chunk00139)) (.fork 158 (.fork 140 (.one 140 CopyStarts.chunk00140)
    (.one 158 CopyStarts.chunk00158)) (.one 159 CopyStarts.chunk00159)))
  copy := ChunkTree.get (.fork 505 (.fork 499 (.fork 496 (.fork 494 (.fork 493 (.one 493 Copies.chunk00493) (.one 494
    Copies.chunk00494)) (.one 496 Copies.chunk00496)) (.fork 498 (.fork 497 (.one 497 Copies.chunk00497) (.one 498
    Copies.chunk00498)) (.one 499 Copies.chunk00499))) (.fork 503 (.fork 501 (.fork 500 (.one 500 Copies.chunk00500)
    (.one 501 Copies.chunk00501)) (.one 503 Copies.chunk00503)) (.fork 504 (.one 504 Copies.chunk00504) (.one 505
    Copies.chunk00505)))) (.fork 511 (.fork 508 (.fork 507 (.fork 506 (.one 506 Copies.chunk00506) (.one 507
    Copies.chunk00507)) (.one 508 Copies.chunk00508)) (.fork 510 (.fork 509 (.one 509 Copies.chunk00509) (.one 510
    Copies.chunk00510)) (.one 511 Copies.chunk00511))) (.fork 921 (.fork 513 (.fork 512 (.one 512 Copies.chunk00512)
    (.one 513 Copies.chunk00513)) (.one 921 Copies.chunk00921)) (.fork 922 (.one 922 Copies.chunk00922) (.one 923
    Copies.chunk00923)))))
  label := ChunkTree.get (.one 71 Labels.chunk00071)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 324608 to 324615. -/
theorem rows000 : run test 324608 8 = true := by decide +kernel
/-- Rows 324616 to 324623. -/
theorem rows001 : run test 324616 8 = true := by decide +kernel
/-- Rows 324624 to 324631. -/
theorem rows002 : run test 324624 8 = true := by decide +kernel
/-- Rows 324632 to 324639. -/
theorem rows003 : run test 324632 8 = true := by decide +kernel
/-- Rows 324640 to 324647. -/
theorem rows004 : run test 324640 8 = true := by decide +kernel
/-- Rows 324648 to 324655. -/
theorem rows005 : run test 324648 8 = true := by decide +kernel
/-- Rows 324656 to 324663. -/
theorem rows006 : run test 324656 8 = true := by decide +kernel
/-- Rows 324664 to 324671. -/
theorem rows007 : run test 324664 8 = true := by decide +kernel
/-- Rows 324672 to 324679. -/
theorem rows008 : run test 324672 8 = true := by decide +kernel
/-- Rows 324680 to 324687. -/
theorem rows009 : run test 324680 8 = true := by decide +kernel
/-- Rows 324688 to 324695. -/
theorem rows010 : run test 324688 8 = true := by decide +kernel
/-- Rows 324696 to 324703. -/
theorem rows011 : run test 324696 8 = true := by decide +kernel
/-- Rows 324704 to 324711. -/
theorem rows012 : run test 324704 8 = true := by decide +kernel
/-- Rows 324712 to 324719. -/
theorem rows013 : run test 324712 8 = true := by decide +kernel
/-- Rows 324720 to 324727. -/
theorem rows014 : run test 324720 8 = true := by decide +kernel
/-- Rows 324728 to 324735. -/
theorem rows015 : run test 324728 8 = true := by decide +kernel
/-- Rows 324736 to 324743. -/
theorem rows016 : run test 324736 8 = true := by decide +kernel
/-- Rows 324744 to 324751. -/
theorem rows017 : run test 324744 8 = true := by decide +kernel
/-- Rows 324752 to 324759. -/
theorem rows018 : run test 324752 8 = true := by decide +kernel
/-- Rows 324760 to 324767. -/
theorem rows019 : run test 324760 8 = true := by decide +kernel
/-- Rows 324768 to 324775. -/
theorem rows020 : run test 324768 8 = true := by decide +kernel
/-- Rows 324776 to 324783. -/
theorem rows021 : run test 324776 8 = true := by decide +kernel
/-- Rows 324784 to 324791. -/
theorem rows022 : run test 324784 8 = true := by decide +kernel
/-- Rows 324792 to 324799. -/
theorem rows023 : run test 324792 8 = true := by decide +kernel
/-- Rows 324800 to 324807. -/
theorem rows024 : run test 324800 8 = true := by decide +kernel
/-- Rows 324808 to 324815. -/
theorem rows025 : run test 324808 8 = true := by decide +kernel
/-- Rows 324816 to 324823. -/
theorem rows026 : run test 324816 8 = true := by decide +kernel
/-- Rows 324824 to 324831. -/
theorem rows027 : run test 324824 8 = true := by decide +kernel
/-- Rows 324832 to 324839. -/
theorem rows028 : run test 324832 8 = true := by decide +kernel
/-- Rows 324840 to 324847. -/
theorem rows029 : run test 324840 8 = true := by decide +kernel
/-- Rows 324848 to 324855. -/
theorem rows030 : run test 324848 8 = true := by decide +kernel
/-- Rows 324856 to 324863. -/
theorem rows031 : run test 324856 8 = true := by decide +kernel
/-- Rows 324864 to 324871. -/
theorem rows032 : run test 324864 8 = true := by decide +kernel
/-- Rows 324872 to 324879. -/
theorem rows033 : run test 324872 8 = true := by decide +kernel
/-- Rows 324880 to 324887. -/
theorem rows034 : run test 324880 8 = true := by decide +kernel
/-- Rows 324888 to 324895. -/
theorem rows035 : run test 324888 8 = true := by decide +kernel
/-- Rows 324896 to 324903. -/
theorem rows036 : run test 324896 8 = true := by decide +kernel
/-- Rows 324904 to 324911. -/
theorem rows037 : run test 324904 8 = true := by decide +kernel
/-- Rows 324912 to 324919. -/
theorem rows038 : run test 324912 8 = true := by decide +kernel
/-- Rows 324920 to 324927. -/
theorem rows039 : run test 324920 8 = true := by decide +kernel
/-- Rows 324928 to 324935. -/
theorem rows040 : run test 324928 8 = true := by decide +kernel
/-- Rows 324936 to 324943. -/
theorem rows041 : run test 324936 8 = true := by decide +kernel
/-- Rows 324944 to 324951. -/
theorem rows042 : run test 324944 8 = true := by decide +kernel
/-- Rows 324952 to 324959. -/
theorem rows043 : run test 324952 8 = true := by decide +kernel
/-- Rows 324960 to 324967. -/
theorem rows044 : run test 324960 8 = true := by decide +kernel
/-- Rows 324968 to 324975. -/
theorem rows045 : run test 324968 8 = true := by decide +kernel
/-- Rows 324976 to 324983. -/
theorem rows046 : run test 324976 8 = true := by decide +kernel
/-- Rows 324984 to 324991. -/
theorem rows047 : run test 324984 8 = true := by decide +kernel
/-- Rows 324992 to 324999. -/
theorem rows048 : run test 324992 8 = true := by decide +kernel
/-- Rows 325000 to 325007. -/
theorem rows049 : run test 325000 8 = true := by decide +kernel
/-- Rows 325008 to 325015. -/
theorem rows050 : run test 325008 8 = true := by decide +kernel
/-- Rows 325016 to 325023. -/
theorem rows051 : run test 325016 8 = true := by decide +kernel
/-- Rows 325024 to 325031. -/
theorem rows052 : run test 325024 8 = true := by decide +kernel
/-- Rows 325032 to 325039. -/
theorem rows053 : run test 325032 8 = true := by decide +kernel
/-- Rows 325040 to 325047. -/
theorem rows054 : run test 325040 8 = true := by decide +kernel
/-- Rows 325048 to 325055. -/
theorem rows055 : run test 325048 8 = true := by decide +kernel
/-- Rows 325056 to 325063. -/
theorem rows056 : run test 325056 8 = true := by decide +kernel
/-- Rows 325064 to 325071. -/
theorem rows057 : run test 325064 8 = true := by decide +kernel
/-- Rows 325072 to 325079. -/
theorem rows058 : run test 325072 8 = true := by decide +kernel
/-- Rows 325080 to 325087. -/
theorem rows059 : run test 325080 8 = true := by decide +kernel
/-- Rows 325088 to 325095. -/
theorem rows060 : run test 325088 8 = true := by decide +kernel
/-- Rows 325096 to 325103. -/
theorem rows061 : run test 325096 8 = true := by decide +kernel
/-- Rows 325104 to 325111. -/
theorem rows062 : run test 325104 8 = true := by decide +kernel
/-- Rows 325112 to 325119. -/
theorem rows063 : run test 325112 8 = true := by decide +kernel
/-- Rows 325120 to 325127. -/
theorem rows064 : run test 325120 8 = true := by decide +kernel
/-- Rows 325128 to 325135. -/
theorem rows065 : run test 325128 8 = true := by decide +kernel
/-- Rows 325136 to 325143. -/
theorem rows066 : run test 325136 8 = true := by decide +kernel
/-- Rows 325144 to 325151. -/
theorem rows067 : run test 325144 8 = true := by decide +kernel
/-- Rows 325152 to 325159. -/
theorem rows068 : run test 325152 8 = true := by decide +kernel
/-- Rows 325160 to 325167. -/
theorem rows069 : run test 325160 8 = true := by decide +kernel
/-- Rows 325168 to 325175. -/
theorem rows070 : run test 325168 8 = true := by decide +kernel
/-- Rows 325176 to 325183. -/
theorem rows071 : run test 325176 8 = true := by decide +kernel
/-- Rows 325184 to 325191. -/
theorem rows072 : run test 325184 8 = true := by decide +kernel
/-- Rows 325192 to 325199. -/
theorem rows073 : run test 325192 8 = true := by decide +kernel
/-- Rows 325200 to 325207. -/
theorem rows074 : run test 325200 8 = true := by decide +kernel
/-- Rows 325208 to 325215. -/
theorem rows075 : run test 325208 8 = true := by decide +kernel
/-- Rows 325216 to 325223. -/
theorem rows076 : run test 325216 8 = true := by decide +kernel
/-- Rows 325224 to 325231. -/
theorem rows077 : run test 325224 8 = true := by decide +kernel
/-- Rows 325232 to 325239. -/
theorem rows078 : run test 325232 8 = true := by decide +kernel
/-- Rows 325240 to 325247. -/
theorem rows079 : run test 325240 8 = true := by decide +kernel
/-- Rows 325248 to 325255. -/
theorem rows080 : run test 325248 8 = true := by decide +kernel
/-- Rows 325256 to 325263. -/
theorem rows081 : run test 325256 8 = true := by decide +kernel
/-- Rows 325264 to 325271. -/
theorem rows082 : run test 325264 8 = true := by decide +kernel
/-- Rows 325272 to 325279. -/
theorem rows083 : run test 325272 8 = true := by decide +kernel
/-- Rows 325280 to 325287. -/
theorem rows084 : run test 325280 8 = true := by decide +kernel
/-- Rows 325288 to 325295. -/
theorem rows085 : run test 325288 8 = true := by decide +kernel
/-- Rows 325296 to 325303. -/
theorem rows086 : run test 325296 8 = true := by decide +kernel
/-- Rows 325304 to 325311. -/
theorem rows087 : run test 325304 8 = true := by decide +kernel
/-- Rows 325312 to 325319. -/
theorem rows088 : run test 325312 8 = true := by decide +kernel
/-- Rows 325320 to 325327. -/
theorem rows089 : run test 325320 8 = true := by decide +kernel
/-- Rows 325328 to 325335. -/
theorem rows090 : run test 325328 8 = true := by decide +kernel
/-- Rows 325336 to 325343. -/
theorem rows091 : run test 325336 8 = true := by decide +kernel
/-- Rows 325344 to 325351. -/
theorem rows092 : run test 325344 8 = true := by decide +kernel
/-- Rows 325352 to 325359. -/
theorem rows093 : run test 325352 8 = true := by decide +kernel
/-- Rows 325360 to 325367. -/
theorem rows094 : run test 325360 8 = true := by decide +kernel
/-- Rows 325368 to 325375. -/
theorem rows095 : run test 325368 8 = true := by decide +kernel
/-- Rows 325376 to 325383. -/
theorem rows096 : run test 325376 8 = true := by decide +kernel
/-- Rows 325384 to 325391. -/
theorem rows097 : run test 325384 8 = true := by decide +kernel
/-- Rows 325392 to 325399. -/
theorem rows098 : run test 325392 8 = true := by decide +kernel
/-- Rows 325400 to 325407. -/
theorem rows099 : run test 325400 8 = true := by decide +kernel
/-- Rows 325408 to 325415. -/
theorem rows100 : run test 325408 8 = true := by decide +kernel
/-- Rows 325416 to 325423. -/
theorem rows101 : run test 325416 8 = true := by decide +kernel
/-- Rows 325424 to 325431. -/
theorem rows102 : run test 325424 8 = true := by decide +kernel
/-- Rows 325432 to 325439. -/
theorem rows103 : run test 325432 8 = true := by decide +kernel
/-- Rows 325440 to 325447. -/
theorem rows104 : run test 325440 8 = true := by decide +kernel
/-- Rows 325448 to 325455. -/
theorem rows105 : run test 325448 8 = true := by decide +kernel
/-- Rows 325456 to 325463. -/
theorem rows106 : run test 325456 8 = true := by decide +kernel
/-- Rows 325464 to 325471. -/
theorem rows107 : run test 325464 8 = true := by decide +kernel
/-- Rows 325472 to 325479. -/
theorem rows108 : run test 325472 8 = true := by decide +kernel
/-- Rows 325480 to 325487. -/
theorem rows109 : run test 325480 8 = true := by decide +kernel
/-- Rows 325488 to 325495. -/
theorem rows110 : run test 325488 8 = true := by decide +kernel
/-- Rows 325496 to 325503. -/
theorem rows111 : run test 325496 8 = true := by decide +kernel
/-- Rows 325504 to 325511. -/
theorem rows112 : run test 325504 8 = true := by decide +kernel
/-- Rows 325512 to 325519. -/
theorem rows113 : run test 325512 8 = true := by decide +kernel
/-- Rows 325520 to 325527. -/
theorem rows114 : run test 325520 8 = true := by decide +kernel
/-- Rows 325528 to 325535. -/
theorem rows115 : run test 325528 8 = true := by decide +kernel
/-- Rows 325536 to 325543. -/
theorem rows116 : run test 325536 8 = true := by decide +kernel
/-- Rows 325544 to 325551. -/
theorem rows117 : run test 325544 8 = true := by decide +kernel
/-- Rows 325552 to 325559. -/
theorem rows118 : run test 325552 8 = true := by decide +kernel
/-- Rows 325560 to 325567. -/
theorem rows119 : run test 325560 8 = true := by decide +kernel
/-- Rows 325568 to 325575. -/
theorem rows120 : run test 325568 8 = true := by decide +kernel
/-- Rows 325576 to 325583. -/
theorem rows121 : run test 325576 8 = true := by decide +kernel
/-- Rows 325584 to 325591. -/
theorem rows122 : run test 325584 8 = true := by decide +kernel
/-- Rows 325592 to 325599. -/
theorem rows123 : run test 325592 8 = true := by decide +kernel
/-- Rows 325600 to 325607. -/
theorem rows124 : run test 325600 8 = true := by decide +kernel
/-- Rows 325608 to 325615. -/
theorem rows125 : run test 325608 8 = true := by decide +kernel
/-- Rows 325616 to 325623. -/
theorem rows126 : run test 325616 8 = true := by decide +kernel
/-- Rows 325624 to 325631. -/
theorem rows127 : run test 325624 8 = true := by decide +kernel

/-- Rows 324608 to 324735 pass. -/
theorem upto0016 : Upto test 324608 128 :=
  Upto.nil (p := test) (a := 324608) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 324608 to 324863 pass. -/
theorem upto0032 : Upto test 324608 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 324608 to 324991 pass. -/
theorem upto0048 : Upto test 324608 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 324608 to 325119 pass. -/
theorem upto0064 : Upto test 324608 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 324608 to 325247 pass. -/
theorem upto0080 : Upto test 324608 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 324608 to 325375 pass. -/
theorem upto0096 : Upto test 324608 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 324608 to 325503 pass. -/
theorem upto0112 : Upto test 324608 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 324608 to 325631 pass. -/
theorem rows : Upto test 324608 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part317
