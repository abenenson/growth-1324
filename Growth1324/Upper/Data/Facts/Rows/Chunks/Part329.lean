import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part190

/-! Rows 336896 to 337919 of the row test, window 329 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part329` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part329
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[712,715,717,724,725,729,730,731,1158,1159,1160,1162,1163,1310,1311,
    1312,1315,1316,1317,1318,1319],[329],[89,90,91,144,145,163,164,165],[9764,9772,9794,9849,9857,9899,9900,9901,9902,
    9904,9905,9906,9907,9909,9919,9920,9921,9922,9923,9924,9926,9927,9929,9938,9939,9941,13834,13838,13840,13842,
    13845,13846,13847,13858,13859,13860,13861,13862,13863,13864,13865,13866,13867,13868,13869,13870,13871,13873,14833,
    14837,14839,14841,14844,14846,14862,14863,14864,14865,14866,14867,14868,14869,14870,14871,14872,14873,14874,14875,
    14876,14877,14878,14879,14880,14881,14882,14883,14884,14885,14886,14887],[89,90,91,144,145,164,165],[683,684,685,
    686,687,688,693,694,695,696,697,698,699,958,959,961,962],[75],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1160 (.fork 729 (.fork 717 (.fork 715 (.fork 712 (.one 712 Edges.chunk00712) (.one 715
    Edges.chunk00715)) (.one 717 Edges.chunk00717)) (.fork 725 (.fork 724 (.one 724 Edges.chunk00724) (.one 725
    Edges.chunk00725)) (.one 729 Edges.chunk00729))) (.fork 1158 (.fork 731 (.fork 730 (.one 730 Edges.chunk00730)
    (.one 731 Edges.chunk00731)) (.one 1158 Edges.chunk01158)) (.fork 1159 (.one 1159 Edges.chunk01159) (.one 1160
    Edges.chunk01160)))) (.fork 1312 (.fork 1310 (.fork 1163 (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1163
    Edges.chunk01163)) (.one 1310 Edges.chunk01310)) (.fork 1311 (.one 1311 Edges.chunk01311) (.one 1312
    Edges.chunk01312))) (.fork 1317 (.fork 1316 (.fork 1315 (.one 1315 Edges.chunk01315) (.one 1316
    Edges.chunk01316)) (.one 1317 Edges.chunk01317)) (.fork 1318 (.one 1318 Edges.chunk01318) (.one 1319
    Edges.chunk01319)))))
  gauge := ChunkTree.get (.one 329 Gauges.chunk00329)
  start := ChunkTree.get (.fork 144 (.fork 90 (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 90
    OutputStarts.chunk00090)) (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 144 OutputStarts.chunk00144)))
    (.fork 163 (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 163 OutputStarts.chunk00163)) (.fork 164 (.one 164
    OutputStarts.chunk00164) (.one 165 OutputStarts.chunk00165))))
  out := ChunkTree.get (.fork 13864 (.fork 9924 (.fork 9904 (.fork 9857 (.fork 9794 (.fork 9772 (.fork 9764
    (.one 9764 Outputs.chunk09764) (.one 9772 Outputs.chunk09772)) (.one 9794 Outputs.chunk09794)) (.fork 9849
    (.one 9849 Outputs.chunk09849) (.one 9857 Outputs.chunk09857))) (.fork 9901 (.fork 9900 (.fork 9899 (.one 9899
    Outputs.chunk09899) (.one 9900 Outputs.chunk09900)) (.one 9901 Outputs.chunk09901)) (.fork 9902 (.one 9902
    Outputs.chunk09902) (.one 9904 Outputs.chunk09904)))) (.fork 9919 (.fork 9907 (.fork 9906 (.fork 9905 (.one 9905
    Outputs.chunk09905) (.one 9906 Outputs.chunk09906)) (.one 9907 Outputs.chunk09907)) (.fork 9909 (.one 9909
    Outputs.chunk09909) (.one 9919 Outputs.chunk09919))) (.fork 9922 (.fork 9921 (.fork 9920 (.one 9920
    Outputs.chunk09920) (.one 9921 Outputs.chunk09921)) (.one 9922 Outputs.chunk09922)) (.fork 9923 (.one 9923
    Outputs.chunk09923) (.one 9924 Outputs.chunk09924))))) (.fork 13842 (.fork 9939 (.fork 9929 (.fork 9927
    (.fork 9926 (.one 9926 Outputs.chunk09926) (.one 9927 Outputs.chunk09927)) (.one 9929 Outputs.chunk09929))
    (.fork 9938 (.one 9938 Outputs.chunk09938) (.one 9939 Outputs.chunk09939))) (.fork 13838 (.fork 13834 (.fork 9941
    (.one 9941 Outputs.chunk09941) (.one 13834 Outputs.chunk13834)) (.one 13838 Outputs.chunk13838)) (.fork 13840
    (.one 13840 Outputs.chunk13840) (.one 13842 Outputs.chunk13842)))) (.fork 13859 (.fork 13847 (.fork 13846
    (.fork 13845 (.one 13845 Outputs.chunk13845) (.one 13846 Outputs.chunk13846)) (.one 13847 Outputs.chunk13847))
    (.fork 13858 (.one 13858 Outputs.chunk13858) (.one 13859 Outputs.chunk13859))) (.fork 13862 (.fork 13861
    (.fork 13860 (.one 13860 Outputs.chunk13860) (.one 13861 Outputs.chunk13861)) (.one 13862 Outputs.chunk13862))
    (.fork 13863 (.one 13863 Outputs.chunk13863) (.one 13864 Outputs.chunk13864)))))) (.fork 14867 (.fork 14837
    (.fork 13869 (.fork 13867 (.fork 13866 (.fork 13865 (.one 13865 Outputs.chunk13865) (.one 13866
    Outputs.chunk13866)) (.one 13867 Outputs.chunk13867)) (.fork 13868 (.one 13868 Outputs.chunk13868) (.one 13869
    Outputs.chunk13869))) (.fork 13873 (.fork 13871 (.fork 13870 (.one 13870 Outputs.chunk13870) (.one 13871
    Outputs.chunk13871)) (.one 13873 Outputs.chunk13873)) (.fork 14833 (.one 14833 Outputs.chunk14833) (.one 14837
    Outputs.chunk14837)))) (.fork 14862 (.fork 14844 (.fork 14841 (.fork 14839 (.one 14839 Outputs.chunk14839)
    (.one 14841 Outputs.chunk14841)) (.one 14844 Outputs.chunk14844)) (.fork 14846 (.one 14846 Outputs.chunk14846)
    (.one 14862 Outputs.chunk14862))) (.fork 14865 (.fork 14864 (.fork 14863 (.one 14863 Outputs.chunk14863)
    (.one 14864 Outputs.chunk14864)) (.one 14865 Outputs.chunk14865)) (.fork 14866 (.one 14866 Outputs.chunk14866)
    (.one 14867 Outputs.chunk14867))))) (.fork 14877 (.fork 14872 (.fork 14870 (.fork 14869 (.fork 14868 (.one 14868
    Outputs.chunk14868) (.one 14869 Outputs.chunk14869)) (.one 14870 Outputs.chunk14870)) (.fork 14871 (.one 14871
    Outputs.chunk14871) (.one 14872 Outputs.chunk14872))) (.fork 14875 (.fork 14874 (.fork 14873 (.one 14873
    Outputs.chunk14873) (.one 14874 Outputs.chunk14874)) (.one 14875 Outputs.chunk14875)) (.fork 14876 (.one 14876
    Outputs.chunk14876) (.one 14877 Outputs.chunk14877)))) (.fork 14882 (.fork 14880 (.fork 14879 (.fork 14878
    (.one 14878 Outputs.chunk14878) (.one 14879 Outputs.chunk14879)) (.one 14880 Outputs.chunk14880)) (.fork 14881
    (.one 14881 Outputs.chunk14881) (.one 14882 Outputs.chunk14882))) (.fork 14885 (.fork 14884 (.fork 14883
    (.one 14883 Outputs.chunk14883) (.one 14884 Outputs.chunk14884)) (.one 14885 Outputs.chunk14885)) (.fork 14886
    (.one 14886 Outputs.chunk14886) (.one 14887 Outputs.chunk14887)))))))
  cstart := ChunkTree.get (.fork 144 (.fork 90 (.fork 89 (.one 89 CopyStarts.chunk00089) (.one 90
    CopyStarts.chunk00090)) (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 144 CopyStarts.chunk00144))) (.fork 164
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 164 CopyStarts.chunk00164)) (.one 165 CopyStarts.chunk00165)))
  copy := ChunkTree.get (.fork 695 (.fork 687 (.fork 685 (.fork 684 (.fork 683 (.one 683 Copies.chunk00683) (.one 684
    Copies.chunk00684)) (.one 685 Copies.chunk00685)) (.fork 686 (.one 686 Copies.chunk00686) (.one 687
    Copies.chunk00687))) (.fork 693 (.fork 688 (.one 688 Copies.chunk00688) (.one 693 Copies.chunk00693)) (.fork 694
    (.one 694 Copies.chunk00694) (.one 695 Copies.chunk00695)))) (.fork 699 (.fork 697 (.fork 696 (.one 696
    Copies.chunk00696) (.one 697 Copies.chunk00697)) (.fork 698 (.one 698 Copies.chunk00698) (.one 699
    Copies.chunk00699))) (.fork 959 (.fork 958 (.one 958 Copies.chunk00958) (.one 959 Copies.chunk00959)) (.fork 961
    (.one 961 Copies.chunk00961) (.one 962 Copies.chunk00962)))))
  label := ChunkTree.get (.one 75 Labels.chunk00075)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 336896 to 336903. -/
theorem rows000 : run test 336896 8 = true := by decide +kernel
/-- Rows 336904 to 336911. -/
theorem rows001 : run test 336904 8 = true := by decide +kernel
/-- Rows 336912 to 336919. -/
theorem rows002 : run test 336912 8 = true := by decide +kernel
/-- Rows 336920 to 336927. -/
theorem rows003 : run test 336920 8 = true := by decide +kernel
/-- Rows 336928 to 336935. -/
theorem rows004 : run test 336928 8 = true := by decide +kernel
/-- Rows 336936 to 336943. -/
theorem rows005 : run test 336936 8 = true := by decide +kernel
/-- Rows 336944 to 336951. -/
theorem rows006 : run test 336944 8 = true := by decide +kernel
/-- Rows 336952 to 336959. -/
theorem rows007 : run test 336952 8 = true := by decide +kernel
/-- Rows 336960 to 336967. -/
theorem rows008 : run test 336960 8 = true := by decide +kernel
/-- Rows 336968 to 336975. -/
theorem rows009 : run test 336968 8 = true := by decide +kernel
/-- Rows 336976 to 336983. -/
theorem rows010 : run test 336976 8 = true := by decide +kernel
/-- Rows 336984 to 336991. -/
theorem rows011 : run test 336984 8 = true := by decide +kernel
/-- Rows 336992 to 336999. -/
theorem rows012 : run test 336992 8 = true := by decide +kernel
/-- Rows 337000 to 337007. -/
theorem rows013 : run test 337000 8 = true := by decide +kernel
/-- Rows 337008 to 337015. -/
theorem rows014 : run test 337008 8 = true := by decide +kernel
/-- Rows 337016 to 337023. -/
theorem rows015 : run test 337016 8 = true := by decide +kernel
/-- Rows 337024 to 337031. -/
theorem rows016 : run test 337024 8 = true := by decide +kernel
/-- Rows 337032 to 337039. -/
theorem rows017 : run test 337032 8 = true := by decide +kernel
/-- Rows 337040 to 337047. -/
theorem rows018 : run test 337040 8 = true := by decide +kernel
/-- Rows 337048 to 337055. -/
theorem rows019 : run test 337048 8 = true := by decide +kernel
/-- Rows 337056 to 337063. -/
theorem rows020 : run test 337056 8 = true := by decide +kernel
/-- Rows 337064 to 337071. -/
theorem rows021 : run test 337064 8 = true := by decide +kernel
/-- Rows 337072 to 337079. -/
theorem rows022 : run test 337072 8 = true := by decide +kernel
/-- Rows 337080 to 337087. -/
theorem rows023 : run test 337080 8 = true := by decide +kernel
/-- Rows 337088 to 337095. -/
theorem rows024 : run test 337088 8 = true := by decide +kernel
/-- Rows 337096 to 337103. -/
theorem rows025 : run test 337096 8 = true := by decide +kernel
/-- Rows 337104 to 337111. -/
theorem rows026 : run test 337104 8 = true := by decide +kernel
/-- Rows 337112 to 337119. -/
theorem rows027 : run test 337112 8 = true := by decide +kernel
/-- Rows 337120 to 337127. -/
theorem rows028 : run test 337120 8 = true := by decide +kernel
/-- Rows 337128 to 337135. -/
theorem rows029 : run test 337128 8 = true := by decide +kernel
/-- Rows 337136 to 337143. -/
theorem rows030 : run test 337136 8 = true := by decide +kernel
/-- Rows 337144 to 337151. -/
theorem rows031 : run test 337144 8 = true := by decide +kernel
/-- Rows 337152 to 337159. -/
theorem rows032 : run test 337152 8 = true := by decide +kernel
/-- Rows 337160 to 337167. -/
theorem rows033 : run test 337160 8 = true := by decide +kernel
/-- Rows 337168 to 337175. -/
theorem rows034 : run test 337168 8 = true := by decide +kernel
/-- Rows 337176 to 337183. -/
theorem rows035 : run test 337176 8 = true := by decide +kernel
/-- Rows 337184 to 337191. -/
theorem rows036 : run test 337184 8 = true := by decide +kernel
/-- Rows 337192 to 337199. -/
theorem rows037 : run test 337192 8 = true := by decide +kernel
/-- Rows 337200 to 337207. -/
theorem rows038 : run test 337200 8 = true := by decide +kernel
/-- Rows 337208 to 337215. -/
theorem rows039 : run test 337208 8 = true := by decide +kernel
/-- Rows 337216 to 337223. -/
theorem rows040 : run test 337216 8 = true := by decide +kernel
/-- Rows 337224 to 337231. -/
theorem rows041 : run test 337224 8 = true := by decide +kernel
/-- Rows 337232 to 337239. -/
theorem rows042 : run test 337232 8 = true := by decide +kernel
/-- Rows 337240 to 337247. -/
theorem rows043 : run test 337240 8 = true := by decide +kernel
/-- Rows 337248 to 337255. -/
theorem rows044 : run test 337248 8 = true := by decide +kernel
/-- Rows 337256 to 337263. -/
theorem rows045 : run test 337256 8 = true := by decide +kernel
/-- Rows 337264 to 337271. -/
theorem rows046 : run test 337264 8 = true := by decide +kernel
/-- Rows 337272 to 337279. -/
theorem rows047 : run test 337272 8 = true := by decide +kernel
/-- Rows 337280 to 337287. -/
theorem rows048 : run test 337280 8 = true := by decide +kernel
/-- Rows 337288 to 337295. -/
theorem rows049 : run test 337288 8 = true := by decide +kernel
/-- Rows 337296 to 337303. -/
theorem rows050 : run test 337296 8 = true := by decide +kernel
/-- Rows 337304 to 337311. -/
theorem rows051 : run test 337304 8 = true := by decide +kernel
/-- Rows 337312 to 337319. -/
theorem rows052 : run test 337312 8 = true := by decide +kernel
/-- Rows 337320 to 337327. -/
theorem rows053 : run test 337320 8 = true := by decide +kernel
/-- Rows 337328 to 337335. -/
theorem rows054 : run test 337328 8 = true := by decide +kernel
/-- Rows 337336 to 337343. -/
theorem rows055 : run test 337336 8 = true := by decide +kernel
/-- Rows 337344 to 337351. -/
theorem rows056 : run test 337344 8 = true := by decide +kernel
/-- Rows 337352 to 337359. -/
theorem rows057 : run test 337352 8 = true := by decide +kernel
/-- Rows 337360 to 337367. -/
theorem rows058 : run test 337360 8 = true := by decide +kernel
/-- Rows 337368 to 337375. -/
theorem rows059 : run test 337368 8 = true := by decide +kernel
/-- Rows 337376 to 337383. -/
theorem rows060 : run test 337376 8 = true := by decide +kernel
/-- Rows 337384 to 337391. -/
theorem rows061 : run test 337384 8 = true := by decide +kernel
/-- Rows 337392 to 337399. -/
theorem rows062 : run test 337392 8 = true := by decide +kernel
/-- Rows 337400 to 337407. -/
theorem rows063 : run test 337400 8 = true := by decide +kernel
/-- Rows 337408 to 337415. -/
theorem rows064 : run test 337408 8 = true := by decide +kernel
/-- Rows 337416 to 337423. -/
theorem rows065 : run test 337416 8 = true := by decide +kernel
/-- Rows 337424 to 337431. -/
theorem rows066 : run test 337424 8 = true := by decide +kernel
/-- Rows 337432 to 337439. -/
theorem rows067 : run test 337432 8 = true := by decide +kernel
/-- Rows 337440 to 337447. -/
theorem rows068 : run test 337440 8 = true := by decide +kernel
/-- Rows 337448 to 337455. -/
theorem rows069 : run test 337448 8 = true := by decide +kernel
/-- Rows 337456 to 337463. -/
theorem rows070 : run test 337456 8 = true := by decide +kernel
/-- Rows 337464 to 337471. -/
theorem rows071 : run test 337464 8 = true := by decide +kernel
/-- Rows 337472 to 337479. -/
theorem rows072 : run test 337472 8 = true := by decide +kernel
/-- Rows 337480 to 337487. -/
theorem rows073 : run test 337480 8 = true := by decide +kernel
/-- Rows 337488 to 337495. -/
theorem rows074 : run test 337488 8 = true := by decide +kernel
/-- Rows 337496 to 337503. -/
theorem rows075 : run test 337496 8 = true := by decide +kernel
/-- Rows 337504 to 337511. -/
theorem rows076 : run test 337504 8 = true := by decide +kernel
/-- Rows 337512 to 337519. -/
theorem rows077 : run test 337512 8 = true := by decide +kernel
/-- Rows 337520 to 337527. -/
theorem rows078 : run test 337520 8 = true := by decide +kernel
/-- Rows 337528 to 337535. -/
theorem rows079 : run test 337528 8 = true := by decide +kernel
/-- Rows 337536 to 337543. -/
theorem rows080 : run test 337536 8 = true := by decide +kernel
/-- Rows 337544 to 337551. -/
theorem rows081 : run test 337544 8 = true := by decide +kernel
/-- Rows 337552 to 337559. -/
theorem rows082 : run test 337552 8 = true := by decide +kernel
/-- Rows 337560 to 337567. -/
theorem rows083 : run test 337560 8 = true := by decide +kernel
/-- Rows 337568 to 337575. -/
theorem rows084 : run test 337568 8 = true := by decide +kernel
/-- Rows 337576 to 337583. -/
theorem rows085 : run test 337576 8 = true := by decide +kernel
/-- Rows 337584 to 337591. -/
theorem rows086 : run test 337584 8 = true := by decide +kernel
/-- Rows 337592 to 337599. -/
theorem rows087 : run test 337592 8 = true := by decide +kernel
/-- Rows 337600 to 337607. -/
theorem rows088 : run test 337600 8 = true := by decide +kernel
/-- Rows 337608 to 337615. -/
theorem rows089 : run test 337608 8 = true := by decide +kernel
/-- Rows 337616 to 337623. -/
theorem rows090 : run test 337616 8 = true := by decide +kernel
/-- Rows 337624 to 337631. -/
theorem rows091 : run test 337624 8 = true := by decide +kernel
/-- Rows 337632 to 337639. -/
theorem rows092 : run test 337632 8 = true := by decide +kernel
/-- Rows 337640 to 337647. -/
theorem rows093 : run test 337640 8 = true := by decide +kernel
/-- Rows 337648 to 337655. -/
theorem rows094 : run test 337648 8 = true := by decide +kernel
/-- Rows 337656 to 337663. -/
theorem rows095 : run test 337656 8 = true := by decide +kernel
/-- Rows 337664 to 337671. -/
theorem rows096 : run test 337664 8 = true := by decide +kernel
/-- Rows 337672 to 337679. -/
theorem rows097 : run test 337672 8 = true := by decide +kernel
/-- Rows 337680 to 337687. -/
theorem rows098 : run test 337680 8 = true := by decide +kernel
/-- Rows 337688 to 337695. -/
theorem rows099 : run test 337688 8 = true := by decide +kernel
/-- Rows 337696 to 337703. -/
theorem rows100 : run test 337696 8 = true := by decide +kernel
/-- Rows 337704 to 337711. -/
theorem rows101 : run test 337704 8 = true := by decide +kernel
/-- Rows 337712 to 337719. -/
theorem rows102 : run test 337712 8 = true := by decide +kernel
/-- Rows 337720 to 337727. -/
theorem rows103 : run test 337720 8 = true := by decide +kernel
/-- Rows 337728 to 337735. -/
theorem rows104 : run test 337728 8 = true := by decide +kernel
/-- Rows 337736 to 337743. -/
theorem rows105 : run test 337736 8 = true := by decide +kernel
/-- Rows 337744 to 337751. -/
theorem rows106 : run test 337744 8 = true := by decide +kernel
/-- Rows 337752 to 337759. -/
theorem rows107 : run test 337752 8 = true := by decide +kernel
/-- Rows 337760 to 337767. -/
theorem rows108 : run test 337760 8 = true := by decide +kernel
/-- Rows 337768 to 337775. -/
theorem rows109 : run test 337768 8 = true := by decide +kernel
/-- Rows 337776 to 337783. -/
theorem rows110 : run test 337776 8 = true := by decide +kernel
/-- Rows 337784 to 337791. -/
theorem rows111 : run test 337784 8 = true := by decide +kernel
/-- Rows 337792 to 337799. -/
theorem rows112 : run test 337792 8 = true := by decide +kernel
/-- Rows 337800 to 337807. -/
theorem rows113 : run test 337800 8 = true := by decide +kernel
/-- Rows 337808 to 337815. -/
theorem rows114 : run test 337808 8 = true := by decide +kernel
/-- Rows 337816 to 337823. -/
theorem rows115 : run test 337816 8 = true := by decide +kernel
/-- Rows 337824 to 337831. -/
theorem rows116 : run test 337824 8 = true := by decide +kernel
/-- Rows 337832 to 337839. -/
theorem rows117 : run test 337832 8 = true := by decide +kernel
/-- Rows 337840 to 337847. -/
theorem rows118 : run test 337840 8 = true := by decide +kernel
/-- Rows 337848 to 337855. -/
theorem rows119 : run test 337848 8 = true := by decide +kernel
/-- Rows 337856 to 337863. -/
theorem rows120 : run test 337856 8 = true := by decide +kernel
/-- Rows 337864 to 337871. -/
theorem rows121 : run test 337864 8 = true := by decide +kernel
/-- Rows 337872 to 337879. -/
theorem rows122 : run test 337872 8 = true := by decide +kernel
/-- Rows 337880 to 337887. -/
theorem rows123 : run test 337880 8 = true := by decide +kernel
/-- Rows 337888 to 337895. -/
theorem rows124 : run test 337888 8 = true := by decide +kernel
/-- Rows 337896 to 337903. -/
theorem rows125 : run test 337896 8 = true := by decide +kernel
/-- Rows 337904 to 337911. -/
theorem rows126 : run test 337904 8 = true := by decide +kernel
/-- Rows 337912 to 337919. -/
theorem rows127 : run test 337912 8 = true := by decide +kernel

/-- Rows 336896 to 337023 pass. -/
theorem upto0016 : Upto test 336896 128 :=
  Upto.nil (p := test) (a := 336896) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 336896 to 337151 pass. -/
theorem upto0032 : Upto test 336896 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 336896 to 337279 pass. -/
theorem upto0048 : Upto test 336896 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 336896 to 337407 pass. -/
theorem upto0064 : Upto test 336896 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 336896 to 337535 pass. -/
theorem upto0080 : Upto test 336896 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 336896 to 337663 pass. -/
theorem upto0096 : Upto test 336896 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 336896 to 337791 pass. -/
theorem upto0112 : Upto test 336896 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 336896 to 337919 pass. -/
theorem rows : Upto test 336896 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part329
