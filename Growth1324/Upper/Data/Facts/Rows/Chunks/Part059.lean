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
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part037

/-! Rows 60416 to 61439 of the row test, window 59 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part059` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part059
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[13,14,61,62,67,235,236,237,238,239],[59],[1,7,8,29,30],[447,448,449,
    450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,1974,1975,1976,1977,1978,1979,1980,1981,1982,1983,
    1984,1985,1986,1987,1988,1989,1990,1991,1992,2161,2162,2164,2165,2168,2170,2174,2893,2894,2895,2896,2897,2898,
    2899,2900,2901,2902,2903,2904,2905,2906,2907,2908,2909],[1,7,8,29,30],[123,124,125,126,127,128,129,130,131,209,
    210,235,236,237],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 67 (.fork 61 (.fork 14 (.fork 13 (.one 13 Edges.chunk00013) (.one 14
    Edges.chunk00014)) (.one 61 Edges.chunk00061)) (.fork 62 (.one 62 Edges.chunk00062) (.one 67 Edges.chunk00067)))
    (.fork 237 (.fork 236 (.fork 235 (.one 235 Edges.chunk00235) (.one 236 Edges.chunk00236)) (.one 237
    Edges.chunk00237)) (.fork 238 (.one 238 Edges.chunk00238) (.one 239 Edges.chunk00239))))
  gauge := ChunkTree.get (.one 59 Gauges.chunk00059)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 29 (.one 29 OutputStarts.chunk00029) (.one 30
    OutputStarts.chunk00030)))
  out := ChunkTree.get (.fork 1985 (.fork 462 (.fork 454 (.fork 450 (.fork 448 (.fork 447 (.one 447
    Outputs.chunk00447) (.one 448 Outputs.chunk00448)) (.fork 449 (.one 449 Outputs.chunk00449) (.one 450
    Outputs.chunk00450))) (.fork 452 (.fork 451 (.one 451 Outputs.chunk00451) (.one 452 Outputs.chunk00452))
    (.fork 453 (.one 453 Outputs.chunk00453) (.one 454 Outputs.chunk00454)))) (.fork 458 (.fork 456 (.fork 455
    (.one 455 Outputs.chunk00455) (.one 456 Outputs.chunk00456)) (.fork 457 (.one 457 Outputs.chunk00457) (.one 458
    Outputs.chunk00458))) (.fork 460 (.fork 459 (.one 459 Outputs.chunk00459) (.one 460 Outputs.chunk00460))
    (.fork 461 (.one 461 Outputs.chunk00461) (.one 462 Outputs.chunk00462))))) (.fork 1978 (.fork 1974 (.fork 464
    (.fork 463 (.one 463 Outputs.chunk00463) (.one 464 Outputs.chunk00464)) (.fork 465 (.one 465 Outputs.chunk00465)
    (.one 1974 Outputs.chunk01974))) (.fork 1976 (.fork 1975 (.one 1975 Outputs.chunk01975) (.one 1976
    Outputs.chunk01976)) (.fork 1977 (.one 1977 Outputs.chunk01977) (.one 1978 Outputs.chunk01978)))) (.fork 1982
    (.fork 1980 (.fork 1979 (.one 1979 Outputs.chunk01979) (.one 1980 Outputs.chunk01980)) (.fork 1981 (.one 1981
    Outputs.chunk01981) (.one 1982 Outputs.chunk01982))) (.fork 1984 (.fork 1983 (.one 1983 Outputs.chunk01983)
    (.one 1984 Outputs.chunk01984)) (.one 1985 Outputs.chunk01985))))) (.fork 2894 (.fork 2161 (.fork 1989
    (.fork 1987 (.fork 1986 (.one 1986 Outputs.chunk01986) (.one 1987 Outputs.chunk01987)) (.fork 1988 (.one 1988
    Outputs.chunk01988) (.one 1989 Outputs.chunk01989))) (.fork 1991 (.fork 1990 (.one 1990 Outputs.chunk01990)
    (.one 1991 Outputs.chunk01991)) (.fork 1992 (.one 1992 Outputs.chunk01992) (.one 2161 Outputs.chunk02161))))
    (.fork 2168 (.fork 2164 (.fork 2162 (.one 2162 Outputs.chunk02162) (.one 2164 Outputs.chunk02164)) (.fork 2165
    (.one 2165 Outputs.chunk02165) (.one 2168 Outputs.chunk02168))) (.fork 2174 (.fork 2170 (.one 2170
    Outputs.chunk02170) (.one 2174 Outputs.chunk02174)) (.fork 2893 (.one 2893 Outputs.chunk02893) (.one 2894
    Outputs.chunk02894))))) (.fork 2902 (.fork 2898 (.fork 2896 (.fork 2895 (.one 2895 Outputs.chunk02895) (.one 2896
    Outputs.chunk02896)) (.fork 2897 (.one 2897 Outputs.chunk02897) (.one 2898 Outputs.chunk02898))) (.fork 2900
    (.fork 2899 (.one 2899 Outputs.chunk02899) (.one 2900 Outputs.chunk02900)) (.fork 2901 (.one 2901
    Outputs.chunk02901) (.one 2902 Outputs.chunk02902)))) (.fork 2906 (.fork 2904 (.fork 2903 (.one 2903
    Outputs.chunk02903) (.one 2904 Outputs.chunk02904)) (.fork 2905 (.one 2905 Outputs.chunk02905) (.one 2906
    Outputs.chunk02906))) (.fork 2908 (.fork 2907 (.one 2907 Outputs.chunk02907) (.one 2908 Outputs.chunk02908))
    (.one 2909 Outputs.chunk02909))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007))
    (.one 8 CopyStarts.chunk00008)) (.fork 29 (.one 29 CopyStarts.chunk00029) (.one 30 CopyStarts.chunk00030)))
  copy := ChunkTree.get (.fork 129 (.fork 126 (.fork 124 (.fork 123 (.one 123 Copies.chunk00123) (.one 124
    Copies.chunk00124)) (.fork 125 (.one 125 Copies.chunk00125) (.one 126 Copies.chunk00126))) (.fork 128 (.fork 127
    (.one 127 Copies.chunk00127) (.one 128 Copies.chunk00128)) (.one 129 Copies.chunk00129))) (.fork 210 (.fork 131
    (.fork 130 (.one 130 Copies.chunk00130) (.one 131 Copies.chunk00131)) (.fork 209 (.one 209 Copies.chunk00209)
    (.one 210 Copies.chunk00210))) (.fork 236 (.fork 235 (.one 235 Copies.chunk00235) (.one 236 Copies.chunk00236))
    (.one 237 Copies.chunk00237))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 60416 to 60423. -/
theorem rows000 : run test 60416 8 = true := by decide +kernel
/-- Rows 60424 to 60431. -/
theorem rows001 : run test 60424 8 = true := by decide +kernel
/-- Rows 60432 to 60439. -/
theorem rows002 : run test 60432 8 = true := by decide +kernel
/-- Rows 60440 to 60447. -/
theorem rows003 : run test 60440 8 = true := by decide +kernel
/-- Rows 60448 to 60455. -/
theorem rows004 : run test 60448 8 = true := by decide +kernel
/-- Rows 60456 to 60463. -/
theorem rows005 : run test 60456 8 = true := by decide +kernel
/-- Rows 60464 to 60471. -/
theorem rows006 : run test 60464 8 = true := by decide +kernel
/-- Rows 60472 to 60479. -/
theorem rows007 : run test 60472 8 = true := by decide +kernel
/-- Rows 60480 to 60487. -/
theorem rows008 : run test 60480 8 = true := by decide +kernel
/-- Rows 60488 to 60495. -/
theorem rows009 : run test 60488 8 = true := by decide +kernel
/-- Rows 60496 to 60503. -/
theorem rows010 : run test 60496 8 = true := by decide +kernel
/-- Rows 60504 to 60511. -/
theorem rows011 : run test 60504 8 = true := by decide +kernel
/-- Rows 60512 to 60519. -/
theorem rows012 : run test 60512 8 = true := by decide +kernel
/-- Rows 60520 to 60527. -/
theorem rows013 : run test 60520 8 = true := by decide +kernel
/-- Rows 60528 to 60535. -/
theorem rows014 : run test 60528 8 = true := by decide +kernel
/-- Rows 60536 to 60543. -/
theorem rows015 : run test 60536 8 = true := by decide +kernel
/-- Rows 60544 to 60551. -/
theorem rows016 : run test 60544 8 = true := by decide +kernel
/-- Rows 60552 to 60559. -/
theorem rows017 : run test 60552 8 = true := by decide +kernel
/-- Rows 60560 to 60567. -/
theorem rows018 : run test 60560 8 = true := by decide +kernel
/-- Rows 60568 to 60575. -/
theorem rows019 : run test 60568 8 = true := by decide +kernel
/-- Rows 60576 to 60583. -/
theorem rows020 : run test 60576 8 = true := by decide +kernel
/-- Rows 60584 to 60591. -/
theorem rows021 : run test 60584 8 = true := by decide +kernel
/-- Rows 60592 to 60599. -/
theorem rows022 : run test 60592 8 = true := by decide +kernel
/-- Rows 60600 to 60607. -/
theorem rows023 : run test 60600 8 = true := by decide +kernel
/-- Rows 60608 to 60615. -/
theorem rows024 : run test 60608 8 = true := by decide +kernel
/-- Rows 60616 to 60623. -/
theorem rows025 : run test 60616 8 = true := by decide +kernel
/-- Rows 60624 to 60631. -/
theorem rows026 : run test 60624 8 = true := by decide +kernel
/-- Rows 60632 to 60639. -/
theorem rows027 : run test 60632 8 = true := by decide +kernel
/-- Rows 60640 to 60647. -/
theorem rows028 : run test 60640 8 = true := by decide +kernel
/-- Rows 60648 to 60655. -/
theorem rows029 : run test 60648 8 = true := by decide +kernel
/-- Rows 60656 to 60663. -/
theorem rows030 : run test 60656 8 = true := by decide +kernel
/-- Rows 60664 to 60671. -/
theorem rows031 : run test 60664 8 = true := by decide +kernel
/-- Rows 60672 to 60679. -/
theorem rows032 : run test 60672 8 = true := by decide +kernel
/-- Rows 60680 to 60687. -/
theorem rows033 : run test 60680 8 = true := by decide +kernel
/-- Rows 60688 to 60695. -/
theorem rows034 : run test 60688 8 = true := by decide +kernel
/-- Rows 60696 to 60703. -/
theorem rows035 : run test 60696 8 = true := by decide +kernel
/-- Rows 60704 to 60711. -/
theorem rows036 : run test 60704 8 = true := by decide +kernel
/-- Rows 60712 to 60719. -/
theorem rows037 : run test 60712 8 = true := by decide +kernel
/-- Rows 60720 to 60727. -/
theorem rows038 : run test 60720 8 = true := by decide +kernel
/-- Rows 60728 to 60735. -/
theorem rows039 : run test 60728 8 = true := by decide +kernel
/-- Rows 60736 to 60743. -/
theorem rows040 : run test 60736 8 = true := by decide +kernel
/-- Rows 60744 to 60751. -/
theorem rows041 : run test 60744 8 = true := by decide +kernel
/-- Rows 60752 to 60759. -/
theorem rows042 : run test 60752 8 = true := by decide +kernel
/-- Rows 60760 to 60767. -/
theorem rows043 : run test 60760 8 = true := by decide +kernel
/-- Rows 60768 to 60775. -/
theorem rows044 : run test 60768 8 = true := by decide +kernel
/-- Rows 60776 to 60783. -/
theorem rows045 : run test 60776 8 = true := by decide +kernel
/-- Rows 60784 to 60791. -/
theorem rows046 : run test 60784 8 = true := by decide +kernel
/-- Rows 60792 to 60799. -/
theorem rows047 : run test 60792 8 = true := by decide +kernel
/-- Rows 60800 to 60807. -/
theorem rows048 : run test 60800 8 = true := by decide +kernel
/-- Rows 60808 to 60815. -/
theorem rows049 : run test 60808 8 = true := by decide +kernel
/-- Rows 60816 to 60823. -/
theorem rows050 : run test 60816 8 = true := by decide +kernel
/-- Rows 60824 to 60831. -/
theorem rows051 : run test 60824 8 = true := by decide +kernel
/-- Rows 60832 to 60839. -/
theorem rows052 : run test 60832 8 = true := by decide +kernel
/-- Rows 60840 to 60847. -/
theorem rows053 : run test 60840 8 = true := by decide +kernel
/-- Rows 60848 to 60855. -/
theorem rows054 : run test 60848 8 = true := by decide +kernel
/-- Rows 60856 to 60863. -/
theorem rows055 : run test 60856 8 = true := by decide +kernel
/-- Rows 60864 to 60871. -/
theorem rows056 : run test 60864 8 = true := by decide +kernel
/-- Rows 60872 to 60879. -/
theorem rows057 : run test 60872 8 = true := by decide +kernel
/-- Rows 60880 to 60887. -/
theorem rows058 : run test 60880 8 = true := by decide +kernel
/-- Rows 60888 to 60895. -/
theorem rows059 : run test 60888 8 = true := by decide +kernel
/-- Rows 60896 to 60903. -/
theorem rows060 : run test 60896 8 = true := by decide +kernel
/-- Rows 60904 to 60911. -/
theorem rows061 : run test 60904 8 = true := by decide +kernel
/-- Rows 60912 to 60919. -/
theorem rows062 : run test 60912 8 = true := by decide +kernel
/-- Rows 60920 to 60927. -/
theorem rows063 : run test 60920 8 = true := by decide +kernel
/-- Rows 60928 to 60935. -/
theorem rows064 : run test 60928 8 = true := by decide +kernel
/-- Rows 60936 to 60943. -/
theorem rows065 : run test 60936 8 = true := by decide +kernel
/-- Rows 60944 to 60951. -/
theorem rows066 : run test 60944 8 = true := by decide +kernel
/-- Rows 60952 to 60959. -/
theorem rows067 : run test 60952 8 = true := by decide +kernel
/-- Rows 60960 to 60967. -/
theorem rows068 : run test 60960 8 = true := by decide +kernel
/-- Rows 60968 to 60975. -/
theorem rows069 : run test 60968 8 = true := by decide +kernel
/-- Rows 60976 to 60983. -/
theorem rows070 : run test 60976 8 = true := by decide +kernel
/-- Rows 60984 to 60991. -/
theorem rows071 : run test 60984 8 = true := by decide +kernel
/-- Rows 60992 to 60999. -/
theorem rows072 : run test 60992 8 = true := by decide +kernel
/-- Rows 61000 to 61007. -/
theorem rows073 : run test 61000 8 = true := by decide +kernel
/-- Rows 61008 to 61015. -/
theorem rows074 : run test 61008 8 = true := by decide +kernel
/-- Rows 61016 to 61023. -/
theorem rows075 : run test 61016 8 = true := by decide +kernel
/-- Rows 61024 to 61031. -/
theorem rows076 : run test 61024 8 = true := by decide +kernel
/-- Rows 61032 to 61039. -/
theorem rows077 : run test 61032 8 = true := by decide +kernel
/-- Rows 61040 to 61047. -/
theorem rows078 : run test 61040 8 = true := by decide +kernel
/-- Rows 61048 to 61055. -/
theorem rows079 : run test 61048 8 = true := by decide +kernel
/-- Rows 61056 to 61063. -/
theorem rows080 : run test 61056 8 = true := by decide +kernel
/-- Rows 61064 to 61071. -/
theorem rows081 : run test 61064 8 = true := by decide +kernel
/-- Rows 61072 to 61079. -/
theorem rows082 : run test 61072 8 = true := by decide +kernel
/-- Rows 61080 to 61087. -/
theorem rows083 : run test 61080 8 = true := by decide +kernel
/-- Rows 61088 to 61095. -/
theorem rows084 : run test 61088 8 = true := by decide +kernel
/-- Rows 61096 to 61103. -/
theorem rows085 : run test 61096 8 = true := by decide +kernel
/-- Rows 61104 to 61111. -/
theorem rows086 : run test 61104 8 = true := by decide +kernel
/-- Rows 61112 to 61119. -/
theorem rows087 : run test 61112 8 = true := by decide +kernel
/-- Rows 61120 to 61127. -/
theorem rows088 : run test 61120 8 = true := by decide +kernel
/-- Rows 61128 to 61135. -/
theorem rows089 : run test 61128 8 = true := by decide +kernel
/-- Rows 61136 to 61143. -/
theorem rows090 : run test 61136 8 = true := by decide +kernel
/-- Rows 61144 to 61151. -/
theorem rows091 : run test 61144 8 = true := by decide +kernel
/-- Rows 61152 to 61159. -/
theorem rows092 : run test 61152 8 = true := by decide +kernel
/-- Rows 61160 to 61167. -/
theorem rows093 : run test 61160 8 = true := by decide +kernel
/-- Rows 61168 to 61175. -/
theorem rows094 : run test 61168 8 = true := by decide +kernel
/-- Rows 61176 to 61183. -/
theorem rows095 : run test 61176 8 = true := by decide +kernel
/-- Rows 61184 to 61191. -/
theorem rows096 : run test 61184 8 = true := by decide +kernel
/-- Rows 61192 to 61199. -/
theorem rows097 : run test 61192 8 = true := by decide +kernel
/-- Rows 61200 to 61207. -/
theorem rows098 : run test 61200 8 = true := by decide +kernel
/-- Rows 61208 to 61215. -/
theorem rows099 : run test 61208 8 = true := by decide +kernel
/-- Rows 61216 to 61223. -/
theorem rows100 : run test 61216 8 = true := by decide +kernel
/-- Rows 61224 to 61231. -/
theorem rows101 : run test 61224 8 = true := by decide +kernel
/-- Rows 61232 to 61239. -/
theorem rows102 : run test 61232 8 = true := by decide +kernel
/-- Rows 61240 to 61247. -/
theorem rows103 : run test 61240 8 = true := by decide +kernel
/-- Rows 61248 to 61255. -/
theorem rows104 : run test 61248 8 = true := by decide +kernel
/-- Rows 61256 to 61263. -/
theorem rows105 : run test 61256 8 = true := by decide +kernel
/-- Rows 61264 to 61271. -/
theorem rows106 : run test 61264 8 = true := by decide +kernel
/-- Rows 61272 to 61279. -/
theorem rows107 : run test 61272 8 = true := by decide +kernel
/-- Rows 61280 to 61287. -/
theorem rows108 : run test 61280 8 = true := by decide +kernel
/-- Rows 61288 to 61295. -/
theorem rows109 : run test 61288 8 = true := by decide +kernel
/-- Rows 61296 to 61303. -/
theorem rows110 : run test 61296 8 = true := by decide +kernel
/-- Rows 61304 to 61311. -/
theorem rows111 : run test 61304 8 = true := by decide +kernel
/-- Rows 61312 to 61319. -/
theorem rows112 : run test 61312 8 = true := by decide +kernel
/-- Rows 61320 to 61327. -/
theorem rows113 : run test 61320 8 = true := by decide +kernel
/-- Rows 61328 to 61335. -/
theorem rows114 : run test 61328 8 = true := by decide +kernel
/-- Rows 61336 to 61343. -/
theorem rows115 : run test 61336 8 = true := by decide +kernel
/-- Rows 61344 to 61351. -/
theorem rows116 : run test 61344 8 = true := by decide +kernel
/-- Rows 61352 to 61359. -/
theorem rows117 : run test 61352 8 = true := by decide +kernel
/-- Rows 61360 to 61367. -/
theorem rows118 : run test 61360 8 = true := by decide +kernel
/-- Rows 61368 to 61375. -/
theorem rows119 : run test 61368 8 = true := by decide +kernel
/-- Rows 61376 to 61383. -/
theorem rows120 : run test 61376 8 = true := by decide +kernel
/-- Rows 61384 to 61391. -/
theorem rows121 : run test 61384 8 = true := by decide +kernel
/-- Rows 61392 to 61399. -/
theorem rows122 : run test 61392 8 = true := by decide +kernel
/-- Rows 61400 to 61407. -/
theorem rows123 : run test 61400 8 = true := by decide +kernel
/-- Rows 61408 to 61415. -/
theorem rows124 : run test 61408 8 = true := by decide +kernel
/-- Rows 61416 to 61423. -/
theorem rows125 : run test 61416 8 = true := by decide +kernel
/-- Rows 61424 to 61431. -/
theorem rows126 : run test 61424 8 = true := by decide +kernel
/-- Rows 61432 to 61439. -/
theorem rows127 : run test 61432 8 = true := by decide +kernel

/-- Rows 60416 to 60543 pass. -/
theorem upto0016 : Upto test 60416 128 :=
  Upto.nil (p := test) (a := 60416) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 60416 to 60671 pass. -/
theorem upto0032 : Upto test 60416 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 60416 to 60799 pass. -/
theorem upto0048 : Upto test 60416 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 60416 to 60927 pass. -/
theorem upto0064 : Upto test 60416 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 60416 to 61055 pass. -/
theorem upto0080 : Upto test 60416 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 60416 to 61183 pass. -/
theorem upto0096 : Upto test 60416 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 60416 to 61311 pass. -/
theorem upto0112 : Upto test 60416 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 60416 to 61439 pass. -/
theorem rows : Upto test 60416 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part059
