import Growth1324.Upper.Check.Rows.Windows.ChunkSets
import Growth1324.Upper.Check.Rows.Windows.ShortTest
import Growth1324.Upper.Data.Labels.Values.Table

/-! Every label record is clean: its 26 numbers are at most `2^58` in size.
All 6918 records, at most 64 consecutive ones to a declaration. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.CleanLabels
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The test of label record `a`. -/
noncomputable def test (a : Nat) : Bool :=
  WindowLight.clean 20 (Labels.file.get _root_.Decode.labelBytes a)

/-- Records 0 to 63. -/
theorem records0000 : run test 0 64 = true := by decide +kernel
/-- Records 64 to 127. -/
theorem records0001 : run test 64 64 = true := by decide +kernel
/-- Records 128 to 191. -/
theorem records0002 : run test 128 64 = true := by decide +kernel
/-- Records 192 to 255. -/
theorem records0003 : run test 192 64 = true := by decide +kernel
/-- Records 256 to 319. -/
theorem records0004 : run test 256 64 = true := by decide +kernel
/-- Records 320 to 383. -/
theorem records0005 : run test 320 64 = true := by decide +kernel
/-- Records 384 to 447. -/
theorem records0006 : run test 384 64 = true := by decide +kernel
/-- Records 448 to 511. -/
theorem records0007 : run test 448 64 = true := by decide +kernel
/-- Records 512 to 575. -/
theorem records0008 : run test 512 64 = true := by decide +kernel
/-- Records 576 to 639. -/
theorem records0009 : run test 576 64 = true := by decide +kernel
/-- Records 640 to 703. -/
theorem records0010 : run test 640 64 = true := by decide +kernel
/-- Records 704 to 767. -/
theorem records0011 : run test 704 64 = true := by decide +kernel
/-- Records 768 to 831. -/
theorem records0012 : run test 768 64 = true := by decide +kernel
/-- Records 832 to 895. -/
theorem records0013 : run test 832 64 = true := by decide +kernel
/-- Records 896 to 959. -/
theorem records0014 : run test 896 64 = true := by decide +kernel
/-- Records 960 to 1023. -/
theorem records0015 : run test 960 64 = true := by decide +kernel
/-- Records 1024 to 1087. -/
theorem records0016 : run test 1024 64 = true := by decide +kernel
/-- Records 1088 to 1151. -/
theorem records0017 : run test 1088 64 = true := by decide +kernel
/-- Records 1152 to 1215. -/
theorem records0018 : run test 1152 64 = true := by decide +kernel
/-- Records 1216 to 1279. -/
theorem records0019 : run test 1216 64 = true := by decide +kernel
/-- Records 1280 to 1343. -/
theorem records0020 : run test 1280 64 = true := by decide +kernel
/-- Records 1344 to 1407. -/
theorem records0021 : run test 1344 64 = true := by decide +kernel
/-- Records 1408 to 1471. -/
theorem records0022 : run test 1408 64 = true := by decide +kernel
/-- Records 1472 to 1535. -/
theorem records0023 : run test 1472 64 = true := by decide +kernel
/-- Records 1536 to 1599. -/
theorem records0024 : run test 1536 64 = true := by decide +kernel
/-- Records 1600 to 1663. -/
theorem records0025 : run test 1600 64 = true := by decide +kernel
/-- Records 1664 to 1727. -/
theorem records0026 : run test 1664 64 = true := by decide +kernel
/-- Records 1728 to 1791. -/
theorem records0027 : run test 1728 64 = true := by decide +kernel
/-- Records 1792 to 1855. -/
theorem records0028 : run test 1792 64 = true := by decide +kernel
/-- Records 1856 to 1919. -/
theorem records0029 : run test 1856 64 = true := by decide +kernel
/-- Records 1920 to 1983. -/
theorem records0030 : run test 1920 64 = true := by decide +kernel
/-- Records 1984 to 2047. -/
theorem records0031 : run test 1984 64 = true := by decide +kernel
/-- Records 2048 to 2111. -/
theorem records0032 : run test 2048 64 = true := by decide +kernel
/-- Records 2112 to 2175. -/
theorem records0033 : run test 2112 64 = true := by decide +kernel
/-- Records 2176 to 2239. -/
theorem records0034 : run test 2176 64 = true := by decide +kernel
/-- Records 2240 to 2303. -/
theorem records0035 : run test 2240 64 = true := by decide +kernel
/-- Records 2304 to 2367. -/
theorem records0036 : run test 2304 64 = true := by decide +kernel
/-- Records 2368 to 2431. -/
theorem records0037 : run test 2368 64 = true := by decide +kernel
/-- Records 2432 to 2495. -/
theorem records0038 : run test 2432 64 = true := by decide +kernel
/-- Records 2496 to 2559. -/
theorem records0039 : run test 2496 64 = true := by decide +kernel
/-- Records 2560 to 2623. -/
theorem records0040 : run test 2560 64 = true := by decide +kernel
/-- Records 2624 to 2687. -/
theorem records0041 : run test 2624 64 = true := by decide +kernel
/-- Records 2688 to 2751. -/
theorem records0042 : run test 2688 64 = true := by decide +kernel
/-- Records 2752 to 2815. -/
theorem records0043 : run test 2752 64 = true := by decide +kernel
/-- Records 2816 to 2879. -/
theorem records0044 : run test 2816 64 = true := by decide +kernel
/-- Records 2880 to 2943. -/
theorem records0045 : run test 2880 64 = true := by decide +kernel
/-- Records 2944 to 3007. -/
theorem records0046 : run test 2944 64 = true := by decide +kernel
/-- Records 3008 to 3071. -/
theorem records0047 : run test 3008 64 = true := by decide +kernel
/-- Records 3072 to 3135. -/
theorem records0048 : run test 3072 64 = true := by decide +kernel
/-- Records 3136 to 3199. -/
theorem records0049 : run test 3136 64 = true := by decide +kernel
/-- Records 3200 to 3263. -/
theorem records0050 : run test 3200 64 = true := by decide +kernel
/-- Records 3264 to 3327. -/
theorem records0051 : run test 3264 64 = true := by decide +kernel
/-- Records 3328 to 3391. -/
theorem records0052 : run test 3328 64 = true := by decide +kernel
/-- Records 3392 to 3455. -/
theorem records0053 : run test 3392 64 = true := by decide +kernel
/-- Records 3456 to 3519. -/
theorem records0054 : run test 3456 64 = true := by decide +kernel
/-- Records 3520 to 3583. -/
theorem records0055 : run test 3520 64 = true := by decide +kernel
/-- Records 3584 to 3647. -/
theorem records0056 : run test 3584 64 = true := by decide +kernel
/-- Records 3648 to 3711. -/
theorem records0057 : run test 3648 64 = true := by decide +kernel
/-- Records 3712 to 3775. -/
theorem records0058 : run test 3712 64 = true := by decide +kernel
/-- Records 3776 to 3839. -/
theorem records0059 : run test 3776 64 = true := by decide +kernel
/-- Records 3840 to 3903. -/
theorem records0060 : run test 3840 64 = true := by decide +kernel
/-- Records 3904 to 3967. -/
theorem records0061 : run test 3904 64 = true := by decide +kernel
/-- Records 3968 to 4031. -/
theorem records0062 : run test 3968 64 = true := by decide +kernel
/-- Records 4032 to 4095. -/
theorem records0063 : run test 4032 64 = true := by decide +kernel
/-- Records 4096 to 4159. -/
theorem records0064 : run test 4096 64 = true := by decide +kernel
/-- Records 4160 to 4223. -/
theorem records0065 : run test 4160 64 = true := by decide +kernel
/-- Records 4224 to 4287. -/
theorem records0066 : run test 4224 64 = true := by decide +kernel
/-- Records 4288 to 4351. -/
theorem records0067 : run test 4288 64 = true := by decide +kernel
/-- Records 4352 to 4415. -/
theorem records0068 : run test 4352 64 = true := by decide +kernel
/-- Records 4416 to 4479. -/
theorem records0069 : run test 4416 64 = true := by decide +kernel
/-- Records 4480 to 4543. -/
theorem records0070 : run test 4480 64 = true := by decide +kernel
/-- Records 4544 to 4607. -/
theorem records0071 : run test 4544 64 = true := by decide +kernel
/-- Records 4608 to 4671. -/
theorem records0072 : run test 4608 64 = true := by decide +kernel
/-- Records 4672 to 4735. -/
theorem records0073 : run test 4672 64 = true := by decide +kernel
/-- Records 4736 to 4799. -/
theorem records0074 : run test 4736 64 = true := by decide +kernel
/-- Records 4800 to 4863. -/
theorem records0075 : run test 4800 64 = true := by decide +kernel
/-- Records 4864 to 4927. -/
theorem records0076 : run test 4864 64 = true := by decide +kernel
/-- Records 4928 to 4991. -/
theorem records0077 : run test 4928 64 = true := by decide +kernel
/-- Records 4992 to 5055. -/
theorem records0078 : run test 4992 64 = true := by decide +kernel
/-- Records 5056 to 5119. -/
theorem records0079 : run test 5056 64 = true := by decide +kernel
/-- Records 5120 to 5183. -/
theorem records0080 : run test 5120 64 = true := by decide +kernel
/-- Records 5184 to 5247. -/
theorem records0081 : run test 5184 64 = true := by decide +kernel
/-- Records 5248 to 5311. -/
theorem records0082 : run test 5248 64 = true := by decide +kernel
/-- Records 5312 to 5375. -/
theorem records0083 : run test 5312 64 = true := by decide +kernel
/-- Records 5376 to 5439. -/
theorem records0084 : run test 5376 64 = true := by decide +kernel
/-- Records 5440 to 5503. -/
theorem records0085 : run test 5440 64 = true := by decide +kernel
/-- Records 5504 to 5567. -/
theorem records0086 : run test 5504 64 = true := by decide +kernel
/-- Records 5568 to 5631. -/
theorem records0087 : run test 5568 64 = true := by decide +kernel
/-- Records 5632 to 5695. -/
theorem records0088 : run test 5632 64 = true := by decide +kernel
/-- Records 5696 to 5759. -/
theorem records0089 : run test 5696 64 = true := by decide +kernel
/-- Records 5760 to 5823. -/
theorem records0090 : run test 5760 64 = true := by decide +kernel
/-- Records 5824 to 5887. -/
theorem records0091 : run test 5824 64 = true := by decide +kernel
/-- Records 5888 to 5951. -/
theorem records0092 : run test 5888 64 = true := by decide +kernel
/-- Records 5952 to 6015. -/
theorem records0093 : run test 5952 64 = true := by decide +kernel
/-- Records 6016 to 6079. -/
theorem records0094 : run test 6016 64 = true := by decide +kernel
/-- Records 6080 to 6143. -/
theorem records0095 : run test 6080 64 = true := by decide +kernel
/-- Records 6144 to 6207. -/
theorem records0096 : run test 6144 64 = true := by decide +kernel
/-- Records 6208 to 6271. -/
theorem records0097 : run test 6208 64 = true := by decide +kernel
/-- Records 6272 to 6335. -/
theorem records0098 : run test 6272 64 = true := by decide +kernel
/-- Records 6336 to 6399. -/
theorem records0099 : run test 6336 64 = true := by decide +kernel
/-- Records 6400 to 6463. -/
theorem records0100 : run test 6400 64 = true := by decide +kernel
/-- Records 6464 to 6527. -/
theorem records0101 : run test 6464 64 = true := by decide +kernel
/-- Records 6528 to 6591. -/
theorem records0102 : run test 6528 64 = true := by decide +kernel
/-- Records 6592 to 6655. -/
theorem records0103 : run test 6592 64 = true := by decide +kernel
/-- Records 6656 to 6719. -/
theorem records0104 : run test 6656 64 = true := by decide +kernel
/-- Records 6720 to 6783. -/
theorem records0105 : run test 6720 64 = true := by decide +kernel
/-- Records 6784 to 6847. -/
theorem records0106 : run test 6784 64 = true := by decide +kernel
/-- Records 6848 to 6911. -/
theorem records0107 : run test 6848 64 = true := by decide +kernel
/-- Records 6912 to 6917. -/
theorem records0108 : run test 6912 6 = true := by decide +kernel

/-- Records 0 to 1023 are clean. -/
theorem upto0016 : Upto test 0 1024 :=
  Upto.nil (p := test) (a := 0) |>.add records0000 |>.add records0001 |>.add records0002 |>.add records0003
    |>.add records0004 |>.add records0005 |>.add records0006 |>.add records0007 |>.add records0008 |>.add records0009
    |>.add records0010 |>.add records0011 |>.add records0012 |>.add records0013 |>.add records0014 |>.add records0015
/-- Records 0 to 2047 are clean. -/
theorem upto0032 : Upto test 0 2048 :=
  upto0016 |>.add records0016 |>.add records0017 |>.add records0018 |>.add records0019 |>.add records0020
    |>.add records0021 |>.add records0022 |>.add records0023 |>.add records0024 |>.add records0025 |>.add records0026
    |>.add records0027 |>.add records0028 |>.add records0029 |>.add records0030 |>.add records0031
/-- Records 0 to 3071 are clean. -/
theorem upto0048 : Upto test 0 3072 :=
  upto0032 |>.add records0032 |>.add records0033 |>.add records0034 |>.add records0035 |>.add records0036
    |>.add records0037 |>.add records0038 |>.add records0039 |>.add records0040 |>.add records0041 |>.add records0042
    |>.add records0043 |>.add records0044 |>.add records0045 |>.add records0046 |>.add records0047
/-- Records 0 to 4095 are clean. -/
theorem upto0064 : Upto test 0 4096 :=
  upto0048 |>.add records0048 |>.add records0049 |>.add records0050 |>.add records0051 |>.add records0052
    |>.add records0053 |>.add records0054 |>.add records0055 |>.add records0056 |>.add records0057 |>.add records0058
    |>.add records0059 |>.add records0060 |>.add records0061 |>.add records0062 |>.add records0063
/-- Records 0 to 5119 are clean. -/
theorem upto0080 : Upto test 0 5120 :=
  upto0064 |>.add records0064 |>.add records0065 |>.add records0066 |>.add records0067 |>.add records0068
    |>.add records0069 |>.add records0070 |>.add records0071 |>.add records0072 |>.add records0073 |>.add records0074
    |>.add records0075 |>.add records0076 |>.add records0077 |>.add records0078 |>.add records0079
/-- Records 0 to 6143 are clean. -/
theorem upto0096 : Upto test 0 6144 :=
  upto0080 |>.add records0080 |>.add records0081 |>.add records0082 |>.add records0083 |>.add records0084
    |>.add records0085 |>.add records0086 |>.add records0087 |>.add records0088 |>.add records0089 |>.add records0090
    |>.add records0091 |>.add records0092 |>.add records0093 |>.add records0094 |>.add records0095
/-- Records 0 to 6917 are clean. -/
theorem records : Upto test 0 6918 :=
  upto0096 |>.add records0096 |>.add records0097 |>.add records0098 |>.add records0099 |>.add records0100
    |>.add records0101 |>.add records0102 |>.add records0103 |>.add records0104 |>.add records0105 |>.add records0106
    |>.add records0107 |>.add records0108

end Growth1324.Upper.Data.RowWindows.CleanLabels
