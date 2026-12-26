import Growth1324.Upper.Check.Rows.Windows.ChunkSets
import Growth1324.Upper.Check.Rows.Windows.ShortTest
import Growth1324.Upper.Data.Copies.Records.Table

/-! Every copy record is clean: its 26 numbers are at most `2^58` in size, and numbers 10 to 19 are zero.
All 74685 records, at most 64 consecutive ones to a declaration. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.CleanCopies
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The test of copy record `a`. -/
noncomputable def test (a : Nat) : Bool :=
  WindowLight.clean 10 (Nat.shiftRight (Copies.file.get _root_.Decode.copyBytes a) 64)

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
/-- Records 6912 to 6975. -/
theorem records0108 : run test 6912 64 = true := by decide +kernel
/-- Records 6976 to 7039. -/
theorem records0109 : run test 6976 64 = true := by decide +kernel
/-- Records 7040 to 7103. -/
theorem records0110 : run test 7040 64 = true := by decide +kernel
/-- Records 7104 to 7167. -/
theorem records0111 : run test 7104 64 = true := by decide +kernel
/-- Records 7168 to 7231. -/
theorem records0112 : run test 7168 64 = true := by decide +kernel
/-- Records 7232 to 7295. -/
theorem records0113 : run test 7232 64 = true := by decide +kernel
/-- Records 7296 to 7359. -/
theorem records0114 : run test 7296 64 = true := by decide +kernel
/-- Records 7360 to 7423. -/
theorem records0115 : run test 7360 64 = true := by decide +kernel
/-- Records 7424 to 7487. -/
theorem records0116 : run test 7424 64 = true := by decide +kernel
/-- Records 7488 to 7551. -/
theorem records0117 : run test 7488 64 = true := by decide +kernel
/-- Records 7552 to 7615. -/
theorem records0118 : run test 7552 64 = true := by decide +kernel
/-- Records 7616 to 7679. -/
theorem records0119 : run test 7616 64 = true := by decide +kernel
/-- Records 7680 to 7743. -/
theorem records0120 : run test 7680 64 = true := by decide +kernel
/-- Records 7744 to 7807. -/
theorem records0121 : run test 7744 64 = true := by decide +kernel
/-- Records 7808 to 7871. -/
theorem records0122 : run test 7808 64 = true := by decide +kernel
/-- Records 7872 to 7935. -/
theorem records0123 : run test 7872 64 = true := by decide +kernel
/-- Records 7936 to 7999. -/
theorem records0124 : run test 7936 64 = true := by decide +kernel
/-- Records 8000 to 8063. -/
theorem records0125 : run test 8000 64 = true := by decide +kernel
/-- Records 8064 to 8127. -/
theorem records0126 : run test 8064 64 = true := by decide +kernel
/-- Records 8128 to 8191. -/
theorem records0127 : run test 8128 64 = true := by decide +kernel
/-- Records 8192 to 8255. -/
theorem records0128 : run test 8192 64 = true := by decide +kernel
/-- Records 8256 to 8319. -/
theorem records0129 : run test 8256 64 = true := by decide +kernel
/-- Records 8320 to 8383. -/
theorem records0130 : run test 8320 64 = true := by decide +kernel
/-- Records 8384 to 8447. -/
theorem records0131 : run test 8384 64 = true := by decide +kernel
/-- Records 8448 to 8511. -/
theorem records0132 : run test 8448 64 = true := by decide +kernel
/-- Records 8512 to 8575. -/
theorem records0133 : run test 8512 64 = true := by decide +kernel
/-- Records 8576 to 8639. -/
theorem records0134 : run test 8576 64 = true := by decide +kernel
/-- Records 8640 to 8703. -/
theorem records0135 : run test 8640 64 = true := by decide +kernel
/-- Records 8704 to 8767. -/
theorem records0136 : run test 8704 64 = true := by decide +kernel
/-- Records 8768 to 8831. -/
theorem records0137 : run test 8768 64 = true := by decide +kernel
/-- Records 8832 to 8895. -/
theorem records0138 : run test 8832 64 = true := by decide +kernel
/-- Records 8896 to 8959. -/
theorem records0139 : run test 8896 64 = true := by decide +kernel
/-- Records 8960 to 9023. -/
theorem records0140 : run test 8960 64 = true := by decide +kernel
/-- Records 9024 to 9087. -/
theorem records0141 : run test 9024 64 = true := by decide +kernel
/-- Records 9088 to 9151. -/
theorem records0142 : run test 9088 64 = true := by decide +kernel
/-- Records 9152 to 9215. -/
theorem records0143 : run test 9152 64 = true := by decide +kernel
/-- Records 9216 to 9279. -/
theorem records0144 : run test 9216 64 = true := by decide +kernel
/-- Records 9280 to 9343. -/
theorem records0145 : run test 9280 64 = true := by decide +kernel
/-- Records 9344 to 9407. -/
theorem records0146 : run test 9344 64 = true := by decide +kernel
/-- Records 9408 to 9471. -/
theorem records0147 : run test 9408 64 = true := by decide +kernel
/-- Records 9472 to 9535. -/
theorem records0148 : run test 9472 64 = true := by decide +kernel
/-- Records 9536 to 9599. -/
theorem records0149 : run test 9536 64 = true := by decide +kernel
/-- Records 9600 to 9663. -/
theorem records0150 : run test 9600 64 = true := by decide +kernel
/-- Records 9664 to 9727. -/
theorem records0151 : run test 9664 64 = true := by decide +kernel
/-- Records 9728 to 9791. -/
theorem records0152 : run test 9728 64 = true := by decide +kernel
/-- Records 9792 to 9855. -/
theorem records0153 : run test 9792 64 = true := by decide +kernel
/-- Records 9856 to 9919. -/
theorem records0154 : run test 9856 64 = true := by decide +kernel
/-- Records 9920 to 9983. -/
theorem records0155 : run test 9920 64 = true := by decide +kernel
/-- Records 9984 to 10047. -/
theorem records0156 : run test 9984 64 = true := by decide +kernel
/-- Records 10048 to 10111. -/
theorem records0157 : run test 10048 64 = true := by decide +kernel
/-- Records 10112 to 10175. -/
theorem records0158 : run test 10112 64 = true := by decide +kernel
/-- Records 10176 to 10239. -/
theorem records0159 : run test 10176 64 = true := by decide +kernel
/-- Records 10240 to 10303. -/
theorem records0160 : run test 10240 64 = true := by decide +kernel
/-- Records 10304 to 10367. -/
theorem records0161 : run test 10304 64 = true := by decide +kernel
/-- Records 10368 to 10431. -/
theorem records0162 : run test 10368 64 = true := by decide +kernel
/-- Records 10432 to 10495. -/
theorem records0163 : run test 10432 64 = true := by decide +kernel
/-- Records 10496 to 10559. -/
theorem records0164 : run test 10496 64 = true := by decide +kernel
/-- Records 10560 to 10623. -/
theorem records0165 : run test 10560 64 = true := by decide +kernel
/-- Records 10624 to 10687. -/
theorem records0166 : run test 10624 64 = true := by decide +kernel
/-- Records 10688 to 10751. -/
theorem records0167 : run test 10688 64 = true := by decide +kernel
/-- Records 10752 to 10815. -/
theorem records0168 : run test 10752 64 = true := by decide +kernel
/-- Records 10816 to 10879. -/
theorem records0169 : run test 10816 64 = true := by decide +kernel
/-- Records 10880 to 10943. -/
theorem records0170 : run test 10880 64 = true := by decide +kernel
/-- Records 10944 to 11007. -/
theorem records0171 : run test 10944 64 = true := by decide +kernel
/-- Records 11008 to 11071. -/
theorem records0172 : run test 11008 64 = true := by decide +kernel
/-- Records 11072 to 11135. -/
theorem records0173 : run test 11072 64 = true := by decide +kernel
/-- Records 11136 to 11199. -/
theorem records0174 : run test 11136 64 = true := by decide +kernel
/-- Records 11200 to 11263. -/
theorem records0175 : run test 11200 64 = true := by decide +kernel
/-- Records 11264 to 11327. -/
theorem records0176 : run test 11264 64 = true := by decide +kernel
/-- Records 11328 to 11391. -/
theorem records0177 : run test 11328 64 = true := by decide +kernel
/-- Records 11392 to 11455. -/
theorem records0178 : run test 11392 64 = true := by decide +kernel
/-- Records 11456 to 11519. -/
theorem records0179 : run test 11456 64 = true := by decide +kernel
/-- Records 11520 to 11583. -/
theorem records0180 : run test 11520 64 = true := by decide +kernel
/-- Records 11584 to 11647. -/
theorem records0181 : run test 11584 64 = true := by decide +kernel
/-- Records 11648 to 11711. -/
theorem records0182 : run test 11648 64 = true := by decide +kernel
/-- Records 11712 to 11775. -/
theorem records0183 : run test 11712 64 = true := by decide +kernel
/-- Records 11776 to 11839. -/
theorem records0184 : run test 11776 64 = true := by decide +kernel
/-- Records 11840 to 11903. -/
theorem records0185 : run test 11840 64 = true := by decide +kernel
/-- Records 11904 to 11967. -/
theorem records0186 : run test 11904 64 = true := by decide +kernel
/-- Records 11968 to 12031. -/
theorem records0187 : run test 11968 64 = true := by decide +kernel
/-- Records 12032 to 12095. -/
theorem records0188 : run test 12032 64 = true := by decide +kernel
/-- Records 12096 to 12159. -/
theorem records0189 : run test 12096 64 = true := by decide +kernel
/-- Records 12160 to 12223. -/
theorem records0190 : run test 12160 64 = true := by decide +kernel
/-- Records 12224 to 12287. -/
theorem records0191 : run test 12224 64 = true := by decide +kernel
/-- Records 12288 to 12351. -/
theorem records0192 : run test 12288 64 = true := by decide +kernel
/-- Records 12352 to 12415. -/
theorem records0193 : run test 12352 64 = true := by decide +kernel
/-- Records 12416 to 12479. -/
theorem records0194 : run test 12416 64 = true := by decide +kernel
/-- Records 12480 to 12543. -/
theorem records0195 : run test 12480 64 = true := by decide +kernel
/-- Records 12544 to 12607. -/
theorem records0196 : run test 12544 64 = true := by decide +kernel
/-- Records 12608 to 12671. -/
theorem records0197 : run test 12608 64 = true := by decide +kernel
/-- Records 12672 to 12735. -/
theorem records0198 : run test 12672 64 = true := by decide +kernel
/-- Records 12736 to 12799. -/
theorem records0199 : run test 12736 64 = true := by decide +kernel
/-- Records 12800 to 12863. -/
theorem records0200 : run test 12800 64 = true := by decide +kernel
/-- Records 12864 to 12927. -/
theorem records0201 : run test 12864 64 = true := by decide +kernel
/-- Records 12928 to 12991. -/
theorem records0202 : run test 12928 64 = true := by decide +kernel
/-- Records 12992 to 13055. -/
theorem records0203 : run test 12992 64 = true := by decide +kernel
/-- Records 13056 to 13119. -/
theorem records0204 : run test 13056 64 = true := by decide +kernel
/-- Records 13120 to 13183. -/
theorem records0205 : run test 13120 64 = true := by decide +kernel
/-- Records 13184 to 13247. -/
theorem records0206 : run test 13184 64 = true := by decide +kernel
/-- Records 13248 to 13311. -/
theorem records0207 : run test 13248 64 = true := by decide +kernel
/-- Records 13312 to 13375. -/
theorem records0208 : run test 13312 64 = true := by decide +kernel
/-- Records 13376 to 13439. -/
theorem records0209 : run test 13376 64 = true := by decide +kernel
/-- Records 13440 to 13503. -/
theorem records0210 : run test 13440 64 = true := by decide +kernel
/-- Records 13504 to 13567. -/
theorem records0211 : run test 13504 64 = true := by decide +kernel
/-- Records 13568 to 13631. -/
theorem records0212 : run test 13568 64 = true := by decide +kernel
/-- Records 13632 to 13695. -/
theorem records0213 : run test 13632 64 = true := by decide +kernel
/-- Records 13696 to 13759. -/
theorem records0214 : run test 13696 64 = true := by decide +kernel
/-- Records 13760 to 13823. -/
theorem records0215 : run test 13760 64 = true := by decide +kernel
/-- Records 13824 to 13887. -/
theorem records0216 : run test 13824 64 = true := by decide +kernel
/-- Records 13888 to 13951. -/
theorem records0217 : run test 13888 64 = true := by decide +kernel
/-- Records 13952 to 14015. -/
theorem records0218 : run test 13952 64 = true := by decide +kernel
/-- Records 14016 to 14079. -/
theorem records0219 : run test 14016 64 = true := by decide +kernel
/-- Records 14080 to 14143. -/
theorem records0220 : run test 14080 64 = true := by decide +kernel
/-- Records 14144 to 14207. -/
theorem records0221 : run test 14144 64 = true := by decide +kernel
/-- Records 14208 to 14271. -/
theorem records0222 : run test 14208 64 = true := by decide +kernel
/-- Records 14272 to 14335. -/
theorem records0223 : run test 14272 64 = true := by decide +kernel
/-- Records 14336 to 14399. -/
theorem records0224 : run test 14336 64 = true := by decide +kernel
/-- Records 14400 to 14463. -/
theorem records0225 : run test 14400 64 = true := by decide +kernel
/-- Records 14464 to 14527. -/
theorem records0226 : run test 14464 64 = true := by decide +kernel
/-- Records 14528 to 14591. -/
theorem records0227 : run test 14528 64 = true := by decide +kernel
/-- Records 14592 to 14655. -/
theorem records0228 : run test 14592 64 = true := by decide +kernel
/-- Records 14656 to 14719. -/
theorem records0229 : run test 14656 64 = true := by decide +kernel
/-- Records 14720 to 14783. -/
theorem records0230 : run test 14720 64 = true := by decide +kernel
/-- Records 14784 to 14847. -/
theorem records0231 : run test 14784 64 = true := by decide +kernel
/-- Records 14848 to 14911. -/
theorem records0232 : run test 14848 64 = true := by decide +kernel
/-- Records 14912 to 14975. -/
theorem records0233 : run test 14912 64 = true := by decide +kernel
/-- Records 14976 to 15039. -/
theorem records0234 : run test 14976 64 = true := by decide +kernel
/-- Records 15040 to 15103. -/
theorem records0235 : run test 15040 64 = true := by decide +kernel
/-- Records 15104 to 15167. -/
theorem records0236 : run test 15104 64 = true := by decide +kernel
/-- Records 15168 to 15231. -/
theorem records0237 : run test 15168 64 = true := by decide +kernel
/-- Records 15232 to 15295. -/
theorem records0238 : run test 15232 64 = true := by decide +kernel
/-- Records 15296 to 15359. -/
theorem records0239 : run test 15296 64 = true := by decide +kernel
/-- Records 15360 to 15423. -/
theorem records0240 : run test 15360 64 = true := by decide +kernel
/-- Records 15424 to 15487. -/
theorem records0241 : run test 15424 64 = true := by decide +kernel
/-- Records 15488 to 15551. -/
theorem records0242 : run test 15488 64 = true := by decide +kernel
/-- Records 15552 to 15615. -/
theorem records0243 : run test 15552 64 = true := by decide +kernel
/-- Records 15616 to 15679. -/
theorem records0244 : run test 15616 64 = true := by decide +kernel
/-- Records 15680 to 15743. -/
theorem records0245 : run test 15680 64 = true := by decide +kernel
/-- Records 15744 to 15807. -/
theorem records0246 : run test 15744 64 = true := by decide +kernel
/-- Records 15808 to 15871. -/
theorem records0247 : run test 15808 64 = true := by decide +kernel
/-- Records 15872 to 15935. -/
theorem records0248 : run test 15872 64 = true := by decide +kernel
/-- Records 15936 to 15999. -/
theorem records0249 : run test 15936 64 = true := by decide +kernel
/-- Records 16000 to 16063. -/
theorem records0250 : run test 16000 64 = true := by decide +kernel
/-- Records 16064 to 16127. -/
theorem records0251 : run test 16064 64 = true := by decide +kernel
/-- Records 16128 to 16191. -/
theorem records0252 : run test 16128 64 = true := by decide +kernel
/-- Records 16192 to 16255. -/
theorem records0253 : run test 16192 64 = true := by decide +kernel
/-- Records 16256 to 16319. -/
theorem records0254 : run test 16256 64 = true := by decide +kernel
/-- Records 16320 to 16383. -/
theorem records0255 : run test 16320 64 = true := by decide +kernel
/-- Records 16384 to 16447. -/
theorem records0256 : run test 16384 64 = true := by decide +kernel
/-- Records 16448 to 16511. -/
theorem records0257 : run test 16448 64 = true := by decide +kernel
/-- Records 16512 to 16575. -/
theorem records0258 : run test 16512 64 = true := by decide +kernel
/-- Records 16576 to 16639. -/
theorem records0259 : run test 16576 64 = true := by decide +kernel
/-- Records 16640 to 16703. -/
theorem records0260 : run test 16640 64 = true := by decide +kernel
/-- Records 16704 to 16767. -/
theorem records0261 : run test 16704 64 = true := by decide +kernel
/-- Records 16768 to 16831. -/
theorem records0262 : run test 16768 64 = true := by decide +kernel
/-- Records 16832 to 16895. -/
theorem records0263 : run test 16832 64 = true := by decide +kernel
/-- Records 16896 to 16959. -/
theorem records0264 : run test 16896 64 = true := by decide +kernel
/-- Records 16960 to 17023. -/
theorem records0265 : run test 16960 64 = true := by decide +kernel
/-- Records 17024 to 17087. -/
theorem records0266 : run test 17024 64 = true := by decide +kernel
/-- Records 17088 to 17151. -/
theorem records0267 : run test 17088 64 = true := by decide +kernel
/-- Records 17152 to 17215. -/
theorem records0268 : run test 17152 64 = true := by decide +kernel
/-- Records 17216 to 17279. -/
theorem records0269 : run test 17216 64 = true := by decide +kernel
/-- Records 17280 to 17343. -/
theorem records0270 : run test 17280 64 = true := by decide +kernel
/-- Records 17344 to 17407. -/
theorem records0271 : run test 17344 64 = true := by decide +kernel
/-- Records 17408 to 17471. -/
theorem records0272 : run test 17408 64 = true := by decide +kernel
/-- Records 17472 to 17535. -/
theorem records0273 : run test 17472 64 = true := by decide +kernel
/-- Records 17536 to 17599. -/
theorem records0274 : run test 17536 64 = true := by decide +kernel
/-- Records 17600 to 17663. -/
theorem records0275 : run test 17600 64 = true := by decide +kernel
/-- Records 17664 to 17727. -/
theorem records0276 : run test 17664 64 = true := by decide +kernel
/-- Records 17728 to 17791. -/
theorem records0277 : run test 17728 64 = true := by decide +kernel
/-- Records 17792 to 17855. -/
theorem records0278 : run test 17792 64 = true := by decide +kernel
/-- Records 17856 to 17919. -/
theorem records0279 : run test 17856 64 = true := by decide +kernel
/-- Records 17920 to 17983. -/
theorem records0280 : run test 17920 64 = true := by decide +kernel
/-- Records 17984 to 18047. -/
theorem records0281 : run test 17984 64 = true := by decide +kernel
/-- Records 18048 to 18111. -/
theorem records0282 : run test 18048 64 = true := by decide +kernel
/-- Records 18112 to 18175. -/
theorem records0283 : run test 18112 64 = true := by decide +kernel
/-- Records 18176 to 18239. -/
theorem records0284 : run test 18176 64 = true := by decide +kernel
/-- Records 18240 to 18303. -/
theorem records0285 : run test 18240 64 = true := by decide +kernel
/-- Records 18304 to 18367. -/
theorem records0286 : run test 18304 64 = true := by decide +kernel
/-- Records 18368 to 18431. -/
theorem records0287 : run test 18368 64 = true := by decide +kernel
/-- Records 18432 to 18495. -/
theorem records0288 : run test 18432 64 = true := by decide +kernel
/-- Records 18496 to 18559. -/
theorem records0289 : run test 18496 64 = true := by decide +kernel
/-- Records 18560 to 18623. -/
theorem records0290 : run test 18560 64 = true := by decide +kernel
/-- Records 18624 to 18687. -/
theorem records0291 : run test 18624 64 = true := by decide +kernel
/-- Records 18688 to 18751. -/
theorem records0292 : run test 18688 64 = true := by decide +kernel
/-- Records 18752 to 18815. -/
theorem records0293 : run test 18752 64 = true := by decide +kernel
/-- Records 18816 to 18879. -/
theorem records0294 : run test 18816 64 = true := by decide +kernel
/-- Records 18880 to 18943. -/
theorem records0295 : run test 18880 64 = true := by decide +kernel
/-- Records 18944 to 19007. -/
theorem records0296 : run test 18944 64 = true := by decide +kernel
/-- Records 19008 to 19071. -/
theorem records0297 : run test 19008 64 = true := by decide +kernel
/-- Records 19072 to 19135. -/
theorem records0298 : run test 19072 64 = true := by decide +kernel
/-- Records 19136 to 19199. -/
theorem records0299 : run test 19136 64 = true := by decide +kernel
/-- Records 19200 to 19263. -/
theorem records0300 : run test 19200 64 = true := by decide +kernel
/-- Records 19264 to 19327. -/
theorem records0301 : run test 19264 64 = true := by decide +kernel
/-- Records 19328 to 19391. -/
theorem records0302 : run test 19328 64 = true := by decide +kernel
/-- Records 19392 to 19455. -/
theorem records0303 : run test 19392 64 = true := by decide +kernel
/-- Records 19456 to 19519. -/
theorem records0304 : run test 19456 64 = true := by decide +kernel
/-- Records 19520 to 19583. -/
theorem records0305 : run test 19520 64 = true := by decide +kernel
/-- Records 19584 to 19647. -/
theorem records0306 : run test 19584 64 = true := by decide +kernel
/-- Records 19648 to 19711. -/
theorem records0307 : run test 19648 64 = true := by decide +kernel
/-- Records 19712 to 19775. -/
theorem records0308 : run test 19712 64 = true := by decide +kernel
/-- Records 19776 to 19839. -/
theorem records0309 : run test 19776 64 = true := by decide +kernel
/-- Records 19840 to 19903. -/
theorem records0310 : run test 19840 64 = true := by decide +kernel
/-- Records 19904 to 19967. -/
theorem records0311 : run test 19904 64 = true := by decide +kernel
/-- Records 19968 to 20031. -/
theorem records0312 : run test 19968 64 = true := by decide +kernel
/-- Records 20032 to 20095. -/
theorem records0313 : run test 20032 64 = true := by decide +kernel
/-- Records 20096 to 20159. -/
theorem records0314 : run test 20096 64 = true := by decide +kernel
/-- Records 20160 to 20223. -/
theorem records0315 : run test 20160 64 = true := by decide +kernel
/-- Records 20224 to 20287. -/
theorem records0316 : run test 20224 64 = true := by decide +kernel
/-- Records 20288 to 20351. -/
theorem records0317 : run test 20288 64 = true := by decide +kernel
/-- Records 20352 to 20415. -/
theorem records0318 : run test 20352 64 = true := by decide +kernel
/-- Records 20416 to 20479. -/
theorem records0319 : run test 20416 64 = true := by decide +kernel
/-- Records 20480 to 20543. -/
theorem records0320 : run test 20480 64 = true := by decide +kernel
/-- Records 20544 to 20607. -/
theorem records0321 : run test 20544 64 = true := by decide +kernel
/-- Records 20608 to 20671. -/
theorem records0322 : run test 20608 64 = true := by decide +kernel
/-- Records 20672 to 20735. -/
theorem records0323 : run test 20672 64 = true := by decide +kernel
/-- Records 20736 to 20799. -/
theorem records0324 : run test 20736 64 = true := by decide +kernel
/-- Records 20800 to 20863. -/
theorem records0325 : run test 20800 64 = true := by decide +kernel
/-- Records 20864 to 20927. -/
theorem records0326 : run test 20864 64 = true := by decide +kernel
/-- Records 20928 to 20991. -/
theorem records0327 : run test 20928 64 = true := by decide +kernel
/-- Records 20992 to 21055. -/
theorem records0328 : run test 20992 64 = true := by decide +kernel
/-- Records 21056 to 21119. -/
theorem records0329 : run test 21056 64 = true := by decide +kernel
/-- Records 21120 to 21183. -/
theorem records0330 : run test 21120 64 = true := by decide +kernel
/-- Records 21184 to 21247. -/
theorem records0331 : run test 21184 64 = true := by decide +kernel
/-- Records 21248 to 21311. -/
theorem records0332 : run test 21248 64 = true := by decide +kernel
/-- Records 21312 to 21375. -/
theorem records0333 : run test 21312 64 = true := by decide +kernel
/-- Records 21376 to 21439. -/
theorem records0334 : run test 21376 64 = true := by decide +kernel
/-- Records 21440 to 21503. -/
theorem records0335 : run test 21440 64 = true := by decide +kernel
/-- Records 21504 to 21567. -/
theorem records0336 : run test 21504 64 = true := by decide +kernel
/-- Records 21568 to 21631. -/
theorem records0337 : run test 21568 64 = true := by decide +kernel
/-- Records 21632 to 21695. -/
theorem records0338 : run test 21632 64 = true := by decide +kernel
/-- Records 21696 to 21759. -/
theorem records0339 : run test 21696 64 = true := by decide +kernel
/-- Records 21760 to 21823. -/
theorem records0340 : run test 21760 64 = true := by decide +kernel
/-- Records 21824 to 21887. -/
theorem records0341 : run test 21824 64 = true := by decide +kernel
/-- Records 21888 to 21951. -/
theorem records0342 : run test 21888 64 = true := by decide +kernel
/-- Records 21952 to 22015. -/
theorem records0343 : run test 21952 64 = true := by decide +kernel
/-- Records 22016 to 22079. -/
theorem records0344 : run test 22016 64 = true := by decide +kernel
/-- Records 22080 to 22143. -/
theorem records0345 : run test 22080 64 = true := by decide +kernel
/-- Records 22144 to 22207. -/
theorem records0346 : run test 22144 64 = true := by decide +kernel
/-- Records 22208 to 22271. -/
theorem records0347 : run test 22208 64 = true := by decide +kernel
/-- Records 22272 to 22335. -/
theorem records0348 : run test 22272 64 = true := by decide +kernel
/-- Records 22336 to 22399. -/
theorem records0349 : run test 22336 64 = true := by decide +kernel
/-- Records 22400 to 22463. -/
theorem records0350 : run test 22400 64 = true := by decide +kernel
/-- Records 22464 to 22527. -/
theorem records0351 : run test 22464 64 = true := by decide +kernel
/-- Records 22528 to 22591. -/
theorem records0352 : run test 22528 64 = true := by decide +kernel
/-- Records 22592 to 22655. -/
theorem records0353 : run test 22592 64 = true := by decide +kernel
/-- Records 22656 to 22719. -/
theorem records0354 : run test 22656 64 = true := by decide +kernel
/-- Records 22720 to 22783. -/
theorem records0355 : run test 22720 64 = true := by decide +kernel
/-- Records 22784 to 22847. -/
theorem records0356 : run test 22784 64 = true := by decide +kernel
/-- Records 22848 to 22911. -/
theorem records0357 : run test 22848 64 = true := by decide +kernel
/-- Records 22912 to 22975. -/
theorem records0358 : run test 22912 64 = true := by decide +kernel
/-- Records 22976 to 23039. -/
theorem records0359 : run test 22976 64 = true := by decide +kernel
/-- Records 23040 to 23103. -/
theorem records0360 : run test 23040 64 = true := by decide +kernel
/-- Records 23104 to 23167. -/
theorem records0361 : run test 23104 64 = true := by decide +kernel
/-- Records 23168 to 23231. -/
theorem records0362 : run test 23168 64 = true := by decide +kernel
/-- Records 23232 to 23295. -/
theorem records0363 : run test 23232 64 = true := by decide +kernel
/-- Records 23296 to 23359. -/
theorem records0364 : run test 23296 64 = true := by decide +kernel
/-- Records 23360 to 23423. -/
theorem records0365 : run test 23360 64 = true := by decide +kernel
/-- Records 23424 to 23487. -/
theorem records0366 : run test 23424 64 = true := by decide +kernel
/-- Records 23488 to 23551. -/
theorem records0367 : run test 23488 64 = true := by decide +kernel
/-- Records 23552 to 23615. -/
theorem records0368 : run test 23552 64 = true := by decide +kernel
/-- Records 23616 to 23679. -/
theorem records0369 : run test 23616 64 = true := by decide +kernel
/-- Records 23680 to 23743. -/
theorem records0370 : run test 23680 64 = true := by decide +kernel
/-- Records 23744 to 23807. -/
theorem records0371 : run test 23744 64 = true := by decide +kernel
/-- Records 23808 to 23871. -/
theorem records0372 : run test 23808 64 = true := by decide +kernel
/-- Records 23872 to 23935. -/
theorem records0373 : run test 23872 64 = true := by decide +kernel
/-- Records 23936 to 23999. -/
theorem records0374 : run test 23936 64 = true := by decide +kernel
/-- Records 24000 to 24063. -/
theorem records0375 : run test 24000 64 = true := by decide +kernel
/-- Records 24064 to 24127. -/
theorem records0376 : run test 24064 64 = true := by decide +kernel
/-- Records 24128 to 24191. -/
theorem records0377 : run test 24128 64 = true := by decide +kernel
/-- Records 24192 to 24255. -/
theorem records0378 : run test 24192 64 = true := by decide +kernel
/-- Records 24256 to 24319. -/
theorem records0379 : run test 24256 64 = true := by decide +kernel
/-- Records 24320 to 24383. -/
theorem records0380 : run test 24320 64 = true := by decide +kernel
/-- Records 24384 to 24447. -/
theorem records0381 : run test 24384 64 = true := by decide +kernel
/-- Records 24448 to 24511. -/
theorem records0382 : run test 24448 64 = true := by decide +kernel
/-- Records 24512 to 24575. -/
theorem records0383 : run test 24512 64 = true := by decide +kernel
/-- Records 24576 to 24639. -/
theorem records0384 : run test 24576 64 = true := by decide +kernel
/-- Records 24640 to 24703. -/
theorem records0385 : run test 24640 64 = true := by decide +kernel
/-- Records 24704 to 24767. -/
theorem records0386 : run test 24704 64 = true := by decide +kernel
/-- Records 24768 to 24831. -/
theorem records0387 : run test 24768 64 = true := by decide +kernel
/-- Records 24832 to 24895. -/
theorem records0388 : run test 24832 64 = true := by decide +kernel
/-- Records 24896 to 24959. -/
theorem records0389 : run test 24896 64 = true := by decide +kernel
/-- Records 24960 to 25023. -/
theorem records0390 : run test 24960 64 = true := by decide +kernel
/-- Records 25024 to 25087. -/
theorem records0391 : run test 25024 64 = true := by decide +kernel
/-- Records 25088 to 25151. -/
theorem records0392 : run test 25088 64 = true := by decide +kernel
/-- Records 25152 to 25215. -/
theorem records0393 : run test 25152 64 = true := by decide +kernel
/-- Records 25216 to 25279. -/
theorem records0394 : run test 25216 64 = true := by decide +kernel
/-- Records 25280 to 25343. -/
theorem records0395 : run test 25280 64 = true := by decide +kernel
/-- Records 25344 to 25407. -/
theorem records0396 : run test 25344 64 = true := by decide +kernel
/-- Records 25408 to 25471. -/
theorem records0397 : run test 25408 64 = true := by decide +kernel
/-- Records 25472 to 25535. -/
theorem records0398 : run test 25472 64 = true := by decide +kernel
/-- Records 25536 to 25599. -/
theorem records0399 : run test 25536 64 = true := by decide +kernel
/-- Records 25600 to 25663. -/
theorem records0400 : run test 25600 64 = true := by decide +kernel
/-- Records 25664 to 25727. -/
theorem records0401 : run test 25664 64 = true := by decide +kernel
/-- Records 25728 to 25791. -/
theorem records0402 : run test 25728 64 = true := by decide +kernel
/-- Records 25792 to 25855. -/
theorem records0403 : run test 25792 64 = true := by decide +kernel
/-- Records 25856 to 25919. -/
theorem records0404 : run test 25856 64 = true := by decide +kernel
/-- Records 25920 to 25983. -/
theorem records0405 : run test 25920 64 = true := by decide +kernel
/-- Records 25984 to 26047. -/
theorem records0406 : run test 25984 64 = true := by decide +kernel
/-- Records 26048 to 26111. -/
theorem records0407 : run test 26048 64 = true := by decide +kernel
/-- Records 26112 to 26175. -/
theorem records0408 : run test 26112 64 = true := by decide +kernel
/-- Records 26176 to 26239. -/
theorem records0409 : run test 26176 64 = true := by decide +kernel
/-- Records 26240 to 26303. -/
theorem records0410 : run test 26240 64 = true := by decide +kernel
/-- Records 26304 to 26367. -/
theorem records0411 : run test 26304 64 = true := by decide +kernel
/-- Records 26368 to 26431. -/
theorem records0412 : run test 26368 64 = true := by decide +kernel
/-- Records 26432 to 26495. -/
theorem records0413 : run test 26432 64 = true := by decide +kernel
/-- Records 26496 to 26559. -/
theorem records0414 : run test 26496 64 = true := by decide +kernel
/-- Records 26560 to 26623. -/
theorem records0415 : run test 26560 64 = true := by decide +kernel
/-- Records 26624 to 26687. -/
theorem records0416 : run test 26624 64 = true := by decide +kernel
/-- Records 26688 to 26751. -/
theorem records0417 : run test 26688 64 = true := by decide +kernel
/-- Records 26752 to 26815. -/
theorem records0418 : run test 26752 64 = true := by decide +kernel
/-- Records 26816 to 26879. -/
theorem records0419 : run test 26816 64 = true := by decide +kernel
/-- Records 26880 to 26943. -/
theorem records0420 : run test 26880 64 = true := by decide +kernel
/-- Records 26944 to 27007. -/
theorem records0421 : run test 26944 64 = true := by decide +kernel
/-- Records 27008 to 27071. -/
theorem records0422 : run test 27008 64 = true := by decide +kernel
/-- Records 27072 to 27135. -/
theorem records0423 : run test 27072 64 = true := by decide +kernel
/-- Records 27136 to 27199. -/
theorem records0424 : run test 27136 64 = true := by decide +kernel
/-- Records 27200 to 27263. -/
theorem records0425 : run test 27200 64 = true := by decide +kernel
/-- Records 27264 to 27327. -/
theorem records0426 : run test 27264 64 = true := by decide +kernel
/-- Records 27328 to 27391. -/
theorem records0427 : run test 27328 64 = true := by decide +kernel
/-- Records 27392 to 27455. -/
theorem records0428 : run test 27392 64 = true := by decide +kernel
/-- Records 27456 to 27519. -/
theorem records0429 : run test 27456 64 = true := by decide +kernel
/-- Records 27520 to 27583. -/
theorem records0430 : run test 27520 64 = true := by decide +kernel
/-- Records 27584 to 27647. -/
theorem records0431 : run test 27584 64 = true := by decide +kernel
/-- Records 27648 to 27711. -/
theorem records0432 : run test 27648 64 = true := by decide +kernel
/-- Records 27712 to 27775. -/
theorem records0433 : run test 27712 64 = true := by decide +kernel
/-- Records 27776 to 27839. -/
theorem records0434 : run test 27776 64 = true := by decide +kernel
/-- Records 27840 to 27903. -/
theorem records0435 : run test 27840 64 = true := by decide +kernel
/-- Records 27904 to 27967. -/
theorem records0436 : run test 27904 64 = true := by decide +kernel
/-- Records 27968 to 28031. -/
theorem records0437 : run test 27968 64 = true := by decide +kernel
/-- Records 28032 to 28095. -/
theorem records0438 : run test 28032 64 = true := by decide +kernel
/-- Records 28096 to 28159. -/
theorem records0439 : run test 28096 64 = true := by decide +kernel
/-- Records 28160 to 28223. -/
theorem records0440 : run test 28160 64 = true := by decide +kernel
/-- Records 28224 to 28287. -/
theorem records0441 : run test 28224 64 = true := by decide +kernel
/-- Records 28288 to 28351. -/
theorem records0442 : run test 28288 64 = true := by decide +kernel
/-- Records 28352 to 28415. -/
theorem records0443 : run test 28352 64 = true := by decide +kernel
/-- Records 28416 to 28479. -/
theorem records0444 : run test 28416 64 = true := by decide +kernel
/-- Records 28480 to 28543. -/
theorem records0445 : run test 28480 64 = true := by decide +kernel
/-- Records 28544 to 28607. -/
theorem records0446 : run test 28544 64 = true := by decide +kernel
/-- Records 28608 to 28671. -/
theorem records0447 : run test 28608 64 = true := by decide +kernel
/-- Records 28672 to 28735. -/
theorem records0448 : run test 28672 64 = true := by decide +kernel
/-- Records 28736 to 28799. -/
theorem records0449 : run test 28736 64 = true := by decide +kernel
/-- Records 28800 to 28863. -/
theorem records0450 : run test 28800 64 = true := by decide +kernel
/-- Records 28864 to 28927. -/
theorem records0451 : run test 28864 64 = true := by decide +kernel
/-- Records 28928 to 28991. -/
theorem records0452 : run test 28928 64 = true := by decide +kernel
/-- Records 28992 to 29055. -/
theorem records0453 : run test 28992 64 = true := by decide +kernel
/-- Records 29056 to 29119. -/
theorem records0454 : run test 29056 64 = true := by decide +kernel
/-- Records 29120 to 29183. -/
theorem records0455 : run test 29120 64 = true := by decide +kernel
/-- Records 29184 to 29247. -/
theorem records0456 : run test 29184 64 = true := by decide +kernel
/-- Records 29248 to 29311. -/
theorem records0457 : run test 29248 64 = true := by decide +kernel
/-- Records 29312 to 29375. -/
theorem records0458 : run test 29312 64 = true := by decide +kernel
/-- Records 29376 to 29439. -/
theorem records0459 : run test 29376 64 = true := by decide +kernel
/-- Records 29440 to 29503. -/
theorem records0460 : run test 29440 64 = true := by decide +kernel
/-- Records 29504 to 29567. -/
theorem records0461 : run test 29504 64 = true := by decide +kernel
/-- Records 29568 to 29631. -/
theorem records0462 : run test 29568 64 = true := by decide +kernel
/-- Records 29632 to 29695. -/
theorem records0463 : run test 29632 64 = true := by decide +kernel
/-- Records 29696 to 29759. -/
theorem records0464 : run test 29696 64 = true := by decide +kernel
/-- Records 29760 to 29823. -/
theorem records0465 : run test 29760 64 = true := by decide +kernel
/-- Records 29824 to 29887. -/
theorem records0466 : run test 29824 64 = true := by decide +kernel
/-- Records 29888 to 29951. -/
theorem records0467 : run test 29888 64 = true := by decide +kernel
/-- Records 29952 to 30015. -/
theorem records0468 : run test 29952 64 = true := by decide +kernel
/-- Records 30016 to 30079. -/
theorem records0469 : run test 30016 64 = true := by decide +kernel
/-- Records 30080 to 30143. -/
theorem records0470 : run test 30080 64 = true := by decide +kernel
/-- Records 30144 to 30207. -/
theorem records0471 : run test 30144 64 = true := by decide +kernel
/-- Records 30208 to 30271. -/
theorem records0472 : run test 30208 64 = true := by decide +kernel
/-- Records 30272 to 30335. -/
theorem records0473 : run test 30272 64 = true := by decide +kernel
/-- Records 30336 to 30399. -/
theorem records0474 : run test 30336 64 = true := by decide +kernel
/-- Records 30400 to 30463. -/
theorem records0475 : run test 30400 64 = true := by decide +kernel
/-- Records 30464 to 30527. -/
theorem records0476 : run test 30464 64 = true := by decide +kernel
/-- Records 30528 to 30591. -/
theorem records0477 : run test 30528 64 = true := by decide +kernel
/-- Records 30592 to 30655. -/
theorem records0478 : run test 30592 64 = true := by decide +kernel
/-- Records 30656 to 30719. -/
theorem records0479 : run test 30656 64 = true := by decide +kernel
/-- Records 30720 to 30783. -/
theorem records0480 : run test 30720 64 = true := by decide +kernel
/-- Records 30784 to 30847. -/
theorem records0481 : run test 30784 64 = true := by decide +kernel
/-- Records 30848 to 30911. -/
theorem records0482 : run test 30848 64 = true := by decide +kernel
/-- Records 30912 to 30975. -/
theorem records0483 : run test 30912 64 = true := by decide +kernel
/-- Records 30976 to 31039. -/
theorem records0484 : run test 30976 64 = true := by decide +kernel
/-- Records 31040 to 31103. -/
theorem records0485 : run test 31040 64 = true := by decide +kernel
/-- Records 31104 to 31167. -/
theorem records0486 : run test 31104 64 = true := by decide +kernel
/-- Records 31168 to 31231. -/
theorem records0487 : run test 31168 64 = true := by decide +kernel
/-- Records 31232 to 31295. -/
theorem records0488 : run test 31232 64 = true := by decide +kernel
/-- Records 31296 to 31359. -/
theorem records0489 : run test 31296 64 = true := by decide +kernel
/-- Records 31360 to 31423. -/
theorem records0490 : run test 31360 64 = true := by decide +kernel
/-- Records 31424 to 31487. -/
theorem records0491 : run test 31424 64 = true := by decide +kernel
/-- Records 31488 to 31551. -/
theorem records0492 : run test 31488 64 = true := by decide +kernel
/-- Records 31552 to 31615. -/
theorem records0493 : run test 31552 64 = true := by decide +kernel
/-- Records 31616 to 31679. -/
theorem records0494 : run test 31616 64 = true := by decide +kernel
/-- Records 31680 to 31743. -/
theorem records0495 : run test 31680 64 = true := by decide +kernel
/-- Records 31744 to 31807. -/
theorem records0496 : run test 31744 64 = true := by decide +kernel
/-- Records 31808 to 31871. -/
theorem records0497 : run test 31808 64 = true := by decide +kernel
/-- Records 31872 to 31935. -/
theorem records0498 : run test 31872 64 = true := by decide +kernel
/-- Records 31936 to 31999. -/
theorem records0499 : run test 31936 64 = true := by decide +kernel
/-- Records 32000 to 32063. -/
theorem records0500 : run test 32000 64 = true := by decide +kernel
/-- Records 32064 to 32127. -/
theorem records0501 : run test 32064 64 = true := by decide +kernel
/-- Records 32128 to 32191. -/
theorem records0502 : run test 32128 64 = true := by decide +kernel
/-- Records 32192 to 32255. -/
theorem records0503 : run test 32192 64 = true := by decide +kernel
/-- Records 32256 to 32319. -/
theorem records0504 : run test 32256 64 = true := by decide +kernel
/-- Records 32320 to 32383. -/
theorem records0505 : run test 32320 64 = true := by decide +kernel
/-- Records 32384 to 32447. -/
theorem records0506 : run test 32384 64 = true := by decide +kernel
/-- Records 32448 to 32511. -/
theorem records0507 : run test 32448 64 = true := by decide +kernel
/-- Records 32512 to 32575. -/
theorem records0508 : run test 32512 64 = true := by decide +kernel
/-- Records 32576 to 32639. -/
theorem records0509 : run test 32576 64 = true := by decide +kernel
/-- Records 32640 to 32703. -/
theorem records0510 : run test 32640 64 = true := by decide +kernel
/-- Records 32704 to 32767. -/
theorem records0511 : run test 32704 64 = true := by decide +kernel
/-- Records 32768 to 32831. -/
theorem records0512 : run test 32768 64 = true := by decide +kernel
/-- Records 32832 to 32895. -/
theorem records0513 : run test 32832 64 = true := by decide +kernel
/-- Records 32896 to 32959. -/
theorem records0514 : run test 32896 64 = true := by decide +kernel
/-- Records 32960 to 33023. -/
theorem records0515 : run test 32960 64 = true := by decide +kernel
/-- Records 33024 to 33087. -/
theorem records0516 : run test 33024 64 = true := by decide +kernel
/-- Records 33088 to 33151. -/
theorem records0517 : run test 33088 64 = true := by decide +kernel
/-- Records 33152 to 33215. -/
theorem records0518 : run test 33152 64 = true := by decide +kernel
/-- Records 33216 to 33279. -/
theorem records0519 : run test 33216 64 = true := by decide +kernel
/-- Records 33280 to 33343. -/
theorem records0520 : run test 33280 64 = true := by decide +kernel
/-- Records 33344 to 33407. -/
theorem records0521 : run test 33344 64 = true := by decide +kernel
/-- Records 33408 to 33471. -/
theorem records0522 : run test 33408 64 = true := by decide +kernel
/-- Records 33472 to 33535. -/
theorem records0523 : run test 33472 64 = true := by decide +kernel
/-- Records 33536 to 33599. -/
theorem records0524 : run test 33536 64 = true := by decide +kernel
/-- Records 33600 to 33663. -/
theorem records0525 : run test 33600 64 = true := by decide +kernel
/-- Records 33664 to 33727. -/
theorem records0526 : run test 33664 64 = true := by decide +kernel
/-- Records 33728 to 33791. -/
theorem records0527 : run test 33728 64 = true := by decide +kernel
/-- Records 33792 to 33855. -/
theorem records0528 : run test 33792 64 = true := by decide +kernel
/-- Records 33856 to 33919. -/
theorem records0529 : run test 33856 64 = true := by decide +kernel
/-- Records 33920 to 33983. -/
theorem records0530 : run test 33920 64 = true := by decide +kernel
/-- Records 33984 to 34047. -/
theorem records0531 : run test 33984 64 = true := by decide +kernel
/-- Records 34048 to 34111. -/
theorem records0532 : run test 34048 64 = true := by decide +kernel
/-- Records 34112 to 34175. -/
theorem records0533 : run test 34112 64 = true := by decide +kernel
/-- Records 34176 to 34239. -/
theorem records0534 : run test 34176 64 = true := by decide +kernel
/-- Records 34240 to 34303. -/
theorem records0535 : run test 34240 64 = true := by decide +kernel
/-- Records 34304 to 34367. -/
theorem records0536 : run test 34304 64 = true := by decide +kernel
/-- Records 34368 to 34431. -/
theorem records0537 : run test 34368 64 = true := by decide +kernel
/-- Records 34432 to 34495. -/
theorem records0538 : run test 34432 64 = true := by decide +kernel
/-- Records 34496 to 34559. -/
theorem records0539 : run test 34496 64 = true := by decide +kernel
/-- Records 34560 to 34623. -/
theorem records0540 : run test 34560 64 = true := by decide +kernel
/-- Records 34624 to 34687. -/
theorem records0541 : run test 34624 64 = true := by decide +kernel
/-- Records 34688 to 34751. -/
theorem records0542 : run test 34688 64 = true := by decide +kernel
/-- Records 34752 to 34815. -/
theorem records0543 : run test 34752 64 = true := by decide +kernel
/-- Records 34816 to 34879. -/
theorem records0544 : run test 34816 64 = true := by decide +kernel
/-- Records 34880 to 34943. -/
theorem records0545 : run test 34880 64 = true := by decide +kernel
/-- Records 34944 to 35007. -/
theorem records0546 : run test 34944 64 = true := by decide +kernel
/-- Records 35008 to 35071. -/
theorem records0547 : run test 35008 64 = true := by decide +kernel
/-- Records 35072 to 35135. -/
theorem records0548 : run test 35072 64 = true := by decide +kernel
/-- Records 35136 to 35199. -/
theorem records0549 : run test 35136 64 = true := by decide +kernel
/-- Records 35200 to 35263. -/
theorem records0550 : run test 35200 64 = true := by decide +kernel
/-- Records 35264 to 35327. -/
theorem records0551 : run test 35264 64 = true := by decide +kernel
/-- Records 35328 to 35391. -/
theorem records0552 : run test 35328 64 = true := by decide +kernel
/-- Records 35392 to 35455. -/
theorem records0553 : run test 35392 64 = true := by decide +kernel
/-- Records 35456 to 35519. -/
theorem records0554 : run test 35456 64 = true := by decide +kernel
/-- Records 35520 to 35583. -/
theorem records0555 : run test 35520 64 = true := by decide +kernel
/-- Records 35584 to 35647. -/
theorem records0556 : run test 35584 64 = true := by decide +kernel
/-- Records 35648 to 35711. -/
theorem records0557 : run test 35648 64 = true := by decide +kernel
/-- Records 35712 to 35775. -/
theorem records0558 : run test 35712 64 = true := by decide +kernel
/-- Records 35776 to 35839. -/
theorem records0559 : run test 35776 64 = true := by decide +kernel
/-- Records 35840 to 35903. -/
theorem records0560 : run test 35840 64 = true := by decide +kernel
/-- Records 35904 to 35967. -/
theorem records0561 : run test 35904 64 = true := by decide +kernel
/-- Records 35968 to 36031. -/
theorem records0562 : run test 35968 64 = true := by decide +kernel
/-- Records 36032 to 36095. -/
theorem records0563 : run test 36032 64 = true := by decide +kernel
/-- Records 36096 to 36159. -/
theorem records0564 : run test 36096 64 = true := by decide +kernel
/-- Records 36160 to 36223. -/
theorem records0565 : run test 36160 64 = true := by decide +kernel
/-- Records 36224 to 36287. -/
theorem records0566 : run test 36224 64 = true := by decide +kernel
/-- Records 36288 to 36351. -/
theorem records0567 : run test 36288 64 = true := by decide +kernel
/-- Records 36352 to 36415. -/
theorem records0568 : run test 36352 64 = true := by decide +kernel
/-- Records 36416 to 36479. -/
theorem records0569 : run test 36416 64 = true := by decide +kernel
/-- Records 36480 to 36543. -/
theorem records0570 : run test 36480 64 = true := by decide +kernel
/-- Records 36544 to 36607. -/
theorem records0571 : run test 36544 64 = true := by decide +kernel
/-- Records 36608 to 36671. -/
theorem records0572 : run test 36608 64 = true := by decide +kernel
/-- Records 36672 to 36735. -/
theorem records0573 : run test 36672 64 = true := by decide +kernel
/-- Records 36736 to 36799. -/
theorem records0574 : run test 36736 64 = true := by decide +kernel
/-- Records 36800 to 36863. -/
theorem records0575 : run test 36800 64 = true := by decide +kernel
/-- Records 36864 to 36927. -/
theorem records0576 : run test 36864 64 = true := by decide +kernel
/-- Records 36928 to 36991. -/
theorem records0577 : run test 36928 64 = true := by decide +kernel
/-- Records 36992 to 37055. -/
theorem records0578 : run test 36992 64 = true := by decide +kernel
/-- Records 37056 to 37119. -/
theorem records0579 : run test 37056 64 = true := by decide +kernel
/-- Records 37120 to 37183. -/
theorem records0580 : run test 37120 64 = true := by decide +kernel
/-- Records 37184 to 37247. -/
theorem records0581 : run test 37184 64 = true := by decide +kernel
/-- Records 37248 to 37311. -/
theorem records0582 : run test 37248 64 = true := by decide +kernel
/-- Records 37312 to 37375. -/
theorem records0583 : run test 37312 64 = true := by decide +kernel
/-- Records 37376 to 37439. -/
theorem records0584 : run test 37376 64 = true := by decide +kernel
/-- Records 37440 to 37503. -/
theorem records0585 : run test 37440 64 = true := by decide +kernel
/-- Records 37504 to 37567. -/
theorem records0586 : run test 37504 64 = true := by decide +kernel
/-- Records 37568 to 37631. -/
theorem records0587 : run test 37568 64 = true := by decide +kernel
/-- Records 37632 to 37695. -/
theorem records0588 : run test 37632 64 = true := by decide +kernel
/-- Records 37696 to 37759. -/
theorem records0589 : run test 37696 64 = true := by decide +kernel
/-- Records 37760 to 37823. -/
theorem records0590 : run test 37760 64 = true := by decide +kernel
/-- Records 37824 to 37887. -/
theorem records0591 : run test 37824 64 = true := by decide +kernel
/-- Records 37888 to 37951. -/
theorem records0592 : run test 37888 64 = true := by decide +kernel
/-- Records 37952 to 38015. -/
theorem records0593 : run test 37952 64 = true := by decide +kernel
/-- Records 38016 to 38079. -/
theorem records0594 : run test 38016 64 = true := by decide +kernel
/-- Records 38080 to 38143. -/
theorem records0595 : run test 38080 64 = true := by decide +kernel
/-- Records 38144 to 38207. -/
theorem records0596 : run test 38144 64 = true := by decide +kernel
/-- Records 38208 to 38271. -/
theorem records0597 : run test 38208 64 = true := by decide +kernel
/-- Records 38272 to 38335. -/
theorem records0598 : run test 38272 64 = true := by decide +kernel
/-- Records 38336 to 38399. -/
theorem records0599 : run test 38336 64 = true := by decide +kernel
/-- Records 38400 to 38463. -/
theorem records0600 : run test 38400 64 = true := by decide +kernel
/-- Records 38464 to 38527. -/
theorem records0601 : run test 38464 64 = true := by decide +kernel
/-- Records 38528 to 38591. -/
theorem records0602 : run test 38528 64 = true := by decide +kernel
/-- Records 38592 to 38655. -/
theorem records0603 : run test 38592 64 = true := by decide +kernel
/-- Records 38656 to 38719. -/
theorem records0604 : run test 38656 64 = true := by decide +kernel
/-- Records 38720 to 38783. -/
theorem records0605 : run test 38720 64 = true := by decide +kernel
/-- Records 38784 to 38847. -/
theorem records0606 : run test 38784 64 = true := by decide +kernel
/-- Records 38848 to 38911. -/
theorem records0607 : run test 38848 64 = true := by decide +kernel
/-- Records 38912 to 38975. -/
theorem records0608 : run test 38912 64 = true := by decide +kernel
/-- Records 38976 to 39039. -/
theorem records0609 : run test 38976 64 = true := by decide +kernel
/-- Records 39040 to 39103. -/
theorem records0610 : run test 39040 64 = true := by decide +kernel
/-- Records 39104 to 39167. -/
theorem records0611 : run test 39104 64 = true := by decide +kernel
/-- Records 39168 to 39231. -/
theorem records0612 : run test 39168 64 = true := by decide +kernel
/-- Records 39232 to 39295. -/
theorem records0613 : run test 39232 64 = true := by decide +kernel
/-- Records 39296 to 39359. -/
theorem records0614 : run test 39296 64 = true := by decide +kernel
/-- Records 39360 to 39423. -/
theorem records0615 : run test 39360 64 = true := by decide +kernel
/-- Records 39424 to 39487. -/
theorem records0616 : run test 39424 64 = true := by decide +kernel
/-- Records 39488 to 39551. -/
theorem records0617 : run test 39488 64 = true := by decide +kernel
/-- Records 39552 to 39615. -/
theorem records0618 : run test 39552 64 = true := by decide +kernel
/-- Records 39616 to 39679. -/
theorem records0619 : run test 39616 64 = true := by decide +kernel
/-- Records 39680 to 39743. -/
theorem records0620 : run test 39680 64 = true := by decide +kernel
/-- Records 39744 to 39807. -/
theorem records0621 : run test 39744 64 = true := by decide +kernel
/-- Records 39808 to 39871. -/
theorem records0622 : run test 39808 64 = true := by decide +kernel
/-- Records 39872 to 39935. -/
theorem records0623 : run test 39872 64 = true := by decide +kernel
/-- Records 39936 to 39999. -/
theorem records0624 : run test 39936 64 = true := by decide +kernel
/-- Records 40000 to 40063. -/
theorem records0625 : run test 40000 64 = true := by decide +kernel
/-- Records 40064 to 40127. -/
theorem records0626 : run test 40064 64 = true := by decide +kernel
/-- Records 40128 to 40191. -/
theorem records0627 : run test 40128 64 = true := by decide +kernel
/-- Records 40192 to 40255. -/
theorem records0628 : run test 40192 64 = true := by decide +kernel
/-- Records 40256 to 40319. -/
theorem records0629 : run test 40256 64 = true := by decide +kernel
/-- Records 40320 to 40383. -/
theorem records0630 : run test 40320 64 = true := by decide +kernel
/-- Records 40384 to 40447. -/
theorem records0631 : run test 40384 64 = true := by decide +kernel
/-- Records 40448 to 40511. -/
theorem records0632 : run test 40448 64 = true := by decide +kernel
/-- Records 40512 to 40575. -/
theorem records0633 : run test 40512 64 = true := by decide +kernel
/-- Records 40576 to 40639. -/
theorem records0634 : run test 40576 64 = true := by decide +kernel
/-- Records 40640 to 40703. -/
theorem records0635 : run test 40640 64 = true := by decide +kernel
/-- Records 40704 to 40767. -/
theorem records0636 : run test 40704 64 = true := by decide +kernel
/-- Records 40768 to 40831. -/
theorem records0637 : run test 40768 64 = true := by decide +kernel
/-- Records 40832 to 40895. -/
theorem records0638 : run test 40832 64 = true := by decide +kernel
/-- Records 40896 to 40959. -/
theorem records0639 : run test 40896 64 = true := by decide +kernel
/-- Records 40960 to 41023. -/
theorem records0640 : run test 40960 64 = true := by decide +kernel
/-- Records 41024 to 41087. -/
theorem records0641 : run test 41024 64 = true := by decide +kernel
/-- Records 41088 to 41151. -/
theorem records0642 : run test 41088 64 = true := by decide +kernel
/-- Records 41152 to 41215. -/
theorem records0643 : run test 41152 64 = true := by decide +kernel
/-- Records 41216 to 41279. -/
theorem records0644 : run test 41216 64 = true := by decide +kernel
/-- Records 41280 to 41343. -/
theorem records0645 : run test 41280 64 = true := by decide +kernel
/-- Records 41344 to 41407. -/
theorem records0646 : run test 41344 64 = true := by decide +kernel
/-- Records 41408 to 41471. -/
theorem records0647 : run test 41408 64 = true := by decide +kernel
/-- Records 41472 to 41535. -/
theorem records0648 : run test 41472 64 = true := by decide +kernel
/-- Records 41536 to 41599. -/
theorem records0649 : run test 41536 64 = true := by decide +kernel
/-- Records 41600 to 41663. -/
theorem records0650 : run test 41600 64 = true := by decide +kernel
/-- Records 41664 to 41727. -/
theorem records0651 : run test 41664 64 = true := by decide +kernel
/-- Records 41728 to 41791. -/
theorem records0652 : run test 41728 64 = true := by decide +kernel
/-- Records 41792 to 41855. -/
theorem records0653 : run test 41792 64 = true := by decide +kernel
/-- Records 41856 to 41919. -/
theorem records0654 : run test 41856 64 = true := by decide +kernel
/-- Records 41920 to 41983. -/
theorem records0655 : run test 41920 64 = true := by decide +kernel
/-- Records 41984 to 42047. -/
theorem records0656 : run test 41984 64 = true := by decide +kernel
/-- Records 42048 to 42111. -/
theorem records0657 : run test 42048 64 = true := by decide +kernel
/-- Records 42112 to 42175. -/
theorem records0658 : run test 42112 64 = true := by decide +kernel
/-- Records 42176 to 42239. -/
theorem records0659 : run test 42176 64 = true := by decide +kernel
/-- Records 42240 to 42303. -/
theorem records0660 : run test 42240 64 = true := by decide +kernel
/-- Records 42304 to 42367. -/
theorem records0661 : run test 42304 64 = true := by decide +kernel
/-- Records 42368 to 42431. -/
theorem records0662 : run test 42368 64 = true := by decide +kernel
/-- Records 42432 to 42495. -/
theorem records0663 : run test 42432 64 = true := by decide +kernel
/-- Records 42496 to 42559. -/
theorem records0664 : run test 42496 64 = true := by decide +kernel
/-- Records 42560 to 42623. -/
theorem records0665 : run test 42560 64 = true := by decide +kernel
/-- Records 42624 to 42687. -/
theorem records0666 : run test 42624 64 = true := by decide +kernel
/-- Records 42688 to 42751. -/
theorem records0667 : run test 42688 64 = true := by decide +kernel
/-- Records 42752 to 42815. -/
theorem records0668 : run test 42752 64 = true := by decide +kernel
/-- Records 42816 to 42879. -/
theorem records0669 : run test 42816 64 = true := by decide +kernel
/-- Records 42880 to 42943. -/
theorem records0670 : run test 42880 64 = true := by decide +kernel
/-- Records 42944 to 43007. -/
theorem records0671 : run test 42944 64 = true := by decide +kernel
/-- Records 43008 to 43071. -/
theorem records0672 : run test 43008 64 = true := by decide +kernel
/-- Records 43072 to 43135. -/
theorem records0673 : run test 43072 64 = true := by decide +kernel
/-- Records 43136 to 43199. -/
theorem records0674 : run test 43136 64 = true := by decide +kernel
/-- Records 43200 to 43263. -/
theorem records0675 : run test 43200 64 = true := by decide +kernel
/-- Records 43264 to 43327. -/
theorem records0676 : run test 43264 64 = true := by decide +kernel
/-- Records 43328 to 43391. -/
theorem records0677 : run test 43328 64 = true := by decide +kernel
/-- Records 43392 to 43455. -/
theorem records0678 : run test 43392 64 = true := by decide +kernel
/-- Records 43456 to 43519. -/
theorem records0679 : run test 43456 64 = true := by decide +kernel
/-- Records 43520 to 43583. -/
theorem records0680 : run test 43520 64 = true := by decide +kernel
/-- Records 43584 to 43647. -/
theorem records0681 : run test 43584 64 = true := by decide +kernel
/-- Records 43648 to 43711. -/
theorem records0682 : run test 43648 64 = true := by decide +kernel
/-- Records 43712 to 43775. -/
theorem records0683 : run test 43712 64 = true := by decide +kernel
/-- Records 43776 to 43839. -/
theorem records0684 : run test 43776 64 = true := by decide +kernel
/-- Records 43840 to 43903. -/
theorem records0685 : run test 43840 64 = true := by decide +kernel
/-- Records 43904 to 43967. -/
theorem records0686 : run test 43904 64 = true := by decide +kernel
/-- Records 43968 to 44031. -/
theorem records0687 : run test 43968 64 = true := by decide +kernel
/-- Records 44032 to 44095. -/
theorem records0688 : run test 44032 64 = true := by decide +kernel
/-- Records 44096 to 44159. -/
theorem records0689 : run test 44096 64 = true := by decide +kernel
/-- Records 44160 to 44223. -/
theorem records0690 : run test 44160 64 = true := by decide +kernel
/-- Records 44224 to 44287. -/
theorem records0691 : run test 44224 64 = true := by decide +kernel
/-- Records 44288 to 44351. -/
theorem records0692 : run test 44288 64 = true := by decide +kernel
/-- Records 44352 to 44415. -/
theorem records0693 : run test 44352 64 = true := by decide +kernel
/-- Records 44416 to 44479. -/
theorem records0694 : run test 44416 64 = true := by decide +kernel
/-- Records 44480 to 44543. -/
theorem records0695 : run test 44480 64 = true := by decide +kernel
/-- Records 44544 to 44607. -/
theorem records0696 : run test 44544 64 = true := by decide +kernel
/-- Records 44608 to 44671. -/
theorem records0697 : run test 44608 64 = true := by decide +kernel
/-- Records 44672 to 44735. -/
theorem records0698 : run test 44672 64 = true := by decide +kernel
/-- Records 44736 to 44799. -/
theorem records0699 : run test 44736 64 = true := by decide +kernel
/-- Records 44800 to 44863. -/
theorem records0700 : run test 44800 64 = true := by decide +kernel
/-- Records 44864 to 44927. -/
theorem records0701 : run test 44864 64 = true := by decide +kernel
/-- Records 44928 to 44991. -/
theorem records0702 : run test 44928 64 = true := by decide +kernel
/-- Records 44992 to 45055. -/
theorem records0703 : run test 44992 64 = true := by decide +kernel
/-- Records 45056 to 45119. -/
theorem records0704 : run test 45056 64 = true := by decide +kernel
/-- Records 45120 to 45183. -/
theorem records0705 : run test 45120 64 = true := by decide +kernel
/-- Records 45184 to 45247. -/
theorem records0706 : run test 45184 64 = true := by decide +kernel
/-- Records 45248 to 45311. -/
theorem records0707 : run test 45248 64 = true := by decide +kernel
/-- Records 45312 to 45375. -/
theorem records0708 : run test 45312 64 = true := by decide +kernel
/-- Records 45376 to 45439. -/
theorem records0709 : run test 45376 64 = true := by decide +kernel
/-- Records 45440 to 45503. -/
theorem records0710 : run test 45440 64 = true := by decide +kernel
/-- Records 45504 to 45567. -/
theorem records0711 : run test 45504 64 = true := by decide +kernel
/-- Records 45568 to 45631. -/
theorem records0712 : run test 45568 64 = true := by decide +kernel
/-- Records 45632 to 45695. -/
theorem records0713 : run test 45632 64 = true := by decide +kernel
/-- Records 45696 to 45759. -/
theorem records0714 : run test 45696 64 = true := by decide +kernel
/-- Records 45760 to 45823. -/
theorem records0715 : run test 45760 64 = true := by decide +kernel
/-- Records 45824 to 45887. -/
theorem records0716 : run test 45824 64 = true := by decide +kernel
/-- Records 45888 to 45951. -/
theorem records0717 : run test 45888 64 = true := by decide +kernel
/-- Records 45952 to 46015. -/
theorem records0718 : run test 45952 64 = true := by decide +kernel
/-- Records 46016 to 46079. -/
theorem records0719 : run test 46016 64 = true := by decide +kernel
/-- Records 46080 to 46143. -/
theorem records0720 : run test 46080 64 = true := by decide +kernel
/-- Records 46144 to 46207. -/
theorem records0721 : run test 46144 64 = true := by decide +kernel
/-- Records 46208 to 46271. -/
theorem records0722 : run test 46208 64 = true := by decide +kernel
/-- Records 46272 to 46335. -/
theorem records0723 : run test 46272 64 = true := by decide +kernel
/-- Records 46336 to 46399. -/
theorem records0724 : run test 46336 64 = true := by decide +kernel
/-- Records 46400 to 46463. -/
theorem records0725 : run test 46400 64 = true := by decide +kernel
/-- Records 46464 to 46527. -/
theorem records0726 : run test 46464 64 = true := by decide +kernel
/-- Records 46528 to 46591. -/
theorem records0727 : run test 46528 64 = true := by decide +kernel
/-- Records 46592 to 46655. -/
theorem records0728 : run test 46592 64 = true := by decide +kernel
/-- Records 46656 to 46719. -/
theorem records0729 : run test 46656 64 = true := by decide +kernel
/-- Records 46720 to 46783. -/
theorem records0730 : run test 46720 64 = true := by decide +kernel
/-- Records 46784 to 46847. -/
theorem records0731 : run test 46784 64 = true := by decide +kernel
/-- Records 46848 to 46911. -/
theorem records0732 : run test 46848 64 = true := by decide +kernel
/-- Records 46912 to 46975. -/
theorem records0733 : run test 46912 64 = true := by decide +kernel
/-- Records 46976 to 47039. -/
theorem records0734 : run test 46976 64 = true := by decide +kernel
/-- Records 47040 to 47103. -/
theorem records0735 : run test 47040 64 = true := by decide +kernel
/-- Records 47104 to 47167. -/
theorem records0736 : run test 47104 64 = true := by decide +kernel
/-- Records 47168 to 47231. -/
theorem records0737 : run test 47168 64 = true := by decide +kernel
/-- Records 47232 to 47295. -/
theorem records0738 : run test 47232 64 = true := by decide +kernel
/-- Records 47296 to 47359. -/
theorem records0739 : run test 47296 64 = true := by decide +kernel
/-- Records 47360 to 47423. -/
theorem records0740 : run test 47360 64 = true := by decide +kernel
/-- Records 47424 to 47487. -/
theorem records0741 : run test 47424 64 = true := by decide +kernel
/-- Records 47488 to 47551. -/
theorem records0742 : run test 47488 64 = true := by decide +kernel
/-- Records 47552 to 47615. -/
theorem records0743 : run test 47552 64 = true := by decide +kernel
/-- Records 47616 to 47679. -/
theorem records0744 : run test 47616 64 = true := by decide +kernel
/-- Records 47680 to 47743. -/
theorem records0745 : run test 47680 64 = true := by decide +kernel
/-- Records 47744 to 47807. -/
theorem records0746 : run test 47744 64 = true := by decide +kernel
/-- Records 47808 to 47871. -/
theorem records0747 : run test 47808 64 = true := by decide +kernel
/-- Records 47872 to 47935. -/
theorem records0748 : run test 47872 64 = true := by decide +kernel
/-- Records 47936 to 47999. -/
theorem records0749 : run test 47936 64 = true := by decide +kernel
/-- Records 48000 to 48063. -/
theorem records0750 : run test 48000 64 = true := by decide +kernel
/-- Records 48064 to 48127. -/
theorem records0751 : run test 48064 64 = true := by decide +kernel
/-- Records 48128 to 48191. -/
theorem records0752 : run test 48128 64 = true := by decide +kernel
/-- Records 48192 to 48255. -/
theorem records0753 : run test 48192 64 = true := by decide +kernel
/-- Records 48256 to 48319. -/
theorem records0754 : run test 48256 64 = true := by decide +kernel
/-- Records 48320 to 48383. -/
theorem records0755 : run test 48320 64 = true := by decide +kernel
/-- Records 48384 to 48447. -/
theorem records0756 : run test 48384 64 = true := by decide +kernel
/-- Records 48448 to 48511. -/
theorem records0757 : run test 48448 64 = true := by decide +kernel
/-- Records 48512 to 48575. -/
theorem records0758 : run test 48512 64 = true := by decide +kernel
/-- Records 48576 to 48639. -/
theorem records0759 : run test 48576 64 = true := by decide +kernel
/-- Records 48640 to 48703. -/
theorem records0760 : run test 48640 64 = true := by decide +kernel
/-- Records 48704 to 48767. -/
theorem records0761 : run test 48704 64 = true := by decide +kernel
/-- Records 48768 to 48831. -/
theorem records0762 : run test 48768 64 = true := by decide +kernel
/-- Records 48832 to 48895. -/
theorem records0763 : run test 48832 64 = true := by decide +kernel
/-- Records 48896 to 48959. -/
theorem records0764 : run test 48896 64 = true := by decide +kernel
/-- Records 48960 to 49023. -/
theorem records0765 : run test 48960 64 = true := by decide +kernel
/-- Records 49024 to 49087. -/
theorem records0766 : run test 49024 64 = true := by decide +kernel
/-- Records 49088 to 49151. -/
theorem records0767 : run test 49088 64 = true := by decide +kernel
/-- Records 49152 to 49215. -/
theorem records0768 : run test 49152 64 = true := by decide +kernel
/-- Records 49216 to 49279. -/
theorem records0769 : run test 49216 64 = true := by decide +kernel
/-- Records 49280 to 49343. -/
theorem records0770 : run test 49280 64 = true := by decide +kernel
/-- Records 49344 to 49407. -/
theorem records0771 : run test 49344 64 = true := by decide +kernel
/-- Records 49408 to 49471. -/
theorem records0772 : run test 49408 64 = true := by decide +kernel
/-- Records 49472 to 49535. -/
theorem records0773 : run test 49472 64 = true := by decide +kernel
/-- Records 49536 to 49599. -/
theorem records0774 : run test 49536 64 = true := by decide +kernel
/-- Records 49600 to 49663. -/
theorem records0775 : run test 49600 64 = true := by decide +kernel
/-- Records 49664 to 49727. -/
theorem records0776 : run test 49664 64 = true := by decide +kernel
/-- Records 49728 to 49791. -/
theorem records0777 : run test 49728 64 = true := by decide +kernel
/-- Records 49792 to 49855. -/
theorem records0778 : run test 49792 64 = true := by decide +kernel
/-- Records 49856 to 49919. -/
theorem records0779 : run test 49856 64 = true := by decide +kernel
/-- Records 49920 to 49983. -/
theorem records0780 : run test 49920 64 = true := by decide +kernel
/-- Records 49984 to 50047. -/
theorem records0781 : run test 49984 64 = true := by decide +kernel
/-- Records 50048 to 50111. -/
theorem records0782 : run test 50048 64 = true := by decide +kernel
/-- Records 50112 to 50175. -/
theorem records0783 : run test 50112 64 = true := by decide +kernel
/-- Records 50176 to 50239. -/
theorem records0784 : run test 50176 64 = true := by decide +kernel
/-- Records 50240 to 50303. -/
theorem records0785 : run test 50240 64 = true := by decide +kernel
/-- Records 50304 to 50367. -/
theorem records0786 : run test 50304 64 = true := by decide +kernel
/-- Records 50368 to 50431. -/
theorem records0787 : run test 50368 64 = true := by decide +kernel
/-- Records 50432 to 50495. -/
theorem records0788 : run test 50432 64 = true := by decide +kernel
/-- Records 50496 to 50559. -/
theorem records0789 : run test 50496 64 = true := by decide +kernel
/-- Records 50560 to 50623. -/
theorem records0790 : run test 50560 64 = true := by decide +kernel
/-- Records 50624 to 50687. -/
theorem records0791 : run test 50624 64 = true := by decide +kernel
/-- Records 50688 to 50751. -/
theorem records0792 : run test 50688 64 = true := by decide +kernel
/-- Records 50752 to 50815. -/
theorem records0793 : run test 50752 64 = true := by decide +kernel
/-- Records 50816 to 50879. -/
theorem records0794 : run test 50816 64 = true := by decide +kernel
/-- Records 50880 to 50943. -/
theorem records0795 : run test 50880 64 = true := by decide +kernel
/-- Records 50944 to 51007. -/
theorem records0796 : run test 50944 64 = true := by decide +kernel
/-- Records 51008 to 51071. -/
theorem records0797 : run test 51008 64 = true := by decide +kernel
/-- Records 51072 to 51135. -/
theorem records0798 : run test 51072 64 = true := by decide +kernel
/-- Records 51136 to 51199. -/
theorem records0799 : run test 51136 64 = true := by decide +kernel
/-- Records 51200 to 51263. -/
theorem records0800 : run test 51200 64 = true := by decide +kernel
/-- Records 51264 to 51327. -/
theorem records0801 : run test 51264 64 = true := by decide +kernel
/-- Records 51328 to 51391. -/
theorem records0802 : run test 51328 64 = true := by decide +kernel
/-- Records 51392 to 51455. -/
theorem records0803 : run test 51392 64 = true := by decide +kernel
/-- Records 51456 to 51519. -/
theorem records0804 : run test 51456 64 = true := by decide +kernel
/-- Records 51520 to 51583. -/
theorem records0805 : run test 51520 64 = true := by decide +kernel
/-- Records 51584 to 51647. -/
theorem records0806 : run test 51584 64 = true := by decide +kernel
/-- Records 51648 to 51711. -/
theorem records0807 : run test 51648 64 = true := by decide +kernel
/-- Records 51712 to 51775. -/
theorem records0808 : run test 51712 64 = true := by decide +kernel
/-- Records 51776 to 51839. -/
theorem records0809 : run test 51776 64 = true := by decide +kernel
/-- Records 51840 to 51903. -/
theorem records0810 : run test 51840 64 = true := by decide +kernel
/-- Records 51904 to 51967. -/
theorem records0811 : run test 51904 64 = true := by decide +kernel
/-- Records 51968 to 52031. -/
theorem records0812 : run test 51968 64 = true := by decide +kernel
/-- Records 52032 to 52095. -/
theorem records0813 : run test 52032 64 = true := by decide +kernel
/-- Records 52096 to 52159. -/
theorem records0814 : run test 52096 64 = true := by decide +kernel
/-- Records 52160 to 52223. -/
theorem records0815 : run test 52160 64 = true := by decide +kernel
/-- Records 52224 to 52287. -/
theorem records0816 : run test 52224 64 = true := by decide +kernel
/-- Records 52288 to 52351. -/
theorem records0817 : run test 52288 64 = true := by decide +kernel
/-- Records 52352 to 52415. -/
theorem records0818 : run test 52352 64 = true := by decide +kernel
/-- Records 52416 to 52479. -/
theorem records0819 : run test 52416 64 = true := by decide +kernel
/-- Records 52480 to 52543. -/
theorem records0820 : run test 52480 64 = true := by decide +kernel
/-- Records 52544 to 52607. -/
theorem records0821 : run test 52544 64 = true := by decide +kernel
/-- Records 52608 to 52671. -/
theorem records0822 : run test 52608 64 = true := by decide +kernel
/-- Records 52672 to 52735. -/
theorem records0823 : run test 52672 64 = true := by decide +kernel
/-- Records 52736 to 52799. -/
theorem records0824 : run test 52736 64 = true := by decide +kernel
/-- Records 52800 to 52863. -/
theorem records0825 : run test 52800 64 = true := by decide +kernel
/-- Records 52864 to 52927. -/
theorem records0826 : run test 52864 64 = true := by decide +kernel
/-- Records 52928 to 52991. -/
theorem records0827 : run test 52928 64 = true := by decide +kernel
/-- Records 52992 to 53055. -/
theorem records0828 : run test 52992 64 = true := by decide +kernel
/-- Records 53056 to 53119. -/
theorem records0829 : run test 53056 64 = true := by decide +kernel
/-- Records 53120 to 53183. -/
theorem records0830 : run test 53120 64 = true := by decide +kernel
/-- Records 53184 to 53247. -/
theorem records0831 : run test 53184 64 = true := by decide +kernel
/-- Records 53248 to 53311. -/
theorem records0832 : run test 53248 64 = true := by decide +kernel
/-- Records 53312 to 53375. -/
theorem records0833 : run test 53312 64 = true := by decide +kernel
/-- Records 53376 to 53439. -/
theorem records0834 : run test 53376 64 = true := by decide +kernel
/-- Records 53440 to 53503. -/
theorem records0835 : run test 53440 64 = true := by decide +kernel
/-- Records 53504 to 53567. -/
theorem records0836 : run test 53504 64 = true := by decide +kernel
/-- Records 53568 to 53631. -/
theorem records0837 : run test 53568 64 = true := by decide +kernel
/-- Records 53632 to 53695. -/
theorem records0838 : run test 53632 64 = true := by decide +kernel
/-- Records 53696 to 53759. -/
theorem records0839 : run test 53696 64 = true := by decide +kernel
/-- Records 53760 to 53823. -/
theorem records0840 : run test 53760 64 = true := by decide +kernel
/-- Records 53824 to 53887. -/
theorem records0841 : run test 53824 64 = true := by decide +kernel
/-- Records 53888 to 53951. -/
theorem records0842 : run test 53888 64 = true := by decide +kernel
/-- Records 53952 to 54015. -/
theorem records0843 : run test 53952 64 = true := by decide +kernel
/-- Records 54016 to 54079. -/
theorem records0844 : run test 54016 64 = true := by decide +kernel
/-- Records 54080 to 54143. -/
theorem records0845 : run test 54080 64 = true := by decide +kernel
/-- Records 54144 to 54207. -/
theorem records0846 : run test 54144 64 = true := by decide +kernel
/-- Records 54208 to 54271. -/
theorem records0847 : run test 54208 64 = true := by decide +kernel
/-- Records 54272 to 54335. -/
theorem records0848 : run test 54272 64 = true := by decide +kernel
/-- Records 54336 to 54399. -/
theorem records0849 : run test 54336 64 = true := by decide +kernel
/-- Records 54400 to 54463. -/
theorem records0850 : run test 54400 64 = true := by decide +kernel
/-- Records 54464 to 54527. -/
theorem records0851 : run test 54464 64 = true := by decide +kernel
/-- Records 54528 to 54591. -/
theorem records0852 : run test 54528 64 = true := by decide +kernel
/-- Records 54592 to 54655. -/
theorem records0853 : run test 54592 64 = true := by decide +kernel
/-- Records 54656 to 54719. -/
theorem records0854 : run test 54656 64 = true := by decide +kernel
/-- Records 54720 to 54783. -/
theorem records0855 : run test 54720 64 = true := by decide +kernel
/-- Records 54784 to 54847. -/
theorem records0856 : run test 54784 64 = true := by decide +kernel
/-- Records 54848 to 54911. -/
theorem records0857 : run test 54848 64 = true := by decide +kernel
/-- Records 54912 to 54975. -/
theorem records0858 : run test 54912 64 = true := by decide +kernel
/-- Records 54976 to 55039. -/
theorem records0859 : run test 54976 64 = true := by decide +kernel
/-- Records 55040 to 55103. -/
theorem records0860 : run test 55040 64 = true := by decide +kernel
/-- Records 55104 to 55167. -/
theorem records0861 : run test 55104 64 = true := by decide +kernel
/-- Records 55168 to 55231. -/
theorem records0862 : run test 55168 64 = true := by decide +kernel
/-- Records 55232 to 55295. -/
theorem records0863 : run test 55232 64 = true := by decide +kernel
/-- Records 55296 to 55359. -/
theorem records0864 : run test 55296 64 = true := by decide +kernel
/-- Records 55360 to 55423. -/
theorem records0865 : run test 55360 64 = true := by decide +kernel
/-- Records 55424 to 55487. -/
theorem records0866 : run test 55424 64 = true := by decide +kernel
/-- Records 55488 to 55551. -/
theorem records0867 : run test 55488 64 = true := by decide +kernel
/-- Records 55552 to 55615. -/
theorem records0868 : run test 55552 64 = true := by decide +kernel
/-- Records 55616 to 55679. -/
theorem records0869 : run test 55616 64 = true := by decide +kernel
/-- Records 55680 to 55743. -/
theorem records0870 : run test 55680 64 = true := by decide +kernel
/-- Records 55744 to 55807. -/
theorem records0871 : run test 55744 64 = true := by decide +kernel
/-- Records 55808 to 55871. -/
theorem records0872 : run test 55808 64 = true := by decide +kernel
/-- Records 55872 to 55935. -/
theorem records0873 : run test 55872 64 = true := by decide +kernel
/-- Records 55936 to 55999. -/
theorem records0874 : run test 55936 64 = true := by decide +kernel
/-- Records 56000 to 56063. -/
theorem records0875 : run test 56000 64 = true := by decide +kernel
/-- Records 56064 to 56127. -/
theorem records0876 : run test 56064 64 = true := by decide +kernel
/-- Records 56128 to 56191. -/
theorem records0877 : run test 56128 64 = true := by decide +kernel
/-- Records 56192 to 56255. -/
theorem records0878 : run test 56192 64 = true := by decide +kernel
/-- Records 56256 to 56319. -/
theorem records0879 : run test 56256 64 = true := by decide +kernel
/-- Records 56320 to 56383. -/
theorem records0880 : run test 56320 64 = true := by decide +kernel
/-- Records 56384 to 56447. -/
theorem records0881 : run test 56384 64 = true := by decide +kernel
/-- Records 56448 to 56511. -/
theorem records0882 : run test 56448 64 = true := by decide +kernel
/-- Records 56512 to 56575. -/
theorem records0883 : run test 56512 64 = true := by decide +kernel
/-- Records 56576 to 56639. -/
theorem records0884 : run test 56576 64 = true := by decide +kernel
/-- Records 56640 to 56703. -/
theorem records0885 : run test 56640 64 = true := by decide +kernel
/-- Records 56704 to 56767. -/
theorem records0886 : run test 56704 64 = true := by decide +kernel
/-- Records 56768 to 56831. -/
theorem records0887 : run test 56768 64 = true := by decide +kernel
/-- Records 56832 to 56895. -/
theorem records0888 : run test 56832 64 = true := by decide +kernel
/-- Records 56896 to 56959. -/
theorem records0889 : run test 56896 64 = true := by decide +kernel
/-- Records 56960 to 57023. -/
theorem records0890 : run test 56960 64 = true := by decide +kernel
/-- Records 57024 to 57087. -/
theorem records0891 : run test 57024 64 = true := by decide +kernel
/-- Records 57088 to 57151. -/
theorem records0892 : run test 57088 64 = true := by decide +kernel
/-- Records 57152 to 57215. -/
theorem records0893 : run test 57152 64 = true := by decide +kernel
/-- Records 57216 to 57279. -/
theorem records0894 : run test 57216 64 = true := by decide +kernel
/-- Records 57280 to 57343. -/
theorem records0895 : run test 57280 64 = true := by decide +kernel
/-- Records 57344 to 57407. -/
theorem records0896 : run test 57344 64 = true := by decide +kernel
/-- Records 57408 to 57471. -/
theorem records0897 : run test 57408 64 = true := by decide +kernel
/-- Records 57472 to 57535. -/
theorem records0898 : run test 57472 64 = true := by decide +kernel
/-- Records 57536 to 57599. -/
theorem records0899 : run test 57536 64 = true := by decide +kernel
/-- Records 57600 to 57663. -/
theorem records0900 : run test 57600 64 = true := by decide +kernel
/-- Records 57664 to 57727. -/
theorem records0901 : run test 57664 64 = true := by decide +kernel
/-- Records 57728 to 57791. -/
theorem records0902 : run test 57728 64 = true := by decide +kernel
/-- Records 57792 to 57855. -/
theorem records0903 : run test 57792 64 = true := by decide +kernel
/-- Records 57856 to 57919. -/
theorem records0904 : run test 57856 64 = true := by decide +kernel
/-- Records 57920 to 57983. -/
theorem records0905 : run test 57920 64 = true := by decide +kernel
/-- Records 57984 to 58047. -/
theorem records0906 : run test 57984 64 = true := by decide +kernel
/-- Records 58048 to 58111. -/
theorem records0907 : run test 58048 64 = true := by decide +kernel
/-- Records 58112 to 58175. -/
theorem records0908 : run test 58112 64 = true := by decide +kernel
/-- Records 58176 to 58239. -/
theorem records0909 : run test 58176 64 = true := by decide +kernel
/-- Records 58240 to 58303. -/
theorem records0910 : run test 58240 64 = true := by decide +kernel
/-- Records 58304 to 58367. -/
theorem records0911 : run test 58304 64 = true := by decide +kernel
/-- Records 58368 to 58431. -/
theorem records0912 : run test 58368 64 = true := by decide +kernel
/-- Records 58432 to 58495. -/
theorem records0913 : run test 58432 64 = true := by decide +kernel
/-- Records 58496 to 58559. -/
theorem records0914 : run test 58496 64 = true := by decide +kernel
/-- Records 58560 to 58623. -/
theorem records0915 : run test 58560 64 = true := by decide +kernel
/-- Records 58624 to 58687. -/
theorem records0916 : run test 58624 64 = true := by decide +kernel
/-- Records 58688 to 58751. -/
theorem records0917 : run test 58688 64 = true := by decide +kernel
/-- Records 58752 to 58815. -/
theorem records0918 : run test 58752 64 = true := by decide +kernel
/-- Records 58816 to 58879. -/
theorem records0919 : run test 58816 64 = true := by decide +kernel
/-- Records 58880 to 58943. -/
theorem records0920 : run test 58880 64 = true := by decide +kernel
/-- Records 58944 to 59007. -/
theorem records0921 : run test 58944 64 = true := by decide +kernel
/-- Records 59008 to 59071. -/
theorem records0922 : run test 59008 64 = true := by decide +kernel
/-- Records 59072 to 59135. -/
theorem records0923 : run test 59072 64 = true := by decide +kernel
/-- Records 59136 to 59199. -/
theorem records0924 : run test 59136 64 = true := by decide +kernel
/-- Records 59200 to 59263. -/
theorem records0925 : run test 59200 64 = true := by decide +kernel
/-- Records 59264 to 59327. -/
theorem records0926 : run test 59264 64 = true := by decide +kernel
/-- Records 59328 to 59391. -/
theorem records0927 : run test 59328 64 = true := by decide +kernel
/-- Records 59392 to 59455. -/
theorem records0928 : run test 59392 64 = true := by decide +kernel
/-- Records 59456 to 59519. -/
theorem records0929 : run test 59456 64 = true := by decide +kernel
/-- Records 59520 to 59583. -/
theorem records0930 : run test 59520 64 = true := by decide +kernel
/-- Records 59584 to 59647. -/
theorem records0931 : run test 59584 64 = true := by decide +kernel
/-- Records 59648 to 59711. -/
theorem records0932 : run test 59648 64 = true := by decide +kernel
/-- Records 59712 to 59775. -/
theorem records0933 : run test 59712 64 = true := by decide +kernel
/-- Records 59776 to 59839. -/
theorem records0934 : run test 59776 64 = true := by decide +kernel
/-- Records 59840 to 59903. -/
theorem records0935 : run test 59840 64 = true := by decide +kernel
/-- Records 59904 to 59967. -/
theorem records0936 : run test 59904 64 = true := by decide +kernel
/-- Records 59968 to 60031. -/
theorem records0937 : run test 59968 64 = true := by decide +kernel
/-- Records 60032 to 60095. -/
theorem records0938 : run test 60032 64 = true := by decide +kernel
/-- Records 60096 to 60159. -/
theorem records0939 : run test 60096 64 = true := by decide +kernel
/-- Records 60160 to 60223. -/
theorem records0940 : run test 60160 64 = true := by decide +kernel
/-- Records 60224 to 60287. -/
theorem records0941 : run test 60224 64 = true := by decide +kernel
/-- Records 60288 to 60351. -/
theorem records0942 : run test 60288 64 = true := by decide +kernel
/-- Records 60352 to 60415. -/
theorem records0943 : run test 60352 64 = true := by decide +kernel
/-- Records 60416 to 60479. -/
theorem records0944 : run test 60416 64 = true := by decide +kernel
/-- Records 60480 to 60543. -/
theorem records0945 : run test 60480 64 = true := by decide +kernel
/-- Records 60544 to 60607. -/
theorem records0946 : run test 60544 64 = true := by decide +kernel
/-- Records 60608 to 60671. -/
theorem records0947 : run test 60608 64 = true := by decide +kernel
/-- Records 60672 to 60735. -/
theorem records0948 : run test 60672 64 = true := by decide +kernel
/-- Records 60736 to 60799. -/
theorem records0949 : run test 60736 64 = true := by decide +kernel
/-- Records 60800 to 60863. -/
theorem records0950 : run test 60800 64 = true := by decide +kernel
/-- Records 60864 to 60927. -/
theorem records0951 : run test 60864 64 = true := by decide +kernel
/-- Records 60928 to 60991. -/
theorem records0952 : run test 60928 64 = true := by decide +kernel
/-- Records 60992 to 61055. -/
theorem records0953 : run test 60992 64 = true := by decide +kernel
/-- Records 61056 to 61119. -/
theorem records0954 : run test 61056 64 = true := by decide +kernel
/-- Records 61120 to 61183. -/
theorem records0955 : run test 61120 64 = true := by decide +kernel
/-- Records 61184 to 61247. -/
theorem records0956 : run test 61184 64 = true := by decide +kernel
/-- Records 61248 to 61311. -/
theorem records0957 : run test 61248 64 = true := by decide +kernel
/-- Records 61312 to 61375. -/
theorem records0958 : run test 61312 64 = true := by decide +kernel
/-- Records 61376 to 61439. -/
theorem records0959 : run test 61376 64 = true := by decide +kernel
/-- Records 61440 to 61503. -/
theorem records0960 : run test 61440 64 = true := by decide +kernel
/-- Records 61504 to 61567. -/
theorem records0961 : run test 61504 64 = true := by decide +kernel
/-- Records 61568 to 61631. -/
theorem records0962 : run test 61568 64 = true := by decide +kernel
/-- Records 61632 to 61695. -/
theorem records0963 : run test 61632 64 = true := by decide +kernel
/-- Records 61696 to 61759. -/
theorem records0964 : run test 61696 64 = true := by decide +kernel
/-- Records 61760 to 61823. -/
theorem records0965 : run test 61760 64 = true := by decide +kernel
/-- Records 61824 to 61887. -/
theorem records0966 : run test 61824 64 = true := by decide +kernel
/-- Records 61888 to 61951. -/
theorem records0967 : run test 61888 64 = true := by decide +kernel
/-- Records 61952 to 62015. -/
theorem records0968 : run test 61952 64 = true := by decide +kernel
/-- Records 62016 to 62079. -/
theorem records0969 : run test 62016 64 = true := by decide +kernel
/-- Records 62080 to 62143. -/
theorem records0970 : run test 62080 64 = true := by decide +kernel
/-- Records 62144 to 62207. -/
theorem records0971 : run test 62144 64 = true := by decide +kernel
/-- Records 62208 to 62271. -/
theorem records0972 : run test 62208 64 = true := by decide +kernel
/-- Records 62272 to 62335. -/
theorem records0973 : run test 62272 64 = true := by decide +kernel
/-- Records 62336 to 62399. -/
theorem records0974 : run test 62336 64 = true := by decide +kernel
/-- Records 62400 to 62463. -/
theorem records0975 : run test 62400 64 = true := by decide +kernel
/-- Records 62464 to 62527. -/
theorem records0976 : run test 62464 64 = true := by decide +kernel
/-- Records 62528 to 62591. -/
theorem records0977 : run test 62528 64 = true := by decide +kernel
/-- Records 62592 to 62655. -/
theorem records0978 : run test 62592 64 = true := by decide +kernel
/-- Records 62656 to 62719. -/
theorem records0979 : run test 62656 64 = true := by decide +kernel
/-- Records 62720 to 62783. -/
theorem records0980 : run test 62720 64 = true := by decide +kernel
/-- Records 62784 to 62847. -/
theorem records0981 : run test 62784 64 = true := by decide +kernel
/-- Records 62848 to 62911. -/
theorem records0982 : run test 62848 64 = true := by decide +kernel
/-- Records 62912 to 62975. -/
theorem records0983 : run test 62912 64 = true := by decide +kernel
/-- Records 62976 to 63039. -/
theorem records0984 : run test 62976 64 = true := by decide +kernel
/-- Records 63040 to 63103. -/
theorem records0985 : run test 63040 64 = true := by decide +kernel
/-- Records 63104 to 63167. -/
theorem records0986 : run test 63104 64 = true := by decide +kernel
/-- Records 63168 to 63231. -/
theorem records0987 : run test 63168 64 = true := by decide +kernel
/-- Records 63232 to 63295. -/
theorem records0988 : run test 63232 64 = true := by decide +kernel
/-- Records 63296 to 63359. -/
theorem records0989 : run test 63296 64 = true := by decide +kernel
/-- Records 63360 to 63423. -/
theorem records0990 : run test 63360 64 = true := by decide +kernel
/-- Records 63424 to 63487. -/
theorem records0991 : run test 63424 64 = true := by decide +kernel
/-- Records 63488 to 63551. -/
theorem records0992 : run test 63488 64 = true := by decide +kernel
/-- Records 63552 to 63615. -/
theorem records0993 : run test 63552 64 = true := by decide +kernel
/-- Records 63616 to 63679. -/
theorem records0994 : run test 63616 64 = true := by decide +kernel
/-- Records 63680 to 63743. -/
theorem records0995 : run test 63680 64 = true := by decide +kernel
/-- Records 63744 to 63807. -/
theorem records0996 : run test 63744 64 = true := by decide +kernel
/-- Records 63808 to 63871. -/
theorem records0997 : run test 63808 64 = true := by decide +kernel
/-- Records 63872 to 63935. -/
theorem records0998 : run test 63872 64 = true := by decide +kernel
/-- Records 63936 to 63999. -/
theorem records0999 : run test 63936 64 = true := by decide +kernel
/-- Records 64000 to 64063. -/
theorem records1000 : run test 64000 64 = true := by decide +kernel
/-- Records 64064 to 64127. -/
theorem records1001 : run test 64064 64 = true := by decide +kernel
/-- Records 64128 to 64191. -/
theorem records1002 : run test 64128 64 = true := by decide +kernel
/-- Records 64192 to 64255. -/
theorem records1003 : run test 64192 64 = true := by decide +kernel
/-- Records 64256 to 64319. -/
theorem records1004 : run test 64256 64 = true := by decide +kernel
/-- Records 64320 to 64383. -/
theorem records1005 : run test 64320 64 = true := by decide +kernel
/-- Records 64384 to 64447. -/
theorem records1006 : run test 64384 64 = true := by decide +kernel
/-- Records 64448 to 64511. -/
theorem records1007 : run test 64448 64 = true := by decide +kernel
/-- Records 64512 to 64575. -/
theorem records1008 : run test 64512 64 = true := by decide +kernel
/-- Records 64576 to 64639. -/
theorem records1009 : run test 64576 64 = true := by decide +kernel
/-- Records 64640 to 64703. -/
theorem records1010 : run test 64640 64 = true := by decide +kernel
/-- Records 64704 to 64767. -/
theorem records1011 : run test 64704 64 = true := by decide +kernel
/-- Records 64768 to 64831. -/
theorem records1012 : run test 64768 64 = true := by decide +kernel
/-- Records 64832 to 64895. -/
theorem records1013 : run test 64832 64 = true := by decide +kernel
/-- Records 64896 to 64959. -/
theorem records1014 : run test 64896 64 = true := by decide +kernel
/-- Records 64960 to 65023. -/
theorem records1015 : run test 64960 64 = true := by decide +kernel
/-- Records 65024 to 65087. -/
theorem records1016 : run test 65024 64 = true := by decide +kernel
/-- Records 65088 to 65151. -/
theorem records1017 : run test 65088 64 = true := by decide +kernel
/-- Records 65152 to 65215. -/
theorem records1018 : run test 65152 64 = true := by decide +kernel
/-- Records 65216 to 65279. -/
theorem records1019 : run test 65216 64 = true := by decide +kernel
/-- Records 65280 to 65343. -/
theorem records1020 : run test 65280 64 = true := by decide +kernel
/-- Records 65344 to 65407. -/
theorem records1021 : run test 65344 64 = true := by decide +kernel
/-- Records 65408 to 65471. -/
theorem records1022 : run test 65408 64 = true := by decide +kernel
/-- Records 65472 to 65535. -/
theorem records1023 : run test 65472 64 = true := by decide +kernel
/-- Records 65536 to 65599. -/
theorem records1024 : run test 65536 64 = true := by decide +kernel
/-- Records 65600 to 65663. -/
theorem records1025 : run test 65600 64 = true := by decide +kernel
/-- Records 65664 to 65727. -/
theorem records1026 : run test 65664 64 = true := by decide +kernel
/-- Records 65728 to 65791. -/
theorem records1027 : run test 65728 64 = true := by decide +kernel
/-- Records 65792 to 65855. -/
theorem records1028 : run test 65792 64 = true := by decide +kernel
/-- Records 65856 to 65919. -/
theorem records1029 : run test 65856 64 = true := by decide +kernel
/-- Records 65920 to 65983. -/
theorem records1030 : run test 65920 64 = true := by decide +kernel
/-- Records 65984 to 66047. -/
theorem records1031 : run test 65984 64 = true := by decide +kernel
/-- Records 66048 to 66111. -/
theorem records1032 : run test 66048 64 = true := by decide +kernel
/-- Records 66112 to 66175. -/
theorem records1033 : run test 66112 64 = true := by decide +kernel
/-- Records 66176 to 66239. -/
theorem records1034 : run test 66176 64 = true := by decide +kernel
/-- Records 66240 to 66303. -/
theorem records1035 : run test 66240 64 = true := by decide +kernel
/-- Records 66304 to 66367. -/
theorem records1036 : run test 66304 64 = true := by decide +kernel
/-- Records 66368 to 66431. -/
theorem records1037 : run test 66368 64 = true := by decide +kernel
/-- Records 66432 to 66495. -/
theorem records1038 : run test 66432 64 = true := by decide +kernel
/-- Records 66496 to 66559. -/
theorem records1039 : run test 66496 64 = true := by decide +kernel
/-- Records 66560 to 66623. -/
theorem records1040 : run test 66560 64 = true := by decide +kernel
/-- Records 66624 to 66687. -/
theorem records1041 : run test 66624 64 = true := by decide +kernel
/-- Records 66688 to 66751. -/
theorem records1042 : run test 66688 64 = true := by decide +kernel
/-- Records 66752 to 66815. -/
theorem records1043 : run test 66752 64 = true := by decide +kernel
/-- Records 66816 to 66879. -/
theorem records1044 : run test 66816 64 = true := by decide +kernel
/-- Records 66880 to 66943. -/
theorem records1045 : run test 66880 64 = true := by decide +kernel
/-- Records 66944 to 67007. -/
theorem records1046 : run test 66944 64 = true := by decide +kernel
/-- Records 67008 to 67071. -/
theorem records1047 : run test 67008 64 = true := by decide +kernel
/-- Records 67072 to 67135. -/
theorem records1048 : run test 67072 64 = true := by decide +kernel
/-- Records 67136 to 67199. -/
theorem records1049 : run test 67136 64 = true := by decide +kernel
/-- Records 67200 to 67263. -/
theorem records1050 : run test 67200 64 = true := by decide +kernel
/-- Records 67264 to 67327. -/
theorem records1051 : run test 67264 64 = true := by decide +kernel
/-- Records 67328 to 67391. -/
theorem records1052 : run test 67328 64 = true := by decide +kernel
/-- Records 67392 to 67455. -/
theorem records1053 : run test 67392 64 = true := by decide +kernel
/-- Records 67456 to 67519. -/
theorem records1054 : run test 67456 64 = true := by decide +kernel
/-- Records 67520 to 67583. -/
theorem records1055 : run test 67520 64 = true := by decide +kernel
/-- Records 67584 to 67647. -/
theorem records1056 : run test 67584 64 = true := by decide +kernel
/-- Records 67648 to 67711. -/
theorem records1057 : run test 67648 64 = true := by decide +kernel
/-- Records 67712 to 67775. -/
theorem records1058 : run test 67712 64 = true := by decide +kernel
/-- Records 67776 to 67839. -/
theorem records1059 : run test 67776 64 = true := by decide +kernel
/-- Records 67840 to 67903. -/
theorem records1060 : run test 67840 64 = true := by decide +kernel
/-- Records 67904 to 67967. -/
theorem records1061 : run test 67904 64 = true := by decide +kernel
/-- Records 67968 to 68031. -/
theorem records1062 : run test 67968 64 = true := by decide +kernel
/-- Records 68032 to 68095. -/
theorem records1063 : run test 68032 64 = true := by decide +kernel
/-- Records 68096 to 68159. -/
theorem records1064 : run test 68096 64 = true := by decide +kernel
/-- Records 68160 to 68223. -/
theorem records1065 : run test 68160 64 = true := by decide +kernel
/-- Records 68224 to 68287. -/
theorem records1066 : run test 68224 64 = true := by decide +kernel
/-- Records 68288 to 68351. -/
theorem records1067 : run test 68288 64 = true := by decide +kernel
/-- Records 68352 to 68415. -/
theorem records1068 : run test 68352 64 = true := by decide +kernel
/-- Records 68416 to 68479. -/
theorem records1069 : run test 68416 64 = true := by decide +kernel
/-- Records 68480 to 68543. -/
theorem records1070 : run test 68480 64 = true := by decide +kernel
/-- Records 68544 to 68607. -/
theorem records1071 : run test 68544 64 = true := by decide +kernel
/-- Records 68608 to 68671. -/
theorem records1072 : run test 68608 64 = true := by decide +kernel
/-- Records 68672 to 68735. -/
theorem records1073 : run test 68672 64 = true := by decide +kernel
/-- Records 68736 to 68799. -/
theorem records1074 : run test 68736 64 = true := by decide +kernel
/-- Records 68800 to 68863. -/
theorem records1075 : run test 68800 64 = true := by decide +kernel
/-- Records 68864 to 68927. -/
theorem records1076 : run test 68864 64 = true := by decide +kernel
/-- Records 68928 to 68991. -/
theorem records1077 : run test 68928 64 = true := by decide +kernel
/-- Records 68992 to 69055. -/
theorem records1078 : run test 68992 64 = true := by decide +kernel
/-- Records 69056 to 69119. -/
theorem records1079 : run test 69056 64 = true := by decide +kernel
/-- Records 69120 to 69183. -/
theorem records1080 : run test 69120 64 = true := by decide +kernel
/-- Records 69184 to 69247. -/
theorem records1081 : run test 69184 64 = true := by decide +kernel
/-- Records 69248 to 69311. -/
theorem records1082 : run test 69248 64 = true := by decide +kernel
/-- Records 69312 to 69375. -/
theorem records1083 : run test 69312 64 = true := by decide +kernel
/-- Records 69376 to 69439. -/
theorem records1084 : run test 69376 64 = true := by decide +kernel
/-- Records 69440 to 69503. -/
theorem records1085 : run test 69440 64 = true := by decide +kernel
/-- Records 69504 to 69567. -/
theorem records1086 : run test 69504 64 = true := by decide +kernel
/-- Records 69568 to 69631. -/
theorem records1087 : run test 69568 64 = true := by decide +kernel
/-- Records 69632 to 69695. -/
theorem records1088 : run test 69632 64 = true := by decide +kernel
/-- Records 69696 to 69759. -/
theorem records1089 : run test 69696 64 = true := by decide +kernel
/-- Records 69760 to 69823. -/
theorem records1090 : run test 69760 64 = true := by decide +kernel
/-- Records 69824 to 69887. -/
theorem records1091 : run test 69824 64 = true := by decide +kernel
/-- Records 69888 to 69951. -/
theorem records1092 : run test 69888 64 = true := by decide +kernel
/-- Records 69952 to 70015. -/
theorem records1093 : run test 69952 64 = true := by decide +kernel
/-- Records 70016 to 70079. -/
theorem records1094 : run test 70016 64 = true := by decide +kernel
/-- Records 70080 to 70143. -/
theorem records1095 : run test 70080 64 = true := by decide +kernel
/-- Records 70144 to 70207. -/
theorem records1096 : run test 70144 64 = true := by decide +kernel
/-- Records 70208 to 70271. -/
theorem records1097 : run test 70208 64 = true := by decide +kernel
/-- Records 70272 to 70335. -/
theorem records1098 : run test 70272 64 = true := by decide +kernel
/-- Records 70336 to 70399. -/
theorem records1099 : run test 70336 64 = true := by decide +kernel
/-- Records 70400 to 70463. -/
theorem records1100 : run test 70400 64 = true := by decide +kernel
/-- Records 70464 to 70527. -/
theorem records1101 : run test 70464 64 = true := by decide +kernel
/-- Records 70528 to 70591. -/
theorem records1102 : run test 70528 64 = true := by decide +kernel
/-- Records 70592 to 70655. -/
theorem records1103 : run test 70592 64 = true := by decide +kernel
/-- Records 70656 to 70719. -/
theorem records1104 : run test 70656 64 = true := by decide +kernel
/-- Records 70720 to 70783. -/
theorem records1105 : run test 70720 64 = true := by decide +kernel
/-- Records 70784 to 70847. -/
theorem records1106 : run test 70784 64 = true := by decide +kernel
/-- Records 70848 to 70911. -/
theorem records1107 : run test 70848 64 = true := by decide +kernel
/-- Records 70912 to 70975. -/
theorem records1108 : run test 70912 64 = true := by decide +kernel
/-- Records 70976 to 71039. -/
theorem records1109 : run test 70976 64 = true := by decide +kernel
/-- Records 71040 to 71103. -/
theorem records1110 : run test 71040 64 = true := by decide +kernel
/-- Records 71104 to 71167. -/
theorem records1111 : run test 71104 64 = true := by decide +kernel
/-- Records 71168 to 71231. -/
theorem records1112 : run test 71168 64 = true := by decide +kernel
/-- Records 71232 to 71295. -/
theorem records1113 : run test 71232 64 = true := by decide +kernel
/-- Records 71296 to 71359. -/
theorem records1114 : run test 71296 64 = true := by decide +kernel
/-- Records 71360 to 71423. -/
theorem records1115 : run test 71360 64 = true := by decide +kernel
/-- Records 71424 to 71487. -/
theorem records1116 : run test 71424 64 = true := by decide +kernel
/-- Records 71488 to 71551. -/
theorem records1117 : run test 71488 64 = true := by decide +kernel
/-- Records 71552 to 71615. -/
theorem records1118 : run test 71552 64 = true := by decide +kernel
/-- Records 71616 to 71679. -/
theorem records1119 : run test 71616 64 = true := by decide +kernel
/-- Records 71680 to 71743. -/
theorem records1120 : run test 71680 64 = true := by decide +kernel
/-- Records 71744 to 71807. -/
theorem records1121 : run test 71744 64 = true := by decide +kernel
/-- Records 71808 to 71871. -/
theorem records1122 : run test 71808 64 = true := by decide +kernel
/-- Records 71872 to 71935. -/
theorem records1123 : run test 71872 64 = true := by decide +kernel
/-- Records 71936 to 71999. -/
theorem records1124 : run test 71936 64 = true := by decide +kernel
/-- Records 72000 to 72063. -/
theorem records1125 : run test 72000 64 = true := by decide +kernel
/-- Records 72064 to 72127. -/
theorem records1126 : run test 72064 64 = true := by decide +kernel
/-- Records 72128 to 72191. -/
theorem records1127 : run test 72128 64 = true := by decide +kernel
/-- Records 72192 to 72255. -/
theorem records1128 : run test 72192 64 = true := by decide +kernel
/-- Records 72256 to 72319. -/
theorem records1129 : run test 72256 64 = true := by decide +kernel
/-- Records 72320 to 72383. -/
theorem records1130 : run test 72320 64 = true := by decide +kernel
/-- Records 72384 to 72447. -/
theorem records1131 : run test 72384 64 = true := by decide +kernel
/-- Records 72448 to 72511. -/
theorem records1132 : run test 72448 64 = true := by decide +kernel
/-- Records 72512 to 72575. -/
theorem records1133 : run test 72512 64 = true := by decide +kernel
/-- Records 72576 to 72639. -/
theorem records1134 : run test 72576 64 = true := by decide +kernel
/-- Records 72640 to 72703. -/
theorem records1135 : run test 72640 64 = true := by decide +kernel
/-- Records 72704 to 72767. -/
theorem records1136 : run test 72704 64 = true := by decide +kernel
/-- Records 72768 to 72831. -/
theorem records1137 : run test 72768 64 = true := by decide +kernel
/-- Records 72832 to 72895. -/
theorem records1138 : run test 72832 64 = true := by decide +kernel
/-- Records 72896 to 72959. -/
theorem records1139 : run test 72896 64 = true := by decide +kernel
/-- Records 72960 to 73023. -/
theorem records1140 : run test 72960 64 = true := by decide +kernel
/-- Records 73024 to 73087. -/
theorem records1141 : run test 73024 64 = true := by decide +kernel
/-- Records 73088 to 73151. -/
theorem records1142 : run test 73088 64 = true := by decide +kernel
/-- Records 73152 to 73215. -/
theorem records1143 : run test 73152 64 = true := by decide +kernel
/-- Records 73216 to 73279. -/
theorem records1144 : run test 73216 64 = true := by decide +kernel
/-- Records 73280 to 73343. -/
theorem records1145 : run test 73280 64 = true := by decide +kernel
/-- Records 73344 to 73407. -/
theorem records1146 : run test 73344 64 = true := by decide +kernel
/-- Records 73408 to 73471. -/
theorem records1147 : run test 73408 64 = true := by decide +kernel
/-- Records 73472 to 73535. -/
theorem records1148 : run test 73472 64 = true := by decide +kernel
/-- Records 73536 to 73599. -/
theorem records1149 : run test 73536 64 = true := by decide +kernel
/-- Records 73600 to 73663. -/
theorem records1150 : run test 73600 64 = true := by decide +kernel
/-- Records 73664 to 73727. -/
theorem records1151 : run test 73664 64 = true := by decide +kernel
/-- Records 73728 to 73791. -/
theorem records1152 : run test 73728 64 = true := by decide +kernel
/-- Records 73792 to 73855. -/
theorem records1153 : run test 73792 64 = true := by decide +kernel
/-- Records 73856 to 73919. -/
theorem records1154 : run test 73856 64 = true := by decide +kernel
/-- Records 73920 to 73983. -/
theorem records1155 : run test 73920 64 = true := by decide +kernel
/-- Records 73984 to 74047. -/
theorem records1156 : run test 73984 64 = true := by decide +kernel
/-- Records 74048 to 74111. -/
theorem records1157 : run test 74048 64 = true := by decide +kernel
/-- Records 74112 to 74175. -/
theorem records1158 : run test 74112 64 = true := by decide +kernel
/-- Records 74176 to 74239. -/
theorem records1159 : run test 74176 64 = true := by decide +kernel
/-- Records 74240 to 74303. -/
theorem records1160 : run test 74240 64 = true := by decide +kernel
/-- Records 74304 to 74367. -/
theorem records1161 : run test 74304 64 = true := by decide +kernel
/-- Records 74368 to 74431. -/
theorem records1162 : run test 74368 64 = true := by decide +kernel
/-- Records 74432 to 74495. -/
theorem records1163 : run test 74432 64 = true := by decide +kernel
/-- Records 74496 to 74559. -/
theorem records1164 : run test 74496 64 = true := by decide +kernel
/-- Records 74560 to 74623. -/
theorem records1165 : run test 74560 64 = true := by decide +kernel
/-- Records 74624 to 74684. -/
theorem records1166 : run test 74624 61 = true := by decide +kernel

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
/-- Records 0 to 7167 are clean. -/
theorem upto0112 : Upto test 0 7168 :=
  upto0096 |>.add records0096 |>.add records0097 |>.add records0098 |>.add records0099 |>.add records0100
    |>.add records0101 |>.add records0102 |>.add records0103 |>.add records0104 |>.add records0105 |>.add records0106
    |>.add records0107 |>.add records0108 |>.add records0109 |>.add records0110 |>.add records0111
/-- Records 0 to 8191 are clean. -/
theorem upto0128 : Upto test 0 8192 :=
  upto0112 |>.add records0112 |>.add records0113 |>.add records0114 |>.add records0115 |>.add records0116
    |>.add records0117 |>.add records0118 |>.add records0119 |>.add records0120 |>.add records0121 |>.add records0122
    |>.add records0123 |>.add records0124 |>.add records0125 |>.add records0126 |>.add records0127
/-- Records 0 to 9215 are clean. -/
theorem upto0144 : Upto test 0 9216 :=
  upto0128 |>.add records0128 |>.add records0129 |>.add records0130 |>.add records0131 |>.add records0132
    |>.add records0133 |>.add records0134 |>.add records0135 |>.add records0136 |>.add records0137 |>.add records0138
    |>.add records0139 |>.add records0140 |>.add records0141 |>.add records0142 |>.add records0143
/-- Records 0 to 10239 are clean. -/
theorem upto0160 : Upto test 0 10240 :=
  upto0144 |>.add records0144 |>.add records0145 |>.add records0146 |>.add records0147 |>.add records0148
    |>.add records0149 |>.add records0150 |>.add records0151 |>.add records0152 |>.add records0153 |>.add records0154
    |>.add records0155 |>.add records0156 |>.add records0157 |>.add records0158 |>.add records0159
/-- Records 0 to 11263 are clean. -/
theorem upto0176 : Upto test 0 11264 :=
  upto0160 |>.add records0160 |>.add records0161 |>.add records0162 |>.add records0163 |>.add records0164
    |>.add records0165 |>.add records0166 |>.add records0167 |>.add records0168 |>.add records0169 |>.add records0170
    |>.add records0171 |>.add records0172 |>.add records0173 |>.add records0174 |>.add records0175
/-- Records 0 to 12287 are clean. -/
theorem upto0192 : Upto test 0 12288 :=
  upto0176 |>.add records0176 |>.add records0177 |>.add records0178 |>.add records0179 |>.add records0180
    |>.add records0181 |>.add records0182 |>.add records0183 |>.add records0184 |>.add records0185 |>.add records0186
    |>.add records0187 |>.add records0188 |>.add records0189 |>.add records0190 |>.add records0191
/-- Records 0 to 13311 are clean. -/
theorem upto0208 : Upto test 0 13312 :=
  upto0192 |>.add records0192 |>.add records0193 |>.add records0194 |>.add records0195 |>.add records0196
    |>.add records0197 |>.add records0198 |>.add records0199 |>.add records0200 |>.add records0201 |>.add records0202
    |>.add records0203 |>.add records0204 |>.add records0205 |>.add records0206 |>.add records0207
/-- Records 0 to 14335 are clean. -/
theorem upto0224 : Upto test 0 14336 :=
  upto0208 |>.add records0208 |>.add records0209 |>.add records0210 |>.add records0211 |>.add records0212
    |>.add records0213 |>.add records0214 |>.add records0215 |>.add records0216 |>.add records0217 |>.add records0218
    |>.add records0219 |>.add records0220 |>.add records0221 |>.add records0222 |>.add records0223
/-- Records 0 to 15359 are clean. -/
theorem upto0240 : Upto test 0 15360 :=
  upto0224 |>.add records0224 |>.add records0225 |>.add records0226 |>.add records0227 |>.add records0228
    |>.add records0229 |>.add records0230 |>.add records0231 |>.add records0232 |>.add records0233 |>.add records0234
    |>.add records0235 |>.add records0236 |>.add records0237 |>.add records0238 |>.add records0239
/-- Records 0 to 16383 are clean. -/
theorem upto0256 : Upto test 0 16384 :=
  upto0240 |>.add records0240 |>.add records0241 |>.add records0242 |>.add records0243 |>.add records0244
    |>.add records0245 |>.add records0246 |>.add records0247 |>.add records0248 |>.add records0249 |>.add records0250
    |>.add records0251 |>.add records0252 |>.add records0253 |>.add records0254 |>.add records0255
/-- Records 0 to 17407 are clean. -/
theorem upto0272 : Upto test 0 17408 :=
  upto0256 |>.add records0256 |>.add records0257 |>.add records0258 |>.add records0259 |>.add records0260
    |>.add records0261 |>.add records0262 |>.add records0263 |>.add records0264 |>.add records0265 |>.add records0266
    |>.add records0267 |>.add records0268 |>.add records0269 |>.add records0270 |>.add records0271
/-- Records 0 to 18431 are clean. -/
theorem upto0288 : Upto test 0 18432 :=
  upto0272 |>.add records0272 |>.add records0273 |>.add records0274 |>.add records0275 |>.add records0276
    |>.add records0277 |>.add records0278 |>.add records0279 |>.add records0280 |>.add records0281 |>.add records0282
    |>.add records0283 |>.add records0284 |>.add records0285 |>.add records0286 |>.add records0287
/-- Records 0 to 19455 are clean. -/
theorem upto0304 : Upto test 0 19456 :=
  upto0288 |>.add records0288 |>.add records0289 |>.add records0290 |>.add records0291 |>.add records0292
    |>.add records0293 |>.add records0294 |>.add records0295 |>.add records0296 |>.add records0297 |>.add records0298
    |>.add records0299 |>.add records0300 |>.add records0301 |>.add records0302 |>.add records0303
/-- Records 0 to 20479 are clean. -/
theorem upto0320 : Upto test 0 20480 :=
  upto0304 |>.add records0304 |>.add records0305 |>.add records0306 |>.add records0307 |>.add records0308
    |>.add records0309 |>.add records0310 |>.add records0311 |>.add records0312 |>.add records0313 |>.add records0314
    |>.add records0315 |>.add records0316 |>.add records0317 |>.add records0318 |>.add records0319
/-- Records 0 to 21503 are clean. -/
theorem upto0336 : Upto test 0 21504 :=
  upto0320 |>.add records0320 |>.add records0321 |>.add records0322 |>.add records0323 |>.add records0324
    |>.add records0325 |>.add records0326 |>.add records0327 |>.add records0328 |>.add records0329 |>.add records0330
    |>.add records0331 |>.add records0332 |>.add records0333 |>.add records0334 |>.add records0335
/-- Records 0 to 22527 are clean. -/
theorem upto0352 : Upto test 0 22528 :=
  upto0336 |>.add records0336 |>.add records0337 |>.add records0338 |>.add records0339 |>.add records0340
    |>.add records0341 |>.add records0342 |>.add records0343 |>.add records0344 |>.add records0345 |>.add records0346
    |>.add records0347 |>.add records0348 |>.add records0349 |>.add records0350 |>.add records0351
/-- Records 0 to 23551 are clean. -/
theorem upto0368 : Upto test 0 23552 :=
  upto0352 |>.add records0352 |>.add records0353 |>.add records0354 |>.add records0355 |>.add records0356
    |>.add records0357 |>.add records0358 |>.add records0359 |>.add records0360 |>.add records0361 |>.add records0362
    |>.add records0363 |>.add records0364 |>.add records0365 |>.add records0366 |>.add records0367
/-- Records 0 to 24575 are clean. -/
theorem upto0384 : Upto test 0 24576 :=
  upto0368 |>.add records0368 |>.add records0369 |>.add records0370 |>.add records0371 |>.add records0372
    |>.add records0373 |>.add records0374 |>.add records0375 |>.add records0376 |>.add records0377 |>.add records0378
    |>.add records0379 |>.add records0380 |>.add records0381 |>.add records0382 |>.add records0383
/-- Records 0 to 25599 are clean. -/
theorem upto0400 : Upto test 0 25600 :=
  upto0384 |>.add records0384 |>.add records0385 |>.add records0386 |>.add records0387 |>.add records0388
    |>.add records0389 |>.add records0390 |>.add records0391 |>.add records0392 |>.add records0393 |>.add records0394
    |>.add records0395 |>.add records0396 |>.add records0397 |>.add records0398 |>.add records0399
/-- Records 0 to 26623 are clean. -/
theorem upto0416 : Upto test 0 26624 :=
  upto0400 |>.add records0400 |>.add records0401 |>.add records0402 |>.add records0403 |>.add records0404
    |>.add records0405 |>.add records0406 |>.add records0407 |>.add records0408 |>.add records0409 |>.add records0410
    |>.add records0411 |>.add records0412 |>.add records0413 |>.add records0414 |>.add records0415
/-- Records 0 to 27647 are clean. -/
theorem upto0432 : Upto test 0 27648 :=
  upto0416 |>.add records0416 |>.add records0417 |>.add records0418 |>.add records0419 |>.add records0420
    |>.add records0421 |>.add records0422 |>.add records0423 |>.add records0424 |>.add records0425 |>.add records0426
    |>.add records0427 |>.add records0428 |>.add records0429 |>.add records0430 |>.add records0431
/-- Records 0 to 28671 are clean. -/
theorem upto0448 : Upto test 0 28672 :=
  upto0432 |>.add records0432 |>.add records0433 |>.add records0434 |>.add records0435 |>.add records0436
    |>.add records0437 |>.add records0438 |>.add records0439 |>.add records0440 |>.add records0441 |>.add records0442
    |>.add records0443 |>.add records0444 |>.add records0445 |>.add records0446 |>.add records0447
/-- Records 0 to 29695 are clean. -/
theorem upto0464 : Upto test 0 29696 :=
  upto0448 |>.add records0448 |>.add records0449 |>.add records0450 |>.add records0451 |>.add records0452
    |>.add records0453 |>.add records0454 |>.add records0455 |>.add records0456 |>.add records0457 |>.add records0458
    |>.add records0459 |>.add records0460 |>.add records0461 |>.add records0462 |>.add records0463
/-- Records 0 to 30719 are clean. -/
theorem upto0480 : Upto test 0 30720 :=
  upto0464 |>.add records0464 |>.add records0465 |>.add records0466 |>.add records0467 |>.add records0468
    |>.add records0469 |>.add records0470 |>.add records0471 |>.add records0472 |>.add records0473 |>.add records0474
    |>.add records0475 |>.add records0476 |>.add records0477 |>.add records0478 |>.add records0479
/-- Records 0 to 31743 are clean. -/
theorem upto0496 : Upto test 0 31744 :=
  upto0480 |>.add records0480 |>.add records0481 |>.add records0482 |>.add records0483 |>.add records0484
    |>.add records0485 |>.add records0486 |>.add records0487 |>.add records0488 |>.add records0489 |>.add records0490
    |>.add records0491 |>.add records0492 |>.add records0493 |>.add records0494 |>.add records0495
/-- Records 0 to 32767 are clean. -/
theorem upto0512 : Upto test 0 32768 :=
  upto0496 |>.add records0496 |>.add records0497 |>.add records0498 |>.add records0499 |>.add records0500
    |>.add records0501 |>.add records0502 |>.add records0503 |>.add records0504 |>.add records0505 |>.add records0506
    |>.add records0507 |>.add records0508 |>.add records0509 |>.add records0510 |>.add records0511
/-- Records 0 to 33791 are clean. -/
theorem upto0528 : Upto test 0 33792 :=
  upto0512 |>.add records0512 |>.add records0513 |>.add records0514 |>.add records0515 |>.add records0516
    |>.add records0517 |>.add records0518 |>.add records0519 |>.add records0520 |>.add records0521 |>.add records0522
    |>.add records0523 |>.add records0524 |>.add records0525 |>.add records0526 |>.add records0527
/-- Records 0 to 34815 are clean. -/
theorem upto0544 : Upto test 0 34816 :=
  upto0528 |>.add records0528 |>.add records0529 |>.add records0530 |>.add records0531 |>.add records0532
    |>.add records0533 |>.add records0534 |>.add records0535 |>.add records0536 |>.add records0537 |>.add records0538
    |>.add records0539 |>.add records0540 |>.add records0541 |>.add records0542 |>.add records0543
/-- Records 0 to 35839 are clean. -/
theorem upto0560 : Upto test 0 35840 :=
  upto0544 |>.add records0544 |>.add records0545 |>.add records0546 |>.add records0547 |>.add records0548
    |>.add records0549 |>.add records0550 |>.add records0551 |>.add records0552 |>.add records0553 |>.add records0554
    |>.add records0555 |>.add records0556 |>.add records0557 |>.add records0558 |>.add records0559
/-- Records 0 to 36863 are clean. -/
theorem upto0576 : Upto test 0 36864 :=
  upto0560 |>.add records0560 |>.add records0561 |>.add records0562 |>.add records0563 |>.add records0564
    |>.add records0565 |>.add records0566 |>.add records0567 |>.add records0568 |>.add records0569 |>.add records0570
    |>.add records0571 |>.add records0572 |>.add records0573 |>.add records0574 |>.add records0575
/-- Records 0 to 37887 are clean. -/
theorem upto0592 : Upto test 0 37888 :=
  upto0576 |>.add records0576 |>.add records0577 |>.add records0578 |>.add records0579 |>.add records0580
    |>.add records0581 |>.add records0582 |>.add records0583 |>.add records0584 |>.add records0585 |>.add records0586
    |>.add records0587 |>.add records0588 |>.add records0589 |>.add records0590 |>.add records0591
/-- Records 0 to 38911 are clean. -/
theorem upto0608 : Upto test 0 38912 :=
  upto0592 |>.add records0592 |>.add records0593 |>.add records0594 |>.add records0595 |>.add records0596
    |>.add records0597 |>.add records0598 |>.add records0599 |>.add records0600 |>.add records0601 |>.add records0602
    |>.add records0603 |>.add records0604 |>.add records0605 |>.add records0606 |>.add records0607
/-- Records 0 to 39935 are clean. -/
theorem upto0624 : Upto test 0 39936 :=
  upto0608 |>.add records0608 |>.add records0609 |>.add records0610 |>.add records0611 |>.add records0612
    |>.add records0613 |>.add records0614 |>.add records0615 |>.add records0616 |>.add records0617 |>.add records0618
    |>.add records0619 |>.add records0620 |>.add records0621 |>.add records0622 |>.add records0623
/-- Records 0 to 40959 are clean. -/
theorem upto0640 : Upto test 0 40960 :=
  upto0624 |>.add records0624 |>.add records0625 |>.add records0626 |>.add records0627 |>.add records0628
    |>.add records0629 |>.add records0630 |>.add records0631 |>.add records0632 |>.add records0633 |>.add records0634
    |>.add records0635 |>.add records0636 |>.add records0637 |>.add records0638 |>.add records0639
/-- Records 0 to 41983 are clean. -/
theorem upto0656 : Upto test 0 41984 :=
  upto0640 |>.add records0640 |>.add records0641 |>.add records0642 |>.add records0643 |>.add records0644
    |>.add records0645 |>.add records0646 |>.add records0647 |>.add records0648 |>.add records0649 |>.add records0650
    |>.add records0651 |>.add records0652 |>.add records0653 |>.add records0654 |>.add records0655
/-- Records 0 to 43007 are clean. -/
theorem upto0672 : Upto test 0 43008 :=
  upto0656 |>.add records0656 |>.add records0657 |>.add records0658 |>.add records0659 |>.add records0660
    |>.add records0661 |>.add records0662 |>.add records0663 |>.add records0664 |>.add records0665 |>.add records0666
    |>.add records0667 |>.add records0668 |>.add records0669 |>.add records0670 |>.add records0671
/-- Records 0 to 44031 are clean. -/
theorem upto0688 : Upto test 0 44032 :=
  upto0672 |>.add records0672 |>.add records0673 |>.add records0674 |>.add records0675 |>.add records0676
    |>.add records0677 |>.add records0678 |>.add records0679 |>.add records0680 |>.add records0681 |>.add records0682
    |>.add records0683 |>.add records0684 |>.add records0685 |>.add records0686 |>.add records0687
/-- Records 0 to 45055 are clean. -/
theorem upto0704 : Upto test 0 45056 :=
  upto0688 |>.add records0688 |>.add records0689 |>.add records0690 |>.add records0691 |>.add records0692
    |>.add records0693 |>.add records0694 |>.add records0695 |>.add records0696 |>.add records0697 |>.add records0698
    |>.add records0699 |>.add records0700 |>.add records0701 |>.add records0702 |>.add records0703
/-- Records 0 to 46079 are clean. -/
theorem upto0720 : Upto test 0 46080 :=
  upto0704 |>.add records0704 |>.add records0705 |>.add records0706 |>.add records0707 |>.add records0708
    |>.add records0709 |>.add records0710 |>.add records0711 |>.add records0712 |>.add records0713 |>.add records0714
    |>.add records0715 |>.add records0716 |>.add records0717 |>.add records0718 |>.add records0719
/-- Records 0 to 47103 are clean. -/
theorem upto0736 : Upto test 0 47104 :=
  upto0720 |>.add records0720 |>.add records0721 |>.add records0722 |>.add records0723 |>.add records0724
    |>.add records0725 |>.add records0726 |>.add records0727 |>.add records0728 |>.add records0729 |>.add records0730
    |>.add records0731 |>.add records0732 |>.add records0733 |>.add records0734 |>.add records0735
/-- Records 0 to 48127 are clean. -/
theorem upto0752 : Upto test 0 48128 :=
  upto0736 |>.add records0736 |>.add records0737 |>.add records0738 |>.add records0739 |>.add records0740
    |>.add records0741 |>.add records0742 |>.add records0743 |>.add records0744 |>.add records0745 |>.add records0746
    |>.add records0747 |>.add records0748 |>.add records0749 |>.add records0750 |>.add records0751
/-- Records 0 to 49151 are clean. -/
theorem upto0768 : Upto test 0 49152 :=
  upto0752 |>.add records0752 |>.add records0753 |>.add records0754 |>.add records0755 |>.add records0756
    |>.add records0757 |>.add records0758 |>.add records0759 |>.add records0760 |>.add records0761 |>.add records0762
    |>.add records0763 |>.add records0764 |>.add records0765 |>.add records0766 |>.add records0767
/-- Records 0 to 50175 are clean. -/
theorem upto0784 : Upto test 0 50176 :=
  upto0768 |>.add records0768 |>.add records0769 |>.add records0770 |>.add records0771 |>.add records0772
    |>.add records0773 |>.add records0774 |>.add records0775 |>.add records0776 |>.add records0777 |>.add records0778
    |>.add records0779 |>.add records0780 |>.add records0781 |>.add records0782 |>.add records0783
/-- Records 0 to 51199 are clean. -/
theorem upto0800 : Upto test 0 51200 :=
  upto0784 |>.add records0784 |>.add records0785 |>.add records0786 |>.add records0787 |>.add records0788
    |>.add records0789 |>.add records0790 |>.add records0791 |>.add records0792 |>.add records0793 |>.add records0794
    |>.add records0795 |>.add records0796 |>.add records0797 |>.add records0798 |>.add records0799
/-- Records 0 to 52223 are clean. -/
theorem upto0816 : Upto test 0 52224 :=
  upto0800 |>.add records0800 |>.add records0801 |>.add records0802 |>.add records0803 |>.add records0804
    |>.add records0805 |>.add records0806 |>.add records0807 |>.add records0808 |>.add records0809 |>.add records0810
    |>.add records0811 |>.add records0812 |>.add records0813 |>.add records0814 |>.add records0815
/-- Records 0 to 53247 are clean. -/
theorem upto0832 : Upto test 0 53248 :=
  upto0816 |>.add records0816 |>.add records0817 |>.add records0818 |>.add records0819 |>.add records0820
    |>.add records0821 |>.add records0822 |>.add records0823 |>.add records0824 |>.add records0825 |>.add records0826
    |>.add records0827 |>.add records0828 |>.add records0829 |>.add records0830 |>.add records0831
/-- Records 0 to 54271 are clean. -/
theorem upto0848 : Upto test 0 54272 :=
  upto0832 |>.add records0832 |>.add records0833 |>.add records0834 |>.add records0835 |>.add records0836
    |>.add records0837 |>.add records0838 |>.add records0839 |>.add records0840 |>.add records0841 |>.add records0842
    |>.add records0843 |>.add records0844 |>.add records0845 |>.add records0846 |>.add records0847
/-- Records 0 to 55295 are clean. -/
theorem upto0864 : Upto test 0 55296 :=
  upto0848 |>.add records0848 |>.add records0849 |>.add records0850 |>.add records0851 |>.add records0852
    |>.add records0853 |>.add records0854 |>.add records0855 |>.add records0856 |>.add records0857 |>.add records0858
    |>.add records0859 |>.add records0860 |>.add records0861 |>.add records0862 |>.add records0863
/-- Records 0 to 56319 are clean. -/
theorem upto0880 : Upto test 0 56320 :=
  upto0864 |>.add records0864 |>.add records0865 |>.add records0866 |>.add records0867 |>.add records0868
    |>.add records0869 |>.add records0870 |>.add records0871 |>.add records0872 |>.add records0873 |>.add records0874
    |>.add records0875 |>.add records0876 |>.add records0877 |>.add records0878 |>.add records0879
/-- Records 0 to 57343 are clean. -/
theorem upto0896 : Upto test 0 57344 :=
  upto0880 |>.add records0880 |>.add records0881 |>.add records0882 |>.add records0883 |>.add records0884
    |>.add records0885 |>.add records0886 |>.add records0887 |>.add records0888 |>.add records0889 |>.add records0890
    |>.add records0891 |>.add records0892 |>.add records0893 |>.add records0894 |>.add records0895
/-- Records 0 to 58367 are clean. -/
theorem upto0912 : Upto test 0 58368 :=
  upto0896 |>.add records0896 |>.add records0897 |>.add records0898 |>.add records0899 |>.add records0900
    |>.add records0901 |>.add records0902 |>.add records0903 |>.add records0904 |>.add records0905 |>.add records0906
    |>.add records0907 |>.add records0908 |>.add records0909 |>.add records0910 |>.add records0911
/-- Records 0 to 59391 are clean. -/
theorem upto0928 : Upto test 0 59392 :=
  upto0912 |>.add records0912 |>.add records0913 |>.add records0914 |>.add records0915 |>.add records0916
    |>.add records0917 |>.add records0918 |>.add records0919 |>.add records0920 |>.add records0921 |>.add records0922
    |>.add records0923 |>.add records0924 |>.add records0925 |>.add records0926 |>.add records0927
/-- Records 0 to 60415 are clean. -/
theorem upto0944 : Upto test 0 60416 :=
  upto0928 |>.add records0928 |>.add records0929 |>.add records0930 |>.add records0931 |>.add records0932
    |>.add records0933 |>.add records0934 |>.add records0935 |>.add records0936 |>.add records0937 |>.add records0938
    |>.add records0939 |>.add records0940 |>.add records0941 |>.add records0942 |>.add records0943
/-- Records 0 to 61439 are clean. -/
theorem upto0960 : Upto test 0 61440 :=
  upto0944 |>.add records0944 |>.add records0945 |>.add records0946 |>.add records0947 |>.add records0948
    |>.add records0949 |>.add records0950 |>.add records0951 |>.add records0952 |>.add records0953 |>.add records0954
    |>.add records0955 |>.add records0956 |>.add records0957 |>.add records0958 |>.add records0959
/-- Records 0 to 62463 are clean. -/
theorem upto0976 : Upto test 0 62464 :=
  upto0960 |>.add records0960 |>.add records0961 |>.add records0962 |>.add records0963 |>.add records0964
    |>.add records0965 |>.add records0966 |>.add records0967 |>.add records0968 |>.add records0969 |>.add records0970
    |>.add records0971 |>.add records0972 |>.add records0973 |>.add records0974 |>.add records0975
/-- Records 0 to 63487 are clean. -/
theorem upto0992 : Upto test 0 63488 :=
  upto0976 |>.add records0976 |>.add records0977 |>.add records0978 |>.add records0979 |>.add records0980
    |>.add records0981 |>.add records0982 |>.add records0983 |>.add records0984 |>.add records0985 |>.add records0986
    |>.add records0987 |>.add records0988 |>.add records0989 |>.add records0990 |>.add records0991
/-- Records 0 to 64511 are clean. -/
theorem upto1008 : Upto test 0 64512 :=
  upto0992 |>.add records0992 |>.add records0993 |>.add records0994 |>.add records0995 |>.add records0996
    |>.add records0997 |>.add records0998 |>.add records0999 |>.add records1000 |>.add records1001 |>.add records1002
    |>.add records1003 |>.add records1004 |>.add records1005 |>.add records1006 |>.add records1007
/-- Records 0 to 65535 are clean. -/
theorem upto1024 : Upto test 0 65536 :=
  upto1008 |>.add records1008 |>.add records1009 |>.add records1010 |>.add records1011 |>.add records1012
    |>.add records1013 |>.add records1014 |>.add records1015 |>.add records1016 |>.add records1017 |>.add records1018
    |>.add records1019 |>.add records1020 |>.add records1021 |>.add records1022 |>.add records1023
/-- Records 0 to 66559 are clean. -/
theorem upto1040 : Upto test 0 66560 :=
  upto1024 |>.add records1024 |>.add records1025 |>.add records1026 |>.add records1027 |>.add records1028
    |>.add records1029 |>.add records1030 |>.add records1031 |>.add records1032 |>.add records1033 |>.add records1034
    |>.add records1035 |>.add records1036 |>.add records1037 |>.add records1038 |>.add records1039
/-- Records 0 to 67583 are clean. -/
theorem upto1056 : Upto test 0 67584 :=
  upto1040 |>.add records1040 |>.add records1041 |>.add records1042 |>.add records1043 |>.add records1044
    |>.add records1045 |>.add records1046 |>.add records1047 |>.add records1048 |>.add records1049 |>.add records1050
    |>.add records1051 |>.add records1052 |>.add records1053 |>.add records1054 |>.add records1055
/-- Records 0 to 68607 are clean. -/
theorem upto1072 : Upto test 0 68608 :=
  upto1056 |>.add records1056 |>.add records1057 |>.add records1058 |>.add records1059 |>.add records1060
    |>.add records1061 |>.add records1062 |>.add records1063 |>.add records1064 |>.add records1065 |>.add records1066
    |>.add records1067 |>.add records1068 |>.add records1069 |>.add records1070 |>.add records1071
/-- Records 0 to 69631 are clean. -/
theorem upto1088 : Upto test 0 69632 :=
  upto1072 |>.add records1072 |>.add records1073 |>.add records1074 |>.add records1075 |>.add records1076
    |>.add records1077 |>.add records1078 |>.add records1079 |>.add records1080 |>.add records1081 |>.add records1082
    |>.add records1083 |>.add records1084 |>.add records1085 |>.add records1086 |>.add records1087
/-- Records 0 to 70655 are clean. -/
theorem upto1104 : Upto test 0 70656 :=
  upto1088 |>.add records1088 |>.add records1089 |>.add records1090 |>.add records1091 |>.add records1092
    |>.add records1093 |>.add records1094 |>.add records1095 |>.add records1096 |>.add records1097 |>.add records1098
    |>.add records1099 |>.add records1100 |>.add records1101 |>.add records1102 |>.add records1103
/-- Records 0 to 71679 are clean. -/
theorem upto1120 : Upto test 0 71680 :=
  upto1104 |>.add records1104 |>.add records1105 |>.add records1106 |>.add records1107 |>.add records1108
    |>.add records1109 |>.add records1110 |>.add records1111 |>.add records1112 |>.add records1113 |>.add records1114
    |>.add records1115 |>.add records1116 |>.add records1117 |>.add records1118 |>.add records1119
/-- Records 0 to 72703 are clean. -/
theorem upto1136 : Upto test 0 72704 :=
  upto1120 |>.add records1120 |>.add records1121 |>.add records1122 |>.add records1123 |>.add records1124
    |>.add records1125 |>.add records1126 |>.add records1127 |>.add records1128 |>.add records1129 |>.add records1130
    |>.add records1131 |>.add records1132 |>.add records1133 |>.add records1134 |>.add records1135
/-- Records 0 to 73727 are clean. -/
theorem upto1152 : Upto test 0 73728 :=
  upto1136 |>.add records1136 |>.add records1137 |>.add records1138 |>.add records1139 |>.add records1140
    |>.add records1141 |>.add records1142 |>.add records1143 |>.add records1144 |>.add records1145 |>.add records1146
    |>.add records1147 |>.add records1148 |>.add records1149 |>.add records1150 |>.add records1151
/-- Records 0 to 74684 are clean. -/
theorem records : Upto test 0 74685 :=
  upto1152 |>.add records1152 |>.add records1153 |>.add records1154 |>.add records1155 |>.add records1156
    |>.add records1157 |>.add records1158 |>.add records1159 |>.add records1160 |>.add records1161 |>.add records1162
    |>.add records1163 |>.add records1164 |>.add records1165 |>.add records1166

end Growth1324.Upper.Data.RowWindows.CleanCopies
