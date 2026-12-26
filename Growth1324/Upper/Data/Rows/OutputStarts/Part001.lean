module

meta import Growth1324.Shared.RawNat

/-! The number of output records before each block, and the total: 32 bits each. Records 262144 to 392348 of
392349, 2048 to a chunk: record `2048*k+i` is `(chunk k >>> (32*i)) % 2^32`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.OutputStarts

/-- Records 262144 through 264191 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 0 1024)
/-- Records 264192 through 266239 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 1024 1024)
/-- Records 266240 through 268287 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 2048 1024)
/-- Records 268288 through 270335 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 3072 1024)
/-- Records 270336 through 272383 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 4096 1024)
/-- Records 272384 through 274431 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 5120 1024)
/-- Records 274432 through 276479 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 6144 1024)
/-- Records 276480 through 278527 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 7168 1024)
/-- Records 278528 through 280575 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 8192 1024)
/-- Records 280576 through 282623 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 9216 1024)
/-- Records 282624 through 284671 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 10240 1024)
/-- Records 284672 through 286719 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 11264 1024)
/-- Records 286720 through 288767 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 12288 1024)
/-- Records 288768 through 290815 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 13312 1024)
/-- Records 290816 through 292863 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 14336 1024)
/-- Records 292864 through 294911 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 15360 1024)
/-- Records 294912 through 296959 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 16384 1024)
/-- Records 296960 through 299007 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 17408 1024)
/-- Records 299008 through 301055 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 18432 1024)
/-- Records 301056 through 303103 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 19456 1024)
/-- Records 303104 through 305151 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 20480 1024)
/-- Records 305152 through 307199 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 21504 1024)
/-- Records 307200 through 309247 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 22528 1024)
/-- Records 309248 through 311295 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 23552 1024)
/-- Records 311296 through 313343 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 24576 1024)
/-- Records 313344 through 315391 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 25600 1024)
/-- Records 315392 through 317439 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 26624 1024)
/-- Records 317440 through 319487 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 27648 1024)
/-- Records 319488 through 321535 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 28672 1024)
/-- Records 321536 through 323583 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 29696 1024)
/-- Records 323584 through 325631 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 30720 1024)
/-- Records 325632 through 327679 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 31744 1024)
/-- Records 327680 through 329727 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 32768 1024)
/-- Records 329728 through 331775 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 33792 1024)
/-- Records 331776 through 333823 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 34816 1024)
/-- Records 333824 through 335871 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 35840 1024)
/-- Records 335872 through 337919 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 36864 1024)
/-- Records 337920 through 339967 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 37888 1024)
/-- Records 339968 through 342015 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 38912 1024)
/-- Records 342016 through 344063 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00167 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 39936 1024)
/-- Records 344064 through 346111 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00168 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 40960 1024)
/-- Records 346112 through 348159 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00169 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 41984 1024)
/-- Records 348160 through 350207 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00170 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 43008 1024)
/-- Records 350208 through 352255 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00171 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 44032 1024)
/-- Records 352256 through 354303 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00172 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 45056 1024)
/-- Records 354304 through 356351 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00173 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 46080 1024)
/-- Records 356352 through 358399 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00174 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 47104 1024)
/-- Records 358400 through 360447 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00175 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 48128 1024)
/-- Records 360448 through 362495 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00176 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 49152 1024)
/-- Records 362496 through 364543 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00177 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 50176 1024)
/-- Records 364544 through 366591 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00178 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 51200 1024)
/-- Records 366592 through 368639 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00179 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 52224 1024)
/-- Records 368640 through 370687 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00180 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 53248 1024)
/-- Records 370688 through 372735 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00181 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 54272 1024)
/-- Records 372736 through 374783 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00182 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 55296 1024)
/-- Records 374784 through 376831 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00183 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 56320 1024)
/-- Records 376832 through 378879 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00184 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 57344 1024)
/-- Records 378880 through 380927 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00185 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 58368 1024)
/-- Records 380928 through 382975 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00186 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 59392 1024)
/-- Records 382976 through 385023 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00187 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 60416 1024)
/-- Records 385024 through 387071 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00188 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 61440 1024)
/-- Records 387072 through 389119 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00189 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 62464 1024)
/-- Records 389120 through 391167 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00190 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 63488 1024)
/-- Records 391168 through 392348 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00191 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part001.bin" 65103 64512 591)

end Growth1324.Upper.Data.Decode.OutputStarts
