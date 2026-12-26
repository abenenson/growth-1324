module

meta import Growth1324.Shared.RawNat

/-! The gauge of each block, one signed number of 64 bits. Records 262144 to 392347 of 392348, 1024 to a
chunk: record `1024*k+i` is `(chunk k >>> (64*i)) % 2^64`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Gauges

/-- Records 262144 through 263167 of the Gauges file, in little-endian order. -/
noncomputable def chunk00256 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 0 1024)
/-- Records 263168 through 264191 of the Gauges file, in little-endian order. -/
noncomputable def chunk00257 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 1024 1024)
/-- Records 264192 through 265215 of the Gauges file, in little-endian order. -/
noncomputable def chunk00258 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 2048 1024)
/-- Records 265216 through 266239 of the Gauges file, in little-endian order. -/
noncomputable def chunk00259 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 3072 1024)
/-- Records 266240 through 267263 of the Gauges file, in little-endian order. -/
noncomputable def chunk00260 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 4096 1024)
/-- Records 267264 through 268287 of the Gauges file, in little-endian order. -/
noncomputable def chunk00261 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 5120 1024)
/-- Records 268288 through 269311 of the Gauges file, in little-endian order. -/
noncomputable def chunk00262 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 6144 1024)
/-- Records 269312 through 270335 of the Gauges file, in little-endian order. -/
noncomputable def chunk00263 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 7168 1024)
/-- Records 270336 through 271359 of the Gauges file, in little-endian order. -/
noncomputable def chunk00264 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 8192 1024)
/-- Records 271360 through 272383 of the Gauges file, in little-endian order. -/
noncomputable def chunk00265 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 9216 1024)
/-- Records 272384 through 273407 of the Gauges file, in little-endian order. -/
noncomputable def chunk00266 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 10240 1024)
/-- Records 273408 through 274431 of the Gauges file, in little-endian order. -/
noncomputable def chunk00267 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 11264 1024)
/-- Records 274432 through 275455 of the Gauges file, in little-endian order. -/
noncomputable def chunk00268 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 12288 1024)
/-- Records 275456 through 276479 of the Gauges file, in little-endian order. -/
noncomputable def chunk00269 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 13312 1024)
/-- Records 276480 through 277503 of the Gauges file, in little-endian order. -/
noncomputable def chunk00270 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 14336 1024)
/-- Records 277504 through 278527 of the Gauges file, in little-endian order. -/
noncomputable def chunk00271 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 15360 1024)
/-- Records 278528 through 279551 of the Gauges file, in little-endian order. -/
noncomputable def chunk00272 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 16384 1024)
/-- Records 279552 through 280575 of the Gauges file, in little-endian order. -/
noncomputable def chunk00273 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 17408 1024)
/-- Records 280576 through 281599 of the Gauges file, in little-endian order. -/
noncomputable def chunk00274 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 18432 1024)
/-- Records 281600 through 282623 of the Gauges file, in little-endian order. -/
noncomputable def chunk00275 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 19456 1024)
/-- Records 282624 through 283647 of the Gauges file, in little-endian order. -/
noncomputable def chunk00276 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 20480 1024)
/-- Records 283648 through 284671 of the Gauges file, in little-endian order. -/
noncomputable def chunk00277 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 21504 1024)
/-- Records 284672 through 285695 of the Gauges file, in little-endian order. -/
noncomputable def chunk00278 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 22528 1024)
/-- Records 285696 through 286719 of the Gauges file, in little-endian order. -/
noncomputable def chunk00279 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 23552 1024)
/-- Records 286720 through 287743 of the Gauges file, in little-endian order. -/
noncomputable def chunk00280 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 24576 1024)
/-- Records 287744 through 288767 of the Gauges file, in little-endian order. -/
noncomputable def chunk00281 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 25600 1024)
/-- Records 288768 through 289791 of the Gauges file, in little-endian order. -/
noncomputable def chunk00282 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 26624 1024)
/-- Records 289792 through 290815 of the Gauges file, in little-endian order. -/
noncomputable def chunk00283 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 27648 1024)
/-- Records 290816 through 291839 of the Gauges file, in little-endian order. -/
noncomputable def chunk00284 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 28672 1024)
/-- Records 291840 through 292863 of the Gauges file, in little-endian order. -/
noncomputable def chunk00285 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 29696 1024)
/-- Records 292864 through 293887 of the Gauges file, in little-endian order. -/
noncomputable def chunk00286 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 30720 1024)
/-- Records 293888 through 294911 of the Gauges file, in little-endian order. -/
noncomputable def chunk00287 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 31744 1024)
/-- Records 294912 through 295935 of the Gauges file, in little-endian order. -/
noncomputable def chunk00288 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 32768 1024)
/-- Records 295936 through 296959 of the Gauges file, in little-endian order. -/
noncomputable def chunk00289 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 33792 1024)
/-- Records 296960 through 297983 of the Gauges file, in little-endian order. -/
noncomputable def chunk00290 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 34816 1024)
/-- Records 297984 through 299007 of the Gauges file, in little-endian order. -/
noncomputable def chunk00291 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 35840 1024)
/-- Records 299008 through 300031 of the Gauges file, in little-endian order. -/
noncomputable def chunk00292 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 36864 1024)
/-- Records 300032 through 301055 of the Gauges file, in little-endian order. -/
noncomputable def chunk00293 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 37888 1024)
/-- Records 301056 through 302079 of the Gauges file, in little-endian order. -/
noncomputable def chunk00294 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 38912 1024)
/-- Records 302080 through 303103 of the Gauges file, in little-endian order. -/
noncomputable def chunk00295 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 39936 1024)
/-- Records 303104 through 304127 of the Gauges file, in little-endian order. -/
noncomputable def chunk00296 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 40960 1024)
/-- Records 304128 through 305151 of the Gauges file, in little-endian order. -/
noncomputable def chunk00297 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 41984 1024)
/-- Records 305152 through 306175 of the Gauges file, in little-endian order. -/
noncomputable def chunk00298 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 43008 1024)
/-- Records 306176 through 307199 of the Gauges file, in little-endian order. -/
noncomputable def chunk00299 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 44032 1024)
/-- Records 307200 through 308223 of the Gauges file, in little-endian order. -/
noncomputable def chunk00300 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 45056 1024)
/-- Records 308224 through 309247 of the Gauges file, in little-endian order. -/
noncomputable def chunk00301 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 46080 1024)
/-- Records 309248 through 310271 of the Gauges file, in little-endian order. -/
noncomputable def chunk00302 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 47104 1024)
/-- Records 310272 through 311295 of the Gauges file, in little-endian order. -/
noncomputable def chunk00303 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 48128 1024)
/-- Records 311296 through 312319 of the Gauges file, in little-endian order. -/
noncomputable def chunk00304 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 49152 1024)
/-- Records 312320 through 313343 of the Gauges file, in little-endian order. -/
noncomputable def chunk00305 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 50176 1024)
/-- Records 313344 through 314367 of the Gauges file, in little-endian order. -/
noncomputable def chunk00306 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 51200 1024)
/-- Records 314368 through 315391 of the Gauges file, in little-endian order. -/
noncomputable def chunk00307 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 52224 1024)
/-- Records 315392 through 316415 of the Gauges file, in little-endian order. -/
noncomputable def chunk00308 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 53248 1024)
/-- Records 316416 through 317439 of the Gauges file, in little-endian order. -/
noncomputable def chunk00309 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 54272 1024)
/-- Records 317440 through 318463 of the Gauges file, in little-endian order. -/
noncomputable def chunk00310 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 55296 1024)
/-- Records 318464 through 319487 of the Gauges file, in little-endian order. -/
noncomputable def chunk00311 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 56320 1024)
/-- Records 319488 through 320511 of the Gauges file, in little-endian order. -/
noncomputable def chunk00312 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 57344 1024)
/-- Records 320512 through 321535 of the Gauges file, in little-endian order. -/
noncomputable def chunk00313 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 58368 1024)
/-- Records 321536 through 322559 of the Gauges file, in little-endian order. -/
noncomputable def chunk00314 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 59392 1024)
/-- Records 322560 through 323583 of the Gauges file, in little-endian order. -/
noncomputable def chunk00315 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 60416 1024)
/-- Records 323584 through 324607 of the Gauges file, in little-endian order. -/
noncomputable def chunk00316 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 61440 1024)
/-- Records 324608 through 325631 of the Gauges file, in little-endian order. -/
noncomputable def chunk00317 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 62464 1024)
/-- Records 325632 through 326655 of the Gauges file, in little-endian order. -/
noncomputable def chunk00318 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 63488 1024)
/-- Records 326656 through 327679 of the Gauges file, in little-endian order. -/
noncomputable def chunk00319 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 64512 1024)
/-- Records 327680 through 328703 of the Gauges file, in little-endian order. -/
noncomputable def chunk00320 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 65536 1024)
/-- Records 328704 through 329727 of the Gauges file, in little-endian order. -/
noncomputable def chunk00321 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 66560 1024)
/-- Records 329728 through 330751 of the Gauges file, in little-endian order. -/
noncomputable def chunk00322 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 67584 1024)
/-- Records 330752 through 331775 of the Gauges file, in little-endian order. -/
noncomputable def chunk00323 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 68608 1024)
/-- Records 331776 through 332799 of the Gauges file, in little-endian order. -/
noncomputable def chunk00324 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 69632 1024)
/-- Records 332800 through 333823 of the Gauges file, in little-endian order. -/
noncomputable def chunk00325 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 70656 1024)
/-- Records 333824 through 334847 of the Gauges file, in little-endian order. -/
noncomputable def chunk00326 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 71680 1024)
/-- Records 334848 through 335871 of the Gauges file, in little-endian order. -/
noncomputable def chunk00327 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 72704 1024)
/-- Records 335872 through 336895 of the Gauges file, in little-endian order. -/
noncomputable def chunk00328 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 73728 1024)
/-- Records 336896 through 337919 of the Gauges file, in little-endian order. -/
noncomputable def chunk00329 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 74752 1024)
/-- Records 337920 through 338943 of the Gauges file, in little-endian order. -/
noncomputable def chunk00330 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 75776 1024)
/-- Records 338944 through 339967 of the Gauges file, in little-endian order. -/
noncomputable def chunk00331 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 76800 1024)
/-- Records 339968 through 340991 of the Gauges file, in little-endian order. -/
noncomputable def chunk00332 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 77824 1024)
/-- Records 340992 through 342015 of the Gauges file, in little-endian order. -/
noncomputable def chunk00333 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 78848 1024)
/-- Records 342016 through 343039 of the Gauges file, in little-endian order. -/
noncomputable def chunk00334 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 79872 1024)
/-- Records 343040 through 344063 of the Gauges file, in little-endian order. -/
noncomputable def chunk00335 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 80896 1024)
/-- Records 344064 through 345087 of the Gauges file, in little-endian order. -/
noncomputable def chunk00336 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 81920 1024)
/-- Records 345088 through 346111 of the Gauges file, in little-endian order. -/
noncomputable def chunk00337 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 82944 1024)
/-- Records 346112 through 347135 of the Gauges file, in little-endian order. -/
noncomputable def chunk00338 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 83968 1024)
/-- Records 347136 through 348159 of the Gauges file, in little-endian order. -/
noncomputable def chunk00339 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 84992 1024)
/-- Records 348160 through 349183 of the Gauges file, in little-endian order. -/
noncomputable def chunk00340 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 86016 1024)
/-- Records 349184 through 350207 of the Gauges file, in little-endian order. -/
noncomputable def chunk00341 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 87040 1024)
/-- Records 350208 through 351231 of the Gauges file, in little-endian order. -/
noncomputable def chunk00342 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 88064 1024)
/-- Records 351232 through 352255 of the Gauges file, in little-endian order. -/
noncomputable def chunk00343 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 89088 1024)
/-- Records 352256 through 353279 of the Gauges file, in little-endian order. -/
noncomputable def chunk00344 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 90112 1024)
/-- Records 353280 through 354303 of the Gauges file, in little-endian order. -/
noncomputable def chunk00345 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 91136 1024)
/-- Records 354304 through 355327 of the Gauges file, in little-endian order. -/
noncomputable def chunk00346 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 92160 1024)
/-- Records 355328 through 356351 of the Gauges file, in little-endian order. -/
noncomputable def chunk00347 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 93184 1024)
/-- Records 356352 through 357375 of the Gauges file, in little-endian order. -/
noncomputable def chunk00348 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 94208 1024)
/-- Records 357376 through 358399 of the Gauges file, in little-endian order. -/
noncomputable def chunk00349 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 95232 1024)
/-- Records 358400 through 359423 of the Gauges file, in little-endian order. -/
noncomputable def chunk00350 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 96256 1024)
/-- Records 359424 through 360447 of the Gauges file, in little-endian order. -/
noncomputable def chunk00351 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 97280 1024)
/-- Records 360448 through 361471 of the Gauges file, in little-endian order. -/
noncomputable def chunk00352 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 98304 1024)
/-- Records 361472 through 362495 of the Gauges file, in little-endian order. -/
noncomputable def chunk00353 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 99328 1024)
/-- Records 362496 through 363519 of the Gauges file, in little-endian order. -/
noncomputable def chunk00354 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 100352 1024)
/-- Records 363520 through 364543 of the Gauges file, in little-endian order. -/
noncomputable def chunk00355 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 101376 1024)
/-- Records 364544 through 365567 of the Gauges file, in little-endian order. -/
noncomputable def chunk00356 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 102400 1024)
/-- Records 365568 through 366591 of the Gauges file, in little-endian order. -/
noncomputable def chunk00357 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 103424 1024)
/-- Records 366592 through 367615 of the Gauges file, in little-endian order. -/
noncomputable def chunk00358 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 104448 1024)
/-- Records 367616 through 368639 of the Gauges file, in little-endian order. -/
noncomputable def chunk00359 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 105472 1024)
/-- Records 368640 through 369663 of the Gauges file, in little-endian order. -/
noncomputable def chunk00360 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 106496 1024)
/-- Records 369664 through 370687 of the Gauges file, in little-endian order. -/
noncomputable def chunk00361 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 107520 1024)
/-- Records 370688 through 371711 of the Gauges file, in little-endian order. -/
noncomputable def chunk00362 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 108544 1024)
/-- Records 371712 through 372735 of the Gauges file, in little-endian order. -/
noncomputable def chunk00363 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 109568 1024)
/-- Records 372736 through 373759 of the Gauges file, in little-endian order. -/
noncomputable def chunk00364 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 110592 1024)
/-- Records 373760 through 374783 of the Gauges file, in little-endian order. -/
noncomputable def chunk00365 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 111616 1024)
/-- Records 374784 through 375807 of the Gauges file, in little-endian order. -/
noncomputable def chunk00366 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 112640 1024)
/-- Records 375808 through 376831 of the Gauges file, in little-endian order. -/
noncomputable def chunk00367 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 113664 1024)
/-- Records 376832 through 377855 of the Gauges file, in little-endian order. -/
noncomputable def chunk00368 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 114688 1024)
/-- Records 377856 through 378879 of the Gauges file, in little-endian order. -/
noncomputable def chunk00369 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 115712 1024)
/-- Records 378880 through 379903 of the Gauges file, in little-endian order. -/
noncomputable def chunk00370 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 116736 1024)
/-- Records 379904 through 380927 of the Gauges file, in little-endian order. -/
noncomputable def chunk00371 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 117760 1024)
/-- Records 380928 through 381951 of the Gauges file, in little-endian order. -/
noncomputable def chunk00372 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 118784 1024)
/-- Records 381952 through 382975 of the Gauges file, in little-endian order. -/
noncomputable def chunk00373 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 119808 1024)
/-- Records 382976 through 383999 of the Gauges file, in little-endian order. -/
noncomputable def chunk00374 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 120832 1024)
/-- Records 384000 through 385023 of the Gauges file, in little-endian order. -/
noncomputable def chunk00375 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 121856 1024)
/-- Records 385024 through 386047 of the Gauges file, in little-endian order. -/
noncomputable def chunk00376 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 122880 1024)
/-- Records 386048 through 387071 of the Gauges file, in little-endian order. -/
noncomputable def chunk00377 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 123904 1024)
/-- Records 387072 through 388095 of the Gauges file, in little-endian order. -/
noncomputable def chunk00378 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 124928 1024)
/-- Records 388096 through 389119 of the Gauges file, in little-endian order. -/
noncomputable def chunk00379 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 125952 1024)
/-- Records 389120 through 390143 of the Gauges file, in little-endian order. -/
noncomputable def chunk00380 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 126976 1024)
/-- Records 390144 through 391167 of the Gauges file, in little-endian order. -/
noncomputable def chunk00381 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 128000 1024)
/-- Records 391168 through 392191 of the Gauges file, in little-endian order. -/
noncomputable def chunk00382 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 129024 1024)
/-- Records 392192 through 392347 of the Gauges file, in little-endian order. -/
noncomputable def chunk00383 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part002.bin" 130204 130048 156)

end Growth1324.Upper.Data.Decode.Gauges
