import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026

/-! Rows 15360 to 16383 of the row test, window 15 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part015` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part015
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,9,10,11,12,13,14,15,16,59,60,61,62,63],[15],[0,1,2,7,8],[30,31,
    32,317,318,319,323,324,325,326,327,331,332,333,334,335,338,339,340,341,345,346,347,348,349,352,353,354,355,356,
    357,360,361,362,363,366,367,368,369,370,371,374,375,376,377,378,381,382,383,384,389,390,391,392,393,396,397,398,
    399,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,423,424,425,426,427,428,429,430,
    431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,
    459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,
    487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,
    515,516,525,526,527,528,529,530,531,532,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,1930,1931,1932,
    1933,1934,1935,1936,1937,1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953,1954,
    1955,1956,1957,1958,1959,1960,1961,1962,1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1973,1974,1975,1976,
    1977,1978,1979,1980,1981,1982,1983,1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,
    1999,2000,2001,2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,
    2021,2022,2023,2024,2025,2026,2027,2028,2029,2030,2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,
    2043,2044,2045,2046,2047],[0,1,2,7,8],[17,18,19,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,
    113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,
    141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,168,171,173,209],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 14 (.fork 10 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001))
    (.fork 9 (.one 9 Edges.chunk00009) (.one 10 Edges.chunk00010))) (.fork 12 (.fork 11 (.one 11 Edges.chunk00011)
    (.one 12 Edges.chunk00012)) (.fork 13 (.one 13 Edges.chunk00013) (.one 14 Edges.chunk00014)))) (.fork 60
    (.fork 16 (.fork 15 (.one 15 Edges.chunk00015) (.one 16 Edges.chunk00016)) (.fork 59 (.one 59 Edges.chunk00059)
    (.one 60 Edges.chunk00060))) (.fork 62 (.fork 61 (.one 61 Edges.chunk00061) (.one 62 Edges.chunk00062)) (.one 63
    Edges.chunk00063))))
  gauge := ChunkTree.get (.one 15 Gauges.chunk00015)
  start := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 2 OutputStarts.chunk00002)) (.fork 7 (.one 7 OutputStarts.chunk00007) (.one 8
    OutputStarts.chunk00008)))
  out := ChunkTree.get (.fork 499 (.fork 421 (.fork 369 (.fork 341 (.fork 326 (.fork 318 (.fork 32 (.fork 31
    (.fork 30 (.one 30 Outputs.chunk00030) (.one 31 Outputs.chunk00031)) (.one 32 Outputs.chunk00032)) (.fork 317
    (.one 317 Outputs.chunk00317) (.one 318 Outputs.chunk00318))) (.fork 324 (.fork 323 (.fork 319 (.one 319
    Outputs.chunk00319) (.one 323 Outputs.chunk00323)) (.one 324 Outputs.chunk00324)) (.fork 325 (.one 325
    Outputs.chunk00325) (.one 326 Outputs.chunk00326)))) (.fork 334 (.fork 332 (.fork 331 (.fork 327 (.one 327
    Outputs.chunk00327) (.one 331 Outputs.chunk00331)) (.one 332 Outputs.chunk00332)) (.fork 333 (.one 333
    Outputs.chunk00333) (.one 334 Outputs.chunk00334))) (.fork 339 (.fork 338 (.fork 335 (.one 335
    Outputs.chunk00335) (.one 338 Outputs.chunk00338)) (.one 339 Outputs.chunk00339)) (.fork 340 (.one 340
    Outputs.chunk00340) (.one 341 Outputs.chunk00341))))) (.fork 356 (.fork 349 (.fork 347 (.fork 346 (.fork 345
    (.one 345 Outputs.chunk00345) (.one 346 Outputs.chunk00346)) (.one 347 Outputs.chunk00347)) (.fork 348 (.one 348
    Outputs.chunk00348) (.one 349 Outputs.chunk00349))) (.fork 354 (.fork 353 (.fork 352 (.one 352
    Outputs.chunk00352) (.one 353 Outputs.chunk00353)) (.one 354 Outputs.chunk00354)) (.fork 355 (.one 355
    Outputs.chunk00355) (.one 356 Outputs.chunk00356)))) (.fork 363 (.fork 361 (.fork 360 (.fork 357 (.one 357
    Outputs.chunk00357) (.one 360 Outputs.chunk00360)) (.one 361 Outputs.chunk00361)) (.fork 362 (.one 362
    Outputs.chunk00362) (.one 363 Outputs.chunk00363))) (.fork 367 (.fork 366 (.one 366 Outputs.chunk00366) (.one 367
    Outputs.chunk00367)) (.fork 368 (.one 368 Outputs.chunk00368) (.one 369 Outputs.chunk00369)))))) (.fork 399
    (.fork 383 (.fork 376 (.fork 374 (.fork 371 (.fork 370 (.one 370 Outputs.chunk00370) (.one 371
    Outputs.chunk00371)) (.one 374 Outputs.chunk00374)) (.fork 375 (.one 375 Outputs.chunk00375) (.one 376
    Outputs.chunk00376))) (.fork 381 (.fork 378 (.fork 377 (.one 377 Outputs.chunk00377) (.one 378
    Outputs.chunk00378)) (.one 381 Outputs.chunk00381)) (.fork 382 (.one 382 Outputs.chunk00382) (.one 383
    Outputs.chunk00383)))) (.fork 392 (.fork 390 (.fork 389 (.fork 384 (.one 384 Outputs.chunk00384) (.one 389
    Outputs.chunk00389)) (.one 390 Outputs.chunk00390)) (.fork 391 (.one 391 Outputs.chunk00391) (.one 392
    Outputs.chunk00392))) (.fork 397 (.fork 396 (.fork 393 (.one 393 Outputs.chunk00393) (.one 396
    Outputs.chunk00396)) (.one 397 Outputs.chunk00397)) (.fork 398 (.one 398 Outputs.chunk00398) (.one 399
    Outputs.chunk00399))))) (.fork 412 (.fork 407 (.fork 405 (.fork 404 (.fork 403 (.one 403 Outputs.chunk00403)
    (.one 404 Outputs.chunk00404)) (.one 405 Outputs.chunk00405)) (.fork 406 (.one 406 Outputs.chunk00406) (.one 407
    Outputs.chunk00407))) (.fork 410 (.fork 409 (.fork 408 (.one 408 Outputs.chunk00408) (.one 409
    Outputs.chunk00409)) (.one 410 Outputs.chunk00410)) (.fork 411 (.one 411 Outputs.chunk00411) (.one 412
    Outputs.chunk00412)))) (.fork 417 (.fork 415 (.fork 414 (.fork 413 (.one 413 Outputs.chunk00413) (.one 414
    Outputs.chunk00414)) (.one 415 Outputs.chunk00415)) (.fork 416 (.one 416 Outputs.chunk00416) (.one 417
    Outputs.chunk00417))) (.fork 419 (.fork 418 (.one 418 Outputs.chunk00418) (.one 419 Outputs.chunk00419))
    (.fork 420 (.one 420 Outputs.chunk00420) (.one 421 Outputs.chunk00421))))))) (.fork 461 (.fork 442 (.fork 432
    (.fork 427 (.fork 425 (.fork 424 (.fork 423 (.one 423 Outputs.chunk00423) (.one 424 Outputs.chunk00424))
    (.one 425 Outputs.chunk00425)) (.fork 426 (.one 426 Outputs.chunk00426) (.one 427 Outputs.chunk00427)))
    (.fork 430 (.fork 429 (.fork 428 (.one 428 Outputs.chunk00428) (.one 429 Outputs.chunk00429)) (.one 430
    Outputs.chunk00430)) (.fork 431 (.one 431 Outputs.chunk00431) (.one 432 Outputs.chunk00432)))) (.fork 437
    (.fork 435 (.fork 434 (.fork 433 (.one 433 Outputs.chunk00433) (.one 434 Outputs.chunk00434)) (.one 435
    Outputs.chunk00435)) (.fork 436 (.one 436 Outputs.chunk00436) (.one 437 Outputs.chunk00437))) (.fork 440
    (.fork 439 (.fork 438 (.one 438 Outputs.chunk00438) (.one 439 Outputs.chunk00439)) (.one 440 Outputs.chunk00440))
    (.fork 441 (.one 441 Outputs.chunk00441) (.one 442 Outputs.chunk00442))))) (.fork 452 (.fork 447 (.fork 445
    (.fork 444 (.fork 443 (.one 443 Outputs.chunk00443) (.one 444 Outputs.chunk00444)) (.one 445 Outputs.chunk00445))
    (.fork 446 (.one 446 Outputs.chunk00446) (.one 447 Outputs.chunk00447))) (.fork 450 (.fork 449 (.fork 448
    (.one 448 Outputs.chunk00448) (.one 449 Outputs.chunk00449)) (.one 450 Outputs.chunk00450)) (.fork 451 (.one 451
    Outputs.chunk00451) (.one 452 Outputs.chunk00452)))) (.fork 457 (.fork 455 (.fork 454 (.fork 453 (.one 453
    Outputs.chunk00453) (.one 454 Outputs.chunk00454)) (.one 455 Outputs.chunk00455)) (.fork 456 (.one 456
    Outputs.chunk00456) (.one 457 Outputs.chunk00457))) (.fork 459 (.fork 458 (.one 458 Outputs.chunk00458) (.one 459
    Outputs.chunk00459)) (.fork 460 (.one 460 Outputs.chunk00460) (.one 461 Outputs.chunk00461)))))) (.fork 480
    (.fork 471 (.fork 466 (.fork 464 (.fork 463 (.fork 462 (.one 462 Outputs.chunk00462) (.one 463
    Outputs.chunk00463)) (.one 464 Outputs.chunk00464)) (.fork 465 (.one 465 Outputs.chunk00465) (.one 466
    Outputs.chunk00466))) (.fork 469 (.fork 468 (.fork 467 (.one 467 Outputs.chunk00467) (.one 468
    Outputs.chunk00468)) (.one 469 Outputs.chunk00469)) (.fork 470 (.one 470 Outputs.chunk00470) (.one 471
    Outputs.chunk00471)))) (.fork 476 (.fork 474 (.fork 473 (.fork 472 (.one 472 Outputs.chunk00472) (.one 473
    Outputs.chunk00473)) (.one 474 Outputs.chunk00474)) (.fork 475 (.one 475 Outputs.chunk00475) (.one 476
    Outputs.chunk00476))) (.fork 478 (.fork 477 (.one 477 Outputs.chunk00477) (.one 478 Outputs.chunk00478))
    (.fork 479 (.one 479 Outputs.chunk00479) (.one 480 Outputs.chunk00480))))) (.fork 490 (.fork 485 (.fork 483
    (.fork 482 (.fork 481 (.one 481 Outputs.chunk00481) (.one 482 Outputs.chunk00482)) (.one 483 Outputs.chunk00483))
    (.fork 484 (.one 484 Outputs.chunk00484) (.one 485 Outputs.chunk00485))) (.fork 488 (.fork 487 (.fork 486
    (.one 486 Outputs.chunk00486) (.one 487 Outputs.chunk00487)) (.one 488 Outputs.chunk00488)) (.fork 489 (.one 489
    Outputs.chunk00489) (.one 490 Outputs.chunk00490)))) (.fork 495 (.fork 493 (.fork 492 (.fork 491 (.one 491
    Outputs.chunk00491) (.one 492 Outputs.chunk00492)) (.one 493 Outputs.chunk00493)) (.fork 494 (.one 494
    Outputs.chunk00494) (.one 495 Outputs.chunk00495))) (.fork 497 (.fork 496 (.one 496 Outputs.chunk00496) (.one 497
    Outputs.chunk00497)) (.fork 498 (.one 498 Outputs.chunk00498) (.one 499 Outputs.chunk00499)))))))) (.fork 1970
    (.fork 1932 (.fork 527 (.fork 509 (.fork 504 (.fork 502 (.fork 501 (.fork 500 (.one 500 Outputs.chunk00500)
    (.one 501 Outputs.chunk00501)) (.one 502 Outputs.chunk00502)) (.fork 503 (.one 503 Outputs.chunk00503) (.one 504
    Outputs.chunk00504))) (.fork 507 (.fork 506 (.fork 505 (.one 505 Outputs.chunk00505) (.one 506
    Outputs.chunk00506)) (.one 507 Outputs.chunk00507)) (.fork 508 (.one 508 Outputs.chunk00508) (.one 509
    Outputs.chunk00509)))) (.fork 514 (.fork 512 (.fork 511 (.fork 510 (.one 510 Outputs.chunk00510) (.one 511
    Outputs.chunk00511)) (.one 512 Outputs.chunk00512)) (.fork 513 (.one 513 Outputs.chunk00513) (.one 514
    Outputs.chunk00514))) (.fork 525 (.fork 516 (.fork 515 (.one 515 Outputs.chunk00515) (.one 516
    Outputs.chunk00516)) (.one 525 Outputs.chunk00525)) (.fork 526 (.one 526 Outputs.chunk00526) (.one 527
    Outputs.chunk00527))))) (.fork 1923 (.fork 532 (.fork 530 (.fork 529 (.fork 528 (.one 528 Outputs.chunk00528)
    (.one 529 Outputs.chunk00529)) (.one 530 Outputs.chunk00530)) (.fork 531 (.one 531 Outputs.chunk00531) (.one 532
    Outputs.chunk00532))) (.fork 1921 (.fork 1920 (.fork 1919 (.one 1919 Outputs.chunk01919) (.one 1920
    Outputs.chunk01920)) (.one 1921 Outputs.chunk01921)) (.fork 1922 (.one 1922 Outputs.chunk01922) (.one 1923
    Outputs.chunk01923)))) (.fork 1928 (.fork 1926 (.fork 1925 (.fork 1924 (.one 1924 Outputs.chunk01924) (.one 1925
    Outputs.chunk01925)) (.one 1926 Outputs.chunk01926)) (.fork 1927 (.one 1927 Outputs.chunk01927) (.one 1928
    Outputs.chunk01928))) (.fork 1930 (.fork 1929 (.one 1929 Outputs.chunk01929) (.one 1930 Outputs.chunk01930))
    (.fork 1931 (.one 1931 Outputs.chunk01931) (.one 1932 Outputs.chunk01932)))))) (.fork 1951 (.fork 1942
    (.fork 1937 (.fork 1935 (.fork 1934 (.fork 1933 (.one 1933 Outputs.chunk01933) (.one 1934 Outputs.chunk01934))
    (.one 1935 Outputs.chunk01935)) (.fork 1936 (.one 1936 Outputs.chunk01936) (.one 1937 Outputs.chunk01937)))
    (.fork 1940 (.fork 1939 (.fork 1938 (.one 1938 Outputs.chunk01938) (.one 1939 Outputs.chunk01939)) (.one 1940
    Outputs.chunk01940)) (.fork 1941 (.one 1941 Outputs.chunk01941) (.one 1942 Outputs.chunk01942)))) (.fork 1947
    (.fork 1945 (.fork 1944 (.fork 1943 (.one 1943 Outputs.chunk01943) (.one 1944 Outputs.chunk01944)) (.one 1945
    Outputs.chunk01945)) (.fork 1946 (.one 1946 Outputs.chunk01946) (.one 1947 Outputs.chunk01947))) (.fork 1949
    (.fork 1948 (.one 1948 Outputs.chunk01948) (.one 1949 Outputs.chunk01949)) (.fork 1950 (.one 1950
    Outputs.chunk01950) (.one 1951 Outputs.chunk01951))))) (.fork 1961 (.fork 1956 (.fork 1954 (.fork 1953
    (.fork 1952 (.one 1952 Outputs.chunk01952) (.one 1953 Outputs.chunk01953)) (.one 1954 Outputs.chunk01954))
    (.fork 1955 (.one 1955 Outputs.chunk01955) (.one 1956 Outputs.chunk01956))) (.fork 1959 (.fork 1958 (.fork 1957
    (.one 1957 Outputs.chunk01957) (.one 1958 Outputs.chunk01958)) (.one 1959 Outputs.chunk01959)) (.fork 1960
    (.one 1960 Outputs.chunk01960) (.one 1961 Outputs.chunk01961)))) (.fork 1966 (.fork 1964 (.fork 1963 (.fork 1962
    (.one 1962 Outputs.chunk01962) (.one 1963 Outputs.chunk01963)) (.one 1964 Outputs.chunk01964)) (.fork 1965
    (.one 1965 Outputs.chunk01965) (.one 1966 Outputs.chunk01966))) (.fork 1968 (.fork 1967 (.one 1967
    Outputs.chunk01967) (.one 1968 Outputs.chunk01968)) (.fork 1969 (.one 1969 Outputs.chunk01969) (.one 1970
    Outputs.chunk01970))))))) (.fork 2009 (.fork 1990 (.fork 1980 (.fork 1975 (.fork 1973 (.fork 1972 (.fork 1971
    (.one 1971 Outputs.chunk01971) (.one 1972 Outputs.chunk01972)) (.one 1973 Outputs.chunk01973)) (.fork 1974
    (.one 1974 Outputs.chunk01974) (.one 1975 Outputs.chunk01975))) (.fork 1978 (.fork 1977 (.fork 1976 (.one 1976
    Outputs.chunk01976) (.one 1977 Outputs.chunk01977)) (.one 1978 Outputs.chunk01978)) (.fork 1979 (.one 1979
    Outputs.chunk01979) (.one 1980 Outputs.chunk01980)))) (.fork 1985 (.fork 1983 (.fork 1982 (.fork 1981 (.one 1981
    Outputs.chunk01981) (.one 1982 Outputs.chunk01982)) (.one 1983 Outputs.chunk01983)) (.fork 1984 (.one 1984
    Outputs.chunk01984) (.one 1985 Outputs.chunk01985))) (.fork 1988 (.fork 1987 (.fork 1986 (.one 1986
    Outputs.chunk01986) (.one 1987 Outputs.chunk01987)) (.one 1988 Outputs.chunk01988)) (.fork 1989 (.one 1989
    Outputs.chunk01989) (.one 1990 Outputs.chunk01990))))) (.fork 2000 (.fork 1995 (.fork 1993 (.fork 1992
    (.fork 1991 (.one 1991 Outputs.chunk01991) (.one 1992 Outputs.chunk01992)) (.one 1993 Outputs.chunk01993))
    (.fork 1994 (.one 1994 Outputs.chunk01994) (.one 1995 Outputs.chunk01995))) (.fork 1998 (.fork 1997 (.fork 1996
    (.one 1996 Outputs.chunk01996) (.one 1997 Outputs.chunk01997)) (.one 1998 Outputs.chunk01998)) (.fork 1999
    (.one 1999 Outputs.chunk01999) (.one 2000 Outputs.chunk02000)))) (.fork 2005 (.fork 2003 (.fork 2002 (.fork 2001
    (.one 2001 Outputs.chunk02001) (.one 2002 Outputs.chunk02002)) (.one 2003 Outputs.chunk02003)) (.fork 2004
    (.one 2004 Outputs.chunk02004) (.one 2005 Outputs.chunk02005))) (.fork 2007 (.fork 2006 (.one 2006
    Outputs.chunk02006) (.one 2007 Outputs.chunk02007)) (.fork 2008 (.one 2008 Outputs.chunk02008) (.one 2009
    Outputs.chunk02009)))))) (.fork 2028 (.fork 2019 (.fork 2014 (.fork 2012 (.fork 2011 (.fork 2010 (.one 2010
    Outputs.chunk02010) (.one 2011 Outputs.chunk02011)) (.one 2012 Outputs.chunk02012)) (.fork 2013 (.one 2013
    Outputs.chunk02013) (.one 2014 Outputs.chunk02014))) (.fork 2017 (.fork 2016 (.fork 2015 (.one 2015
    Outputs.chunk02015) (.one 2016 Outputs.chunk02016)) (.one 2017 Outputs.chunk02017)) (.fork 2018 (.one 2018
    Outputs.chunk02018) (.one 2019 Outputs.chunk02019)))) (.fork 2024 (.fork 2022 (.fork 2021 (.fork 2020 (.one 2020
    Outputs.chunk02020) (.one 2021 Outputs.chunk02021)) (.one 2022 Outputs.chunk02022)) (.fork 2023 (.one 2023
    Outputs.chunk02023) (.one 2024 Outputs.chunk02024))) (.fork 2026 (.fork 2025 (.one 2025 Outputs.chunk02025)
    (.one 2026 Outputs.chunk02026)) (.fork 2027 (.one 2027 Outputs.chunk02027) (.one 2028 Outputs.chunk02028)))))
    (.fork 2038 (.fork 2033 (.fork 2031 (.fork 2030 (.fork 2029 (.one 2029 Outputs.chunk02029) (.one 2030
    Outputs.chunk02030)) (.one 2031 Outputs.chunk02031)) (.fork 2032 (.one 2032 Outputs.chunk02032) (.one 2033
    Outputs.chunk02033))) (.fork 2036 (.fork 2035 (.fork 2034 (.one 2034 Outputs.chunk02034) (.one 2035
    Outputs.chunk02035)) (.one 2036 Outputs.chunk02036)) (.fork 2037 (.one 2037 Outputs.chunk02037) (.one 2038
    Outputs.chunk02038)))) (.fork 2043 (.fork 2041 (.fork 2040 (.fork 2039 (.one 2039 Outputs.chunk02039) (.one 2040
    Outputs.chunk02040)) (.one 2041 Outputs.chunk02041)) (.fork 2042 (.one 2042 Outputs.chunk02042) (.one 2043
    Outputs.chunk02043))) (.fork 2045 (.fork 2044 (.one 2044 Outputs.chunk02044) (.one 2045 Outputs.chunk02045))
    (.fork 2046 (.one 2046 Outputs.chunk02046) (.one 2047 Outputs.chunk02047)))))))))
  cstart := ChunkTree.get (.fork 2 (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
    (.one 2 CopyStarts.chunk00002)) (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 8 CopyStarts.chunk00008)))
  copy := ChunkTree.get (.fork 127 (.fork 110 (.fork 101 (.fork 97 (.fork 19 (.fork 18 (.fork 17 (.one 17
    Copies.chunk00017) (.one 18 Copies.chunk00018)) (.one 19 Copies.chunk00019)) (.fork 96 (.one 96
    Copies.chunk00096) (.one 97 Copies.chunk00097))) (.fork 99 (.fork 98 (.one 98 Copies.chunk00098) (.one 99
    Copies.chunk00099)) (.fork 100 (.one 100 Copies.chunk00100) (.one 101 Copies.chunk00101)))) (.fork 106 (.fork 104
    (.fork 103 (.fork 102 (.one 102 Copies.chunk00102) (.one 103 Copies.chunk00103)) (.one 104 Copies.chunk00104))
    (.fork 105 (.one 105 Copies.chunk00105) (.one 106 Copies.chunk00106))) (.fork 108 (.fork 107 (.one 107
    Copies.chunk00107) (.one 108 Copies.chunk00108)) (.fork 109 (.one 109 Copies.chunk00109) (.one 110
    Copies.chunk00110))))) (.fork 119 (.fork 115 (.fork 113 (.fork 112 (.fork 111 (.one 111 Copies.chunk00111)
    (.one 112 Copies.chunk00112)) (.one 113 Copies.chunk00113)) (.fork 114 (.one 114 Copies.chunk00114) (.one 115
    Copies.chunk00115))) (.fork 117 (.fork 116 (.one 116 Copies.chunk00116) (.one 117 Copies.chunk00117)) (.fork 118
    (.one 118 Copies.chunk00118) (.one 119 Copies.chunk00119)))) (.fork 123 (.fork 121 (.fork 120 (.one 120
    Copies.chunk00120) (.one 121 Copies.chunk00121)) (.fork 122 (.one 122 Copies.chunk00122) (.one 123
    Copies.chunk00123))) (.fork 125 (.fork 124 (.one 124 Copies.chunk00124) (.one 125 Copies.chunk00125)) (.fork 126
    (.one 126 Copies.chunk00126) (.one 127 Copies.chunk00127)))))) (.fork 145 (.fork 136 (.fork 132 (.fork 130
    (.fork 129 (.fork 128 (.one 128 Copies.chunk00128) (.one 129 Copies.chunk00129)) (.one 130 Copies.chunk00130))
    (.fork 131 (.one 131 Copies.chunk00131) (.one 132 Copies.chunk00132))) (.fork 134 (.fork 133 (.one 133
    Copies.chunk00133) (.one 134 Copies.chunk00134)) (.fork 135 (.one 135 Copies.chunk00135) (.one 136
    Copies.chunk00136)))) (.fork 141 (.fork 139 (.fork 138 (.fork 137 (.one 137 Copies.chunk00137) (.one 138
    Copies.chunk00138)) (.one 139 Copies.chunk00139)) (.fork 140 (.one 140 Copies.chunk00140) (.one 141
    Copies.chunk00141))) (.fork 143 (.fork 142 (.one 142 Copies.chunk00142) (.one 143 Copies.chunk00143)) (.fork 144
    (.one 144 Copies.chunk00144) (.one 145 Copies.chunk00145))))) (.fork 154 (.fork 150 (.fork 148 (.fork 147
    (.fork 146 (.one 146 Copies.chunk00146) (.one 147 Copies.chunk00147)) (.one 148 Copies.chunk00148)) (.fork 149
    (.one 149 Copies.chunk00149) (.one 150 Copies.chunk00150))) (.fork 152 (.fork 151 (.one 151 Copies.chunk00151)
    (.one 152 Copies.chunk00152)) (.fork 153 (.one 153 Copies.chunk00153) (.one 154 Copies.chunk00154)))) (.fork 158
    (.fork 156 (.fork 155 (.one 155 Copies.chunk00155) (.one 156 Copies.chunk00156)) (.fork 157 (.one 157
    Copies.chunk00157) (.one 158 Copies.chunk00158))) (.fork 171 (.fork 168 (.one 168 Copies.chunk00168) (.one 171
    Copies.chunk00171)) (.fork 173 (.one 173 Copies.chunk00173) (.one 209 Copies.chunk00209)))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 15360 to 15367. -/
theorem rows000 : run test 15360 8 = true := by decide +kernel
/-- Rows 15368 to 15375. -/
theorem rows001 : run test 15368 8 = true := by decide +kernel
/-- Rows 15376 to 15383. -/
theorem rows002 : run test 15376 8 = true := by decide +kernel
/-- Rows 15384 to 15391. -/
theorem rows003 : run test 15384 8 = true := by decide +kernel
/-- Rows 15392 to 15399. -/
theorem rows004 : run test 15392 8 = true := by decide +kernel
/-- Rows 15400 to 15407. -/
theorem rows005 : run test 15400 8 = true := by decide +kernel
/-- Rows 15408 to 15415. -/
theorem rows006 : run test 15408 8 = true := by decide +kernel
/-- Rows 15416 to 15423. -/
theorem rows007 : run test 15416 8 = true := by decide +kernel
/-- Rows 15424 to 15431. -/
theorem rows008 : run test 15424 8 = true := by decide +kernel
/-- Rows 15432 to 15439. -/
theorem rows009 : run test 15432 8 = true := by decide +kernel
/-- Rows 15440 to 15447. -/
theorem rows010 : run test 15440 8 = true := by decide +kernel
/-- Rows 15448 to 15455. -/
theorem rows011 : run test 15448 8 = true := by decide +kernel
/-- Rows 15456 to 15463. -/
theorem rows012 : run test 15456 8 = true := by decide +kernel
/-- Rows 15464 to 15471. -/
theorem rows013 : run test 15464 8 = true := by decide +kernel
/-- Rows 15472 to 15479. -/
theorem rows014 : run test 15472 8 = true := by decide +kernel
/-- Rows 15480 to 15487. -/
theorem rows015 : run test 15480 8 = true := by decide +kernel
/-- Rows 15488 to 15495. -/
theorem rows016 : run test 15488 8 = true := by decide +kernel
/-- Rows 15496 to 15503. -/
theorem rows017 : run test 15496 8 = true := by decide +kernel
/-- Rows 15504 to 15511. -/
theorem rows018 : run test 15504 8 = true := by decide +kernel
/-- Rows 15512 to 15519. -/
theorem rows019 : run test 15512 8 = true := by decide +kernel
/-- Rows 15520 to 15527. -/
theorem rows020 : run test 15520 8 = true := by decide +kernel
/-- Rows 15528 to 15535. -/
theorem rows021 : run test 15528 8 = true := by decide +kernel
/-- Rows 15536 to 15543. -/
theorem rows022 : run test 15536 8 = true := by decide +kernel
/-- Rows 15544 to 15551. -/
theorem rows023 : run test 15544 8 = true := by decide +kernel
/-- Rows 15552 to 15559. -/
theorem rows024 : run test 15552 8 = true := by decide +kernel
/-- Rows 15560 to 15567. -/
theorem rows025 : run test 15560 8 = true := by decide +kernel
/-- Rows 15568 to 15575. -/
theorem rows026 : run test 15568 8 = true := by decide +kernel
/-- Rows 15576 to 15583. -/
theorem rows027 : run test 15576 8 = true := by decide +kernel
/-- Rows 15584 to 15591. -/
theorem rows028 : run test 15584 8 = true := by decide +kernel
/-- Rows 15592 to 15599. -/
theorem rows029 : run test 15592 8 = true := by decide +kernel
/-- Rows 15600 to 15607. -/
theorem rows030 : run test 15600 8 = true := by decide +kernel
/-- Rows 15608 to 15615. -/
theorem rows031 : run test 15608 8 = true := by decide +kernel
/-- Rows 15616 to 15623. -/
theorem rows032 : run test 15616 8 = true := by decide +kernel
/-- Rows 15624 to 15631. -/
theorem rows033 : run test 15624 8 = true := by decide +kernel
/-- Rows 15632 to 15639. -/
theorem rows034 : run test 15632 8 = true := by decide +kernel
/-- Rows 15640 to 15647. -/
theorem rows035 : run test 15640 8 = true := by decide +kernel
/-- Rows 15648 to 15655. -/
theorem rows036 : run test 15648 8 = true := by decide +kernel
/-- Rows 15656 to 15663. -/
theorem rows037 : run test 15656 8 = true := by decide +kernel
/-- Rows 15664 to 15671. -/
theorem rows038 : run test 15664 8 = true := by decide +kernel
/-- Rows 15672 to 15679. -/
theorem rows039 : run test 15672 8 = true := by decide +kernel
/-- Rows 15680 to 15687. -/
theorem rows040 : run test 15680 8 = true := by decide +kernel
/-- Rows 15688 to 15695. -/
theorem rows041 : run test 15688 8 = true := by decide +kernel
/-- Rows 15696 to 15703. -/
theorem rows042 : run test 15696 8 = true := by decide +kernel
/-- Rows 15704 to 15711. -/
theorem rows043 : run test 15704 8 = true := by decide +kernel
/-- Rows 15712 to 15719. -/
theorem rows044 : run test 15712 8 = true := by decide +kernel
/-- Rows 15720 to 15727. -/
theorem rows045 : run test 15720 8 = true := by decide +kernel
/-- Rows 15728 to 15735. -/
theorem rows046 : run test 15728 8 = true := by decide +kernel
/-- Rows 15736 to 15743. -/
theorem rows047 : run test 15736 8 = true := by decide +kernel
/-- Rows 15744 to 15751. -/
theorem rows048 : run test 15744 8 = true := by decide +kernel
/-- Rows 15752 to 15759. -/
theorem rows049 : run test 15752 8 = true := by decide +kernel
/-- Rows 15760 to 15767. -/
theorem rows050 : run test 15760 8 = true := by decide +kernel
/-- Rows 15768 to 15775. -/
theorem rows051 : run test 15768 8 = true := by decide +kernel
/-- Rows 15776 to 15783. -/
theorem rows052 : run test 15776 8 = true := by decide +kernel
/-- Rows 15784 to 15791. -/
theorem rows053 : run test 15784 8 = true := by decide +kernel
/-- Rows 15792 to 15799. -/
theorem rows054 : run test 15792 8 = true := by decide +kernel
/-- Rows 15800 to 15807. -/
theorem rows055 : run test 15800 8 = true := by decide +kernel
/-- Rows 15808 to 15815. -/
theorem rows056 : run test 15808 8 = true := by decide +kernel
/-- Rows 15816 to 15823. -/
theorem rows057 : run test 15816 8 = true := by decide +kernel
/-- Rows 15824 to 15831. -/
theorem rows058 : run test 15824 8 = true := by decide +kernel
/-- Rows 15832 to 15839. -/
theorem rows059 : run test 15832 8 = true := by decide +kernel
/-- Rows 15840 to 15847. -/
theorem rows060 : run test 15840 8 = true := by decide +kernel
/-- Rows 15848 to 15855. -/
theorem rows061 : run test 15848 8 = true := by decide +kernel
/-- Rows 15856 to 15863. -/
theorem rows062 : run test 15856 8 = true := by decide +kernel
/-- Rows 15864 to 15871. -/
theorem rows063 : run test 15864 8 = true := by decide +kernel
/-- Rows 15872 to 15879. -/
theorem rows064 : run test 15872 8 = true := by decide +kernel
/-- Rows 15880 to 15887. -/
theorem rows065 : run test 15880 8 = true := by decide +kernel
/-- Rows 15888 to 15895. -/
theorem rows066 : run test 15888 8 = true := by decide +kernel
/-- Rows 15896 to 15903. -/
theorem rows067 : run test 15896 8 = true := by decide +kernel
/-- Rows 15904 to 15911. -/
theorem rows068 : run test 15904 8 = true := by decide +kernel
/-- Rows 15912 to 15919. -/
theorem rows069 : run test 15912 8 = true := by decide +kernel
/-- Rows 15920 to 15927. -/
theorem rows070 : run test 15920 8 = true := by decide +kernel
/-- Rows 15928 to 15935. -/
theorem rows071 : run test 15928 8 = true := by decide +kernel
/-- Rows 15936 to 15943. -/
theorem rows072 : run test 15936 8 = true := by decide +kernel
/-- Rows 15944 to 15951. -/
theorem rows073 : run test 15944 8 = true := by decide +kernel
/-- Rows 15952 to 15959. -/
theorem rows074 : run test 15952 8 = true := by decide +kernel
/-- Rows 15960 to 15967. -/
theorem rows075 : run test 15960 8 = true := by decide +kernel
/-- Rows 15968 to 15975. -/
theorem rows076 : run test 15968 8 = true := by decide +kernel
/-- Rows 15976 to 15983. -/
theorem rows077 : run test 15976 8 = true := by decide +kernel
/-- Rows 15984 to 15991. -/
theorem rows078 : run test 15984 8 = true := by decide +kernel
/-- Rows 15992 to 15999. -/
theorem rows079 : run test 15992 8 = true := by decide +kernel
/-- Rows 16000 to 16007. -/
theorem rows080 : run test 16000 8 = true := by decide +kernel
/-- Rows 16008 to 16015. -/
theorem rows081 : run test 16008 8 = true := by decide +kernel
/-- Rows 16016 to 16023. -/
theorem rows082 : run test 16016 8 = true := by decide +kernel
/-- Rows 16024 to 16031. -/
theorem rows083 : run test 16024 8 = true := by decide +kernel
/-- Rows 16032 to 16039. -/
theorem rows084 : run test 16032 8 = true := by decide +kernel
/-- Rows 16040 to 16047. -/
theorem rows085 : run test 16040 8 = true := by decide +kernel
/-- Rows 16048 to 16055. -/
theorem rows086 : run test 16048 8 = true := by decide +kernel
/-- Rows 16056 to 16063. -/
theorem rows087 : run test 16056 8 = true := by decide +kernel
/-- Rows 16064 to 16071. -/
theorem rows088 : run test 16064 8 = true := by decide +kernel
/-- Rows 16072 to 16079. -/
theorem rows089 : run test 16072 8 = true := by decide +kernel
/-- Rows 16080 to 16087. -/
theorem rows090 : run test 16080 8 = true := by decide +kernel
/-- Rows 16088 to 16095. -/
theorem rows091 : run test 16088 8 = true := by decide +kernel
/-- Rows 16096 to 16103. -/
theorem rows092 : run test 16096 8 = true := by decide +kernel
/-- Rows 16104 to 16111. -/
theorem rows093 : run test 16104 8 = true := by decide +kernel
/-- Rows 16112 to 16119. -/
theorem rows094 : run test 16112 8 = true := by decide +kernel
/-- Rows 16120 to 16127. -/
theorem rows095 : run test 16120 8 = true := by decide +kernel
/-- Rows 16128 to 16135. -/
theorem rows096 : run test 16128 8 = true := by decide +kernel
/-- Rows 16136 to 16143. -/
theorem rows097 : run test 16136 8 = true := by decide +kernel
/-- Rows 16144 to 16151. -/
theorem rows098 : run test 16144 8 = true := by decide +kernel
/-- Rows 16152 to 16159. -/
theorem rows099 : run test 16152 8 = true := by decide +kernel
/-- Rows 16160 to 16167. -/
theorem rows100 : run test 16160 8 = true := by decide +kernel
/-- Rows 16168 to 16175. -/
theorem rows101 : run test 16168 8 = true := by decide +kernel
/-- Rows 16176 to 16183. -/
theorem rows102 : run test 16176 8 = true := by decide +kernel
/-- Rows 16184 to 16191. -/
theorem rows103 : run test 16184 8 = true := by decide +kernel
/-- Rows 16192 to 16199. -/
theorem rows104 : run test 16192 8 = true := by decide +kernel
/-- Rows 16200 to 16207. -/
theorem rows105 : run test 16200 8 = true := by decide +kernel
/-- Rows 16208 to 16215. -/
theorem rows106 : run test 16208 8 = true := by decide +kernel
/-- Rows 16216 to 16223. -/
theorem rows107 : run test 16216 8 = true := by decide +kernel
/-- Rows 16224 to 16231. -/
theorem rows108 : run test 16224 8 = true := by decide +kernel
/-- Rows 16232 to 16239. -/
theorem rows109 : run test 16232 8 = true := by decide +kernel
/-- Rows 16240 to 16247. -/
theorem rows110 : run test 16240 8 = true := by decide +kernel
/-- Rows 16248 to 16255. -/
theorem rows111 : run test 16248 8 = true := by decide +kernel
/-- Rows 16256 to 16263. -/
theorem rows112 : run test 16256 8 = true := by decide +kernel
/-- Rows 16264 to 16271. -/
theorem rows113 : run test 16264 8 = true := by decide +kernel
/-- Rows 16272 to 16279. -/
theorem rows114 : run test 16272 8 = true := by decide +kernel
/-- Rows 16280 to 16287. -/
theorem rows115 : run test 16280 8 = true := by decide +kernel
/-- Rows 16288 to 16295. -/
theorem rows116 : run test 16288 8 = true := by decide +kernel
/-- Rows 16296 to 16303. -/
theorem rows117 : run test 16296 8 = true := by decide +kernel
/-- Rows 16304 to 16311. -/
theorem rows118 : run test 16304 8 = true := by decide +kernel
/-- Rows 16312 to 16319. -/
theorem rows119 : run test 16312 8 = true := by decide +kernel
/-- Rows 16320 to 16327. -/
theorem rows120 : run test 16320 8 = true := by decide +kernel
/-- Rows 16328 to 16335. -/
theorem rows121 : run test 16328 8 = true := by decide +kernel
/-- Rows 16336 to 16343. -/
theorem rows122 : run test 16336 8 = true := by decide +kernel
/-- Rows 16344 to 16351. -/
theorem rows123 : run test 16344 8 = true := by decide +kernel
/-- Rows 16352 to 16359. -/
theorem rows124 : run test 16352 8 = true := by decide +kernel
/-- Rows 16360 to 16367. -/
theorem rows125 : run test 16360 8 = true := by decide +kernel
/-- Rows 16368 to 16375. -/
theorem rows126 : run test 16368 8 = true := by decide +kernel
/-- Rows 16376 to 16383. -/
theorem rows127 : run test 16376 8 = true := by decide +kernel

/-- Rows 15360 to 15487 pass. -/
theorem upto0016 : Upto test 15360 128 :=
  Upto.nil (p := test) (a := 15360) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 15360 to 15615 pass. -/
theorem upto0032 : Upto test 15360 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 15360 to 15743 pass. -/
theorem upto0048 : Upto test 15360 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 15360 to 15871 pass. -/
theorem upto0064 : Upto test 15360 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 15360 to 15999 pass. -/
theorem upto0080 : Upto test 15360 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 15360 to 16127 pass. -/
theorem upto0096 : Upto test 15360 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 15360 to 16255 pass. -/
theorem upto0112 : Upto test 15360 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 15360 to 16383 pass. -/
theorem rows : Upto test 15360 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part015
