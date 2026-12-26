module

public import Growth1324.Lower.Finite.Runs.StoredTables
meta import Growth1324.Shared.TableCommands

/-! # The kept sums of all 60,000 labels

The words are read from checked bytes, one subtree for each page. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

noncomputable def keep000 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 0 1000
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep001 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 1000 842
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep002 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 1842 943
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep003 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 2785 1057
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep004 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 3842 1000
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep005 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 4842 614
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep006 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 5456 698
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep007 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 6154 489
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep008 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 6643 785
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep009 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 7428 933
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep010 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 8361 927
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep011 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 9288 911
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep012 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 10199 676
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep013 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 10875 1015
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep014 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 11890 969
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep015 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 12859 804
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep016 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 13663 574
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep017 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 14237 529
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep018 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 14766 448
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep019 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 15214 497
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep020 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 15711 474
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep021 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 16185 446
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep022 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 16631 442
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep023 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 17073 363
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep024 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 17436 624
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep025 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 18060 656
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep026 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 18716 557
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep027 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 19273 726
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep028 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 19999 618
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep029 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 20617 719
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep030 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 21336 424
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep031 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 21760 557
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep032 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 22317 716
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep033 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 23033 696
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep034 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 23729 699
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep035 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 24428 885
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep036 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 25313 516
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep037 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 25829 453
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep038 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 26282 407
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep039 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 26689 414
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep040 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 27103 406
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep041 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 27509 356
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep042 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 27865 348
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep043 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 28213 373
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep044 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 28586 339
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep045 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 28925 341
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep046 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 29266 361
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep047 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 29627 336
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep048 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 29963 335
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep049 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 30298 318
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep050 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 30616 369
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep051 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 30985 445
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep052 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 31430 374
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep053 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 31804 438
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep054 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 32242 406
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep055 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 32648 459
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep056 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 33107 520
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep057 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 33627 347
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep058 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 33974 313
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep059 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 34287 429
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep060 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 34716 446
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep061 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 35162 529
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep062 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 35691 369
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep063 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 36060 560
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep064 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 36620 534
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep065 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 37154 600
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep066 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 37754 374
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep067 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 38128 364
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep068 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 38492 353
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep069 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 38845 315
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep070 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 39160 324
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep071 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 39484 310
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep072 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 39794 316
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep073 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 40110 305
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep074 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 40415 282
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep075 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 40697 279
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep076 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 40976 286
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep077 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 41262 276
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep078 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 41538 270
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep079 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 41808 286
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep080 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 42094 273
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep081 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 42367 271
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep082 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 42638 278
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep083 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 42916 271
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep084 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 43187 261
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep085 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 43448 273
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep086 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 43721 304
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep087 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 44025 313
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep088 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 44338 351
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep089 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 44689 304
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep090 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 44993 253
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep091 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 45246 303
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep092 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 45549 362
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep093 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 45911 292
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep094 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 46203 371
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep095 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 46574 403
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep096 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 46977 379
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep097 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 47356 297
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep098 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 47653 281
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep099 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 47934 274
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep100 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 48208 259
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep101 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 48467 251
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep102 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 48718 254
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep103 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 48972 251
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep104 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 49223 246
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep105 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 49469 226
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep106 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 49695 230
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep107 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 49925 223
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep108 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 50148 229
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep109 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 50377 224
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep110 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 50601 224
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep111 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 50825 225
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep112 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 51050 225
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep113 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 51275 220
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep114 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 51495 237
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep115 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 51732 252
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep116 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 51984 223
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep117 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 52207 232
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep118 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 52439 253
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep119 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 52692 268
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep120 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 52960 287
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep121 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 53247 240
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep122 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 53487 238
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep123 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 53725 228
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep124 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 53953 217
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep125 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 54170 215
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep126 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 54385 215
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep127 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 54600 214
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep128 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 54814 210
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep129 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 55024 198
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep130 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 55222 196
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep131 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 55418 195
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep132 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 55613 194
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep133 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 55807 196
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep134 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56003 194
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep135 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56197 191
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep136 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56388 191
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep137 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56579 196
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep138 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56775 193
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep139 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 56968 215
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep140 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 57183 196
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep141 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 57379 192
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep142 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 57571 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep143 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 57752 181
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep144 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 57933 175
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep145 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58108 167
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep146 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58275 167
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep147 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58442 167
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep148 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58609 163
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep149 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58772 170
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep150 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 58942 163
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep151 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59105 160
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep152 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59265 151
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep153 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59416 150
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep154 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59566 146
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep155 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59712 138
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep156 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59850 129
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf
noncomputable def keep157 : Bank := rawBank% "raw/keep-store/kept.bin" 2 1 60000 59979 21
  Domino.Motif.Bind.KeepStore.Bank.fork Domino.Motif.Bind.KeepStore.Bank.leaf

/-- The kept sums of all 60,000 labels. -/
noncomputable def kept : Bank :=
  .fork 75471650934828429 (.fork 1232622400350572 (.fork 71504868975947 (.fork 36320431023147 (.fork 1138200971306 (.fork 69863507017 (.fork 35503867113 keep000 keep001) (.fork 1135050136874 keep002 keep003)) (.fork 2234491511082 (.fork 1172560708906 keep004 keep005) (.fork 2235699365002 keep006 (.fork 2306432140330 keep007 keep008)))) (.fork 37420007695403 (.fork 36355998753835 (.fork 36323646835851 keep009 keep010) (.fork 36391292576043 keep011 (.fork 36426893790539 keep012 keep013))) (.fork 37522110457163 (.fork 37487622792523 keep014 keep015) (.fork 38519450109003 keep016 (.fork 38621494379851 keep017 keep018))))) (.fork 1164422785565804 (.fork 1162219265239404 (.fork 71611098178603 (.fork 71540232363275 keep019 keep020) (.fork 73702921471307 keep021 (.fork 73805826499627 keep022 keep023))) (.fork 1162327907962220 (.fork 1162258087708012 keep024 keep025) (.fork 1163387629513068 keep026 (.fork 1163426353415532 keep027 keep028)))) (.fork 1197541271046508 (.fork 1165655434102124 (.fork 1164555756644396 keep029 keep030) (.fork 1197405987177548 keep031 (.fork 1197442494146924 keep032 keep033))) (.fork 1199710229529964 (.fork 1199606949029932 keep034 keep035) (.fork 1200702240359788 keep036 (.fork 1200844973346988 keep037 keep038)))))) (.fork 37301145916441997 (.fork 2361923883533676 (.fork 2289361486120300 (.fork 1235891914048876 (.fork 1232731012105292 keep039 keep040) (.fork 1236029546759244 keep041 (.fork 2288261974501740 keep042 keep043))) (.fork 2358493278677356 (.fork 2291555348284780 keep044 keep045) (.fork 2358625355991404 keep046 (.fork 2361786511960108 keep047 keep048)))) (.fork 37229505635462541 (.fork 37192253437193613 (.fork 2361929259583532 keep049 keep050) (.fork 37194457829158285 keep051 (.fork 37226338323869069 keep052 keep053))) (.fork 37264684840453517 (.fork 37261387370933645 keep054 keep055) (.fork 37265783311608877 keep056 (.fork 37296741427774861 keep057 keep058))))) (.fork 38427039380834413 (.fork 38387427945294893 (.fork 38318187738367373 (.fork 38317087983480205 keep059 keep060) (.fork 38320386560296333 keep061 (.fork 38387285130259853 keep062 keep063))) (.fork 38390761948251533 (.fork 38390590141180973 keep064 keep065) (.fork 38422470449999245 keep066 (.fork 38422647785172013 keep067 keep068)))) (.fork 39552773939823693 (.fork 39447220815168909 (.fork 39442994333822349 keep069 keep070) (.fork 39548371598640205 keep071 (.fork 39548547457428877 keep072 keep073))) (.fork 73224389827538317 (.fork 73219819982620045 keep074 keep075) (.fork 73325366656435597 keep076 (.fork 73329771145112973 keep077 keep078))))))) (.fork 39237794557284713935 (.fork 1229519059768684974 (.fork 1191384869781221422 (.fork 75577344476392493 (.fork 75476189397944717 (.fork 75472884462847373 keep079 keep080) (.fork 75577200594693517 keep081 keep082)) (.fork 75581742514211981 (.fork 75581570715586957 keep083 keep084) (.fork 1190187501628010926 keep085 (.fork 1191312232196452782 keep086 keep087)))) (.fork 1226252368855740846 (.fork 1192510769428728238 (.fork 1192474450346749998 keep088 keep089) (.fork 1193636669326471214 keep090 (.fork 1226178915251630510 keep091 keep092))) (.fork 1228398821469696430 (.fork 1228393194221580718 keep093 keep094) (.fork 1228503240947380270 keep095 (.fork 1228533897090871726 keep096 keep097))))) (.fork 2415097323514605998 (.fork 1265553525875740078 (.fork 1229665458864894382 (.fork 1229659789582512558 keep098 keep099) (.fork 1262207609191378990 keep100 (.fork 1262316563921405358 keep101 keep102))) (.fork 1265694256125740462 (.fork 1265688766074401198 keep103 keep104) (.fork 2344165636909139374 keep105 (.fork 2346552676643320238 keep106 keep107)))) (.fork 2418615760497717678 (.fork 2418470490836677038 (.fork 2415237862101725230 keep108 keep109) (.fork 2418610057888444846 keep110 (.fork 2418615554299769262 keep111 keep112))) (.fork 38124315592480929231 (.fork 38087125951701202383 keep113 keep114) (.fork 38160168708148180431 keep115 (.fork 38196366624110818767 keep116 keep117)))))) (.fork 1221130817063673575920 (.fork 40502209633314026543 (.fork 39349119001227048399 (.fork 39311964313149125679 (.fork 39241208300370802127 keep118 keep119) (.fork 39313090212764452303 keep120 (.fork 39344650345722033615 keep121 keep122))) (.fork 40393953883116844495 (.fork 39349294931634128335 keep123 keep124) (.fork 40497536915054408751 keep125 (.fork 40502033711464056271 keep126 keep127)))) (.fork 77287618192914549199 (.fork 75017803740202021935 (.fork 40502216427962414543 keep128 keep129) (.fork 75089861333927474639 keep130 (.fork 77284240493183546831 keep131 keep132))) (.fork 77395528653210006991 (.fork 77391200743815787983 keep133 keep134) (.fork 77395704334595274191 keep135 (.fork 77395704583669462479 keep136 keep137))))) (.fork 2476662546403361732656 (.fork 1296065085363584416240 (.fork 1258024305211092679152 (.fork 1255713043808577305072 keep138 keep139) (.fork 1259177220118964910576 keep140 (.fork 1292500697355425069552 keep141 keep142))) (.fork 2402731447507602553328 (.fork 1296070918273104918576 keep143 keep144) (.fork 2473203782172931111408 keep145 (.fork 2476656917177899727344 keep146 keep147)))) (.fork 79142521029544878574097 (.fork 40293678010301490347537 (.fork 39113086134508454362641 keep148 keep149) (.fork 41474083681623485136401 keep150 (.fork 41474269631029961637393 keep151 keep152))) (.fork 1323634853049331977011762 (.fork 79253201239999950306833 keep153 keep154) (.fork 2535954873854998685925938 keep155 (.fork 81155278077641248447415891 keep156 keep157)))))))

end Domino.Motif.Bind.KeepStore
