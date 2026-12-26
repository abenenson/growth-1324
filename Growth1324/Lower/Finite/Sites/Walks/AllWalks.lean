module

public import Growth1324.Lower.Data.Facts.Sites.Exact.Part000
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part001
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part002
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part003
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part004
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part005
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part006
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part007
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part008
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part009
public import Growth1324.Lower.Data.Facts.Sites.Exact.Part010
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part000
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part001
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part002
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part003
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part004
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part005
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part006
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part007
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part008
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part009
public import Growth1324.Lower.Data.Facts.Sites.Masked.Part010

/-! # The walks of all sites in both modes

The trunk above the 429 cuts, and the branch below each of them. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Domino.Motif.Bind.Rule.Real

theorem trunk_ok (mode : Bool) : walkP (tableOf (read sites)) mode (entry (read sites) mode) (none,[]) (trunk cutAt 18 0) = true := by
  cases mode <;> decide +kernel

theorem exact_part0 : rangeOk (branchAt (read sites) false) 72 197 = true :=
  rangeOk_trans (a := 15) (b := 57) exact_197 <|
  rangeOk_trans (a := 13) (b := 44) exact_212 <|
  rangeOk_trans (a := 11) (b := 33) exact_225 <|
  rangeOk_trans (a := 11) (b := 22) exact_236 <|
  rangeOk_trans (a := 10) (b := 12) exact_247 <|
  rangeOk_trans (a := 6) (b := 6) exact_257 <|
  exact_263

theorem exact_part1 : rangeOk (branchAt (read sites) false) 52 269 = true :=
  rangeOk_trans (a := 10) (b := 42) exact_269 <|
  rangeOk_trans (a := 10) (b := 32) exact_279 <|
  rangeOk_trans (a := 9) (b := 23) exact_289 <|
  rangeOk_trans (a := 6) (b := 17) exact_298 <|
  rangeOk_trans (a := 6) (b := 11) exact_304 <|
  rangeOk_trans (a := 4) (b := 7) exact_310 <|
  exact_314

theorem exact_part2 : rangeOk (branchAt (read sites) false) 36 321 = true :=
  rangeOk_trans (a := 7) (b := 29) exact_321 <|
  rangeOk_trans (a := 5) (b := 24) exact_328 <|
  rangeOk_trans (a := 3) (b := 21) exact_333 <|
  rangeOk_trans (a := 3) (b := 18) exact_336 <|
  rangeOk_trans (a := 3) (b := 15) exact_339 <|
  rangeOk_trans (a := 4) (b := 11) exact_342 <|
  rangeOk_trans (a := 4) (b := 7) exact_346 <|
  exact_350

theorem exact_part3 : rangeOk (branchAt (read sites) false) 39 357 = true :=
  rangeOk_trans (a := 3) (b := 36) exact_357 <|
  rangeOk_trans (a := 2) (b := 34) exact_360 <|
  rangeOk_trans (a := 7) (b := 27) exact_362 <|
  rangeOk_trans (a := 7) (b := 20) exact_369 <|
  rangeOk_trans (a := 5) (b := 15) exact_376 <|
  rangeOk_trans (a := 6) (b := 9) exact_381 <|
  rangeOk_trans (a := 5) (b := 4) exact_387 <|
  exact_392

theorem exact_part4 : rangeOk (branchAt (read sites) false) 25 396 = true :=
  rangeOk_trans (a := 4) (b := 21) exact_396 <|
  rangeOk_trans (a := 2) (b := 19) exact_400 <|
  rangeOk_trans (a := 4) (b := 15) exact_402 <|
  rangeOk_trans (a := 3) (b := 12) exact_406 <|
  rangeOk_trans (a := 2) (b := 10) exact_409 <|
  rangeOk_trans (a := 4) (b := 6) exact_411 <|
  rangeOk_trans (a := 4) (b := 2) exact_415 <|
  exact_419

theorem exact_part5 : rangeOk (branchAt (read sites) false) 18 421 = true :=
  rangeOk_trans (a := 3) (b := 15) exact_421 <|
  rangeOk_trans (a := 2) (b := 13) exact_424 <|
  rangeOk_trans (a := 2) (b := 11) exact_426 <|
  rangeOk_trans (a := 1) (b := 10) exact_428 <|
  rangeOk_trans (a := 1) (b := 9) exact_429 <|
  rangeOk_trans (a := 2) (b := 7) exact_430 <|
  rangeOk_trans (a := 3) (b := 4) exact_432 <|
  rangeOk_trans (a := 2) (b := 2) exact_435 <|
  exact_437

theorem exact_part6 : rangeOk (branchAt (read sites) false) 31 439 = true :=
  rangeOk_trans (a := 5) (b := 26) exact_439 <|
  rangeOk_trans (a := 2) (b := 24) exact_444 <|
  rangeOk_trans (a := 2) (b := 22) exact_446 <|
  rangeOk_trans (a := 2) (b := 20) exact_448 <|
  rangeOk_trans (a := 1) (b := 19) exact_450 <|
  rangeOk_trans (a := 1) (b := 18) exact_451 <|
  rangeOk_trans (a := 10) (b := 8) exact_452 <|
  exact_462

theorem exact_part7 : rangeOk (branchAt (read sites) false) 22 470 = true :=
  rangeOk_trans (a := 5) (b := 17) exact_470 <|
  rangeOk_trans (a := 3) (b := 14) exact_475 <|
  rangeOk_trans (a := 1) (b := 13) exact_478 <|
  rangeOk_trans (a := 2) (b := 11) exact_479 <|
  rangeOk_trans (a := 4) (b := 7) exact_481 <|
  rangeOk_trans (a := 3) (b := 4) exact_485 <|
  rangeOk_trans (a := 1) (b := 3) exact_488 <|
  rangeOk_trans (a := 2) (b := 1) exact_489 <|
  exact_491

theorem exact_part8 : rangeOk (branchAt (read sites) false) 84 492 = true :=
  rangeOk_trans (a := 1) (b := 83) exact_492 <|
  rangeOk_trans (a := 1) (b := 82) exact_493 <|
  rangeOk_trans (a := 27) (b := 55) exact_494 <|
  rangeOk_trans (a := 19) (b := 36) exact_521 <|
  rangeOk_trans (a := 15) (b := 21) exact_540 <|
  rangeOk_trans (a := 12) (b := 9) exact_555 <|
  exact_567

theorem exact_part9 : rangeOk (branchAt (read sites) false) 37 576 = true :=
  rangeOk_trans (a := 5) (b := 32) exact_576 <|
  rangeOk_trans (a := 2) (b := 30) exact_581 <|
  rangeOk_trans (a := 5) (b := 25) exact_583 <|
  rangeOk_trans (a := 9) (b := 16) exact_588 <|
  rangeOk_trans (a := 7) (b := 9) exact_597 <|
  rangeOk_trans (a := 5) (b := 4) exact_604 <|
  rangeOk_trans (a := 2) (b := 2) exact_609 <|
  exact_611

theorem exact_part10 : rangeOk (branchAt (read sites) false) 13 613 = true :=
  rangeOk_trans (a := 4) (b := 9) exact_613 <|
  rangeOk_trans (a := 3) (b := 6) exact_617 <|
  rangeOk_trans (a := 1) (b := 5) exact_620 <|
  rangeOk_trans (a := 1) (b := 4) exact_621 <|
  rangeOk_trans (a := 1) (b := 3) exact_622 <|
  rangeOk_trans (a := 1) (b := 2) exact_623 <|
  rangeOk_trans (a := 1) (b := 1) exact_624 <|
  exact_625

theorem exact_all : rangeOk (branchAt (read sites) false) 429 197 = true :=
  rangeOk_trans (a := 72) (b := 357) exact_part0 <|
  rangeOk_trans (a := 52) (b := 305) exact_part1 <|
  rangeOk_trans (a := 36) (b := 269) exact_part2 <|
  rangeOk_trans (a := 39) (b := 230) exact_part3 <|
  rangeOk_trans (a := 25) (b := 205) exact_part4 <|
  rangeOk_trans (a := 18) (b := 187) exact_part5 <|
  rangeOk_trans (a := 31) (b := 156) exact_part6 <|
  rangeOk_trans (a := 22) (b := 134) exact_part7 <|
  rangeOk_trans (a := 84) (b := 50) exact_part8 <|
  rangeOk_trans (a := 37) (b := 13) exact_part9 <|
  exact_part10

theorem masked_part0 : rangeOk (branchAt (read sites) true) 72 197 = true :=
  rangeOk_trans (a := 15) (b := 57) masked_197 <|
  rangeOk_trans (a := 13) (b := 44) masked_212 <|
  rangeOk_trans (a := 11) (b := 33) masked_225 <|
  rangeOk_trans (a := 11) (b := 22) masked_236 <|
  rangeOk_trans (a := 10) (b := 12) masked_247 <|
  rangeOk_trans (a := 6) (b := 6) masked_257 <|
  masked_263

theorem masked_part1 : rangeOk (branchAt (read sites) true) 52 269 = true :=
  rangeOk_trans (a := 10) (b := 42) masked_269 <|
  rangeOk_trans (a := 10) (b := 32) masked_279 <|
  rangeOk_trans (a := 9) (b := 23) masked_289 <|
  rangeOk_trans (a := 6) (b := 17) masked_298 <|
  rangeOk_trans (a := 6) (b := 11) masked_304 <|
  rangeOk_trans (a := 4) (b := 7) masked_310 <|
  masked_314

theorem masked_part2 : rangeOk (branchAt (read sites) true) 36 321 = true :=
  rangeOk_trans (a := 7) (b := 29) masked_321 <|
  rangeOk_trans (a := 5) (b := 24) masked_328 <|
  rangeOk_trans (a := 3) (b := 21) masked_333 <|
  rangeOk_trans (a := 3) (b := 18) masked_336 <|
  rangeOk_trans (a := 3) (b := 15) masked_339 <|
  rangeOk_trans (a := 4) (b := 11) masked_342 <|
  rangeOk_trans (a := 4) (b := 7) masked_346 <|
  masked_350

theorem masked_part3 : rangeOk (branchAt (read sites) true) 39 357 = true :=
  rangeOk_trans (a := 3) (b := 36) masked_357 <|
  rangeOk_trans (a := 2) (b := 34) masked_360 <|
  rangeOk_trans (a := 7) (b := 27) masked_362 <|
  rangeOk_trans (a := 7) (b := 20) masked_369 <|
  rangeOk_trans (a := 5) (b := 15) masked_376 <|
  rangeOk_trans (a := 6) (b := 9) masked_381 <|
  rangeOk_trans (a := 5) (b := 4) masked_387 <|
  masked_392

theorem masked_part4 : rangeOk (branchAt (read sites) true) 25 396 = true :=
  rangeOk_trans (a := 4) (b := 21) masked_396 <|
  rangeOk_trans (a := 2) (b := 19) masked_400 <|
  rangeOk_trans (a := 4) (b := 15) masked_402 <|
  rangeOk_trans (a := 3) (b := 12) masked_406 <|
  rangeOk_trans (a := 2) (b := 10) masked_409 <|
  rangeOk_trans (a := 4) (b := 6) masked_411 <|
  rangeOk_trans (a := 4) (b := 2) masked_415 <|
  masked_419

theorem masked_part5 : rangeOk (branchAt (read sites) true) 18 421 = true :=
  rangeOk_trans (a := 3) (b := 15) masked_421 <|
  rangeOk_trans (a := 2) (b := 13) masked_424 <|
  rangeOk_trans (a := 2) (b := 11) masked_426 <|
  rangeOk_trans (a := 1) (b := 10) masked_428 <|
  rangeOk_trans (a := 1) (b := 9) masked_429 <|
  rangeOk_trans (a := 2) (b := 7) masked_430 <|
  rangeOk_trans (a := 3) (b := 4) masked_432 <|
  rangeOk_trans (a := 2) (b := 2) masked_435 <|
  masked_437

theorem masked_part6 : rangeOk (branchAt (read sites) true) 31 439 = true :=
  rangeOk_trans (a := 5) (b := 26) masked_439 <|
  rangeOk_trans (a := 2) (b := 24) masked_444 <|
  rangeOk_trans (a := 2) (b := 22) masked_446 <|
  rangeOk_trans (a := 2) (b := 20) masked_448 <|
  rangeOk_trans (a := 1) (b := 19) masked_450 <|
  rangeOk_trans (a := 1) (b := 18) masked_451 <|
  rangeOk_trans (a := 10) (b := 8) masked_452 <|
  masked_462

theorem masked_part7 : rangeOk (branchAt (read sites) true) 22 470 = true :=
  rangeOk_trans (a := 5) (b := 17) masked_470 <|
  rangeOk_trans (a := 3) (b := 14) masked_475 <|
  rangeOk_trans (a := 1) (b := 13) masked_478 <|
  rangeOk_trans (a := 2) (b := 11) masked_479 <|
  rangeOk_trans (a := 4) (b := 7) masked_481 <|
  rangeOk_trans (a := 3) (b := 4) masked_485 <|
  rangeOk_trans (a := 1) (b := 3) masked_488 <|
  rangeOk_trans (a := 2) (b := 1) masked_489 <|
  masked_491

theorem masked_part8 : rangeOk (branchAt (read sites) true) 84 492 = true :=
  rangeOk_trans (a := 1) (b := 83) masked_492 <|
  rangeOk_trans (a := 1) (b := 82) masked_493 <|
  rangeOk_trans (a := 27) (b := 55) masked_494 <|
  rangeOk_trans (a := 19) (b := 36) masked_521 <|
  rangeOk_trans (a := 15) (b := 21) masked_540 <|
  rangeOk_trans (a := 12) (b := 9) masked_555 <|
  masked_567

theorem masked_part9 : rangeOk (branchAt (read sites) true) 37 576 = true :=
  rangeOk_trans (a := 5) (b := 32) masked_576 <|
  rangeOk_trans (a := 2) (b := 30) masked_581 <|
  rangeOk_trans (a := 5) (b := 25) masked_583 <|
  rangeOk_trans (a := 9) (b := 16) masked_588 <|
  rangeOk_trans (a := 7) (b := 9) masked_597 <|
  rangeOk_trans (a := 5) (b := 4) masked_604 <|
  rangeOk_trans (a := 2) (b := 2) masked_609 <|
  masked_611

theorem masked_part10 : rangeOk (branchAt (read sites) true) 13 613 = true :=
  rangeOk_trans (a := 4) (b := 9) masked_613 <|
  rangeOk_trans (a := 3) (b := 6) masked_617 <|
  rangeOk_trans (a := 1) (b := 5) masked_620 <|
  rangeOk_trans (a := 1) (b := 4) masked_621 <|
  rangeOk_trans (a := 1) (b := 3) masked_622 <|
  rangeOk_trans (a := 1) (b := 2) masked_623 <|
  rangeOk_trans (a := 1) (b := 1) masked_624 <|
  masked_625

theorem masked_all : rangeOk (branchAt (read sites) true) 429 197 = true :=
  rangeOk_trans (a := 72) (b := 357) masked_part0 <|
  rangeOk_trans (a := 52) (b := 305) masked_part1 <|
  rangeOk_trans (a := 36) (b := 269) masked_part2 <|
  rangeOk_trans (a := 39) (b := 230) masked_part3 <|
  rangeOk_trans (a := 25) (b := 205) masked_part4 <|
  rangeOk_trans (a := 18) (b := 187) masked_part5 <|
  rangeOk_trans (a := 31) (b := 156) masked_part6 <|
  rangeOk_trans (a := 22) (b := 134) masked_part7 <|
  rangeOk_trans (a := 84) (b := 50) masked_part8 <|
  rangeOk_trans (a := 37) (b := 13) masked_part9 <|
  masked_part10

/-- **The branch below every cut, in both modes, at all eighty sites at once.** -/
theorem branches_ok (mode : Bool) (c : ℕ) (hc : c < 60000) (cut : cutAt c = true) : branchAt (read sites) mode c = true := by
  cases mode
  exacts [cuts_of exact_all c hc cut,cuts_of masked_all c hc cut]

end Domino.Motif.Bind.Rule.Lanes.Data
