module

public import Growth1324.Lower.Data.Facts.Bills.Part000
public import Growth1324.Lower.Data.Facts.Bills.Part001
public import Growth1324.Lower.Data.Facts.Bills.Part002
public import Growth1324.Lower.Data.Facts.Bills.Part003
public import Growth1324.Lower.Data.Facts.Bills.Part004
public import Growth1324.Lower.Data.Facts.Bills.Part005
public import Growth1324.Lower.Data.Facts.Bills.Part006
public import Growth1324.Lower.Data.Facts.Bills.Part007
public import Growth1324.Lower.Data.Facts.Bills.Part008
public import Growth1324.Lower.Data.Facts.Bills.Part009
public import Growth1324.Lower.Data.Facts.Bills.Part010
public import Growth1324.Lower.Data.Facts.Bills.Part011
public import Growth1324.Lower.Data.Facts.Bills.Part012
public import Growth1324.Lower.Data.Facts.Bills.Part013
public import Growth1324.Lower.Data.Facts.Bills.Part014
public import Growth1324.Lower.Data.Facts.Bills.Part015
public import Growth1324.Lower.Data.Facts.Bills.Part016
public import Growth1324.Lower.Data.Facts.Bills.Part017
public import Growth1324.Lower.Data.Facts.Bills.Part018
public import Growth1324.Lower.Data.Facts.Bills.Part019
public import Growth1324.Lower.Data.Facts.Bills.Part020
public import Growth1324.Lower.Data.Facts.Bills.Part021
public import Growth1324.Lower.Data.Facts.Bills.Part022
public import Growth1324.Lower.Data.Facts.Bills.Part023
public import Growth1324.Lower.Data.Facts.Bills.Part024
public import Growth1324.Lower.Data.Facts.Bills.Part025
public import Growth1324.Lower.Data.Facts.Bills.Part026
public import Growth1324.Lower.Data.Facts.Bills.Part027
public import Growth1324.Lower.Data.Facts.Bills.Part028
public import Growth1324.Lower.Data.Facts.Bills.Part029

/-! # The two tests on all 59,649 labels, joined

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store
/-- All 59,649 rows pass the shared checks of their source, budget and cut names. -/
theorem named : Named index cell rows 0 59649 :=
  (Named.join (a := 0) (n := 30720) (m := 28929) (Named.join (a := 0) (n := 14336) (m := 16384) (Named.join (a := 0) (n := 6144) (m := 8192) (Named.join (a := 0) (n := 2048) (m := 4096) namedPart0 (Named.join (a := 2048) (n := 2048) (m := 2048) namedPart1 namedPart2)) (Named.join (a := 6144) (n := 4096) (m := 4096) (Named.join (a := 6144) (n := 2048) (m := 2048) namedPart3 namedPart4) (Named.join (a := 10240) (n := 2048) (m := 2048) namedPart5 namedPart6))) (Named.join (a := 14336) (n := 8192) (m := 8192) (Named.join (a := 14336) (n := 4096) (m := 4096) (Named.join (a := 14336) (n := 2048) (m := 2048) namedPart7 namedPart8) (Named.join (a := 18432) (n := 2048) (m := 2048) namedPart9 namedPart10)) (Named.join (a := 22528) (n := 4096) (m := 4096) (Named.join (a := 22528) (n := 2048) (m := 2048) namedPart11 namedPart12) (Named.join (a := 26624) (n := 2048) (m := 2048) namedPart13 namedPart14)))) (Named.join (a := 30720) (n := 14336) (m := 14593) (Named.join (a := 30720) (n := 6144) (m := 8192) (Named.join (a := 30720) (n := 2048) (m := 4096) namedPart15 (Named.join (a := 32768) (n := 2048) (m := 2048) namedPart16 namedPart17)) (Named.join (a := 36864) (n := 4096) (m := 4096) (Named.join (a := 36864) (n := 2048) (m := 2048) namedPart18 namedPart19) (Named.join (a := 40960) (n := 2048) (m := 2048) namedPart20 namedPart21))) (Named.join (a := 45056) (n := 8192) (m := 6401) (Named.join (a := 45056) (n := 4096) (m := 4096) (Named.join (a := 45056) (n := 2048) (m := 2048) namedPart22 namedPart23) (Named.join (a := 49152) (n := 2048) (m := 2048) namedPart24 namedPart25)) (Named.join (a := 53248) (n := 4096) (m := 2305) (Named.join (a := 53248) (n := 2048) (m := 2048) namedPart26 namedPart27) (Named.join (a := 57344) (n := 2048) (m := 257) namedPart28 namedPart29)))))

theorem paid : Paid lanes rows 0 59649 :=
  (Paid.join (a := 0) (n := 30720) (m := 28929) (Paid.join (a := 0) (n := 14336) (m := 16384) (Paid.join (a := 0) (n := 6144) (m := 8192) (Paid.join (a := 0) (n := 2048) (m := 4096) paidPart0 (Paid.join (a := 2048) (n := 2048) (m := 2048) paidPart1 paidPart2)) (Paid.join (a := 6144) (n := 4096) (m := 4096) (Paid.join (a := 6144) (n := 2048) (m := 2048) paidPart3 paidPart4) (Paid.join (a := 10240) (n := 2048) (m := 2048) paidPart5 paidPart6))) (Paid.join (a := 14336) (n := 8192) (m := 8192) (Paid.join (a := 14336) (n := 4096) (m := 4096) (Paid.join (a := 14336) (n := 2048) (m := 2048) paidPart7 paidPart8) (Paid.join (a := 18432) (n := 2048) (m := 2048) paidPart9 paidPart10)) (Paid.join (a := 22528) (n := 4096) (m := 4096) (Paid.join (a := 22528) (n := 2048) (m := 2048) paidPart11 paidPart12) (Paid.join (a := 26624) (n := 2048) (m := 2048) paidPart13 paidPart14)))) (Paid.join (a := 30720) (n := 14336) (m := 14593) (Paid.join (a := 30720) (n := 6144) (m := 8192) (Paid.join (a := 30720) (n := 2048) (m := 4096) paidPart15 (Paid.join (a := 32768) (n := 2048) (m := 2048) paidPart16 paidPart17)) (Paid.join (a := 36864) (n := 4096) (m := 4096) (Paid.join (a := 36864) (n := 2048) (m := 2048) paidPart18 paidPart19) (Paid.join (a := 40960) (n := 2048) (m := 2048) paidPart20 paidPart21))) (Paid.join (a := 45056) (n := 8192) (m := 6401) (Paid.join (a := 45056) (n := 4096) (m := 4096) (Paid.join (a := 45056) (n := 2048) (m := 2048) paidPart22 paidPart23) (Paid.join (a := 49152) (n := 2048) (m := 2048) paidPart24 paidPart25)) (Paid.join (a := 53248) (n := 4096) (m := 2305) (Paid.join (a := 53248) (n := 2048) (m := 2048) paidPart26 paidPart27) (Paid.join (a := 57344) (n := 2048) (m := 257) paidPart28 paidPart29)))))

end Domino.Motif.Bind.BillTest.Store
