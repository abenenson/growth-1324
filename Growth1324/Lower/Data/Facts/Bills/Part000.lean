module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 0 to 2047

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names0 : namesOk index cell rows 128 0 = true := by decide +kernel
theorem pays0 : lanesOk lanes rows 128 0 = true := by decide +kernel
theorem names1 : namesOk index cell rows 128 128 = true := by decide +kernel
theorem pays1 : lanesOk lanes rows 128 128 = true := by decide +kernel
theorem names2 : namesOk index cell rows 128 256 = true := by decide +kernel
theorem pays2 : lanesOk lanes rows 128 256 = true := by decide +kernel
theorem names3 : namesOk index cell rows 128 384 = true := by decide +kernel
theorem pays3 : lanesOk lanes rows 128 384 = true := by decide +kernel
theorem names4 : namesOk index cell rows 128 512 = true := by decide +kernel
theorem pays4 : lanesOk lanes rows 128 512 = true := by decide +kernel
theorem names5 : namesOk index cell rows 128 640 = true := by decide +kernel
theorem pays5 : lanesOk lanes rows 128 640 = true := by decide +kernel
theorem names6 : namesOk index cell rows 128 768 = true := by decide +kernel
theorem pays6 : lanesOk lanes rows 128 768 = true := by decide +kernel
theorem names7 : namesOk index cell rows 128 896 = true := by decide +kernel
theorem pays7 : lanesOk lanes rows 128 896 = true := by decide +kernel
theorem names8 : namesOk index cell rows 128 1024 = true := by decide +kernel
theorem pays8 : lanesOk lanes rows 128 1024 = true := by decide +kernel
theorem names9 : namesOk index cell rows 128 1152 = true := by decide +kernel
theorem pays9 : lanesOk lanes rows 128 1152 = true := by decide +kernel
theorem names10 : namesOk index cell rows 128 1280 = true := by decide +kernel
theorem pays10 : lanesOk lanes rows 128 1280 = true := by decide +kernel
theorem names11 : namesOk index cell rows 128 1408 = true := by decide +kernel
theorem pays11 : lanesOk lanes rows 128 1408 = true := by decide +kernel
theorem names12 : namesOk index cell rows 128 1536 = true := by decide +kernel
theorem pays12 : lanesOk lanes rows 128 1536 = true := by decide +kernel
theorem names13 : namesOk index cell rows 128 1664 = true := by decide +kernel
theorem pays13 : lanesOk lanes rows 128 1664 = true := by decide +kernel
theorem names14 : namesOk index cell rows 128 1792 = true := by decide +kernel
theorem pays14 : lanesOk lanes rows 128 1792 = true := by decide +kernel
theorem names15 : namesOk index cell rows 128 1920 = true := by decide +kernel
theorem pays15 : lanesOk lanes rows 128 1920 = true := by decide +kernel

theorem namedPart0 : Named index cell rows 0 2048 :=
  (Named.join (a := 0) (n := 1024) (m := 1024) (Named.join (a := 0) (n := 512) (m := 512) (Named.join (a := 0) (n := 256) (m := 256) (Named.join (a := 0) (n := 128) (m := 128) (.of names0) (.of names1)) (Named.join (a := 256) (n := 128) (m := 128) (.of names2) (.of names3))) (Named.join (a := 512) (n := 256) (m := 256) (Named.join (a := 512) (n := 128) (m := 128) (.of names4) (.of names5)) (Named.join (a := 768) (n := 128) (m := 128) (.of names6) (.of names7)))) (Named.join (a := 1024) (n := 512) (m := 512) (Named.join (a := 1024) (n := 256) (m := 256) (Named.join (a := 1024) (n := 128) (m := 128) (.of names8) (.of names9)) (Named.join (a := 1280) (n := 128) (m := 128) (.of names10) (.of names11))) (Named.join (a := 1536) (n := 256) (m := 256) (Named.join (a := 1536) (n := 128) (m := 128) (.of names12) (.of names13)) (Named.join (a := 1792) (n := 128) (m := 128) (.of names14) (.of names15)))))

theorem paidPart0 : Paid lanes rows 0 2048 :=
  (Paid.join (a := 0) (n := 1024) (m := 1024) (Paid.join (a := 0) (n := 512) (m := 512) (Paid.join (a := 0) (n := 256) (m := 256) (Paid.join (a := 0) (n := 128) (m := 128) (.of pays0) (.of pays1)) (Paid.join (a := 256) (n := 128) (m := 128) (.of pays2) (.of pays3))) (Paid.join (a := 512) (n := 256) (m := 256) (Paid.join (a := 512) (n := 128) (m := 128) (.of pays4) (.of pays5)) (Paid.join (a := 768) (n := 128) (m := 128) (.of pays6) (.of pays7)))) (Paid.join (a := 1024) (n := 512) (m := 512) (Paid.join (a := 1024) (n := 256) (m := 256) (Paid.join (a := 1024) (n := 128) (m := 128) (.of pays8) (.of pays9)) (Paid.join (a := 1280) (n := 128) (m := 128) (.of pays10) (.of pays11))) (Paid.join (a := 1536) (n := 256) (m := 256) (Paid.join (a := 1536) (n := 128) (m := 128) (.of pays12) (.of pays13)) (Paid.join (a := 1792) (n := 128) (m := 128) (.of pays14) (.of pays15)))))

end Domino.Motif.Bind.BillTest.Store
