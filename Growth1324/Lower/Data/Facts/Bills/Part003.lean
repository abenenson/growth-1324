module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 6144 to 8191

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names48 : namesOk index cell rows 128 6144 = true := by decide +kernel
theorem pays48 : lanesOk lanes rows 128 6144 = true := by decide +kernel
theorem names49 : namesOk index cell rows 128 6272 = true := by decide +kernel
theorem pays49 : lanesOk lanes rows 128 6272 = true := by decide +kernel
theorem names50 : namesOk index cell rows 128 6400 = true := by decide +kernel
theorem pays50 : lanesOk lanes rows 128 6400 = true := by decide +kernel
theorem names51 : namesOk index cell rows 128 6528 = true := by decide +kernel
theorem pays51 : lanesOk lanes rows 128 6528 = true := by decide +kernel
theorem names52 : namesOk index cell rows 128 6656 = true := by decide +kernel
theorem pays52 : lanesOk lanes rows 128 6656 = true := by decide +kernel
theorem names53 : namesOk index cell rows 128 6784 = true := by decide +kernel
theorem pays53 : lanesOk lanes rows 128 6784 = true := by decide +kernel
theorem names54 : namesOk index cell rows 128 6912 = true := by decide +kernel
theorem pays54 : lanesOk lanes rows 128 6912 = true := by decide +kernel
theorem names55 : namesOk index cell rows 128 7040 = true := by decide +kernel
theorem pays55 : lanesOk lanes rows 128 7040 = true := by decide +kernel
theorem names56 : namesOk index cell rows 128 7168 = true := by decide +kernel
theorem pays56 : lanesOk lanes rows 128 7168 = true := by decide +kernel
theorem names57 : namesOk index cell rows 128 7296 = true := by decide +kernel
theorem pays57 : lanesOk lanes rows 128 7296 = true := by decide +kernel
theorem names58 : namesOk index cell rows 128 7424 = true := by decide +kernel
theorem pays58 : lanesOk lanes rows 128 7424 = true := by decide +kernel
theorem names59 : namesOk index cell rows 128 7552 = true := by decide +kernel
theorem pays59 : lanesOk lanes rows 128 7552 = true := by decide +kernel
theorem names60 : namesOk index cell rows 128 7680 = true := by decide +kernel
theorem pays60 : lanesOk lanes rows 128 7680 = true := by decide +kernel
theorem names61 : namesOk index cell rows 128 7808 = true := by decide +kernel
theorem pays61 : lanesOk lanes rows 128 7808 = true := by decide +kernel
theorem names62 : namesOk index cell rows 128 7936 = true := by decide +kernel
theorem pays62 : lanesOk lanes rows 128 7936 = true := by decide +kernel
theorem names63 : namesOk index cell rows 128 8064 = true := by decide +kernel
theorem pays63 : lanesOk lanes rows 128 8064 = true := by decide +kernel

theorem namedPart3 : Named index cell rows 6144 2048 :=
  (Named.join (a := 6144) (n := 1024) (m := 1024) (Named.join (a := 6144) (n := 512) (m := 512) (Named.join (a := 6144) (n := 256) (m := 256) (Named.join (a := 6144) (n := 128) (m := 128) (.of names48) (.of names49)) (Named.join (a := 6400) (n := 128) (m := 128) (.of names50) (.of names51))) (Named.join (a := 6656) (n := 256) (m := 256) (Named.join (a := 6656) (n := 128) (m := 128) (.of names52) (.of names53)) (Named.join (a := 6912) (n := 128) (m := 128) (.of names54) (.of names55)))) (Named.join (a := 7168) (n := 512) (m := 512) (Named.join (a := 7168) (n := 256) (m := 256) (Named.join (a := 7168) (n := 128) (m := 128) (.of names56) (.of names57)) (Named.join (a := 7424) (n := 128) (m := 128) (.of names58) (.of names59))) (Named.join (a := 7680) (n := 256) (m := 256) (Named.join (a := 7680) (n := 128) (m := 128) (.of names60) (.of names61)) (Named.join (a := 7936) (n := 128) (m := 128) (.of names62) (.of names63)))))

theorem paidPart3 : Paid lanes rows 6144 2048 :=
  (Paid.join (a := 6144) (n := 1024) (m := 1024) (Paid.join (a := 6144) (n := 512) (m := 512) (Paid.join (a := 6144) (n := 256) (m := 256) (Paid.join (a := 6144) (n := 128) (m := 128) (.of pays48) (.of pays49)) (Paid.join (a := 6400) (n := 128) (m := 128) (.of pays50) (.of pays51))) (Paid.join (a := 6656) (n := 256) (m := 256) (Paid.join (a := 6656) (n := 128) (m := 128) (.of pays52) (.of pays53)) (Paid.join (a := 6912) (n := 128) (m := 128) (.of pays54) (.of pays55)))) (Paid.join (a := 7168) (n := 512) (m := 512) (Paid.join (a := 7168) (n := 256) (m := 256) (Paid.join (a := 7168) (n := 128) (m := 128) (.of pays56) (.of pays57)) (Paid.join (a := 7424) (n := 128) (m := 128) (.of pays58) (.of pays59))) (Paid.join (a := 7680) (n := 256) (m := 256) (Paid.join (a := 7680) (n := 128) (m := 128) (.of pays60) (.of pays61)) (Paid.join (a := 7936) (n := 128) (m := 128) (.of pays62) (.of pays63)))))

end Domino.Motif.Bind.BillTest.Store
