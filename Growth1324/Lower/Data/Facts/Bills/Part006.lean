module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 12288 to 14335

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names96 : namesOk index cell rows 128 12288 = true := by decide +kernel
theorem pays96 : lanesOk lanes rows 128 12288 = true := by decide +kernel
theorem names97 : namesOk index cell rows 128 12416 = true := by decide +kernel
theorem pays97 : lanesOk lanes rows 128 12416 = true := by decide +kernel
theorem names98 : namesOk index cell rows 128 12544 = true := by decide +kernel
theorem pays98 : lanesOk lanes rows 128 12544 = true := by decide +kernel
theorem names99 : namesOk index cell rows 128 12672 = true := by decide +kernel
theorem pays99 : lanesOk lanes rows 128 12672 = true := by decide +kernel
theorem names100 : namesOk index cell rows 128 12800 = true := by decide +kernel
theorem pays100 : lanesOk lanes rows 128 12800 = true := by decide +kernel
theorem names101 : namesOk index cell rows 128 12928 = true := by decide +kernel
theorem pays101 : lanesOk lanes rows 128 12928 = true := by decide +kernel
theorem names102 : namesOk index cell rows 128 13056 = true := by decide +kernel
theorem pays102 : lanesOk lanes rows 128 13056 = true := by decide +kernel
theorem names103 : namesOk index cell rows 128 13184 = true := by decide +kernel
theorem pays103 : lanesOk lanes rows 128 13184 = true := by decide +kernel
theorem names104 : namesOk index cell rows 128 13312 = true := by decide +kernel
theorem pays104 : lanesOk lanes rows 128 13312 = true := by decide +kernel
theorem names105 : namesOk index cell rows 128 13440 = true := by decide +kernel
theorem pays105 : lanesOk lanes rows 128 13440 = true := by decide +kernel
theorem names106 : namesOk index cell rows 128 13568 = true := by decide +kernel
theorem pays106 : lanesOk lanes rows 128 13568 = true := by decide +kernel
theorem names107 : namesOk index cell rows 128 13696 = true := by decide +kernel
theorem pays107 : lanesOk lanes rows 128 13696 = true := by decide +kernel
theorem names108 : namesOk index cell rows 128 13824 = true := by decide +kernel
theorem pays108 : lanesOk lanes rows 128 13824 = true := by decide +kernel
theorem names109 : namesOk index cell rows 128 13952 = true := by decide +kernel
theorem pays109 : lanesOk lanes rows 128 13952 = true := by decide +kernel
theorem names110 : namesOk index cell rows 128 14080 = true := by decide +kernel
theorem pays110 : lanesOk lanes rows 128 14080 = true := by decide +kernel
theorem names111 : namesOk index cell rows 128 14208 = true := by decide +kernel
theorem pays111 : lanesOk lanes rows 128 14208 = true := by decide +kernel

theorem namedPart6 : Named index cell rows 12288 2048 :=
  (Named.join (a := 12288) (n := 1024) (m := 1024) (Named.join (a := 12288) (n := 512) (m := 512) (Named.join (a := 12288) (n := 256) (m := 256) (Named.join (a := 12288) (n := 128) (m := 128) (.of names96) (.of names97)) (Named.join (a := 12544) (n := 128) (m := 128) (.of names98) (.of names99))) (Named.join (a := 12800) (n := 256) (m := 256) (Named.join (a := 12800) (n := 128) (m := 128) (.of names100) (.of names101)) (Named.join (a := 13056) (n := 128) (m := 128) (.of names102) (.of names103)))) (Named.join (a := 13312) (n := 512) (m := 512) (Named.join (a := 13312) (n := 256) (m := 256) (Named.join (a := 13312) (n := 128) (m := 128) (.of names104) (.of names105)) (Named.join (a := 13568) (n := 128) (m := 128) (.of names106) (.of names107))) (Named.join (a := 13824) (n := 256) (m := 256) (Named.join (a := 13824) (n := 128) (m := 128) (.of names108) (.of names109)) (Named.join (a := 14080) (n := 128) (m := 128) (.of names110) (.of names111)))))

theorem paidPart6 : Paid lanes rows 12288 2048 :=
  (Paid.join (a := 12288) (n := 1024) (m := 1024) (Paid.join (a := 12288) (n := 512) (m := 512) (Paid.join (a := 12288) (n := 256) (m := 256) (Paid.join (a := 12288) (n := 128) (m := 128) (.of pays96) (.of pays97)) (Paid.join (a := 12544) (n := 128) (m := 128) (.of pays98) (.of pays99))) (Paid.join (a := 12800) (n := 256) (m := 256) (Paid.join (a := 12800) (n := 128) (m := 128) (.of pays100) (.of pays101)) (Paid.join (a := 13056) (n := 128) (m := 128) (.of pays102) (.of pays103)))) (Paid.join (a := 13312) (n := 512) (m := 512) (Paid.join (a := 13312) (n := 256) (m := 256) (Paid.join (a := 13312) (n := 128) (m := 128) (.of pays104) (.of pays105)) (Paid.join (a := 13568) (n := 128) (m := 128) (.of pays106) (.of pays107))) (Paid.join (a := 13824) (n := 256) (m := 256) (Paid.join (a := 13824) (n := 128) (m := 128) (.of pays108) (.of pays109)) (Paid.join (a := 14080) (n := 128) (m := 128) (.of pays110) (.of pays111)))))

end Domino.Motif.Bind.BillTest.Store
