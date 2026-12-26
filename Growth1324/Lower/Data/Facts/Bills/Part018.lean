module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 36864 to 38911

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names288 : namesOk index cell rows 128 36864 = true := by decide +kernel
theorem pays288 : lanesOk lanes rows 128 36864 = true := by decide +kernel
theorem names289 : namesOk index cell rows 128 36992 = true := by decide +kernel
theorem pays289 : lanesOk lanes rows 128 36992 = true := by decide +kernel
theorem names290 : namesOk index cell rows 128 37120 = true := by decide +kernel
theorem pays290 : lanesOk lanes rows 128 37120 = true := by decide +kernel
theorem names291 : namesOk index cell rows 128 37248 = true := by decide +kernel
theorem pays291 : lanesOk lanes rows 128 37248 = true := by decide +kernel
theorem names292 : namesOk index cell rows 128 37376 = true := by decide +kernel
theorem pays292 : lanesOk lanes rows 128 37376 = true := by decide +kernel
theorem names293 : namesOk index cell rows 128 37504 = true := by decide +kernel
theorem pays293 : lanesOk lanes rows 128 37504 = true := by decide +kernel
theorem names294 : namesOk index cell rows 128 37632 = true := by decide +kernel
theorem pays294 : lanesOk lanes rows 128 37632 = true := by decide +kernel
theorem names295 : namesOk index cell rows 128 37760 = true := by decide +kernel
theorem pays295 : lanesOk lanes rows 128 37760 = true := by decide +kernel
theorem names296 : namesOk index cell rows 128 37888 = true := by decide +kernel
theorem pays296 : lanesOk lanes rows 128 37888 = true := by decide +kernel
theorem names297 : namesOk index cell rows 128 38016 = true := by decide +kernel
theorem pays297 : lanesOk lanes rows 128 38016 = true := by decide +kernel
theorem names298 : namesOk index cell rows 128 38144 = true := by decide +kernel
theorem pays298 : lanesOk lanes rows 128 38144 = true := by decide +kernel
theorem names299 : namesOk index cell rows 128 38272 = true := by decide +kernel
theorem pays299 : lanesOk lanes rows 128 38272 = true := by decide +kernel
theorem names300 : namesOk index cell rows 128 38400 = true := by decide +kernel
theorem pays300 : lanesOk lanes rows 128 38400 = true := by decide +kernel
theorem names301 : namesOk index cell rows 128 38528 = true := by decide +kernel
theorem pays301 : lanesOk lanes rows 128 38528 = true := by decide +kernel
theorem names302 : namesOk index cell rows 128 38656 = true := by decide +kernel
theorem pays302 : lanesOk lanes rows 128 38656 = true := by decide +kernel
theorem names303 : namesOk index cell rows 128 38784 = true := by decide +kernel
theorem pays303 : lanesOk lanes rows 128 38784 = true := by decide +kernel

theorem namedPart18 : Named index cell rows 36864 2048 :=
  (Named.join (a := 36864) (n := 1024) (m := 1024) (Named.join (a := 36864) (n := 512) (m := 512) (Named.join (a := 36864) (n := 256) (m := 256) (Named.join (a := 36864) (n := 128) (m := 128) (.of names288) (.of names289)) (Named.join (a := 37120) (n := 128) (m := 128) (.of names290) (.of names291))) (Named.join (a := 37376) (n := 256) (m := 256) (Named.join (a := 37376) (n := 128) (m := 128) (.of names292) (.of names293)) (Named.join (a := 37632) (n := 128) (m := 128) (.of names294) (.of names295)))) (Named.join (a := 37888) (n := 512) (m := 512) (Named.join (a := 37888) (n := 256) (m := 256) (Named.join (a := 37888) (n := 128) (m := 128) (.of names296) (.of names297)) (Named.join (a := 38144) (n := 128) (m := 128) (.of names298) (.of names299))) (Named.join (a := 38400) (n := 256) (m := 256) (Named.join (a := 38400) (n := 128) (m := 128) (.of names300) (.of names301)) (Named.join (a := 38656) (n := 128) (m := 128) (.of names302) (.of names303)))))

theorem paidPart18 : Paid lanes rows 36864 2048 :=
  (Paid.join (a := 36864) (n := 1024) (m := 1024) (Paid.join (a := 36864) (n := 512) (m := 512) (Paid.join (a := 36864) (n := 256) (m := 256) (Paid.join (a := 36864) (n := 128) (m := 128) (.of pays288) (.of pays289)) (Paid.join (a := 37120) (n := 128) (m := 128) (.of pays290) (.of pays291))) (Paid.join (a := 37376) (n := 256) (m := 256) (Paid.join (a := 37376) (n := 128) (m := 128) (.of pays292) (.of pays293)) (Paid.join (a := 37632) (n := 128) (m := 128) (.of pays294) (.of pays295)))) (Paid.join (a := 37888) (n := 512) (m := 512) (Paid.join (a := 37888) (n := 256) (m := 256) (Paid.join (a := 37888) (n := 128) (m := 128) (.of pays296) (.of pays297)) (Paid.join (a := 38144) (n := 128) (m := 128) (.of pays298) (.of pays299))) (Paid.join (a := 38400) (n := 256) (m := 256) (Paid.join (a := 38400) (n := 128) (m := 128) (.of pays300) (.of pays301)) (Paid.join (a := 38656) (n := 128) (m := 128) (.of pays302) (.of pays303)))))

end Domino.Motif.Bind.BillTest.Store
