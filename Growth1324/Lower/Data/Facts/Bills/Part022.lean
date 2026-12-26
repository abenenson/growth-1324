module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 45056 to 47103

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names352 : namesOk index cell rows 128 45056 = true := by decide +kernel
theorem pays352 : lanesOk lanes rows 128 45056 = true := by decide +kernel
theorem names353 : namesOk index cell rows 128 45184 = true := by decide +kernel
theorem pays353 : lanesOk lanes rows 128 45184 = true := by decide +kernel
theorem names354 : namesOk index cell rows 128 45312 = true := by decide +kernel
theorem pays354 : lanesOk lanes rows 128 45312 = true := by decide +kernel
theorem names355 : namesOk index cell rows 128 45440 = true := by decide +kernel
theorem pays355 : lanesOk lanes rows 128 45440 = true := by decide +kernel
theorem names356 : namesOk index cell rows 128 45568 = true := by decide +kernel
theorem pays356 : lanesOk lanes rows 128 45568 = true := by decide +kernel
theorem names357 : namesOk index cell rows 128 45696 = true := by decide +kernel
theorem pays357 : lanesOk lanes rows 128 45696 = true := by decide +kernel
theorem names358 : namesOk index cell rows 128 45824 = true := by decide +kernel
theorem pays358 : lanesOk lanes rows 128 45824 = true := by decide +kernel
theorem names359 : namesOk index cell rows 128 45952 = true := by decide +kernel
theorem pays359 : lanesOk lanes rows 128 45952 = true := by decide +kernel
theorem names360 : namesOk index cell rows 128 46080 = true := by decide +kernel
theorem pays360 : lanesOk lanes rows 128 46080 = true := by decide +kernel
theorem names361 : namesOk index cell rows 128 46208 = true := by decide +kernel
theorem pays361 : lanesOk lanes rows 128 46208 = true := by decide +kernel
theorem names362 : namesOk index cell rows 128 46336 = true := by decide +kernel
theorem pays362 : lanesOk lanes rows 128 46336 = true := by decide +kernel
theorem names363 : namesOk index cell rows 128 46464 = true := by decide +kernel
theorem pays363 : lanesOk lanes rows 128 46464 = true := by decide +kernel
theorem names364 : namesOk index cell rows 128 46592 = true := by decide +kernel
theorem pays364 : lanesOk lanes rows 128 46592 = true := by decide +kernel
theorem names365 : namesOk index cell rows 128 46720 = true := by decide +kernel
theorem pays365 : lanesOk lanes rows 128 46720 = true := by decide +kernel
theorem names366 : namesOk index cell rows 128 46848 = true := by decide +kernel
theorem pays366 : lanesOk lanes rows 128 46848 = true := by decide +kernel
theorem names367 : namesOk index cell rows 128 46976 = true := by decide +kernel
theorem pays367 : lanesOk lanes rows 128 46976 = true := by decide +kernel

theorem namedPart22 : Named index cell rows 45056 2048 :=
  (Named.join (a := 45056) (n := 1024) (m := 1024) (Named.join (a := 45056) (n := 512) (m := 512) (Named.join (a := 45056) (n := 256) (m := 256) (Named.join (a := 45056) (n := 128) (m := 128) (.of names352) (.of names353)) (Named.join (a := 45312) (n := 128) (m := 128) (.of names354) (.of names355))) (Named.join (a := 45568) (n := 256) (m := 256) (Named.join (a := 45568) (n := 128) (m := 128) (.of names356) (.of names357)) (Named.join (a := 45824) (n := 128) (m := 128) (.of names358) (.of names359)))) (Named.join (a := 46080) (n := 512) (m := 512) (Named.join (a := 46080) (n := 256) (m := 256) (Named.join (a := 46080) (n := 128) (m := 128) (.of names360) (.of names361)) (Named.join (a := 46336) (n := 128) (m := 128) (.of names362) (.of names363))) (Named.join (a := 46592) (n := 256) (m := 256) (Named.join (a := 46592) (n := 128) (m := 128) (.of names364) (.of names365)) (Named.join (a := 46848) (n := 128) (m := 128) (.of names366) (.of names367)))))

theorem paidPart22 : Paid lanes rows 45056 2048 :=
  (Paid.join (a := 45056) (n := 1024) (m := 1024) (Paid.join (a := 45056) (n := 512) (m := 512) (Paid.join (a := 45056) (n := 256) (m := 256) (Paid.join (a := 45056) (n := 128) (m := 128) (.of pays352) (.of pays353)) (Paid.join (a := 45312) (n := 128) (m := 128) (.of pays354) (.of pays355))) (Paid.join (a := 45568) (n := 256) (m := 256) (Paid.join (a := 45568) (n := 128) (m := 128) (.of pays356) (.of pays357)) (Paid.join (a := 45824) (n := 128) (m := 128) (.of pays358) (.of pays359)))) (Paid.join (a := 46080) (n := 512) (m := 512) (Paid.join (a := 46080) (n := 256) (m := 256) (Paid.join (a := 46080) (n := 128) (m := 128) (.of pays360) (.of pays361)) (Paid.join (a := 46336) (n := 128) (m := 128) (.of pays362) (.of pays363))) (Paid.join (a := 46592) (n := 256) (m := 256) (Paid.join (a := 46592) (n := 128) (m := 128) (.of pays364) (.of pays365)) (Paid.join (a := 46848) (n := 128) (m := 128) (.of pays366) (.of pays367)))))

end Domino.Motif.Bind.BillTest.Store
