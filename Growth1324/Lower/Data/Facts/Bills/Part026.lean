module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 53248 to 55295

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names416 : namesOk index cell rows 128 53248 = true := by decide +kernel
theorem pays416 : lanesOk lanes rows 128 53248 = true := by decide +kernel
theorem names417 : namesOk index cell rows 128 53376 = true := by decide +kernel
theorem pays417 : lanesOk lanes rows 128 53376 = true := by decide +kernel
theorem names418 : namesOk index cell rows 128 53504 = true := by decide +kernel
theorem pays418 : lanesOk lanes rows 128 53504 = true := by decide +kernel
theorem names419 : namesOk index cell rows 128 53632 = true := by decide +kernel
theorem pays419 : lanesOk lanes rows 128 53632 = true := by decide +kernel
theorem names420 : namesOk index cell rows 128 53760 = true := by decide +kernel
theorem pays420 : lanesOk lanes rows 128 53760 = true := by decide +kernel
theorem names421 : namesOk index cell rows 128 53888 = true := by decide +kernel
theorem pays421 : lanesOk lanes rows 128 53888 = true := by decide +kernel
theorem names422 : namesOk index cell rows 128 54016 = true := by decide +kernel
theorem pays422 : lanesOk lanes rows 128 54016 = true := by decide +kernel
theorem names423 : namesOk index cell rows 128 54144 = true := by decide +kernel
theorem pays423 : lanesOk lanes rows 128 54144 = true := by decide +kernel
theorem names424 : namesOk index cell rows 128 54272 = true := by decide +kernel
theorem pays424 : lanesOk lanes rows 128 54272 = true := by decide +kernel
theorem names425 : namesOk index cell rows 128 54400 = true := by decide +kernel
theorem pays425 : lanesOk lanes rows 128 54400 = true := by decide +kernel
theorem names426 : namesOk index cell rows 128 54528 = true := by decide +kernel
theorem pays426 : lanesOk lanes rows 128 54528 = true := by decide +kernel
theorem names427 : namesOk index cell rows 128 54656 = true := by decide +kernel
theorem pays427 : lanesOk lanes rows 128 54656 = true := by decide +kernel
theorem names428 : namesOk index cell rows 128 54784 = true := by decide +kernel
theorem pays428 : lanesOk lanes rows 128 54784 = true := by decide +kernel
theorem names429 : namesOk index cell rows 128 54912 = true := by decide +kernel
theorem pays429 : lanesOk lanes rows 128 54912 = true := by decide +kernel
theorem names430 : namesOk index cell rows 128 55040 = true := by decide +kernel
theorem pays430 : lanesOk lanes rows 128 55040 = true := by decide +kernel
theorem names431 : namesOk index cell rows 128 55168 = true := by decide +kernel
theorem pays431 : lanesOk lanes rows 128 55168 = true := by decide +kernel

theorem namedPart26 : Named index cell rows 53248 2048 :=
  (Named.join (a := 53248) (n := 1024) (m := 1024) (Named.join (a := 53248) (n := 512) (m := 512) (Named.join (a := 53248) (n := 256) (m := 256) (Named.join (a := 53248) (n := 128) (m := 128) (.of names416) (.of names417)) (Named.join (a := 53504) (n := 128) (m := 128) (.of names418) (.of names419))) (Named.join (a := 53760) (n := 256) (m := 256) (Named.join (a := 53760) (n := 128) (m := 128) (.of names420) (.of names421)) (Named.join (a := 54016) (n := 128) (m := 128) (.of names422) (.of names423)))) (Named.join (a := 54272) (n := 512) (m := 512) (Named.join (a := 54272) (n := 256) (m := 256) (Named.join (a := 54272) (n := 128) (m := 128) (.of names424) (.of names425)) (Named.join (a := 54528) (n := 128) (m := 128) (.of names426) (.of names427))) (Named.join (a := 54784) (n := 256) (m := 256) (Named.join (a := 54784) (n := 128) (m := 128) (.of names428) (.of names429)) (Named.join (a := 55040) (n := 128) (m := 128) (.of names430) (.of names431)))))

theorem paidPart26 : Paid lanes rows 53248 2048 :=
  (Paid.join (a := 53248) (n := 1024) (m := 1024) (Paid.join (a := 53248) (n := 512) (m := 512) (Paid.join (a := 53248) (n := 256) (m := 256) (Paid.join (a := 53248) (n := 128) (m := 128) (.of pays416) (.of pays417)) (Paid.join (a := 53504) (n := 128) (m := 128) (.of pays418) (.of pays419))) (Paid.join (a := 53760) (n := 256) (m := 256) (Paid.join (a := 53760) (n := 128) (m := 128) (.of pays420) (.of pays421)) (Paid.join (a := 54016) (n := 128) (m := 128) (.of pays422) (.of pays423)))) (Paid.join (a := 54272) (n := 512) (m := 512) (Paid.join (a := 54272) (n := 256) (m := 256) (Paid.join (a := 54272) (n := 128) (m := 128) (.of pays424) (.of pays425)) (Paid.join (a := 54528) (n := 128) (m := 128) (.of pays426) (.of pays427))) (Paid.join (a := 54784) (n := 256) (m := 256) (Paid.join (a := 54784) (n := 128) (m := 128) (.of pays428) (.of pays429)) (Paid.join (a := 55040) (n := 128) (m := 128) (.of pays430) (.of pays431)))))

end Domino.Motif.Bind.BillTest.Store
