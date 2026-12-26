module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 47104 to 49151

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names368 : namesOk index cell rows 128 47104 = true := by decide +kernel
theorem pays368 : lanesOk lanes rows 128 47104 = true := by decide +kernel
theorem names369 : namesOk index cell rows 128 47232 = true := by decide +kernel
theorem pays369 : lanesOk lanes rows 128 47232 = true := by decide +kernel
theorem names370 : namesOk index cell rows 128 47360 = true := by decide +kernel
theorem pays370 : lanesOk lanes rows 128 47360 = true := by decide +kernel
theorem names371 : namesOk index cell rows 128 47488 = true := by decide +kernel
theorem pays371 : lanesOk lanes rows 128 47488 = true := by decide +kernel
theorem names372 : namesOk index cell rows 128 47616 = true := by decide +kernel
theorem pays372 : lanesOk lanes rows 128 47616 = true := by decide +kernel
theorem names373 : namesOk index cell rows 128 47744 = true := by decide +kernel
theorem pays373 : lanesOk lanes rows 128 47744 = true := by decide +kernel
theorem names374 : namesOk index cell rows 128 47872 = true := by decide +kernel
theorem pays374 : lanesOk lanes rows 128 47872 = true := by decide +kernel
theorem names375 : namesOk index cell rows 128 48000 = true := by decide +kernel
theorem pays375 : lanesOk lanes rows 128 48000 = true := by decide +kernel
theorem names376 : namesOk index cell rows 128 48128 = true := by decide +kernel
theorem pays376 : lanesOk lanes rows 128 48128 = true := by decide +kernel
theorem names377 : namesOk index cell rows 128 48256 = true := by decide +kernel
theorem pays377 : lanesOk lanes rows 128 48256 = true := by decide +kernel
theorem names378 : namesOk index cell rows 128 48384 = true := by decide +kernel
theorem pays378 : lanesOk lanes rows 128 48384 = true := by decide +kernel
theorem names379 : namesOk index cell rows 128 48512 = true := by decide +kernel
theorem pays379 : lanesOk lanes rows 128 48512 = true := by decide +kernel
theorem names380 : namesOk index cell rows 128 48640 = true := by decide +kernel
theorem pays380 : lanesOk lanes rows 128 48640 = true := by decide +kernel
theorem names381 : namesOk index cell rows 128 48768 = true := by decide +kernel
theorem pays381 : lanesOk lanes rows 128 48768 = true := by decide +kernel
theorem names382 : namesOk index cell rows 128 48896 = true := by decide +kernel
theorem pays382 : lanesOk lanes rows 128 48896 = true := by decide +kernel
theorem names383 : namesOk index cell rows 128 49024 = true := by decide +kernel
theorem pays383 : lanesOk lanes rows 128 49024 = true := by decide +kernel

theorem namedPart23 : Named index cell rows 47104 2048 :=
  (Named.join (a := 47104) (n := 1024) (m := 1024) (Named.join (a := 47104) (n := 512) (m := 512) (Named.join (a := 47104) (n := 256) (m := 256) (Named.join (a := 47104) (n := 128) (m := 128) (.of names368) (.of names369)) (Named.join (a := 47360) (n := 128) (m := 128) (.of names370) (.of names371))) (Named.join (a := 47616) (n := 256) (m := 256) (Named.join (a := 47616) (n := 128) (m := 128) (.of names372) (.of names373)) (Named.join (a := 47872) (n := 128) (m := 128) (.of names374) (.of names375)))) (Named.join (a := 48128) (n := 512) (m := 512) (Named.join (a := 48128) (n := 256) (m := 256) (Named.join (a := 48128) (n := 128) (m := 128) (.of names376) (.of names377)) (Named.join (a := 48384) (n := 128) (m := 128) (.of names378) (.of names379))) (Named.join (a := 48640) (n := 256) (m := 256) (Named.join (a := 48640) (n := 128) (m := 128) (.of names380) (.of names381)) (Named.join (a := 48896) (n := 128) (m := 128) (.of names382) (.of names383)))))

theorem paidPart23 : Paid lanes rows 47104 2048 :=
  (Paid.join (a := 47104) (n := 1024) (m := 1024) (Paid.join (a := 47104) (n := 512) (m := 512) (Paid.join (a := 47104) (n := 256) (m := 256) (Paid.join (a := 47104) (n := 128) (m := 128) (.of pays368) (.of pays369)) (Paid.join (a := 47360) (n := 128) (m := 128) (.of pays370) (.of pays371))) (Paid.join (a := 47616) (n := 256) (m := 256) (Paid.join (a := 47616) (n := 128) (m := 128) (.of pays372) (.of pays373)) (Paid.join (a := 47872) (n := 128) (m := 128) (.of pays374) (.of pays375)))) (Paid.join (a := 48128) (n := 512) (m := 512) (Paid.join (a := 48128) (n := 256) (m := 256) (Paid.join (a := 48128) (n := 128) (m := 128) (.of pays376) (.of pays377)) (Paid.join (a := 48384) (n := 128) (m := 128) (.of pays378) (.of pays379))) (Paid.join (a := 48640) (n := 256) (m := 256) (Paid.join (a := 48640) (n := 128) (m := 128) (.of pays380) (.of pays381)) (Paid.join (a := 48896) (n := 128) (m := 128) (.of pays382) (.of pays383)))))

end Domino.Motif.Bind.BillTest.Store
