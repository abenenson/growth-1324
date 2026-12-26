module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 49152 to 51199

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names384 : namesOk index cell rows 128 49152 = true := by decide +kernel
theorem pays384 : lanesOk lanes rows 128 49152 = true := by decide +kernel
theorem names385 : namesOk index cell rows 128 49280 = true := by decide +kernel
theorem pays385 : lanesOk lanes rows 128 49280 = true := by decide +kernel
theorem names386 : namesOk index cell rows 128 49408 = true := by decide +kernel
theorem pays386 : lanesOk lanes rows 128 49408 = true := by decide +kernel
theorem names387 : namesOk index cell rows 128 49536 = true := by decide +kernel
theorem pays387 : lanesOk lanes rows 128 49536 = true := by decide +kernel
theorem names388 : namesOk index cell rows 128 49664 = true := by decide +kernel
theorem pays388 : lanesOk lanes rows 128 49664 = true := by decide +kernel
theorem names389 : namesOk index cell rows 128 49792 = true := by decide +kernel
theorem pays389 : lanesOk lanes rows 128 49792 = true := by decide +kernel
theorem names390 : namesOk index cell rows 128 49920 = true := by decide +kernel
theorem pays390 : lanesOk lanes rows 128 49920 = true := by decide +kernel
theorem names391 : namesOk index cell rows 128 50048 = true := by decide +kernel
theorem pays391 : lanesOk lanes rows 128 50048 = true := by decide +kernel
theorem names392 : namesOk index cell rows 128 50176 = true := by decide +kernel
theorem pays392 : lanesOk lanes rows 128 50176 = true := by decide +kernel
theorem names393 : namesOk index cell rows 128 50304 = true := by decide +kernel
theorem pays393 : lanesOk lanes rows 128 50304 = true := by decide +kernel
theorem names394 : namesOk index cell rows 128 50432 = true := by decide +kernel
theorem pays394 : lanesOk lanes rows 128 50432 = true := by decide +kernel
theorem names395 : namesOk index cell rows 128 50560 = true := by decide +kernel
theorem pays395 : lanesOk lanes rows 128 50560 = true := by decide +kernel
theorem names396 : namesOk index cell rows 128 50688 = true := by decide +kernel
theorem pays396 : lanesOk lanes rows 128 50688 = true := by decide +kernel
theorem names397 : namesOk index cell rows 128 50816 = true := by decide +kernel
theorem pays397 : lanesOk lanes rows 128 50816 = true := by decide +kernel
theorem names398 : namesOk index cell rows 128 50944 = true := by decide +kernel
theorem pays398 : lanesOk lanes rows 128 50944 = true := by decide +kernel
theorem names399 : namesOk index cell rows 128 51072 = true := by decide +kernel
theorem pays399 : lanesOk lanes rows 128 51072 = true := by decide +kernel

theorem namedPart24 : Named index cell rows 49152 2048 :=
  (Named.join (a := 49152) (n := 1024) (m := 1024) (Named.join (a := 49152) (n := 512) (m := 512) (Named.join (a := 49152) (n := 256) (m := 256) (Named.join (a := 49152) (n := 128) (m := 128) (.of names384) (.of names385)) (Named.join (a := 49408) (n := 128) (m := 128) (.of names386) (.of names387))) (Named.join (a := 49664) (n := 256) (m := 256) (Named.join (a := 49664) (n := 128) (m := 128) (.of names388) (.of names389)) (Named.join (a := 49920) (n := 128) (m := 128) (.of names390) (.of names391)))) (Named.join (a := 50176) (n := 512) (m := 512) (Named.join (a := 50176) (n := 256) (m := 256) (Named.join (a := 50176) (n := 128) (m := 128) (.of names392) (.of names393)) (Named.join (a := 50432) (n := 128) (m := 128) (.of names394) (.of names395))) (Named.join (a := 50688) (n := 256) (m := 256) (Named.join (a := 50688) (n := 128) (m := 128) (.of names396) (.of names397)) (Named.join (a := 50944) (n := 128) (m := 128) (.of names398) (.of names399)))))

theorem paidPart24 : Paid lanes rows 49152 2048 :=
  (Paid.join (a := 49152) (n := 1024) (m := 1024) (Paid.join (a := 49152) (n := 512) (m := 512) (Paid.join (a := 49152) (n := 256) (m := 256) (Paid.join (a := 49152) (n := 128) (m := 128) (.of pays384) (.of pays385)) (Paid.join (a := 49408) (n := 128) (m := 128) (.of pays386) (.of pays387))) (Paid.join (a := 49664) (n := 256) (m := 256) (Paid.join (a := 49664) (n := 128) (m := 128) (.of pays388) (.of pays389)) (Paid.join (a := 49920) (n := 128) (m := 128) (.of pays390) (.of pays391)))) (Paid.join (a := 50176) (n := 512) (m := 512) (Paid.join (a := 50176) (n := 256) (m := 256) (Paid.join (a := 50176) (n := 128) (m := 128) (.of pays392) (.of pays393)) (Paid.join (a := 50432) (n := 128) (m := 128) (.of pays394) (.of pays395))) (Paid.join (a := 50688) (n := 256) (m := 256) (Paid.join (a := 50688) (n := 128) (m := 128) (.of pays396) (.of pays397)) (Paid.join (a := 50944) (n := 128) (m := 128) (.of pays398) (.of pays399)))))

end Domino.Motif.Bind.BillTest.Store
