module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 51200 to 53247

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names400 : namesOk index cell rows 128 51200 = true := by decide +kernel
theorem pays400 : lanesOk lanes rows 128 51200 = true := by decide +kernel
theorem names401 : namesOk index cell rows 128 51328 = true := by decide +kernel
theorem pays401 : lanesOk lanes rows 128 51328 = true := by decide +kernel
theorem names402 : namesOk index cell rows 128 51456 = true := by decide +kernel
theorem pays402 : lanesOk lanes rows 128 51456 = true := by decide +kernel
theorem names403 : namesOk index cell rows 128 51584 = true := by decide +kernel
theorem pays403 : lanesOk lanes rows 128 51584 = true := by decide +kernel
theorem names404 : namesOk index cell rows 128 51712 = true := by decide +kernel
theorem pays404 : lanesOk lanes rows 128 51712 = true := by decide +kernel
theorem names405 : namesOk index cell rows 128 51840 = true := by decide +kernel
theorem pays405 : lanesOk lanes rows 128 51840 = true := by decide +kernel
theorem names406 : namesOk index cell rows 128 51968 = true := by decide +kernel
theorem pays406 : lanesOk lanes rows 128 51968 = true := by decide +kernel
theorem names407 : namesOk index cell rows 128 52096 = true := by decide +kernel
theorem pays407 : lanesOk lanes rows 128 52096 = true := by decide +kernel
theorem names408 : namesOk index cell rows 128 52224 = true := by decide +kernel
theorem pays408 : lanesOk lanes rows 128 52224 = true := by decide +kernel
theorem names409 : namesOk index cell rows 128 52352 = true := by decide +kernel
theorem pays409 : lanesOk lanes rows 128 52352 = true := by decide +kernel
theorem names410 : namesOk index cell rows 128 52480 = true := by decide +kernel
theorem pays410 : lanesOk lanes rows 128 52480 = true := by decide +kernel
theorem names411 : namesOk index cell rows 128 52608 = true := by decide +kernel
theorem pays411 : lanesOk lanes rows 128 52608 = true := by decide +kernel
theorem names412 : namesOk index cell rows 128 52736 = true := by decide +kernel
theorem pays412 : lanesOk lanes rows 128 52736 = true := by decide +kernel
theorem names413 : namesOk index cell rows 128 52864 = true := by decide +kernel
theorem pays413 : lanesOk lanes rows 128 52864 = true := by decide +kernel
theorem names414 : namesOk index cell rows 128 52992 = true := by decide +kernel
theorem pays414 : lanesOk lanes rows 128 52992 = true := by decide +kernel
theorem names415 : namesOk index cell rows 128 53120 = true := by decide +kernel
theorem pays415 : lanesOk lanes rows 128 53120 = true := by decide +kernel

theorem namedPart25 : Named index cell rows 51200 2048 :=
  (Named.join (a := 51200) (n := 1024) (m := 1024) (Named.join (a := 51200) (n := 512) (m := 512) (Named.join (a := 51200) (n := 256) (m := 256) (Named.join (a := 51200) (n := 128) (m := 128) (.of names400) (.of names401)) (Named.join (a := 51456) (n := 128) (m := 128) (.of names402) (.of names403))) (Named.join (a := 51712) (n := 256) (m := 256) (Named.join (a := 51712) (n := 128) (m := 128) (.of names404) (.of names405)) (Named.join (a := 51968) (n := 128) (m := 128) (.of names406) (.of names407)))) (Named.join (a := 52224) (n := 512) (m := 512) (Named.join (a := 52224) (n := 256) (m := 256) (Named.join (a := 52224) (n := 128) (m := 128) (.of names408) (.of names409)) (Named.join (a := 52480) (n := 128) (m := 128) (.of names410) (.of names411))) (Named.join (a := 52736) (n := 256) (m := 256) (Named.join (a := 52736) (n := 128) (m := 128) (.of names412) (.of names413)) (Named.join (a := 52992) (n := 128) (m := 128) (.of names414) (.of names415)))))

theorem paidPart25 : Paid lanes rows 51200 2048 :=
  (Paid.join (a := 51200) (n := 1024) (m := 1024) (Paid.join (a := 51200) (n := 512) (m := 512) (Paid.join (a := 51200) (n := 256) (m := 256) (Paid.join (a := 51200) (n := 128) (m := 128) (.of pays400) (.of pays401)) (Paid.join (a := 51456) (n := 128) (m := 128) (.of pays402) (.of pays403))) (Paid.join (a := 51712) (n := 256) (m := 256) (Paid.join (a := 51712) (n := 128) (m := 128) (.of pays404) (.of pays405)) (Paid.join (a := 51968) (n := 128) (m := 128) (.of pays406) (.of pays407)))) (Paid.join (a := 52224) (n := 512) (m := 512) (Paid.join (a := 52224) (n := 256) (m := 256) (Paid.join (a := 52224) (n := 128) (m := 128) (.of pays408) (.of pays409)) (Paid.join (a := 52480) (n := 128) (m := 128) (.of pays410) (.of pays411))) (Paid.join (a := 52736) (n := 256) (m := 256) (Paid.join (a := 52736) (n := 128) (m := 128) (.of pays412) (.of pays413)) (Paid.join (a := 52992) (n := 128) (m := 128) (.of pays414) (.of pays415)))))

end Domino.Motif.Bind.BillTest.Store
