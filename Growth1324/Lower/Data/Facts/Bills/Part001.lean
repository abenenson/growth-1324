module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 2048 to 4095

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names16 : namesOk index cell rows 128 2048 = true := by decide +kernel
theorem pays16 : lanesOk lanes rows 128 2048 = true := by decide +kernel
theorem names17 : namesOk index cell rows 128 2176 = true := by decide +kernel
theorem pays17 : lanesOk lanes rows 128 2176 = true := by decide +kernel
theorem names18 : namesOk index cell rows 128 2304 = true := by decide +kernel
theorem pays18 : lanesOk lanes rows 128 2304 = true := by decide +kernel
theorem names19 : namesOk index cell rows 128 2432 = true := by decide +kernel
theorem pays19 : lanesOk lanes rows 128 2432 = true := by decide +kernel
theorem names20 : namesOk index cell rows 128 2560 = true := by decide +kernel
theorem pays20 : lanesOk lanes rows 128 2560 = true := by decide +kernel
theorem names21 : namesOk index cell rows 128 2688 = true := by decide +kernel
theorem pays21 : lanesOk lanes rows 128 2688 = true := by decide +kernel
theorem names22 : namesOk index cell rows 128 2816 = true := by decide +kernel
theorem pays22 : lanesOk lanes rows 128 2816 = true := by decide +kernel
theorem names23 : namesOk index cell rows 128 2944 = true := by decide +kernel
theorem pays23 : lanesOk lanes rows 128 2944 = true := by decide +kernel
theorem names24 : namesOk index cell rows 128 3072 = true := by decide +kernel
theorem pays24 : lanesOk lanes rows 128 3072 = true := by decide +kernel
theorem names25 : namesOk index cell rows 128 3200 = true := by decide +kernel
theorem pays25 : lanesOk lanes rows 128 3200 = true := by decide +kernel
theorem names26 : namesOk index cell rows 128 3328 = true := by decide +kernel
theorem pays26 : lanesOk lanes rows 128 3328 = true := by decide +kernel
theorem names27 : namesOk index cell rows 128 3456 = true := by decide +kernel
theorem pays27 : lanesOk lanes rows 128 3456 = true := by decide +kernel
theorem names28 : namesOk index cell rows 128 3584 = true := by decide +kernel
theorem pays28 : lanesOk lanes rows 128 3584 = true := by decide +kernel
theorem names29 : namesOk index cell rows 128 3712 = true := by decide +kernel
theorem pays29 : lanesOk lanes rows 128 3712 = true := by decide +kernel
theorem names30 : namesOk index cell rows 128 3840 = true := by decide +kernel
theorem pays30 : lanesOk lanes rows 128 3840 = true := by decide +kernel
theorem names31 : namesOk index cell rows 128 3968 = true := by decide +kernel
theorem pays31 : lanesOk lanes rows 128 3968 = true := by decide +kernel

theorem namedPart1 : Named index cell rows 2048 2048 :=
  (Named.join (a := 2048) (n := 1024) (m := 1024) (Named.join (a := 2048) (n := 512) (m := 512) (Named.join (a := 2048) (n := 256) (m := 256) (Named.join (a := 2048) (n := 128) (m := 128) (.of names16) (.of names17)) (Named.join (a := 2304) (n := 128) (m := 128) (.of names18) (.of names19))) (Named.join (a := 2560) (n := 256) (m := 256) (Named.join (a := 2560) (n := 128) (m := 128) (.of names20) (.of names21)) (Named.join (a := 2816) (n := 128) (m := 128) (.of names22) (.of names23)))) (Named.join (a := 3072) (n := 512) (m := 512) (Named.join (a := 3072) (n := 256) (m := 256) (Named.join (a := 3072) (n := 128) (m := 128) (.of names24) (.of names25)) (Named.join (a := 3328) (n := 128) (m := 128) (.of names26) (.of names27))) (Named.join (a := 3584) (n := 256) (m := 256) (Named.join (a := 3584) (n := 128) (m := 128) (.of names28) (.of names29)) (Named.join (a := 3840) (n := 128) (m := 128) (.of names30) (.of names31)))))

theorem paidPart1 : Paid lanes rows 2048 2048 :=
  (Paid.join (a := 2048) (n := 1024) (m := 1024) (Paid.join (a := 2048) (n := 512) (m := 512) (Paid.join (a := 2048) (n := 256) (m := 256) (Paid.join (a := 2048) (n := 128) (m := 128) (.of pays16) (.of pays17)) (Paid.join (a := 2304) (n := 128) (m := 128) (.of pays18) (.of pays19))) (Paid.join (a := 2560) (n := 256) (m := 256) (Paid.join (a := 2560) (n := 128) (m := 128) (.of pays20) (.of pays21)) (Paid.join (a := 2816) (n := 128) (m := 128) (.of pays22) (.of pays23)))) (Paid.join (a := 3072) (n := 512) (m := 512) (Paid.join (a := 3072) (n := 256) (m := 256) (Paid.join (a := 3072) (n := 128) (m := 128) (.of pays24) (.of pays25)) (Paid.join (a := 3328) (n := 128) (m := 128) (.of pays26) (.of pays27))) (Paid.join (a := 3584) (n := 256) (m := 256) (Paid.join (a := 3584) (n := 128) (m := 128) (.of pays28) (.of pays29)) (Paid.join (a := 3840) (n := 128) (m := 128) (.of pays30) (.of pays31)))))

end Domino.Motif.Bind.BillTest.Store
