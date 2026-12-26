module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 30720 to 32767

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names240 : namesOk index cell rows 128 30720 = true := by decide +kernel
theorem pays240 : lanesOk lanes rows 128 30720 = true := by decide +kernel
theorem names241 : namesOk index cell rows 128 30848 = true := by decide +kernel
theorem pays241 : lanesOk lanes rows 128 30848 = true := by decide +kernel
theorem names242 : namesOk index cell rows 128 30976 = true := by decide +kernel
theorem pays242 : lanesOk lanes rows 128 30976 = true := by decide +kernel
theorem names243 : namesOk index cell rows 128 31104 = true := by decide +kernel
theorem pays243 : lanesOk lanes rows 128 31104 = true := by decide +kernel
theorem names244 : namesOk index cell rows 128 31232 = true := by decide +kernel
theorem pays244 : lanesOk lanes rows 128 31232 = true := by decide +kernel
theorem names245 : namesOk index cell rows 128 31360 = true := by decide +kernel
theorem pays245 : lanesOk lanes rows 128 31360 = true := by decide +kernel
theorem names246 : namesOk index cell rows 128 31488 = true := by decide +kernel
theorem pays246 : lanesOk lanes rows 128 31488 = true := by decide +kernel
theorem names247 : namesOk index cell rows 128 31616 = true := by decide +kernel
theorem pays247 : lanesOk lanes rows 128 31616 = true := by decide +kernel
theorem names248 : namesOk index cell rows 128 31744 = true := by decide +kernel
theorem pays248 : lanesOk lanes rows 128 31744 = true := by decide +kernel
theorem names249 : namesOk index cell rows 128 31872 = true := by decide +kernel
theorem pays249 : lanesOk lanes rows 128 31872 = true := by decide +kernel
theorem names250 : namesOk index cell rows 128 32000 = true := by decide +kernel
theorem pays250 : lanesOk lanes rows 128 32000 = true := by decide +kernel
theorem names251 : namesOk index cell rows 128 32128 = true := by decide +kernel
theorem pays251 : lanesOk lanes rows 128 32128 = true := by decide +kernel
theorem names252 : namesOk index cell rows 128 32256 = true := by decide +kernel
theorem pays252 : lanesOk lanes rows 128 32256 = true := by decide +kernel
theorem names253 : namesOk index cell rows 128 32384 = true := by decide +kernel
theorem pays253 : lanesOk lanes rows 128 32384 = true := by decide +kernel
theorem names254 : namesOk index cell rows 128 32512 = true := by decide +kernel
theorem pays254 : lanesOk lanes rows 128 32512 = true := by decide +kernel
theorem names255 : namesOk index cell rows 128 32640 = true := by decide +kernel
theorem pays255 : lanesOk lanes rows 128 32640 = true := by decide +kernel

theorem namedPart15 : Named index cell rows 30720 2048 :=
  (Named.join (a := 30720) (n := 1024) (m := 1024) (Named.join (a := 30720) (n := 512) (m := 512) (Named.join (a := 30720) (n := 256) (m := 256) (Named.join (a := 30720) (n := 128) (m := 128) (.of names240) (.of names241)) (Named.join (a := 30976) (n := 128) (m := 128) (.of names242) (.of names243))) (Named.join (a := 31232) (n := 256) (m := 256) (Named.join (a := 31232) (n := 128) (m := 128) (.of names244) (.of names245)) (Named.join (a := 31488) (n := 128) (m := 128) (.of names246) (.of names247)))) (Named.join (a := 31744) (n := 512) (m := 512) (Named.join (a := 31744) (n := 256) (m := 256) (Named.join (a := 31744) (n := 128) (m := 128) (.of names248) (.of names249)) (Named.join (a := 32000) (n := 128) (m := 128) (.of names250) (.of names251))) (Named.join (a := 32256) (n := 256) (m := 256) (Named.join (a := 32256) (n := 128) (m := 128) (.of names252) (.of names253)) (Named.join (a := 32512) (n := 128) (m := 128) (.of names254) (.of names255)))))

theorem paidPart15 : Paid lanes rows 30720 2048 :=
  (Paid.join (a := 30720) (n := 1024) (m := 1024) (Paid.join (a := 30720) (n := 512) (m := 512) (Paid.join (a := 30720) (n := 256) (m := 256) (Paid.join (a := 30720) (n := 128) (m := 128) (.of pays240) (.of pays241)) (Paid.join (a := 30976) (n := 128) (m := 128) (.of pays242) (.of pays243))) (Paid.join (a := 31232) (n := 256) (m := 256) (Paid.join (a := 31232) (n := 128) (m := 128) (.of pays244) (.of pays245)) (Paid.join (a := 31488) (n := 128) (m := 128) (.of pays246) (.of pays247)))) (Paid.join (a := 31744) (n := 512) (m := 512) (Paid.join (a := 31744) (n := 256) (m := 256) (Paid.join (a := 31744) (n := 128) (m := 128) (.of pays248) (.of pays249)) (Paid.join (a := 32000) (n := 128) (m := 128) (.of pays250) (.of pays251))) (Paid.join (a := 32256) (n := 256) (m := 256) (Paid.join (a := 32256) (n := 128) (m := 128) (.of pays252) (.of pays253)) (Paid.join (a := 32512) (n := 128) (m := 128) (.of pays254) (.of pays255)))))

end Domino.Motif.Bind.BillTest.Store
