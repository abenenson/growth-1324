module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 40960 to 43007

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names320 : namesOk index cell rows 128 40960 = true := by decide +kernel
theorem pays320 : lanesOk lanes rows 128 40960 = true := by decide +kernel
theorem names321 : namesOk index cell rows 128 41088 = true := by decide +kernel
theorem pays321 : lanesOk lanes rows 128 41088 = true := by decide +kernel
theorem names322 : namesOk index cell rows 128 41216 = true := by decide +kernel
theorem pays322 : lanesOk lanes rows 128 41216 = true := by decide +kernel
theorem names323 : namesOk index cell rows 128 41344 = true := by decide +kernel
theorem pays323 : lanesOk lanes rows 128 41344 = true := by decide +kernel
theorem names324 : namesOk index cell rows 128 41472 = true := by decide +kernel
theorem pays324 : lanesOk lanes rows 128 41472 = true := by decide +kernel
theorem names325 : namesOk index cell rows 128 41600 = true := by decide +kernel
theorem pays325 : lanesOk lanes rows 128 41600 = true := by decide +kernel
theorem names326 : namesOk index cell rows 128 41728 = true := by decide +kernel
theorem pays326 : lanesOk lanes rows 128 41728 = true := by decide +kernel
theorem names327 : namesOk index cell rows 128 41856 = true := by decide +kernel
theorem pays327 : lanesOk lanes rows 128 41856 = true := by decide +kernel
theorem names328 : namesOk index cell rows 128 41984 = true := by decide +kernel
theorem pays328 : lanesOk lanes rows 128 41984 = true := by decide +kernel
theorem names329 : namesOk index cell rows 128 42112 = true := by decide +kernel
theorem pays329 : lanesOk lanes rows 128 42112 = true := by decide +kernel
theorem names330 : namesOk index cell rows 128 42240 = true := by decide +kernel
theorem pays330 : lanesOk lanes rows 128 42240 = true := by decide +kernel
theorem names331 : namesOk index cell rows 128 42368 = true := by decide +kernel
theorem pays331 : lanesOk lanes rows 128 42368 = true := by decide +kernel
theorem names332 : namesOk index cell rows 128 42496 = true := by decide +kernel
theorem pays332 : lanesOk lanes rows 128 42496 = true := by decide +kernel
theorem names333 : namesOk index cell rows 128 42624 = true := by decide +kernel
theorem pays333 : lanesOk lanes rows 128 42624 = true := by decide +kernel
theorem names334 : namesOk index cell rows 128 42752 = true := by decide +kernel
theorem pays334 : lanesOk lanes rows 128 42752 = true := by decide +kernel
theorem names335 : namesOk index cell rows 128 42880 = true := by decide +kernel
theorem pays335 : lanesOk lanes rows 128 42880 = true := by decide +kernel

theorem namedPart20 : Named index cell rows 40960 2048 :=
  (Named.join (a := 40960) (n := 1024) (m := 1024) (Named.join (a := 40960) (n := 512) (m := 512) (Named.join (a := 40960) (n := 256) (m := 256) (Named.join (a := 40960) (n := 128) (m := 128) (.of names320) (.of names321)) (Named.join (a := 41216) (n := 128) (m := 128) (.of names322) (.of names323))) (Named.join (a := 41472) (n := 256) (m := 256) (Named.join (a := 41472) (n := 128) (m := 128) (.of names324) (.of names325)) (Named.join (a := 41728) (n := 128) (m := 128) (.of names326) (.of names327)))) (Named.join (a := 41984) (n := 512) (m := 512) (Named.join (a := 41984) (n := 256) (m := 256) (Named.join (a := 41984) (n := 128) (m := 128) (.of names328) (.of names329)) (Named.join (a := 42240) (n := 128) (m := 128) (.of names330) (.of names331))) (Named.join (a := 42496) (n := 256) (m := 256) (Named.join (a := 42496) (n := 128) (m := 128) (.of names332) (.of names333)) (Named.join (a := 42752) (n := 128) (m := 128) (.of names334) (.of names335)))))

theorem paidPart20 : Paid lanes rows 40960 2048 :=
  (Paid.join (a := 40960) (n := 1024) (m := 1024) (Paid.join (a := 40960) (n := 512) (m := 512) (Paid.join (a := 40960) (n := 256) (m := 256) (Paid.join (a := 40960) (n := 128) (m := 128) (.of pays320) (.of pays321)) (Paid.join (a := 41216) (n := 128) (m := 128) (.of pays322) (.of pays323))) (Paid.join (a := 41472) (n := 256) (m := 256) (Paid.join (a := 41472) (n := 128) (m := 128) (.of pays324) (.of pays325)) (Paid.join (a := 41728) (n := 128) (m := 128) (.of pays326) (.of pays327)))) (Paid.join (a := 41984) (n := 512) (m := 512) (Paid.join (a := 41984) (n := 256) (m := 256) (Paid.join (a := 41984) (n := 128) (m := 128) (.of pays328) (.of pays329)) (Paid.join (a := 42240) (n := 128) (m := 128) (.of pays330) (.of pays331))) (Paid.join (a := 42496) (n := 256) (m := 256) (Paid.join (a := 42496) (n := 128) (m := 128) (.of pays332) (.of pays333)) (Paid.join (a := 42752) (n := 128) (m := 128) (.of pays334) (.of pays335)))))

end Domino.Motif.Bind.BillTest.Store
