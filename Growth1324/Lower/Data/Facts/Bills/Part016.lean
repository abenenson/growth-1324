module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 32768 to 34815

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names256 : namesOk index cell rows 128 32768 = true := by decide +kernel
theorem pays256 : lanesOk lanes rows 128 32768 = true := by decide +kernel
theorem names257 : namesOk index cell rows 128 32896 = true := by decide +kernel
theorem pays257 : lanesOk lanes rows 128 32896 = true := by decide +kernel
theorem names258 : namesOk index cell rows 128 33024 = true := by decide +kernel
theorem pays258 : lanesOk lanes rows 128 33024 = true := by decide +kernel
theorem names259 : namesOk index cell rows 128 33152 = true := by decide +kernel
theorem pays259 : lanesOk lanes rows 128 33152 = true := by decide +kernel
theorem names260 : namesOk index cell rows 128 33280 = true := by decide +kernel
theorem pays260 : lanesOk lanes rows 128 33280 = true := by decide +kernel
theorem names261 : namesOk index cell rows 128 33408 = true := by decide +kernel
theorem pays261 : lanesOk lanes rows 128 33408 = true := by decide +kernel
theorem names262 : namesOk index cell rows 128 33536 = true := by decide +kernel
theorem pays262 : lanesOk lanes rows 128 33536 = true := by decide +kernel
theorem names263 : namesOk index cell rows 128 33664 = true := by decide +kernel
theorem pays263 : lanesOk lanes rows 128 33664 = true := by decide +kernel
theorem names264 : namesOk index cell rows 128 33792 = true := by decide +kernel
theorem pays264 : lanesOk lanes rows 128 33792 = true := by decide +kernel
theorem names265 : namesOk index cell rows 128 33920 = true := by decide +kernel
theorem pays265 : lanesOk lanes rows 128 33920 = true := by decide +kernel
theorem names266 : namesOk index cell rows 128 34048 = true := by decide +kernel
theorem pays266 : lanesOk lanes rows 128 34048 = true := by decide +kernel
theorem names267 : namesOk index cell rows 128 34176 = true := by decide +kernel
theorem pays267 : lanesOk lanes rows 128 34176 = true := by decide +kernel
theorem names268 : namesOk index cell rows 128 34304 = true := by decide +kernel
theorem pays268 : lanesOk lanes rows 128 34304 = true := by decide +kernel
theorem names269 : namesOk index cell rows 128 34432 = true := by decide +kernel
theorem pays269 : lanesOk lanes rows 128 34432 = true := by decide +kernel
theorem names270 : namesOk index cell rows 128 34560 = true := by decide +kernel
theorem pays270 : lanesOk lanes rows 128 34560 = true := by decide +kernel
theorem names271 : namesOk index cell rows 128 34688 = true := by decide +kernel
theorem pays271 : lanesOk lanes rows 128 34688 = true := by decide +kernel

theorem namedPart16 : Named index cell rows 32768 2048 :=
  (Named.join (a := 32768) (n := 1024) (m := 1024) (Named.join (a := 32768) (n := 512) (m := 512) (Named.join (a := 32768) (n := 256) (m := 256) (Named.join (a := 32768) (n := 128) (m := 128) (.of names256) (.of names257)) (Named.join (a := 33024) (n := 128) (m := 128) (.of names258) (.of names259))) (Named.join (a := 33280) (n := 256) (m := 256) (Named.join (a := 33280) (n := 128) (m := 128) (.of names260) (.of names261)) (Named.join (a := 33536) (n := 128) (m := 128) (.of names262) (.of names263)))) (Named.join (a := 33792) (n := 512) (m := 512) (Named.join (a := 33792) (n := 256) (m := 256) (Named.join (a := 33792) (n := 128) (m := 128) (.of names264) (.of names265)) (Named.join (a := 34048) (n := 128) (m := 128) (.of names266) (.of names267))) (Named.join (a := 34304) (n := 256) (m := 256) (Named.join (a := 34304) (n := 128) (m := 128) (.of names268) (.of names269)) (Named.join (a := 34560) (n := 128) (m := 128) (.of names270) (.of names271)))))

theorem paidPart16 : Paid lanes rows 32768 2048 :=
  (Paid.join (a := 32768) (n := 1024) (m := 1024) (Paid.join (a := 32768) (n := 512) (m := 512) (Paid.join (a := 32768) (n := 256) (m := 256) (Paid.join (a := 32768) (n := 128) (m := 128) (.of pays256) (.of pays257)) (Paid.join (a := 33024) (n := 128) (m := 128) (.of pays258) (.of pays259))) (Paid.join (a := 33280) (n := 256) (m := 256) (Paid.join (a := 33280) (n := 128) (m := 128) (.of pays260) (.of pays261)) (Paid.join (a := 33536) (n := 128) (m := 128) (.of pays262) (.of pays263)))) (Paid.join (a := 33792) (n := 512) (m := 512) (Paid.join (a := 33792) (n := 256) (m := 256) (Paid.join (a := 33792) (n := 128) (m := 128) (.of pays264) (.of pays265)) (Paid.join (a := 34048) (n := 128) (m := 128) (.of pays266) (.of pays267))) (Paid.join (a := 34304) (n := 256) (m := 256) (Paid.join (a := 34304) (n := 128) (m := 128) (.of pays268) (.of pays269)) (Paid.join (a := 34560) (n := 128) (m := 128) (.of pays270) (.of pays271)))))

end Domino.Motif.Bind.BillTest.Store
