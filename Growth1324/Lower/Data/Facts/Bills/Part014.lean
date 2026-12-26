module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 28672 to 30719

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names224 : namesOk index cell rows 128 28672 = true := by decide +kernel
theorem pays224 : lanesOk lanes rows 128 28672 = true := by decide +kernel
theorem names225 : namesOk index cell rows 128 28800 = true := by decide +kernel
theorem pays225 : lanesOk lanes rows 128 28800 = true := by decide +kernel
theorem names226 : namesOk index cell rows 128 28928 = true := by decide +kernel
theorem pays226 : lanesOk lanes rows 128 28928 = true := by decide +kernel
theorem names227 : namesOk index cell rows 128 29056 = true := by decide +kernel
theorem pays227 : lanesOk lanes rows 128 29056 = true := by decide +kernel
theorem names228 : namesOk index cell rows 128 29184 = true := by decide +kernel
theorem pays228 : lanesOk lanes rows 128 29184 = true := by decide +kernel
theorem names229 : namesOk index cell rows 128 29312 = true := by decide +kernel
theorem pays229 : lanesOk lanes rows 128 29312 = true := by decide +kernel
theorem names230 : namesOk index cell rows 128 29440 = true := by decide +kernel
theorem pays230 : lanesOk lanes rows 128 29440 = true := by decide +kernel
theorem names231 : namesOk index cell rows 128 29568 = true := by decide +kernel
theorem pays231 : lanesOk lanes rows 128 29568 = true := by decide +kernel
theorem names232 : namesOk index cell rows 128 29696 = true := by decide +kernel
theorem pays232 : lanesOk lanes rows 128 29696 = true := by decide +kernel
theorem names233 : namesOk index cell rows 128 29824 = true := by decide +kernel
theorem pays233 : lanesOk lanes rows 128 29824 = true := by decide +kernel
theorem names234 : namesOk index cell rows 128 29952 = true := by decide +kernel
theorem pays234 : lanesOk lanes rows 128 29952 = true := by decide +kernel
theorem names235 : namesOk index cell rows 128 30080 = true := by decide +kernel
theorem pays235 : lanesOk lanes rows 128 30080 = true := by decide +kernel
theorem names236 : namesOk index cell rows 128 30208 = true := by decide +kernel
theorem pays236 : lanesOk lanes rows 128 30208 = true := by decide +kernel
theorem names237 : namesOk index cell rows 128 30336 = true := by decide +kernel
theorem pays237 : lanesOk lanes rows 128 30336 = true := by decide +kernel
theorem names238 : namesOk index cell rows 128 30464 = true := by decide +kernel
theorem pays238 : lanesOk lanes rows 128 30464 = true := by decide +kernel
theorem names239 : namesOk index cell rows 128 30592 = true := by decide +kernel
theorem pays239 : lanesOk lanes rows 128 30592 = true := by decide +kernel

theorem namedPart14 : Named index cell rows 28672 2048 :=
  (Named.join (a := 28672) (n := 1024) (m := 1024) (Named.join (a := 28672) (n := 512) (m := 512) (Named.join (a := 28672) (n := 256) (m := 256) (Named.join (a := 28672) (n := 128) (m := 128) (.of names224) (.of names225)) (Named.join (a := 28928) (n := 128) (m := 128) (.of names226) (.of names227))) (Named.join (a := 29184) (n := 256) (m := 256) (Named.join (a := 29184) (n := 128) (m := 128) (.of names228) (.of names229)) (Named.join (a := 29440) (n := 128) (m := 128) (.of names230) (.of names231)))) (Named.join (a := 29696) (n := 512) (m := 512) (Named.join (a := 29696) (n := 256) (m := 256) (Named.join (a := 29696) (n := 128) (m := 128) (.of names232) (.of names233)) (Named.join (a := 29952) (n := 128) (m := 128) (.of names234) (.of names235))) (Named.join (a := 30208) (n := 256) (m := 256) (Named.join (a := 30208) (n := 128) (m := 128) (.of names236) (.of names237)) (Named.join (a := 30464) (n := 128) (m := 128) (.of names238) (.of names239)))))

theorem paidPart14 : Paid lanes rows 28672 2048 :=
  (Paid.join (a := 28672) (n := 1024) (m := 1024) (Paid.join (a := 28672) (n := 512) (m := 512) (Paid.join (a := 28672) (n := 256) (m := 256) (Paid.join (a := 28672) (n := 128) (m := 128) (.of pays224) (.of pays225)) (Paid.join (a := 28928) (n := 128) (m := 128) (.of pays226) (.of pays227))) (Paid.join (a := 29184) (n := 256) (m := 256) (Paid.join (a := 29184) (n := 128) (m := 128) (.of pays228) (.of pays229)) (Paid.join (a := 29440) (n := 128) (m := 128) (.of pays230) (.of pays231)))) (Paid.join (a := 29696) (n := 512) (m := 512) (Paid.join (a := 29696) (n := 256) (m := 256) (Paid.join (a := 29696) (n := 128) (m := 128) (.of pays232) (.of pays233)) (Paid.join (a := 29952) (n := 128) (m := 128) (.of pays234) (.of pays235))) (Paid.join (a := 30208) (n := 256) (m := 256) (Paid.join (a := 30208) (n := 128) (m := 128) (.of pays236) (.of pays237)) (Paid.join (a := 30464) (n := 128) (m := 128) (.of pays238) (.of pays239)))))

end Domino.Motif.Bind.BillTest.Store
