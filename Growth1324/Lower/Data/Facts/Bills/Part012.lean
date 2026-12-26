module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 24576 to 26623

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names192 : namesOk index cell rows 128 24576 = true := by decide +kernel
theorem pays192 : lanesOk lanes rows 128 24576 = true := by decide +kernel
theorem names193 : namesOk index cell rows 128 24704 = true := by decide +kernel
theorem pays193 : lanesOk lanes rows 128 24704 = true := by decide +kernel
theorem names194 : namesOk index cell rows 128 24832 = true := by decide +kernel
theorem pays194 : lanesOk lanes rows 128 24832 = true := by decide +kernel
theorem names195 : namesOk index cell rows 128 24960 = true := by decide +kernel
theorem pays195 : lanesOk lanes rows 128 24960 = true := by decide +kernel
theorem names196 : namesOk index cell rows 128 25088 = true := by decide +kernel
theorem pays196 : lanesOk lanes rows 128 25088 = true := by decide +kernel
theorem names197 : namesOk index cell rows 128 25216 = true := by decide +kernel
theorem pays197 : lanesOk lanes rows 128 25216 = true := by decide +kernel
theorem names198 : namesOk index cell rows 128 25344 = true := by decide +kernel
theorem pays198 : lanesOk lanes rows 128 25344 = true := by decide +kernel
theorem names199 : namesOk index cell rows 128 25472 = true := by decide +kernel
theorem pays199 : lanesOk lanes rows 128 25472 = true := by decide +kernel
theorem names200 : namesOk index cell rows 128 25600 = true := by decide +kernel
theorem pays200 : lanesOk lanes rows 128 25600 = true := by decide +kernel
theorem names201 : namesOk index cell rows 128 25728 = true := by decide +kernel
theorem pays201 : lanesOk lanes rows 128 25728 = true := by decide +kernel
theorem names202 : namesOk index cell rows 128 25856 = true := by decide +kernel
theorem pays202 : lanesOk lanes rows 128 25856 = true := by decide +kernel
theorem names203 : namesOk index cell rows 128 25984 = true := by decide +kernel
theorem pays203 : lanesOk lanes rows 128 25984 = true := by decide +kernel
theorem names204 : namesOk index cell rows 128 26112 = true := by decide +kernel
theorem pays204 : lanesOk lanes rows 128 26112 = true := by decide +kernel
theorem names205 : namesOk index cell rows 128 26240 = true := by decide +kernel
theorem pays205 : lanesOk lanes rows 128 26240 = true := by decide +kernel
theorem names206 : namesOk index cell rows 128 26368 = true := by decide +kernel
theorem pays206 : lanesOk lanes rows 128 26368 = true := by decide +kernel
theorem names207 : namesOk index cell rows 128 26496 = true := by decide +kernel
theorem pays207 : lanesOk lanes rows 128 26496 = true := by decide +kernel

theorem namedPart12 : Named index cell rows 24576 2048 :=
  (Named.join (a := 24576) (n := 1024) (m := 1024) (Named.join (a := 24576) (n := 512) (m := 512) (Named.join (a := 24576) (n := 256) (m := 256) (Named.join (a := 24576) (n := 128) (m := 128) (.of names192) (.of names193)) (Named.join (a := 24832) (n := 128) (m := 128) (.of names194) (.of names195))) (Named.join (a := 25088) (n := 256) (m := 256) (Named.join (a := 25088) (n := 128) (m := 128) (.of names196) (.of names197)) (Named.join (a := 25344) (n := 128) (m := 128) (.of names198) (.of names199)))) (Named.join (a := 25600) (n := 512) (m := 512) (Named.join (a := 25600) (n := 256) (m := 256) (Named.join (a := 25600) (n := 128) (m := 128) (.of names200) (.of names201)) (Named.join (a := 25856) (n := 128) (m := 128) (.of names202) (.of names203))) (Named.join (a := 26112) (n := 256) (m := 256) (Named.join (a := 26112) (n := 128) (m := 128) (.of names204) (.of names205)) (Named.join (a := 26368) (n := 128) (m := 128) (.of names206) (.of names207)))))

theorem paidPart12 : Paid lanes rows 24576 2048 :=
  (Paid.join (a := 24576) (n := 1024) (m := 1024) (Paid.join (a := 24576) (n := 512) (m := 512) (Paid.join (a := 24576) (n := 256) (m := 256) (Paid.join (a := 24576) (n := 128) (m := 128) (.of pays192) (.of pays193)) (Paid.join (a := 24832) (n := 128) (m := 128) (.of pays194) (.of pays195))) (Paid.join (a := 25088) (n := 256) (m := 256) (Paid.join (a := 25088) (n := 128) (m := 128) (.of pays196) (.of pays197)) (Paid.join (a := 25344) (n := 128) (m := 128) (.of pays198) (.of pays199)))) (Paid.join (a := 25600) (n := 512) (m := 512) (Paid.join (a := 25600) (n := 256) (m := 256) (Paid.join (a := 25600) (n := 128) (m := 128) (.of pays200) (.of pays201)) (Paid.join (a := 25856) (n := 128) (m := 128) (.of pays202) (.of pays203))) (Paid.join (a := 26112) (n := 256) (m := 256) (Paid.join (a := 26112) (n := 128) (m := 128) (.of pays204) (.of pays205)) (Paid.join (a := 26368) (n := 128) (m := 128) (.of pays206) (.of pays207)))))

end Domino.Motif.Bind.BillTest.Store
