module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 20480 to 22527

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names160 : namesOk index cell rows 128 20480 = true := by decide +kernel
theorem pays160 : lanesOk lanes rows 128 20480 = true := by decide +kernel
theorem names161 : namesOk index cell rows 128 20608 = true := by decide +kernel
theorem pays161 : lanesOk lanes rows 128 20608 = true := by decide +kernel
theorem names162 : namesOk index cell rows 128 20736 = true := by decide +kernel
theorem pays162 : lanesOk lanes rows 128 20736 = true := by decide +kernel
theorem names163 : namesOk index cell rows 128 20864 = true := by decide +kernel
theorem pays163 : lanesOk lanes rows 128 20864 = true := by decide +kernel
theorem names164 : namesOk index cell rows 128 20992 = true := by decide +kernel
theorem pays164 : lanesOk lanes rows 128 20992 = true := by decide +kernel
theorem names165 : namesOk index cell rows 128 21120 = true := by decide +kernel
theorem pays165 : lanesOk lanes rows 128 21120 = true := by decide +kernel
theorem names166 : namesOk index cell rows 128 21248 = true := by decide +kernel
theorem pays166 : lanesOk lanes rows 128 21248 = true := by decide +kernel
theorem names167 : namesOk index cell rows 128 21376 = true := by decide +kernel
theorem pays167 : lanesOk lanes rows 128 21376 = true := by decide +kernel
theorem names168 : namesOk index cell rows 128 21504 = true := by decide +kernel
theorem pays168 : lanesOk lanes rows 128 21504 = true := by decide +kernel
theorem names169 : namesOk index cell rows 128 21632 = true := by decide +kernel
theorem pays169 : lanesOk lanes rows 128 21632 = true := by decide +kernel
theorem names170 : namesOk index cell rows 128 21760 = true := by decide +kernel
theorem pays170 : lanesOk lanes rows 128 21760 = true := by decide +kernel
theorem names171 : namesOk index cell rows 128 21888 = true := by decide +kernel
theorem pays171 : lanesOk lanes rows 128 21888 = true := by decide +kernel
theorem names172 : namesOk index cell rows 128 22016 = true := by decide +kernel
theorem pays172 : lanesOk lanes rows 128 22016 = true := by decide +kernel
theorem names173 : namesOk index cell rows 128 22144 = true := by decide +kernel
theorem pays173 : lanesOk lanes rows 128 22144 = true := by decide +kernel
theorem names174 : namesOk index cell rows 128 22272 = true := by decide +kernel
theorem pays174 : lanesOk lanes rows 128 22272 = true := by decide +kernel
theorem names175 : namesOk index cell rows 128 22400 = true := by decide +kernel
theorem pays175 : lanesOk lanes rows 128 22400 = true := by decide +kernel

theorem namedPart10 : Named index cell rows 20480 2048 :=
  (Named.join (a := 20480) (n := 1024) (m := 1024) (Named.join (a := 20480) (n := 512) (m := 512) (Named.join (a := 20480) (n := 256) (m := 256) (Named.join (a := 20480) (n := 128) (m := 128) (.of names160) (.of names161)) (Named.join (a := 20736) (n := 128) (m := 128) (.of names162) (.of names163))) (Named.join (a := 20992) (n := 256) (m := 256) (Named.join (a := 20992) (n := 128) (m := 128) (.of names164) (.of names165)) (Named.join (a := 21248) (n := 128) (m := 128) (.of names166) (.of names167)))) (Named.join (a := 21504) (n := 512) (m := 512) (Named.join (a := 21504) (n := 256) (m := 256) (Named.join (a := 21504) (n := 128) (m := 128) (.of names168) (.of names169)) (Named.join (a := 21760) (n := 128) (m := 128) (.of names170) (.of names171))) (Named.join (a := 22016) (n := 256) (m := 256) (Named.join (a := 22016) (n := 128) (m := 128) (.of names172) (.of names173)) (Named.join (a := 22272) (n := 128) (m := 128) (.of names174) (.of names175)))))

theorem paidPart10 : Paid lanes rows 20480 2048 :=
  (Paid.join (a := 20480) (n := 1024) (m := 1024) (Paid.join (a := 20480) (n := 512) (m := 512) (Paid.join (a := 20480) (n := 256) (m := 256) (Paid.join (a := 20480) (n := 128) (m := 128) (.of pays160) (.of pays161)) (Paid.join (a := 20736) (n := 128) (m := 128) (.of pays162) (.of pays163))) (Paid.join (a := 20992) (n := 256) (m := 256) (Paid.join (a := 20992) (n := 128) (m := 128) (.of pays164) (.of pays165)) (Paid.join (a := 21248) (n := 128) (m := 128) (.of pays166) (.of pays167)))) (Paid.join (a := 21504) (n := 512) (m := 512) (Paid.join (a := 21504) (n := 256) (m := 256) (Paid.join (a := 21504) (n := 128) (m := 128) (.of pays168) (.of pays169)) (Paid.join (a := 21760) (n := 128) (m := 128) (.of pays170) (.of pays171))) (Paid.join (a := 22016) (n := 256) (m := 256) (Paid.join (a := 22016) (n := 128) (m := 128) (.of pays172) (.of pays173)) (Paid.join (a := 22272) (n := 128) (m := 128) (.of pays174) (.of pays175)))))

end Domino.Motif.Bind.BillTest.Store
