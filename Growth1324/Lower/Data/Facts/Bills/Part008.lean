module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 16384 to 18431

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names128 : namesOk index cell rows 128 16384 = true := by decide +kernel
theorem pays128 : lanesOk lanes rows 128 16384 = true := by decide +kernel
theorem names129 : namesOk index cell rows 128 16512 = true := by decide +kernel
theorem pays129 : lanesOk lanes rows 128 16512 = true := by decide +kernel
theorem names130 : namesOk index cell rows 128 16640 = true := by decide +kernel
theorem pays130 : lanesOk lanes rows 128 16640 = true := by decide +kernel
theorem names131 : namesOk index cell rows 128 16768 = true := by decide +kernel
theorem pays131 : lanesOk lanes rows 128 16768 = true := by decide +kernel
theorem names132 : namesOk index cell rows 128 16896 = true := by decide +kernel
theorem pays132 : lanesOk lanes rows 128 16896 = true := by decide +kernel
theorem names133 : namesOk index cell rows 128 17024 = true := by decide +kernel
theorem pays133 : lanesOk lanes rows 128 17024 = true := by decide +kernel
theorem names134 : namesOk index cell rows 128 17152 = true := by decide +kernel
theorem pays134 : lanesOk lanes rows 128 17152 = true := by decide +kernel
theorem names135 : namesOk index cell rows 128 17280 = true := by decide +kernel
theorem pays135 : lanesOk lanes rows 128 17280 = true := by decide +kernel
theorem names136 : namesOk index cell rows 128 17408 = true := by decide +kernel
theorem pays136 : lanesOk lanes rows 128 17408 = true := by decide +kernel
theorem names137 : namesOk index cell rows 128 17536 = true := by decide +kernel
theorem pays137 : lanesOk lanes rows 128 17536 = true := by decide +kernel
theorem names138 : namesOk index cell rows 128 17664 = true := by decide +kernel
theorem pays138 : lanesOk lanes rows 128 17664 = true := by decide +kernel
theorem names139 : namesOk index cell rows 128 17792 = true := by decide +kernel
theorem pays139 : lanesOk lanes rows 128 17792 = true := by decide +kernel
theorem names140 : namesOk index cell rows 128 17920 = true := by decide +kernel
theorem pays140 : lanesOk lanes rows 128 17920 = true := by decide +kernel
theorem names141 : namesOk index cell rows 128 18048 = true := by decide +kernel
theorem pays141 : lanesOk lanes rows 128 18048 = true := by decide +kernel
theorem names142 : namesOk index cell rows 128 18176 = true := by decide +kernel
theorem pays142 : lanesOk lanes rows 128 18176 = true := by decide +kernel
theorem names143 : namesOk index cell rows 128 18304 = true := by decide +kernel
theorem pays143 : lanesOk lanes rows 128 18304 = true := by decide +kernel

theorem namedPart8 : Named index cell rows 16384 2048 :=
  (Named.join (a := 16384) (n := 1024) (m := 1024) (Named.join (a := 16384) (n := 512) (m := 512) (Named.join (a := 16384) (n := 256) (m := 256) (Named.join (a := 16384) (n := 128) (m := 128) (.of names128) (.of names129)) (Named.join (a := 16640) (n := 128) (m := 128) (.of names130) (.of names131))) (Named.join (a := 16896) (n := 256) (m := 256) (Named.join (a := 16896) (n := 128) (m := 128) (.of names132) (.of names133)) (Named.join (a := 17152) (n := 128) (m := 128) (.of names134) (.of names135)))) (Named.join (a := 17408) (n := 512) (m := 512) (Named.join (a := 17408) (n := 256) (m := 256) (Named.join (a := 17408) (n := 128) (m := 128) (.of names136) (.of names137)) (Named.join (a := 17664) (n := 128) (m := 128) (.of names138) (.of names139))) (Named.join (a := 17920) (n := 256) (m := 256) (Named.join (a := 17920) (n := 128) (m := 128) (.of names140) (.of names141)) (Named.join (a := 18176) (n := 128) (m := 128) (.of names142) (.of names143)))))

theorem paidPart8 : Paid lanes rows 16384 2048 :=
  (Paid.join (a := 16384) (n := 1024) (m := 1024) (Paid.join (a := 16384) (n := 512) (m := 512) (Paid.join (a := 16384) (n := 256) (m := 256) (Paid.join (a := 16384) (n := 128) (m := 128) (.of pays128) (.of pays129)) (Paid.join (a := 16640) (n := 128) (m := 128) (.of pays130) (.of pays131))) (Paid.join (a := 16896) (n := 256) (m := 256) (Paid.join (a := 16896) (n := 128) (m := 128) (.of pays132) (.of pays133)) (Paid.join (a := 17152) (n := 128) (m := 128) (.of pays134) (.of pays135)))) (Paid.join (a := 17408) (n := 512) (m := 512) (Paid.join (a := 17408) (n := 256) (m := 256) (Paid.join (a := 17408) (n := 128) (m := 128) (.of pays136) (.of pays137)) (Paid.join (a := 17664) (n := 128) (m := 128) (.of pays138) (.of pays139))) (Paid.join (a := 17920) (n := 256) (m := 256) (Paid.join (a := 17920) (n := 128) (m := 128) (.of pays140) (.of pays141)) (Paid.join (a := 18176) (n := 128) (m := 128) (.of pays142) (.of pays143)))))

end Domino.Motif.Bind.BillTest.Store
