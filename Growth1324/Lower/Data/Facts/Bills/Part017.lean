module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 34816 to 36863

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names272 : namesOk index cell rows 128 34816 = true := by decide +kernel
theorem pays272 : lanesOk lanes rows 128 34816 = true := by decide +kernel
theorem names273 : namesOk index cell rows 128 34944 = true := by decide +kernel
theorem pays273 : lanesOk lanes rows 128 34944 = true := by decide +kernel
theorem names274 : namesOk index cell rows 128 35072 = true := by decide +kernel
theorem pays274 : lanesOk lanes rows 128 35072 = true := by decide +kernel
theorem names275 : namesOk index cell rows 128 35200 = true := by decide +kernel
theorem pays275 : lanesOk lanes rows 128 35200 = true := by decide +kernel
theorem names276 : namesOk index cell rows 128 35328 = true := by decide +kernel
theorem pays276 : lanesOk lanes rows 128 35328 = true := by decide +kernel
theorem names277 : namesOk index cell rows 128 35456 = true := by decide +kernel
theorem pays277 : lanesOk lanes rows 128 35456 = true := by decide +kernel
theorem names278 : namesOk index cell rows 128 35584 = true := by decide +kernel
theorem pays278 : lanesOk lanes rows 128 35584 = true := by decide +kernel
theorem names279 : namesOk index cell rows 128 35712 = true := by decide +kernel
theorem pays279 : lanesOk lanes rows 128 35712 = true := by decide +kernel
theorem names280 : namesOk index cell rows 128 35840 = true := by decide +kernel
theorem pays280 : lanesOk lanes rows 128 35840 = true := by decide +kernel
theorem names281 : namesOk index cell rows 128 35968 = true := by decide +kernel
theorem pays281 : lanesOk lanes rows 128 35968 = true := by decide +kernel
theorem names282 : namesOk index cell rows 128 36096 = true := by decide +kernel
theorem pays282 : lanesOk lanes rows 128 36096 = true := by decide +kernel
theorem names283 : namesOk index cell rows 128 36224 = true := by decide +kernel
theorem pays283 : lanesOk lanes rows 128 36224 = true := by decide +kernel
theorem names284 : namesOk index cell rows 128 36352 = true := by decide +kernel
theorem pays284 : lanesOk lanes rows 128 36352 = true := by decide +kernel
theorem names285 : namesOk index cell rows 128 36480 = true := by decide +kernel
theorem pays285 : lanesOk lanes rows 128 36480 = true := by decide +kernel
theorem names286 : namesOk index cell rows 128 36608 = true := by decide +kernel
theorem pays286 : lanesOk lanes rows 128 36608 = true := by decide +kernel
theorem names287 : namesOk index cell rows 128 36736 = true := by decide +kernel
theorem pays287 : lanesOk lanes rows 128 36736 = true := by decide +kernel

theorem namedPart17 : Named index cell rows 34816 2048 :=
  (Named.join (a := 34816) (n := 1024) (m := 1024) (Named.join (a := 34816) (n := 512) (m := 512) (Named.join (a := 34816) (n := 256) (m := 256) (Named.join (a := 34816) (n := 128) (m := 128) (.of names272) (.of names273)) (Named.join (a := 35072) (n := 128) (m := 128) (.of names274) (.of names275))) (Named.join (a := 35328) (n := 256) (m := 256) (Named.join (a := 35328) (n := 128) (m := 128) (.of names276) (.of names277)) (Named.join (a := 35584) (n := 128) (m := 128) (.of names278) (.of names279)))) (Named.join (a := 35840) (n := 512) (m := 512) (Named.join (a := 35840) (n := 256) (m := 256) (Named.join (a := 35840) (n := 128) (m := 128) (.of names280) (.of names281)) (Named.join (a := 36096) (n := 128) (m := 128) (.of names282) (.of names283))) (Named.join (a := 36352) (n := 256) (m := 256) (Named.join (a := 36352) (n := 128) (m := 128) (.of names284) (.of names285)) (Named.join (a := 36608) (n := 128) (m := 128) (.of names286) (.of names287)))))

theorem paidPart17 : Paid lanes rows 34816 2048 :=
  (Paid.join (a := 34816) (n := 1024) (m := 1024) (Paid.join (a := 34816) (n := 512) (m := 512) (Paid.join (a := 34816) (n := 256) (m := 256) (Paid.join (a := 34816) (n := 128) (m := 128) (.of pays272) (.of pays273)) (Paid.join (a := 35072) (n := 128) (m := 128) (.of pays274) (.of pays275))) (Paid.join (a := 35328) (n := 256) (m := 256) (Paid.join (a := 35328) (n := 128) (m := 128) (.of pays276) (.of pays277)) (Paid.join (a := 35584) (n := 128) (m := 128) (.of pays278) (.of pays279)))) (Paid.join (a := 35840) (n := 512) (m := 512) (Paid.join (a := 35840) (n := 256) (m := 256) (Paid.join (a := 35840) (n := 128) (m := 128) (.of pays280) (.of pays281)) (Paid.join (a := 36096) (n := 128) (m := 128) (.of pays282) (.of pays283))) (Paid.join (a := 36352) (n := 256) (m := 256) (Paid.join (a := 36352) (n := 128) (m := 128) (.of pays284) (.of pays285)) (Paid.join (a := 36608) (n := 128) (m := 128) (.of pays286) (.of pays287)))))

end Domino.Motif.Bind.BillTest.Store
