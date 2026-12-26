module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 57344 to 59391

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names448 : namesOk index cell rows 128 57344 = true := by decide +kernel
theorem pays448 : lanesOk lanes rows 128 57344 = true := by decide +kernel
theorem names449 : namesOk index cell rows 128 57472 = true := by decide +kernel
theorem pays449 : lanesOk lanes rows 128 57472 = true := by decide +kernel
theorem names450 : namesOk index cell rows 128 57600 = true := by decide +kernel
theorem pays450 : lanesOk lanes rows 128 57600 = true := by decide +kernel
theorem names451 : namesOk index cell rows 128 57728 = true := by decide +kernel
theorem pays451 : lanesOk lanes rows 128 57728 = true := by decide +kernel
theorem names452 : namesOk index cell rows 128 57856 = true := by decide +kernel
theorem pays452 : lanesOk lanes rows 128 57856 = true := by decide +kernel
theorem names453 : namesOk index cell rows 128 57984 = true := by decide +kernel
theorem pays453 : lanesOk lanes rows 128 57984 = true := by decide +kernel
theorem names454 : namesOk index cell rows 128 58112 = true := by decide +kernel
theorem pays454 : lanesOk lanes rows 128 58112 = true := by decide +kernel
theorem names455 : namesOk index cell rows 128 58240 = true := by decide +kernel
theorem pays455 : lanesOk lanes rows 128 58240 = true := by decide +kernel
theorem names456 : namesOk index cell rows 128 58368 = true := by decide +kernel
theorem pays456 : lanesOk lanes rows 128 58368 = true := by decide +kernel
theorem names457 : namesOk index cell rows 128 58496 = true := by decide +kernel
theorem pays457 : lanesOk lanes rows 128 58496 = true := by decide +kernel
theorem names458 : namesOk index cell rows 128 58624 = true := by decide +kernel
theorem pays458 : lanesOk lanes rows 128 58624 = true := by decide +kernel
theorem names459 : namesOk index cell rows 128 58752 = true := by decide +kernel
theorem pays459 : lanesOk lanes rows 128 58752 = true := by decide +kernel
theorem names460 : namesOk index cell rows 128 58880 = true := by decide +kernel
theorem pays460 : lanesOk lanes rows 128 58880 = true := by decide +kernel
theorem names461 : namesOk index cell rows 128 59008 = true := by decide +kernel
theorem pays461 : lanesOk lanes rows 128 59008 = true := by decide +kernel
theorem names462 : namesOk index cell rows 128 59136 = true := by decide +kernel
theorem pays462 : lanesOk lanes rows 128 59136 = true := by decide +kernel
theorem names463 : namesOk index cell rows 128 59264 = true := by decide +kernel
theorem pays463 : lanesOk lanes rows 128 59264 = true := by decide +kernel

theorem namedPart28 : Named index cell rows 57344 2048 :=
  (Named.join (a := 57344) (n := 1024) (m := 1024) (Named.join (a := 57344) (n := 512) (m := 512) (Named.join (a := 57344) (n := 256) (m := 256) (Named.join (a := 57344) (n := 128) (m := 128) (.of names448) (.of names449)) (Named.join (a := 57600) (n := 128) (m := 128) (.of names450) (.of names451))) (Named.join (a := 57856) (n := 256) (m := 256) (Named.join (a := 57856) (n := 128) (m := 128) (.of names452) (.of names453)) (Named.join (a := 58112) (n := 128) (m := 128) (.of names454) (.of names455)))) (Named.join (a := 58368) (n := 512) (m := 512) (Named.join (a := 58368) (n := 256) (m := 256) (Named.join (a := 58368) (n := 128) (m := 128) (.of names456) (.of names457)) (Named.join (a := 58624) (n := 128) (m := 128) (.of names458) (.of names459))) (Named.join (a := 58880) (n := 256) (m := 256) (Named.join (a := 58880) (n := 128) (m := 128) (.of names460) (.of names461)) (Named.join (a := 59136) (n := 128) (m := 128) (.of names462) (.of names463)))))

theorem paidPart28 : Paid lanes rows 57344 2048 :=
  (Paid.join (a := 57344) (n := 1024) (m := 1024) (Paid.join (a := 57344) (n := 512) (m := 512) (Paid.join (a := 57344) (n := 256) (m := 256) (Paid.join (a := 57344) (n := 128) (m := 128) (.of pays448) (.of pays449)) (Paid.join (a := 57600) (n := 128) (m := 128) (.of pays450) (.of pays451))) (Paid.join (a := 57856) (n := 256) (m := 256) (Paid.join (a := 57856) (n := 128) (m := 128) (.of pays452) (.of pays453)) (Paid.join (a := 58112) (n := 128) (m := 128) (.of pays454) (.of pays455)))) (Paid.join (a := 58368) (n := 512) (m := 512) (Paid.join (a := 58368) (n := 256) (m := 256) (Paid.join (a := 58368) (n := 128) (m := 128) (.of pays456) (.of pays457)) (Paid.join (a := 58624) (n := 128) (m := 128) (.of pays458) (.of pays459))) (Paid.join (a := 58880) (n := 256) (m := 256) (Paid.join (a := 58880) (n := 128) (m := 128) (.of pays460) (.of pays461)) (Paid.join (a := 59136) (n := 128) (m := 128) (.of pays462) (.of pays463)))))

end Domino.Motif.Bind.BillTest.Store
