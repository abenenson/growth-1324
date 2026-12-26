module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 55296 to 57343

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names432 : namesOk index cell rows 128 55296 = true := by decide +kernel
theorem pays432 : lanesOk lanes rows 128 55296 = true := by decide +kernel
theorem names433 : namesOk index cell rows 128 55424 = true := by decide +kernel
theorem pays433 : lanesOk lanes rows 128 55424 = true := by decide +kernel
theorem names434 : namesOk index cell rows 128 55552 = true := by decide +kernel
theorem pays434 : lanesOk lanes rows 128 55552 = true := by decide +kernel
theorem names435 : namesOk index cell rows 128 55680 = true := by decide +kernel
theorem pays435 : lanesOk lanes rows 128 55680 = true := by decide +kernel
theorem names436 : namesOk index cell rows 128 55808 = true := by decide +kernel
theorem pays436 : lanesOk lanes rows 128 55808 = true := by decide +kernel
theorem names437 : namesOk index cell rows 128 55936 = true := by decide +kernel
theorem pays437 : lanesOk lanes rows 128 55936 = true := by decide +kernel
theorem names438 : namesOk index cell rows 128 56064 = true := by decide +kernel
theorem pays438 : lanesOk lanes rows 128 56064 = true := by decide +kernel
theorem names439 : namesOk index cell rows 128 56192 = true := by decide +kernel
theorem pays439 : lanesOk lanes rows 128 56192 = true := by decide +kernel
theorem names440 : namesOk index cell rows 128 56320 = true := by decide +kernel
theorem pays440 : lanesOk lanes rows 128 56320 = true := by decide +kernel
theorem names441 : namesOk index cell rows 128 56448 = true := by decide +kernel
theorem pays441 : lanesOk lanes rows 128 56448 = true := by decide +kernel
theorem names442 : namesOk index cell rows 128 56576 = true := by decide +kernel
theorem pays442 : lanesOk lanes rows 128 56576 = true := by decide +kernel
theorem names443 : namesOk index cell rows 128 56704 = true := by decide +kernel
theorem pays443 : lanesOk lanes rows 128 56704 = true := by decide +kernel
theorem names444 : namesOk index cell rows 128 56832 = true := by decide +kernel
theorem pays444 : lanesOk lanes rows 128 56832 = true := by decide +kernel
theorem names445 : namesOk index cell rows 128 56960 = true := by decide +kernel
theorem pays445 : lanesOk lanes rows 128 56960 = true := by decide +kernel
theorem names446 : namesOk index cell rows 128 57088 = true := by decide +kernel
theorem pays446 : lanesOk lanes rows 128 57088 = true := by decide +kernel
theorem names447 : namesOk index cell rows 128 57216 = true := by decide +kernel
theorem pays447 : lanesOk lanes rows 128 57216 = true := by decide +kernel

theorem namedPart27 : Named index cell rows 55296 2048 :=
  (Named.join (a := 55296) (n := 1024) (m := 1024) (Named.join (a := 55296) (n := 512) (m := 512) (Named.join (a := 55296) (n := 256) (m := 256) (Named.join (a := 55296) (n := 128) (m := 128) (.of names432) (.of names433)) (Named.join (a := 55552) (n := 128) (m := 128) (.of names434) (.of names435))) (Named.join (a := 55808) (n := 256) (m := 256) (Named.join (a := 55808) (n := 128) (m := 128) (.of names436) (.of names437)) (Named.join (a := 56064) (n := 128) (m := 128) (.of names438) (.of names439)))) (Named.join (a := 56320) (n := 512) (m := 512) (Named.join (a := 56320) (n := 256) (m := 256) (Named.join (a := 56320) (n := 128) (m := 128) (.of names440) (.of names441)) (Named.join (a := 56576) (n := 128) (m := 128) (.of names442) (.of names443))) (Named.join (a := 56832) (n := 256) (m := 256) (Named.join (a := 56832) (n := 128) (m := 128) (.of names444) (.of names445)) (Named.join (a := 57088) (n := 128) (m := 128) (.of names446) (.of names447)))))

theorem paidPart27 : Paid lanes rows 55296 2048 :=
  (Paid.join (a := 55296) (n := 1024) (m := 1024) (Paid.join (a := 55296) (n := 512) (m := 512) (Paid.join (a := 55296) (n := 256) (m := 256) (Paid.join (a := 55296) (n := 128) (m := 128) (.of pays432) (.of pays433)) (Paid.join (a := 55552) (n := 128) (m := 128) (.of pays434) (.of pays435))) (Paid.join (a := 55808) (n := 256) (m := 256) (Paid.join (a := 55808) (n := 128) (m := 128) (.of pays436) (.of pays437)) (Paid.join (a := 56064) (n := 128) (m := 128) (.of pays438) (.of pays439)))) (Paid.join (a := 56320) (n := 512) (m := 512) (Paid.join (a := 56320) (n := 256) (m := 256) (Paid.join (a := 56320) (n := 128) (m := 128) (.of pays440) (.of pays441)) (Paid.join (a := 56576) (n := 128) (m := 128) (.of pays442) (.of pays443))) (Paid.join (a := 56832) (n := 256) (m := 256) (Paid.join (a := 56832) (n := 128) (m := 128) (.of pays444) (.of pays445)) (Paid.join (a := 57088) (n := 128) (m := 128) (.of pays446) (.of pays447)))))

end Domino.Motif.Bind.BillTest.Store
