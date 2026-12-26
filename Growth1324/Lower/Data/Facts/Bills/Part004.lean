module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 8192 to 10239

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names64 : namesOk index cell rows 128 8192 = true := by decide +kernel
theorem pays64 : lanesOk lanes rows 128 8192 = true := by decide +kernel
theorem names65 : namesOk index cell rows 128 8320 = true := by decide +kernel
theorem pays65 : lanesOk lanes rows 128 8320 = true := by decide +kernel
theorem names66 : namesOk index cell rows 128 8448 = true := by decide +kernel
theorem pays66 : lanesOk lanes rows 128 8448 = true := by decide +kernel
theorem names67 : namesOk index cell rows 128 8576 = true := by decide +kernel
theorem pays67 : lanesOk lanes rows 128 8576 = true := by decide +kernel
theorem names68 : namesOk index cell rows 128 8704 = true := by decide +kernel
theorem pays68 : lanesOk lanes rows 128 8704 = true := by decide +kernel
theorem names69 : namesOk index cell rows 128 8832 = true := by decide +kernel
theorem pays69 : lanesOk lanes rows 128 8832 = true := by decide +kernel
theorem names70 : namesOk index cell rows 128 8960 = true := by decide +kernel
theorem pays70 : lanesOk lanes rows 128 8960 = true := by decide +kernel
theorem names71 : namesOk index cell rows 128 9088 = true := by decide +kernel
theorem pays71 : lanesOk lanes rows 128 9088 = true := by decide +kernel
theorem names72 : namesOk index cell rows 128 9216 = true := by decide +kernel
theorem pays72 : lanesOk lanes rows 128 9216 = true := by decide +kernel
theorem names73 : namesOk index cell rows 128 9344 = true := by decide +kernel
theorem pays73 : lanesOk lanes rows 128 9344 = true := by decide +kernel
theorem names74 : namesOk index cell rows 128 9472 = true := by decide +kernel
theorem pays74 : lanesOk lanes rows 128 9472 = true := by decide +kernel
theorem names75 : namesOk index cell rows 128 9600 = true := by decide +kernel
theorem pays75 : lanesOk lanes rows 128 9600 = true := by decide +kernel
theorem names76 : namesOk index cell rows 128 9728 = true := by decide +kernel
theorem pays76 : lanesOk lanes rows 128 9728 = true := by decide +kernel
theorem names77 : namesOk index cell rows 128 9856 = true := by decide +kernel
theorem pays77 : lanesOk lanes rows 128 9856 = true := by decide +kernel
theorem names78 : namesOk index cell rows 128 9984 = true := by decide +kernel
theorem pays78 : lanesOk lanes rows 128 9984 = true := by decide +kernel
theorem names79 : namesOk index cell rows 128 10112 = true := by decide +kernel
theorem pays79 : lanesOk lanes rows 128 10112 = true := by decide +kernel

theorem namedPart4 : Named index cell rows 8192 2048 :=
  (Named.join (a := 8192) (n := 1024) (m := 1024) (Named.join (a := 8192) (n := 512) (m := 512) (Named.join (a := 8192) (n := 256) (m := 256) (Named.join (a := 8192) (n := 128) (m := 128) (.of names64) (.of names65)) (Named.join (a := 8448) (n := 128) (m := 128) (.of names66) (.of names67))) (Named.join (a := 8704) (n := 256) (m := 256) (Named.join (a := 8704) (n := 128) (m := 128) (.of names68) (.of names69)) (Named.join (a := 8960) (n := 128) (m := 128) (.of names70) (.of names71)))) (Named.join (a := 9216) (n := 512) (m := 512) (Named.join (a := 9216) (n := 256) (m := 256) (Named.join (a := 9216) (n := 128) (m := 128) (.of names72) (.of names73)) (Named.join (a := 9472) (n := 128) (m := 128) (.of names74) (.of names75))) (Named.join (a := 9728) (n := 256) (m := 256) (Named.join (a := 9728) (n := 128) (m := 128) (.of names76) (.of names77)) (Named.join (a := 9984) (n := 128) (m := 128) (.of names78) (.of names79)))))

theorem paidPart4 : Paid lanes rows 8192 2048 :=
  (Paid.join (a := 8192) (n := 1024) (m := 1024) (Paid.join (a := 8192) (n := 512) (m := 512) (Paid.join (a := 8192) (n := 256) (m := 256) (Paid.join (a := 8192) (n := 128) (m := 128) (.of pays64) (.of pays65)) (Paid.join (a := 8448) (n := 128) (m := 128) (.of pays66) (.of pays67))) (Paid.join (a := 8704) (n := 256) (m := 256) (Paid.join (a := 8704) (n := 128) (m := 128) (.of pays68) (.of pays69)) (Paid.join (a := 8960) (n := 128) (m := 128) (.of pays70) (.of pays71)))) (Paid.join (a := 9216) (n := 512) (m := 512) (Paid.join (a := 9216) (n := 256) (m := 256) (Paid.join (a := 9216) (n := 128) (m := 128) (.of pays72) (.of pays73)) (Paid.join (a := 9472) (n := 128) (m := 128) (.of pays74) (.of pays75))) (Paid.join (a := 9728) (n := 256) (m := 256) (Paid.join (a := 9728) (n := 128) (m := 128) (.of pays76) (.of pays77)) (Paid.join (a := 9984) (n := 128) (m := 128) (.of pays78) (.of pays79)))))

end Domino.Motif.Bind.BillTest.Store
