module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 22528 to 24575

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names176 : namesOk index cell rows 128 22528 = true := by decide +kernel
theorem pays176 : lanesOk lanes rows 128 22528 = true := by decide +kernel
theorem names177 : namesOk index cell rows 128 22656 = true := by decide +kernel
theorem pays177 : lanesOk lanes rows 128 22656 = true := by decide +kernel
theorem names178 : namesOk index cell rows 128 22784 = true := by decide +kernel
theorem pays178 : lanesOk lanes rows 128 22784 = true := by decide +kernel
theorem names179 : namesOk index cell rows 128 22912 = true := by decide +kernel
theorem pays179 : lanesOk lanes rows 128 22912 = true := by decide +kernel
theorem names180 : namesOk index cell rows 128 23040 = true := by decide +kernel
theorem pays180 : lanesOk lanes rows 128 23040 = true := by decide +kernel
theorem names181 : namesOk index cell rows 128 23168 = true := by decide +kernel
theorem pays181 : lanesOk lanes rows 128 23168 = true := by decide +kernel
theorem names182 : namesOk index cell rows 128 23296 = true := by decide +kernel
theorem pays182 : lanesOk lanes rows 128 23296 = true := by decide +kernel
theorem names183 : namesOk index cell rows 128 23424 = true := by decide +kernel
theorem pays183 : lanesOk lanes rows 128 23424 = true := by decide +kernel
theorem names184 : namesOk index cell rows 128 23552 = true := by decide +kernel
theorem pays184 : lanesOk lanes rows 128 23552 = true := by decide +kernel
theorem names185 : namesOk index cell rows 128 23680 = true := by decide +kernel
theorem pays185 : lanesOk lanes rows 128 23680 = true := by decide +kernel
theorem names186 : namesOk index cell rows 128 23808 = true := by decide +kernel
theorem pays186 : lanesOk lanes rows 128 23808 = true := by decide +kernel
theorem names187 : namesOk index cell rows 128 23936 = true := by decide +kernel
theorem pays187 : lanesOk lanes rows 128 23936 = true := by decide +kernel
theorem names188 : namesOk index cell rows 128 24064 = true := by decide +kernel
theorem pays188 : lanesOk lanes rows 128 24064 = true := by decide +kernel
theorem names189 : namesOk index cell rows 128 24192 = true := by decide +kernel
theorem pays189 : lanesOk lanes rows 128 24192 = true := by decide +kernel
theorem names190 : namesOk index cell rows 128 24320 = true := by decide +kernel
theorem pays190 : lanesOk lanes rows 128 24320 = true := by decide +kernel
theorem names191 : namesOk index cell rows 128 24448 = true := by decide +kernel
theorem pays191 : lanesOk lanes rows 128 24448 = true := by decide +kernel

theorem namedPart11 : Named index cell rows 22528 2048 :=
  (Named.join (a := 22528) (n := 1024) (m := 1024) (Named.join (a := 22528) (n := 512) (m := 512) (Named.join (a := 22528) (n := 256) (m := 256) (Named.join (a := 22528) (n := 128) (m := 128) (.of names176) (.of names177)) (Named.join (a := 22784) (n := 128) (m := 128) (.of names178) (.of names179))) (Named.join (a := 23040) (n := 256) (m := 256) (Named.join (a := 23040) (n := 128) (m := 128) (.of names180) (.of names181)) (Named.join (a := 23296) (n := 128) (m := 128) (.of names182) (.of names183)))) (Named.join (a := 23552) (n := 512) (m := 512) (Named.join (a := 23552) (n := 256) (m := 256) (Named.join (a := 23552) (n := 128) (m := 128) (.of names184) (.of names185)) (Named.join (a := 23808) (n := 128) (m := 128) (.of names186) (.of names187))) (Named.join (a := 24064) (n := 256) (m := 256) (Named.join (a := 24064) (n := 128) (m := 128) (.of names188) (.of names189)) (Named.join (a := 24320) (n := 128) (m := 128) (.of names190) (.of names191)))))

theorem paidPart11 : Paid lanes rows 22528 2048 :=
  (Paid.join (a := 22528) (n := 1024) (m := 1024) (Paid.join (a := 22528) (n := 512) (m := 512) (Paid.join (a := 22528) (n := 256) (m := 256) (Paid.join (a := 22528) (n := 128) (m := 128) (.of pays176) (.of pays177)) (Paid.join (a := 22784) (n := 128) (m := 128) (.of pays178) (.of pays179))) (Paid.join (a := 23040) (n := 256) (m := 256) (Paid.join (a := 23040) (n := 128) (m := 128) (.of pays180) (.of pays181)) (Paid.join (a := 23296) (n := 128) (m := 128) (.of pays182) (.of pays183)))) (Paid.join (a := 23552) (n := 512) (m := 512) (Paid.join (a := 23552) (n := 256) (m := 256) (Paid.join (a := 23552) (n := 128) (m := 128) (.of pays184) (.of pays185)) (Paid.join (a := 23808) (n := 128) (m := 128) (.of pays186) (.of pays187))) (Paid.join (a := 24064) (n := 256) (m := 256) (Paid.join (a := 24064) (n := 128) (m := 128) (.of pays188) (.of pays189)) (Paid.join (a := 24320) (n := 128) (m := 128) (.of pays190) (.of pays191)))))

end Domino.Motif.Bind.BillTest.Store
