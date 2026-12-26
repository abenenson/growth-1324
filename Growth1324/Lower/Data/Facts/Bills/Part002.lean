module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 4096 to 6143

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names32 : namesOk index cell rows 128 4096 = true := by decide +kernel
theorem pays32 : lanesOk lanes rows 128 4096 = true := by decide +kernel
theorem names33 : namesOk index cell rows 128 4224 = true := by decide +kernel
theorem pays33 : lanesOk lanes rows 128 4224 = true := by decide +kernel
theorem names34 : namesOk index cell rows 128 4352 = true := by decide +kernel
theorem pays34 : lanesOk lanes rows 128 4352 = true := by decide +kernel
theorem names35 : namesOk index cell rows 128 4480 = true := by decide +kernel
theorem pays35 : lanesOk lanes rows 128 4480 = true := by decide +kernel
theorem names36 : namesOk index cell rows 128 4608 = true := by decide +kernel
theorem pays36 : lanesOk lanes rows 128 4608 = true := by decide +kernel
theorem names37 : namesOk index cell rows 128 4736 = true := by decide +kernel
theorem pays37 : lanesOk lanes rows 128 4736 = true := by decide +kernel
theorem names38 : namesOk index cell rows 128 4864 = true := by decide +kernel
theorem pays38 : lanesOk lanes rows 128 4864 = true := by decide +kernel
theorem names39 : namesOk index cell rows 128 4992 = true := by decide +kernel
theorem pays39 : lanesOk lanes rows 128 4992 = true := by decide +kernel
theorem names40 : namesOk index cell rows 128 5120 = true := by decide +kernel
theorem pays40 : lanesOk lanes rows 128 5120 = true := by decide +kernel
theorem names41 : namesOk index cell rows 128 5248 = true := by decide +kernel
theorem pays41 : lanesOk lanes rows 128 5248 = true := by decide +kernel
theorem names42 : namesOk index cell rows 128 5376 = true := by decide +kernel
theorem pays42 : lanesOk lanes rows 128 5376 = true := by decide +kernel
theorem names43 : namesOk index cell rows 128 5504 = true := by decide +kernel
theorem pays43 : lanesOk lanes rows 128 5504 = true := by decide +kernel
theorem names44 : namesOk index cell rows 128 5632 = true := by decide +kernel
theorem pays44 : lanesOk lanes rows 128 5632 = true := by decide +kernel
theorem names45 : namesOk index cell rows 128 5760 = true := by decide +kernel
theorem pays45 : lanesOk lanes rows 128 5760 = true := by decide +kernel
theorem names46 : namesOk index cell rows 128 5888 = true := by decide +kernel
theorem pays46 : lanesOk lanes rows 128 5888 = true := by decide +kernel
theorem names47 : namesOk index cell rows 128 6016 = true := by decide +kernel
theorem pays47 : lanesOk lanes rows 128 6016 = true := by decide +kernel

theorem namedPart2 : Named index cell rows 4096 2048 :=
  (Named.join (a := 4096) (n := 1024) (m := 1024) (Named.join (a := 4096) (n := 512) (m := 512) (Named.join (a := 4096) (n := 256) (m := 256) (Named.join (a := 4096) (n := 128) (m := 128) (.of names32) (.of names33)) (Named.join (a := 4352) (n := 128) (m := 128) (.of names34) (.of names35))) (Named.join (a := 4608) (n := 256) (m := 256) (Named.join (a := 4608) (n := 128) (m := 128) (.of names36) (.of names37)) (Named.join (a := 4864) (n := 128) (m := 128) (.of names38) (.of names39)))) (Named.join (a := 5120) (n := 512) (m := 512) (Named.join (a := 5120) (n := 256) (m := 256) (Named.join (a := 5120) (n := 128) (m := 128) (.of names40) (.of names41)) (Named.join (a := 5376) (n := 128) (m := 128) (.of names42) (.of names43))) (Named.join (a := 5632) (n := 256) (m := 256) (Named.join (a := 5632) (n := 128) (m := 128) (.of names44) (.of names45)) (Named.join (a := 5888) (n := 128) (m := 128) (.of names46) (.of names47)))))

theorem paidPart2 : Paid lanes rows 4096 2048 :=
  (Paid.join (a := 4096) (n := 1024) (m := 1024) (Paid.join (a := 4096) (n := 512) (m := 512) (Paid.join (a := 4096) (n := 256) (m := 256) (Paid.join (a := 4096) (n := 128) (m := 128) (.of pays32) (.of pays33)) (Paid.join (a := 4352) (n := 128) (m := 128) (.of pays34) (.of pays35))) (Paid.join (a := 4608) (n := 256) (m := 256) (Paid.join (a := 4608) (n := 128) (m := 128) (.of pays36) (.of pays37)) (Paid.join (a := 4864) (n := 128) (m := 128) (.of pays38) (.of pays39)))) (Paid.join (a := 5120) (n := 512) (m := 512) (Paid.join (a := 5120) (n := 256) (m := 256) (Paid.join (a := 5120) (n := 128) (m := 128) (.of pays40) (.of pays41)) (Paid.join (a := 5376) (n := 128) (m := 128) (.of pays42) (.of pays43))) (Paid.join (a := 5632) (n := 256) (m := 256) (Paid.join (a := 5632) (n := 128) (m := 128) (.of pays44) (.of pays45)) (Paid.join (a := 5888) (n := 128) (m := 128) (.of pays46) (.of pays47)))))

end Domino.Motif.Bind.BillTest.Store
