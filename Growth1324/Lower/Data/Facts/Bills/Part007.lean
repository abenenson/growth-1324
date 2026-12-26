module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 14336 to 16383

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names112 : namesOk index cell rows 128 14336 = true := by decide +kernel
theorem pays112 : lanesOk lanes rows 128 14336 = true := by decide +kernel
theorem names113 : namesOk index cell rows 128 14464 = true := by decide +kernel
theorem pays113 : lanesOk lanes rows 128 14464 = true := by decide +kernel
theorem names114 : namesOk index cell rows 128 14592 = true := by decide +kernel
theorem pays114 : lanesOk lanes rows 128 14592 = true := by decide +kernel
theorem names115 : namesOk index cell rows 128 14720 = true := by decide +kernel
theorem pays115 : lanesOk lanes rows 128 14720 = true := by decide +kernel
theorem names116 : namesOk index cell rows 128 14848 = true := by decide +kernel
theorem pays116 : lanesOk lanes rows 128 14848 = true := by decide +kernel
theorem names117 : namesOk index cell rows 128 14976 = true := by decide +kernel
theorem pays117 : lanesOk lanes rows 128 14976 = true := by decide +kernel
theorem names118 : namesOk index cell rows 128 15104 = true := by decide +kernel
theorem pays118 : lanesOk lanes rows 128 15104 = true := by decide +kernel
theorem names119 : namesOk index cell rows 128 15232 = true := by decide +kernel
theorem pays119 : lanesOk lanes rows 128 15232 = true := by decide +kernel
theorem names120 : namesOk index cell rows 128 15360 = true := by decide +kernel
theorem pays120 : lanesOk lanes rows 128 15360 = true := by decide +kernel
theorem names121 : namesOk index cell rows 128 15488 = true := by decide +kernel
theorem pays121 : lanesOk lanes rows 128 15488 = true := by decide +kernel
theorem names122 : namesOk index cell rows 128 15616 = true := by decide +kernel
theorem pays122 : lanesOk lanes rows 128 15616 = true := by decide +kernel
theorem names123 : namesOk index cell rows 128 15744 = true := by decide +kernel
theorem pays123 : lanesOk lanes rows 128 15744 = true := by decide +kernel
theorem names124 : namesOk index cell rows 128 15872 = true := by decide +kernel
theorem pays124 : lanesOk lanes rows 128 15872 = true := by decide +kernel
theorem names125 : namesOk index cell rows 128 16000 = true := by decide +kernel
theorem pays125 : lanesOk lanes rows 128 16000 = true := by decide +kernel
theorem names126 : namesOk index cell rows 128 16128 = true := by decide +kernel
theorem pays126 : lanesOk lanes rows 128 16128 = true := by decide +kernel
theorem names127 : namesOk index cell rows 128 16256 = true := by decide +kernel
theorem pays127 : lanesOk lanes rows 128 16256 = true := by decide +kernel

theorem namedPart7 : Named index cell rows 14336 2048 :=
  (Named.join (a := 14336) (n := 1024) (m := 1024) (Named.join (a := 14336) (n := 512) (m := 512) (Named.join (a := 14336) (n := 256) (m := 256) (Named.join (a := 14336) (n := 128) (m := 128) (.of names112) (.of names113)) (Named.join (a := 14592) (n := 128) (m := 128) (.of names114) (.of names115))) (Named.join (a := 14848) (n := 256) (m := 256) (Named.join (a := 14848) (n := 128) (m := 128) (.of names116) (.of names117)) (Named.join (a := 15104) (n := 128) (m := 128) (.of names118) (.of names119)))) (Named.join (a := 15360) (n := 512) (m := 512) (Named.join (a := 15360) (n := 256) (m := 256) (Named.join (a := 15360) (n := 128) (m := 128) (.of names120) (.of names121)) (Named.join (a := 15616) (n := 128) (m := 128) (.of names122) (.of names123))) (Named.join (a := 15872) (n := 256) (m := 256) (Named.join (a := 15872) (n := 128) (m := 128) (.of names124) (.of names125)) (Named.join (a := 16128) (n := 128) (m := 128) (.of names126) (.of names127)))))

theorem paidPart7 : Paid lanes rows 14336 2048 :=
  (Paid.join (a := 14336) (n := 1024) (m := 1024) (Paid.join (a := 14336) (n := 512) (m := 512) (Paid.join (a := 14336) (n := 256) (m := 256) (Paid.join (a := 14336) (n := 128) (m := 128) (.of pays112) (.of pays113)) (Paid.join (a := 14592) (n := 128) (m := 128) (.of pays114) (.of pays115))) (Paid.join (a := 14848) (n := 256) (m := 256) (Paid.join (a := 14848) (n := 128) (m := 128) (.of pays116) (.of pays117)) (Paid.join (a := 15104) (n := 128) (m := 128) (.of pays118) (.of pays119)))) (Paid.join (a := 15360) (n := 512) (m := 512) (Paid.join (a := 15360) (n := 256) (m := 256) (Paid.join (a := 15360) (n := 128) (m := 128) (.of pays120) (.of pays121)) (Paid.join (a := 15616) (n := 128) (m := 128) (.of pays122) (.of pays123))) (Paid.join (a := 15872) (n := 256) (m := 256) (Paid.join (a := 15872) (n := 128) (m := 128) (.of pays124) (.of pays125)) (Paid.join (a := 16128) (n := 128) (m := 128) (.of pays126) (.of pays127)))))

end Domino.Motif.Bind.BillTest.Store
