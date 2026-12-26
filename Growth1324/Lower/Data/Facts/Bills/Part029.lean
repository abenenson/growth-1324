module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 59392 to 59648

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names464 : namesOk index cell rows 128 59392 = true := by decide +kernel
theorem pays464 : lanesOk lanes rows 128 59392 = true := by decide +kernel
theorem names465 : namesOk index cell rows 128 59520 = true := by decide +kernel
theorem pays465 : lanesOk lanes rows 128 59520 = true := by decide +kernel
theorem names466 : namesOk index cell rows 1 59648 = true := by decide +kernel
theorem pays466 : lanesOk lanes rows 1 59648 = true := by decide +kernel

theorem namedPart29 : Named index cell rows 59392 257 :=
  (Named.join (a := 59392) (n := 128) (m := 129) (.of names464) (Named.join (a := 59520) (n := 128) (m := 1) (.of names465) (.of names466)))

theorem paidPart29 : Paid lanes rows 59392 257 :=
  (Paid.join (a := 59392) (n := 128) (m := 129) (.of pays464) (Paid.join (a := 59520) (n := 128) (m := 1) (.of pays465) (.of pays466)))

end Domino.Motif.Bind.BillTest.Store
