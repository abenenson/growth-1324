module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 10240 to 12287

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names80 : namesOk index cell rows 128 10240 = true := by decide +kernel
theorem pays80 : lanesOk lanes rows 128 10240 = true := by decide +kernel
theorem names81 : namesOk index cell rows 128 10368 = true := by decide +kernel
theorem pays81 : lanesOk lanes rows 128 10368 = true := by decide +kernel
theorem names82 : namesOk index cell rows 128 10496 = true := by decide +kernel
theorem pays82 : lanesOk lanes rows 128 10496 = true := by decide +kernel
theorem names83 : namesOk index cell rows 128 10624 = true := by decide +kernel
theorem pays83 : lanesOk lanes rows 128 10624 = true := by decide +kernel
theorem names84 : namesOk index cell rows 128 10752 = true := by decide +kernel
theorem pays84 : lanesOk lanes rows 128 10752 = true := by decide +kernel
theorem names85 : namesOk index cell rows 128 10880 = true := by decide +kernel
theorem pays85 : lanesOk lanes rows 128 10880 = true := by decide +kernel
theorem names86 : namesOk index cell rows 128 11008 = true := by decide +kernel
theorem pays86 : lanesOk lanes rows 128 11008 = true := by decide +kernel
theorem names87 : namesOk index cell rows 128 11136 = true := by decide +kernel
theorem pays87 : lanesOk lanes rows 128 11136 = true := by decide +kernel
theorem names88 : namesOk index cell rows 128 11264 = true := by decide +kernel
theorem pays88 : lanesOk lanes rows 128 11264 = true := by decide +kernel
theorem names89 : namesOk index cell rows 128 11392 = true := by decide +kernel
theorem pays89 : lanesOk lanes rows 128 11392 = true := by decide +kernel
theorem names90 : namesOk index cell rows 128 11520 = true := by decide +kernel
theorem pays90 : lanesOk lanes rows 128 11520 = true := by decide +kernel
theorem names91 : namesOk index cell rows 128 11648 = true := by decide +kernel
theorem pays91 : lanesOk lanes rows 128 11648 = true := by decide +kernel
theorem names92 : namesOk index cell rows 128 11776 = true := by decide +kernel
theorem pays92 : lanesOk lanes rows 128 11776 = true := by decide +kernel
theorem names93 : namesOk index cell rows 128 11904 = true := by decide +kernel
theorem pays93 : lanesOk lanes rows 128 11904 = true := by decide +kernel
theorem names94 : namesOk index cell rows 128 12032 = true := by decide +kernel
theorem pays94 : lanesOk lanes rows 128 12032 = true := by decide +kernel
theorem names95 : namesOk index cell rows 128 12160 = true := by decide +kernel
theorem pays95 : lanesOk lanes rows 128 12160 = true := by decide +kernel

theorem namedPart5 : Named index cell rows 10240 2048 :=
  (Named.join (a := 10240) (n := 1024) (m := 1024) (Named.join (a := 10240) (n := 512) (m := 512) (Named.join (a := 10240) (n := 256) (m := 256) (Named.join (a := 10240) (n := 128) (m := 128) (.of names80) (.of names81)) (Named.join (a := 10496) (n := 128) (m := 128) (.of names82) (.of names83))) (Named.join (a := 10752) (n := 256) (m := 256) (Named.join (a := 10752) (n := 128) (m := 128) (.of names84) (.of names85)) (Named.join (a := 11008) (n := 128) (m := 128) (.of names86) (.of names87)))) (Named.join (a := 11264) (n := 512) (m := 512) (Named.join (a := 11264) (n := 256) (m := 256) (Named.join (a := 11264) (n := 128) (m := 128) (.of names88) (.of names89)) (Named.join (a := 11520) (n := 128) (m := 128) (.of names90) (.of names91))) (Named.join (a := 11776) (n := 256) (m := 256) (Named.join (a := 11776) (n := 128) (m := 128) (.of names92) (.of names93)) (Named.join (a := 12032) (n := 128) (m := 128) (.of names94) (.of names95)))))

theorem paidPart5 : Paid lanes rows 10240 2048 :=
  (Paid.join (a := 10240) (n := 1024) (m := 1024) (Paid.join (a := 10240) (n := 512) (m := 512) (Paid.join (a := 10240) (n := 256) (m := 256) (Paid.join (a := 10240) (n := 128) (m := 128) (.of pays80) (.of pays81)) (Paid.join (a := 10496) (n := 128) (m := 128) (.of pays82) (.of pays83))) (Paid.join (a := 10752) (n := 256) (m := 256) (Paid.join (a := 10752) (n := 128) (m := 128) (.of pays84) (.of pays85)) (Paid.join (a := 11008) (n := 128) (m := 128) (.of pays86) (.of pays87)))) (Paid.join (a := 11264) (n := 512) (m := 512) (Paid.join (a := 11264) (n := 256) (m := 256) (Paid.join (a := 11264) (n := 128) (m := 128) (.of pays88) (.of pays89)) (Paid.join (a := 11520) (n := 128) (m := 128) (.of pays90) (.of pays91))) (Paid.join (a := 11776) (n := 256) (m := 256) (Paid.join (a := 11776) (n := 128) (m := 128) (.of pays92) (.of pays93)) (Paid.join (a := 12032) (n := 128) (m := 128) (.of pays94) (.of pays95)))))

end Domino.Motif.Bind.BillTest.Store
