module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 26624 to 28671

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names208 : namesOk index cell rows 128 26624 = true := by decide +kernel
theorem pays208 : lanesOk lanes rows 128 26624 = true := by decide +kernel
theorem names209 : namesOk index cell rows 128 26752 = true := by decide +kernel
theorem pays209 : lanesOk lanes rows 128 26752 = true := by decide +kernel
theorem names210 : namesOk index cell rows 128 26880 = true := by decide +kernel
theorem pays210 : lanesOk lanes rows 128 26880 = true := by decide +kernel
theorem names211 : namesOk index cell rows 128 27008 = true := by decide +kernel
theorem pays211 : lanesOk lanes rows 128 27008 = true := by decide +kernel
theorem names212 : namesOk index cell rows 128 27136 = true := by decide +kernel
theorem pays212 : lanesOk lanes rows 128 27136 = true := by decide +kernel
theorem names213 : namesOk index cell rows 128 27264 = true := by decide +kernel
theorem pays213 : lanesOk lanes rows 128 27264 = true := by decide +kernel
theorem names214 : namesOk index cell rows 128 27392 = true := by decide +kernel
theorem pays214 : lanesOk lanes rows 128 27392 = true := by decide +kernel
theorem names215 : namesOk index cell rows 128 27520 = true := by decide +kernel
theorem pays215 : lanesOk lanes rows 128 27520 = true := by decide +kernel
theorem names216 : namesOk index cell rows 128 27648 = true := by decide +kernel
theorem pays216 : lanesOk lanes rows 128 27648 = true := by decide +kernel
theorem names217 : namesOk index cell rows 128 27776 = true := by decide +kernel
theorem pays217 : lanesOk lanes rows 128 27776 = true := by decide +kernel
theorem names218 : namesOk index cell rows 128 27904 = true := by decide +kernel
theorem pays218 : lanesOk lanes rows 128 27904 = true := by decide +kernel
theorem names219 : namesOk index cell rows 128 28032 = true := by decide +kernel
theorem pays219 : lanesOk lanes rows 128 28032 = true := by decide +kernel
theorem names220 : namesOk index cell rows 128 28160 = true := by decide +kernel
theorem pays220 : lanesOk lanes rows 128 28160 = true := by decide +kernel
theorem names221 : namesOk index cell rows 128 28288 = true := by decide +kernel
theorem pays221 : lanesOk lanes rows 128 28288 = true := by decide +kernel
theorem names222 : namesOk index cell rows 128 28416 = true := by decide +kernel
theorem pays222 : lanesOk lanes rows 128 28416 = true := by decide +kernel
theorem names223 : namesOk index cell rows 128 28544 = true := by decide +kernel
theorem pays223 : lanesOk lanes rows 128 28544 = true := by decide +kernel

theorem namedPart13 : Named index cell rows 26624 2048 :=
  (Named.join (a := 26624) (n := 1024) (m := 1024) (Named.join (a := 26624) (n := 512) (m := 512) (Named.join (a := 26624) (n := 256) (m := 256) (Named.join (a := 26624) (n := 128) (m := 128) (.of names208) (.of names209)) (Named.join (a := 26880) (n := 128) (m := 128) (.of names210) (.of names211))) (Named.join (a := 27136) (n := 256) (m := 256) (Named.join (a := 27136) (n := 128) (m := 128) (.of names212) (.of names213)) (Named.join (a := 27392) (n := 128) (m := 128) (.of names214) (.of names215)))) (Named.join (a := 27648) (n := 512) (m := 512) (Named.join (a := 27648) (n := 256) (m := 256) (Named.join (a := 27648) (n := 128) (m := 128) (.of names216) (.of names217)) (Named.join (a := 27904) (n := 128) (m := 128) (.of names218) (.of names219))) (Named.join (a := 28160) (n := 256) (m := 256) (Named.join (a := 28160) (n := 128) (m := 128) (.of names220) (.of names221)) (Named.join (a := 28416) (n := 128) (m := 128) (.of names222) (.of names223)))))

theorem paidPart13 : Paid lanes rows 26624 2048 :=
  (Paid.join (a := 26624) (n := 1024) (m := 1024) (Paid.join (a := 26624) (n := 512) (m := 512) (Paid.join (a := 26624) (n := 256) (m := 256) (Paid.join (a := 26624) (n := 128) (m := 128) (.of pays208) (.of pays209)) (Paid.join (a := 26880) (n := 128) (m := 128) (.of pays210) (.of pays211))) (Paid.join (a := 27136) (n := 256) (m := 256) (Paid.join (a := 27136) (n := 128) (m := 128) (.of pays212) (.of pays213)) (Paid.join (a := 27392) (n := 128) (m := 128) (.of pays214) (.of pays215)))) (Paid.join (a := 27648) (n := 512) (m := 512) (Paid.join (a := 27648) (n := 256) (m := 256) (Paid.join (a := 27648) (n := 128) (m := 128) (.of pays216) (.of pays217)) (Paid.join (a := 27904) (n := 128) (m := 128) (.of pays218) (.of pays219))) (Paid.join (a := 28160) (n := 256) (m := 256) (Paid.join (a := 28160) (n := 128) (m := 128) (.of pays220) (.of pays221)) (Paid.join (a := 28416) (n := 128) (m := 128) (.of pays222) (.of pays223)))))

end Domino.Motif.Bind.BillTest.Store
