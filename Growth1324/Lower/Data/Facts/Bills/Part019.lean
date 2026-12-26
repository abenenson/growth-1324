module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 38912 to 40959

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names304 : namesOk index cell rows 128 38912 = true := by decide +kernel
theorem pays304 : lanesOk lanes rows 128 38912 = true := by decide +kernel
theorem names305 : namesOk index cell rows 128 39040 = true := by decide +kernel
theorem pays305 : lanesOk lanes rows 128 39040 = true := by decide +kernel
theorem names306 : namesOk index cell rows 128 39168 = true := by decide +kernel
theorem pays306 : lanesOk lanes rows 128 39168 = true := by decide +kernel
theorem names307 : namesOk index cell rows 128 39296 = true := by decide +kernel
theorem pays307 : lanesOk lanes rows 128 39296 = true := by decide +kernel
theorem names308 : namesOk index cell rows 128 39424 = true := by decide +kernel
theorem pays308 : lanesOk lanes rows 128 39424 = true := by decide +kernel
theorem names309 : namesOk index cell rows 128 39552 = true := by decide +kernel
theorem pays309 : lanesOk lanes rows 128 39552 = true := by decide +kernel
theorem names310 : namesOk index cell rows 128 39680 = true := by decide +kernel
theorem pays310 : lanesOk lanes rows 128 39680 = true := by decide +kernel
theorem names311 : namesOk index cell rows 128 39808 = true := by decide +kernel
theorem pays311 : lanesOk lanes rows 128 39808 = true := by decide +kernel
theorem names312 : namesOk index cell rows 128 39936 = true := by decide +kernel
theorem pays312 : lanesOk lanes rows 128 39936 = true := by decide +kernel
theorem names313 : namesOk index cell rows 128 40064 = true := by decide +kernel
theorem pays313 : lanesOk lanes rows 128 40064 = true := by decide +kernel
theorem names314 : namesOk index cell rows 128 40192 = true := by decide +kernel
theorem pays314 : lanesOk lanes rows 128 40192 = true := by decide +kernel
theorem names315 : namesOk index cell rows 128 40320 = true := by decide +kernel
theorem pays315 : lanesOk lanes rows 128 40320 = true := by decide +kernel
theorem names316 : namesOk index cell rows 128 40448 = true := by decide +kernel
theorem pays316 : lanesOk lanes rows 128 40448 = true := by decide +kernel
theorem names317 : namesOk index cell rows 128 40576 = true := by decide +kernel
theorem pays317 : lanesOk lanes rows 128 40576 = true := by decide +kernel
theorem names318 : namesOk index cell rows 128 40704 = true := by decide +kernel
theorem pays318 : lanesOk lanes rows 128 40704 = true := by decide +kernel
theorem names319 : namesOk index cell rows 128 40832 = true := by decide +kernel
theorem pays319 : lanesOk lanes rows 128 40832 = true := by decide +kernel

theorem namedPart19 : Named index cell rows 38912 2048 :=
  (Named.join (a := 38912) (n := 1024) (m := 1024) (Named.join (a := 38912) (n := 512) (m := 512) (Named.join (a := 38912) (n := 256) (m := 256) (Named.join (a := 38912) (n := 128) (m := 128) (.of names304) (.of names305)) (Named.join (a := 39168) (n := 128) (m := 128) (.of names306) (.of names307))) (Named.join (a := 39424) (n := 256) (m := 256) (Named.join (a := 39424) (n := 128) (m := 128) (.of names308) (.of names309)) (Named.join (a := 39680) (n := 128) (m := 128) (.of names310) (.of names311)))) (Named.join (a := 39936) (n := 512) (m := 512) (Named.join (a := 39936) (n := 256) (m := 256) (Named.join (a := 39936) (n := 128) (m := 128) (.of names312) (.of names313)) (Named.join (a := 40192) (n := 128) (m := 128) (.of names314) (.of names315))) (Named.join (a := 40448) (n := 256) (m := 256) (Named.join (a := 40448) (n := 128) (m := 128) (.of names316) (.of names317)) (Named.join (a := 40704) (n := 128) (m := 128) (.of names318) (.of names319)))))

theorem paidPart19 : Paid lanes rows 38912 2048 :=
  (Paid.join (a := 38912) (n := 1024) (m := 1024) (Paid.join (a := 38912) (n := 512) (m := 512) (Paid.join (a := 38912) (n := 256) (m := 256) (Paid.join (a := 38912) (n := 128) (m := 128) (.of pays304) (.of pays305)) (Paid.join (a := 39168) (n := 128) (m := 128) (.of pays306) (.of pays307))) (Paid.join (a := 39424) (n := 256) (m := 256) (Paid.join (a := 39424) (n := 128) (m := 128) (.of pays308) (.of pays309)) (Paid.join (a := 39680) (n := 128) (m := 128) (.of pays310) (.of pays311)))) (Paid.join (a := 39936) (n := 512) (m := 512) (Paid.join (a := 39936) (n := 256) (m := 256) (Paid.join (a := 39936) (n := 128) (m := 128) (.of pays312) (.of pays313)) (Paid.join (a := 40192) (n := 128) (m := 128) (.of pays314) (.of pays315))) (Paid.join (a := 40448) (n := 256) (m := 256) (Paid.join (a := 40448) (n := 128) (m := 128) (.of pays316) (.of pays317)) (Paid.join (a := 40704) (n := 128) (m := 128) (.of pays318) (.of pays319)))))

end Domino.Motif.Bind.BillTest.Store
