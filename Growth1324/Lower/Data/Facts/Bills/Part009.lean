module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 18432 to 20479

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names144 : namesOk index cell rows 128 18432 = true := by decide +kernel
theorem pays144 : lanesOk lanes rows 128 18432 = true := by decide +kernel
theorem names145 : namesOk index cell rows 128 18560 = true := by decide +kernel
theorem pays145 : lanesOk lanes rows 128 18560 = true := by decide +kernel
theorem names146 : namesOk index cell rows 128 18688 = true := by decide +kernel
theorem pays146 : lanesOk lanes rows 128 18688 = true := by decide +kernel
theorem names147 : namesOk index cell rows 128 18816 = true := by decide +kernel
theorem pays147 : lanesOk lanes rows 128 18816 = true := by decide +kernel
theorem names148 : namesOk index cell rows 128 18944 = true := by decide +kernel
theorem pays148 : lanesOk lanes rows 128 18944 = true := by decide +kernel
theorem names149 : namesOk index cell rows 128 19072 = true := by decide +kernel
theorem pays149 : lanesOk lanes rows 128 19072 = true := by decide +kernel
theorem names150 : namesOk index cell rows 128 19200 = true := by decide +kernel
theorem pays150 : lanesOk lanes rows 128 19200 = true := by decide +kernel
theorem names151 : namesOk index cell rows 128 19328 = true := by decide +kernel
theorem pays151 : lanesOk lanes rows 128 19328 = true := by decide +kernel
theorem names152 : namesOk index cell rows 128 19456 = true := by decide +kernel
theorem pays152 : lanesOk lanes rows 128 19456 = true := by decide +kernel
theorem names153 : namesOk index cell rows 128 19584 = true := by decide +kernel
theorem pays153 : lanesOk lanes rows 128 19584 = true := by decide +kernel
theorem names154 : namesOk index cell rows 128 19712 = true := by decide +kernel
theorem pays154 : lanesOk lanes rows 128 19712 = true := by decide +kernel
theorem names155 : namesOk index cell rows 128 19840 = true := by decide +kernel
theorem pays155 : lanesOk lanes rows 128 19840 = true := by decide +kernel
theorem names156 : namesOk index cell rows 128 19968 = true := by decide +kernel
theorem pays156 : lanesOk lanes rows 128 19968 = true := by decide +kernel
theorem names157 : namesOk index cell rows 128 20096 = true := by decide +kernel
theorem pays157 : lanesOk lanes rows 128 20096 = true := by decide +kernel
theorem names158 : namesOk index cell rows 128 20224 = true := by decide +kernel
theorem pays158 : lanesOk lanes rows 128 20224 = true := by decide +kernel
theorem names159 : namesOk index cell rows 128 20352 = true := by decide +kernel
theorem pays159 : lanesOk lanes rows 128 20352 = true := by decide +kernel

theorem namedPart9 : Named index cell rows 18432 2048 :=
  (Named.join (a := 18432) (n := 1024) (m := 1024) (Named.join (a := 18432) (n := 512) (m := 512) (Named.join (a := 18432) (n := 256) (m := 256) (Named.join (a := 18432) (n := 128) (m := 128) (.of names144) (.of names145)) (Named.join (a := 18688) (n := 128) (m := 128) (.of names146) (.of names147))) (Named.join (a := 18944) (n := 256) (m := 256) (Named.join (a := 18944) (n := 128) (m := 128) (.of names148) (.of names149)) (Named.join (a := 19200) (n := 128) (m := 128) (.of names150) (.of names151)))) (Named.join (a := 19456) (n := 512) (m := 512) (Named.join (a := 19456) (n := 256) (m := 256) (Named.join (a := 19456) (n := 128) (m := 128) (.of names152) (.of names153)) (Named.join (a := 19712) (n := 128) (m := 128) (.of names154) (.of names155))) (Named.join (a := 19968) (n := 256) (m := 256) (Named.join (a := 19968) (n := 128) (m := 128) (.of names156) (.of names157)) (Named.join (a := 20224) (n := 128) (m := 128) (.of names158) (.of names159)))))

theorem paidPart9 : Paid lanes rows 18432 2048 :=
  (Paid.join (a := 18432) (n := 1024) (m := 1024) (Paid.join (a := 18432) (n := 512) (m := 512) (Paid.join (a := 18432) (n := 256) (m := 256) (Paid.join (a := 18432) (n := 128) (m := 128) (.of pays144) (.of pays145)) (Paid.join (a := 18688) (n := 128) (m := 128) (.of pays146) (.of pays147))) (Paid.join (a := 18944) (n := 256) (m := 256) (Paid.join (a := 18944) (n := 128) (m := 128) (.of pays148) (.of pays149)) (Paid.join (a := 19200) (n := 128) (m := 128) (.of pays150) (.of pays151)))) (Paid.join (a := 19456) (n := 512) (m := 512) (Paid.join (a := 19456) (n := 256) (m := 256) (Paid.join (a := 19456) (n := 128) (m := 128) (.of pays152) (.of pays153)) (Paid.join (a := 19712) (n := 128) (m := 128) (.of pays154) (.of pays155))) (Paid.join (a := 19968) (n := 256) (m := 256) (Paid.join (a := 19968) (n := 128) (m := 128) (.of pays156) (.of pays157)) (Paid.join (a := 20224) (n := 128) (m := 128) (.of pays158) (.of pays159)))))

end Domino.Motif.Bind.BillTest.Store
