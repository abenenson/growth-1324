module

public import Growth1324.Lower.Data.Bills.Pages.Table

/-! # Tests of the labels 43008 to 45055

-/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.BillTest.Store

theorem names336 : namesOk index cell rows 128 43008 = true := by decide +kernel
theorem pays336 : lanesOk lanes rows 128 43008 = true := by decide +kernel
theorem names337 : namesOk index cell rows 128 43136 = true := by decide +kernel
theorem pays337 : lanesOk lanes rows 128 43136 = true := by decide +kernel
theorem names338 : namesOk index cell rows 128 43264 = true := by decide +kernel
theorem pays338 : lanesOk lanes rows 128 43264 = true := by decide +kernel
theorem names339 : namesOk index cell rows 128 43392 = true := by decide +kernel
theorem pays339 : lanesOk lanes rows 128 43392 = true := by decide +kernel
theorem names340 : namesOk index cell rows 128 43520 = true := by decide +kernel
theorem pays340 : lanesOk lanes rows 128 43520 = true := by decide +kernel
theorem names341 : namesOk index cell rows 128 43648 = true := by decide +kernel
theorem pays341 : lanesOk lanes rows 128 43648 = true := by decide +kernel
theorem names342 : namesOk index cell rows 128 43776 = true := by decide +kernel
theorem pays342 : lanesOk lanes rows 128 43776 = true := by decide +kernel
theorem names343 : namesOk index cell rows 128 43904 = true := by decide +kernel
theorem pays343 : lanesOk lanes rows 128 43904 = true := by decide +kernel
theorem names344 : namesOk index cell rows 128 44032 = true := by decide +kernel
theorem pays344 : lanesOk lanes rows 128 44032 = true := by decide +kernel
theorem names345 : namesOk index cell rows 128 44160 = true := by decide +kernel
theorem pays345 : lanesOk lanes rows 128 44160 = true := by decide +kernel
theorem names346 : namesOk index cell rows 128 44288 = true := by decide +kernel
theorem pays346 : lanesOk lanes rows 128 44288 = true := by decide +kernel
theorem names347 : namesOk index cell rows 128 44416 = true := by decide +kernel
theorem pays347 : lanesOk lanes rows 128 44416 = true := by decide +kernel
theorem names348 : namesOk index cell rows 128 44544 = true := by decide +kernel
theorem pays348 : lanesOk lanes rows 128 44544 = true := by decide +kernel
theorem names349 : namesOk index cell rows 128 44672 = true := by decide +kernel
theorem pays349 : lanesOk lanes rows 128 44672 = true := by decide +kernel
theorem names350 : namesOk index cell rows 128 44800 = true := by decide +kernel
theorem pays350 : lanesOk lanes rows 128 44800 = true := by decide +kernel
theorem names351 : namesOk index cell rows 128 44928 = true := by decide +kernel
theorem pays351 : lanesOk lanes rows 128 44928 = true := by decide +kernel

theorem namedPart21 : Named index cell rows 43008 2048 :=
  (Named.join (a := 43008) (n := 1024) (m := 1024) (Named.join (a := 43008) (n := 512) (m := 512) (Named.join (a := 43008) (n := 256) (m := 256) (Named.join (a := 43008) (n := 128) (m := 128) (.of names336) (.of names337)) (Named.join (a := 43264) (n := 128) (m := 128) (.of names338) (.of names339))) (Named.join (a := 43520) (n := 256) (m := 256) (Named.join (a := 43520) (n := 128) (m := 128) (.of names340) (.of names341)) (Named.join (a := 43776) (n := 128) (m := 128) (.of names342) (.of names343)))) (Named.join (a := 44032) (n := 512) (m := 512) (Named.join (a := 44032) (n := 256) (m := 256) (Named.join (a := 44032) (n := 128) (m := 128) (.of names344) (.of names345)) (Named.join (a := 44288) (n := 128) (m := 128) (.of names346) (.of names347))) (Named.join (a := 44544) (n := 256) (m := 256) (Named.join (a := 44544) (n := 128) (m := 128) (.of names348) (.of names349)) (Named.join (a := 44800) (n := 128) (m := 128) (.of names350) (.of names351)))))

theorem paidPart21 : Paid lanes rows 43008 2048 :=
  (Paid.join (a := 43008) (n := 1024) (m := 1024) (Paid.join (a := 43008) (n := 512) (m := 512) (Paid.join (a := 43008) (n := 256) (m := 256) (Paid.join (a := 43008) (n := 128) (m := 128) (.of pays336) (.of pays337)) (Paid.join (a := 43264) (n := 128) (m := 128) (.of pays338) (.of pays339))) (Paid.join (a := 43520) (n := 256) (m := 256) (Paid.join (a := 43520) (n := 128) (m := 128) (.of pays340) (.of pays341)) (Paid.join (a := 43776) (n := 128) (m := 128) (.of pays342) (.of pays343)))) (Paid.join (a := 44032) (n := 512) (m := 512) (Paid.join (a := 44032) (n := 256) (m := 256) (Paid.join (a := 44032) (n := 128) (m := 128) (.of pays344) (.of pays345)) (Paid.join (a := 44288) (n := 128) (m := 128) (.of pays346) (.of pays347))) (Paid.join (a := 44544) (n := 256) (m := 256) (Paid.join (a := 44544) (n := 128) (m := 128) (.of pays348) (.of pays349)) (Paid.join (a := 44800) (n := 128) (m := 128) (.of pays350) (.of pays351)))))

end Domino.Motif.Bind.BillTest.Store
