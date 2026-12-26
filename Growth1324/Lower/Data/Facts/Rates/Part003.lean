module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment12288 : scan allData 128 12288 = true := by decide +kernel
private theorem segment12416 : scan allData 128 12416 = true := by decide +kernel
private theorem segment12544 : scan allData 128 12544 = true := by decide +kernel
private theorem segment12672 : scan allData 128 12672 = true := by decide +kernel
private theorem segment12800 : scan allData 128 12800 = true := by decide +kernel
private theorem segment12928 : scan allData 128 12928 = true := by decide +kernel
private theorem segment13056 : scan allData 128 13056 = true := by decide +kernel
private theorem segment13184 : scan allData 128 13184 = true := by decide +kernel
private theorem segment13312 : scan allData 128 13312 = true := by decide +kernel
private theorem segment13440 : scan allData 128 13440 = true := by decide +kernel
private theorem segment13568 : scan allData 128 13568 = true := by decide +kernel
private theorem segment13696 : scan allData 128 13696 = true := by decide +kernel
private theorem segment13824 : scan allData 128 13824 = true := by decide +kernel
private theorem segment13952 : scan allData 128 13952 = true := by decide +kernel
private theorem segment14080 : scan allData 128 14080 = true := by decide +kernel
private theorem segment14208 : scan allData 128 14208 = true := by decide +kernel
private theorem segment14336 : scan allData 128 14336 = true := by decide +kernel
private theorem segment14464 : scan allData 128 14464 = true := by decide +kernel
private theorem segment14592 : scan allData 128 14592 = true := by decide +kernel
private theorem segment14720 : scan allData 128 14720 = true := by decide +kernel
private theorem segment14848 : scan allData 128 14848 = true := by decide +kernel
private theorem segment14976 : scan allData 128 14976 = true := by decide +kernel
private theorem segment15104 : scan allData 128 15104 = true := by decide +kernel
private theorem segment15232 : scan allData 128 15232 = true := by decide +kernel
private theorem segment15360 : scan allData 128 15360 = true := by decide +kernel
private theorem segment15488 : scan allData 128 15488 = true := by decide +kernel
private theorem segment15616 : scan allData 128 15616 = true := by decide +kernel
private theorem segment15744 : scan allData 128 15744 = true := by decide +kernel
private theorem segment15872 : scan allData 128 15872 = true := by decide +kernel
private theorem segment16000 : scan allData 128 16000 = true := by decide +kernel
private theorem segment16128 : scan allData 128 16128 = true := by decide +kernel
private theorem segment16256 : scan allData 128 16256 = true := by decide +kernel
/-- The rate test passes at places 12288 through 16383. -/
theorem range3 : Places (Pass allData) 12288 16384 :=
  (scan_sound segment12288).trans <|
  (scan_sound segment12416).trans <|
  (scan_sound segment12544).trans <|
  (scan_sound segment12672).trans <|
  (scan_sound segment12800).trans <|
  (scan_sound segment12928).trans <|
  (scan_sound segment13056).trans <|
  (scan_sound segment13184).trans <|
  (scan_sound segment13312).trans <|
  (scan_sound segment13440).trans <|
  (scan_sound segment13568).trans <|
  (scan_sound segment13696).trans <|
  (scan_sound segment13824).trans <|
  (scan_sound segment13952).trans <|
  (scan_sound segment14080).trans <|
  (scan_sound segment14208).trans <|
  (scan_sound segment14336).trans <|
  (scan_sound segment14464).trans <|
  (scan_sound segment14592).trans <|
  (scan_sound segment14720).trans <|
  (scan_sound segment14848).trans <|
  (scan_sound segment14976).trans <|
  (scan_sound segment15104).trans <|
  (scan_sound segment15232).trans <|
  (scan_sound segment15360).trans <|
  (scan_sound segment15488).trans <|
  (scan_sound segment15616).trans <|
  (scan_sound segment15744).trans <|
  (scan_sound segment15872).trans <|
  (scan_sound segment16000).trans <|
  (scan_sound segment16128).trans <|
  scan_sound segment16256

end Domino.Motif.Bind.Rule.Real.Stored
