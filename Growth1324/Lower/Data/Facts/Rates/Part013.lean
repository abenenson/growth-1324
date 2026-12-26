module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment53248 : scan allData 128 53248 = true := by decide +kernel
private theorem segment53376 : scan allData 128 53376 = true := by decide +kernel
private theorem segment53504 : scan allData 128 53504 = true := by decide +kernel
private theorem segment53632 : scan allData 128 53632 = true := by decide +kernel
private theorem segment53760 : scan allData 128 53760 = true := by decide +kernel
private theorem segment53888 : scan allData 128 53888 = true := by decide +kernel
private theorem segment54016 : scan allData 128 54016 = true := by decide +kernel
private theorem segment54144 : scan allData 128 54144 = true := by decide +kernel
private theorem segment54272 : scan allData 128 54272 = true := by decide +kernel
private theorem segment54400 : scan allData 128 54400 = true := by decide +kernel
private theorem segment54528 : scan allData 128 54528 = true := by decide +kernel
private theorem segment54656 : scan allData 128 54656 = true := by decide +kernel
private theorem segment54784 : scan allData 128 54784 = true := by decide +kernel
private theorem segment54912 : scan allData 128 54912 = true := by decide +kernel
private theorem segment55040 : scan allData 128 55040 = true := by decide +kernel
private theorem segment55168 : scan allData 128 55168 = true := by decide +kernel
private theorem segment55296 : scan allData 128 55296 = true := by decide +kernel
private theorem segment55424 : scan allData 128 55424 = true := by decide +kernel
private theorem segment55552 : scan allData 128 55552 = true := by decide +kernel
private theorem segment55680 : scan allData 128 55680 = true := by decide +kernel
private theorem segment55808 : scan allData 128 55808 = true := by decide +kernel
private theorem segment55936 : scan allData 128 55936 = true := by decide +kernel
private theorem segment56064 : scan allData 128 56064 = true := by decide +kernel
private theorem segment56192 : scan allData 128 56192 = true := by decide +kernel
private theorem segment56320 : scan allData 128 56320 = true := by decide +kernel
private theorem segment56448 : scan allData 128 56448 = true := by decide +kernel
private theorem segment56576 : scan allData 128 56576 = true := by decide +kernel
private theorem segment56704 : scan allData 128 56704 = true := by decide +kernel
private theorem segment56832 : scan allData 128 56832 = true := by decide +kernel
private theorem segment56960 : scan allData 128 56960 = true := by decide +kernel
private theorem segment57088 : scan allData 128 57088 = true := by decide +kernel
private theorem segment57216 : scan allData 128 57216 = true := by decide +kernel
/-- The rate test passes at places 53248 through 57343. -/
theorem range13 : Places (Pass allData) 53248 57344 :=
  (scan_sound segment53248).trans <|
  (scan_sound segment53376).trans <|
  (scan_sound segment53504).trans <|
  (scan_sound segment53632).trans <|
  (scan_sound segment53760).trans <|
  (scan_sound segment53888).trans <|
  (scan_sound segment54016).trans <|
  (scan_sound segment54144).trans <|
  (scan_sound segment54272).trans <|
  (scan_sound segment54400).trans <|
  (scan_sound segment54528).trans <|
  (scan_sound segment54656).trans <|
  (scan_sound segment54784).trans <|
  (scan_sound segment54912).trans <|
  (scan_sound segment55040).trans <|
  (scan_sound segment55168).trans <|
  (scan_sound segment55296).trans <|
  (scan_sound segment55424).trans <|
  (scan_sound segment55552).trans <|
  (scan_sound segment55680).trans <|
  (scan_sound segment55808).trans <|
  (scan_sound segment55936).trans <|
  (scan_sound segment56064).trans <|
  (scan_sound segment56192).trans <|
  (scan_sound segment56320).trans <|
  (scan_sound segment56448).trans <|
  (scan_sound segment56576).trans <|
  (scan_sound segment56704).trans <|
  (scan_sound segment56832).trans <|
  (scan_sound segment56960).trans <|
  (scan_sound segment57088).trans <|
  scan_sound segment57216

end Domino.Motif.Bind.Rule.Real.Stored
