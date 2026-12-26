module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment4096 : scan allData 128 4096 = true := by decide +kernel
private theorem segment4224 : scan allData 128 4224 = true := by decide +kernel
private theorem segment4352 : scan allData 128 4352 = true := by decide +kernel
private theorem segment4480 : scan allData 128 4480 = true := by decide +kernel
private theorem segment4608 : scan allData 128 4608 = true := by decide +kernel
private theorem segment4736 : scan allData 128 4736 = true := by decide +kernel
private theorem segment4864 : scan allData 128 4864 = true := by decide +kernel
private theorem segment4992 : scan allData 128 4992 = true := by decide +kernel
private theorem segment5120 : scan allData 128 5120 = true := by decide +kernel
private theorem segment5248 : scan allData 128 5248 = true := by decide +kernel
private theorem segment5376 : scan allData 128 5376 = true := by decide +kernel
private theorem segment5504 : scan allData 128 5504 = true := by decide +kernel
private theorem segment5632 : scan allData 128 5632 = true := by decide +kernel
private theorem segment5760 : scan allData 128 5760 = true := by decide +kernel
private theorem segment5888 : scan allData 128 5888 = true := by decide +kernel
private theorem segment6016 : scan allData 128 6016 = true := by decide +kernel
private theorem segment6144 : scan allData 128 6144 = true := by decide +kernel
private theorem segment6272 : scan allData 128 6272 = true := by decide +kernel
private theorem segment6400 : scan allData 128 6400 = true := by decide +kernel
private theorem segment6528 : scan allData 128 6528 = true := by decide +kernel
private theorem segment6656 : scan allData 128 6656 = true := by decide +kernel
private theorem segment6784 : scan allData 128 6784 = true := by decide +kernel
private theorem segment6912 : scan allData 128 6912 = true := by decide +kernel
private theorem segment7040 : scan allData 128 7040 = true := by decide +kernel
private theorem segment7168 : scan allData 128 7168 = true := by decide +kernel
private theorem segment7296 : scan allData 128 7296 = true := by decide +kernel
private theorem segment7424 : scan allData 128 7424 = true := by decide +kernel
private theorem segment7552 : scan allData 128 7552 = true := by decide +kernel
private theorem segment7680 : scan allData 128 7680 = true := by decide +kernel
private theorem segment7808 : scan allData 128 7808 = true := by decide +kernel
private theorem segment7936 : scan allData 128 7936 = true := by decide +kernel
private theorem segment8064 : scan allData 128 8064 = true := by decide +kernel
/-- The rate test passes at places 4096 through 8191. -/
theorem range1 : Places (Pass allData) 4096 8192 :=
  (scan_sound segment4096).trans <|
  (scan_sound segment4224).trans <|
  (scan_sound segment4352).trans <|
  (scan_sound segment4480).trans <|
  (scan_sound segment4608).trans <|
  (scan_sound segment4736).trans <|
  (scan_sound segment4864).trans <|
  (scan_sound segment4992).trans <|
  (scan_sound segment5120).trans <|
  (scan_sound segment5248).trans <|
  (scan_sound segment5376).trans <|
  (scan_sound segment5504).trans <|
  (scan_sound segment5632).trans <|
  (scan_sound segment5760).trans <|
  (scan_sound segment5888).trans <|
  (scan_sound segment6016).trans <|
  (scan_sound segment6144).trans <|
  (scan_sound segment6272).trans <|
  (scan_sound segment6400).trans <|
  (scan_sound segment6528).trans <|
  (scan_sound segment6656).trans <|
  (scan_sound segment6784).trans <|
  (scan_sound segment6912).trans <|
  (scan_sound segment7040).trans <|
  (scan_sound segment7168).trans <|
  (scan_sound segment7296).trans <|
  (scan_sound segment7424).trans <|
  (scan_sound segment7552).trans <|
  (scan_sound segment7680).trans <|
  (scan_sound segment7808).trans <|
  (scan_sound segment7936).trans <|
  scan_sound segment8064

end Domino.Motif.Bind.Rule.Real.Stored
