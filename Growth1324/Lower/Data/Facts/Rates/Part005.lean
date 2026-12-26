module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment20480 : scan allData 128 20480 = true := by decide +kernel
private theorem segment20608 : scan allData 128 20608 = true := by decide +kernel
private theorem segment20736 : scan allData 128 20736 = true := by decide +kernel
private theorem segment20864 : scan allData 128 20864 = true := by decide +kernel
private theorem segment20992 : scan allData 128 20992 = true := by decide +kernel
private theorem segment21120 : scan allData 128 21120 = true := by decide +kernel
private theorem segment21248 : scan allData 128 21248 = true := by decide +kernel
private theorem segment21376 : scan allData 128 21376 = true := by decide +kernel
private theorem segment21504 : scan allData 128 21504 = true := by decide +kernel
private theorem segment21632 : scan allData 128 21632 = true := by decide +kernel
private theorem segment21760 : scan allData 128 21760 = true := by decide +kernel
private theorem segment21888 : scan allData 128 21888 = true := by decide +kernel
private theorem segment22016 : scan allData 128 22016 = true := by decide +kernel
private theorem segment22144 : scan allData 128 22144 = true := by decide +kernel
private theorem segment22272 : scan allData 128 22272 = true := by decide +kernel
private theorem segment22400 : scan allData 128 22400 = true := by decide +kernel
private theorem segment22528 : scan allData 128 22528 = true := by decide +kernel
private theorem segment22656 : scan allData 128 22656 = true := by decide +kernel
private theorem segment22784 : scan allData 128 22784 = true := by decide +kernel
private theorem segment22912 : scan allData 128 22912 = true := by decide +kernel
private theorem segment23040 : scan allData 128 23040 = true := by decide +kernel
private theorem segment23168 : scan allData 128 23168 = true := by decide +kernel
private theorem segment23296 : scan allData 128 23296 = true := by decide +kernel
private theorem segment23424 : scan allData 128 23424 = true := by decide +kernel
private theorem segment23552 : scan allData 128 23552 = true := by decide +kernel
private theorem segment23680 : scan allData 128 23680 = true := by decide +kernel
private theorem segment23808 : scan allData 128 23808 = true := by decide +kernel
private theorem segment23936 : scan allData 128 23936 = true := by decide +kernel
private theorem segment24064 : scan allData 128 24064 = true := by decide +kernel
private theorem segment24192 : scan allData 128 24192 = true := by decide +kernel
private theorem segment24320 : scan allData 128 24320 = true := by decide +kernel
private theorem segment24448 : scan allData 128 24448 = true := by decide +kernel
/-- The rate test passes at places 20480 through 24575. -/
theorem range5 : Places (Pass allData) 20480 24576 :=
  (scan_sound segment20480).trans <|
  (scan_sound segment20608).trans <|
  (scan_sound segment20736).trans <|
  (scan_sound segment20864).trans <|
  (scan_sound segment20992).trans <|
  (scan_sound segment21120).trans <|
  (scan_sound segment21248).trans <|
  (scan_sound segment21376).trans <|
  (scan_sound segment21504).trans <|
  (scan_sound segment21632).trans <|
  (scan_sound segment21760).trans <|
  (scan_sound segment21888).trans <|
  (scan_sound segment22016).trans <|
  (scan_sound segment22144).trans <|
  (scan_sound segment22272).trans <|
  (scan_sound segment22400).trans <|
  (scan_sound segment22528).trans <|
  (scan_sound segment22656).trans <|
  (scan_sound segment22784).trans <|
  (scan_sound segment22912).trans <|
  (scan_sound segment23040).trans <|
  (scan_sound segment23168).trans <|
  (scan_sound segment23296).trans <|
  (scan_sound segment23424).trans <|
  (scan_sound segment23552).trans <|
  (scan_sound segment23680).trans <|
  (scan_sound segment23808).trans <|
  (scan_sound segment23936).trans <|
  (scan_sound segment24064).trans <|
  (scan_sound segment24192).trans <|
  (scan_sound segment24320).trans <|
  scan_sound segment24448

end Domino.Motif.Bind.Rule.Real.Stored
