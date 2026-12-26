module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment57344 : scan allData 128 57344 = true := by decide +kernel
private theorem segment57472 : scan allData 128 57472 = true := by decide +kernel
private theorem segment57600 : scan allData 128 57600 = true := by decide +kernel
private theorem segment57728 : scan allData 128 57728 = true := by decide +kernel
private theorem segment57856 : scan allData 128 57856 = true := by decide +kernel
private theorem segment57984 : scan allData 128 57984 = true := by decide +kernel
private theorem segment58112 : scan allData 128 58112 = true := by decide +kernel
private theorem segment58240 : scan allData 128 58240 = true := by decide +kernel
private theorem segment58368 : scan allData 128 58368 = true := by decide +kernel
private theorem segment58496 : scan allData 128 58496 = true := by decide +kernel
private theorem segment58624 : scan allData 128 58624 = true := by decide +kernel
private theorem segment58752 : scan allData 128 58752 = true := by decide +kernel
private theorem segment58880 : scan allData 128 58880 = true := by decide +kernel
private theorem segment59008 : scan allData 128 59008 = true := by decide +kernel
private theorem segment59136 : scan allData 128 59136 = true := by decide +kernel
private theorem segment59264 : scan allData 128 59264 = true := by decide +kernel
private theorem segment59392 : scan allData 128 59392 = true := by decide +kernel
private theorem segment59520 : scan allData 128 59520 = true := by decide +kernel
private theorem segment59648 : scan allData 128 59648 = true := by decide +kernel
private theorem segment59776 : scan allData 128 59776 = true := by decide +kernel
private theorem segment59904 : scan allData 96 59904 = true := by decide +kernel
/-- The rate test passes at places 57344 through 59999. -/
theorem range14 : Places (Pass allData) 57344 60000 :=
  (scan_sound segment57344).trans <|
  (scan_sound segment57472).trans <|
  (scan_sound segment57600).trans <|
  (scan_sound segment57728).trans <|
  (scan_sound segment57856).trans <|
  (scan_sound segment57984).trans <|
  (scan_sound segment58112).trans <|
  (scan_sound segment58240).trans <|
  (scan_sound segment58368).trans <|
  (scan_sound segment58496).trans <|
  (scan_sound segment58624).trans <|
  (scan_sound segment58752).trans <|
  (scan_sound segment58880).trans <|
  (scan_sound segment59008).trans <|
  (scan_sound segment59136).trans <|
  (scan_sound segment59264).trans <|
  (scan_sound segment59392).trans <|
  (scan_sound segment59520).trans <|
  (scan_sound segment59648).trans <|
  (scan_sound segment59776).trans <|
  scan_sound segment59904

end Domino.Motif.Bind.Rule.Real.Stored
