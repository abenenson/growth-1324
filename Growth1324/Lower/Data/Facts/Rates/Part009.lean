module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment36864 : scan allData 128 36864 = true := by decide +kernel
private theorem segment36992 : scan allData 128 36992 = true := by decide +kernel
private theorem segment37120 : scan allData 128 37120 = true := by decide +kernel
private theorem segment37248 : scan allData 128 37248 = true := by decide +kernel
private theorem segment37376 : scan allData 128 37376 = true := by decide +kernel
private theorem segment37504 : scan allData 128 37504 = true := by decide +kernel
private theorem segment37632 : scan allData 128 37632 = true := by decide +kernel
private theorem segment37760 : scan allData 128 37760 = true := by decide +kernel
private theorem segment37888 : scan allData 128 37888 = true := by decide +kernel
private theorem segment38016 : scan allData 128 38016 = true := by decide +kernel
private theorem segment38144 : scan allData 128 38144 = true := by decide +kernel
private theorem segment38272 : scan allData 128 38272 = true := by decide +kernel
private theorem segment38400 : scan allData 128 38400 = true := by decide +kernel
private theorem segment38528 : scan allData 128 38528 = true := by decide +kernel
private theorem segment38656 : scan allData 128 38656 = true := by decide +kernel
private theorem segment38784 : scan allData 128 38784 = true := by decide +kernel
private theorem segment38912 : scan allData 128 38912 = true := by decide +kernel
private theorem segment39040 : scan allData 128 39040 = true := by decide +kernel
private theorem segment39168 : scan allData 128 39168 = true := by decide +kernel
private theorem segment39296 : scan allData 128 39296 = true := by decide +kernel
private theorem segment39424 : scan allData 128 39424 = true := by decide +kernel
private theorem segment39552 : scan allData 128 39552 = true := by decide +kernel
private theorem segment39680 : scan allData 128 39680 = true := by decide +kernel
private theorem segment39808 : scan allData 128 39808 = true := by decide +kernel
private theorem segment39936 : scan allData 128 39936 = true := by decide +kernel
private theorem segment40064 : scan allData 128 40064 = true := by decide +kernel
private theorem segment40192 : scan allData 128 40192 = true := by decide +kernel
private theorem segment40320 : scan allData 128 40320 = true := by decide +kernel
private theorem segment40448 : scan allData 128 40448 = true := by decide +kernel
private theorem segment40576 : scan allData 128 40576 = true := by decide +kernel
private theorem segment40704 : scan allData 128 40704 = true := by decide +kernel
private theorem segment40832 : scan allData 128 40832 = true := by decide +kernel
/-- The rate test passes at places 36864 through 40959. -/
theorem range9 : Places (Pass allData) 36864 40960 :=
  (scan_sound segment36864).trans <|
  (scan_sound segment36992).trans <|
  (scan_sound segment37120).trans <|
  (scan_sound segment37248).trans <|
  (scan_sound segment37376).trans <|
  (scan_sound segment37504).trans <|
  (scan_sound segment37632).trans <|
  (scan_sound segment37760).trans <|
  (scan_sound segment37888).trans <|
  (scan_sound segment38016).trans <|
  (scan_sound segment38144).trans <|
  (scan_sound segment38272).trans <|
  (scan_sound segment38400).trans <|
  (scan_sound segment38528).trans <|
  (scan_sound segment38656).trans <|
  (scan_sound segment38784).trans <|
  (scan_sound segment38912).trans <|
  (scan_sound segment39040).trans <|
  (scan_sound segment39168).trans <|
  (scan_sound segment39296).trans <|
  (scan_sound segment39424).trans <|
  (scan_sound segment39552).trans <|
  (scan_sound segment39680).trans <|
  (scan_sound segment39808).trans <|
  (scan_sound segment39936).trans <|
  (scan_sound segment40064).trans <|
  (scan_sound segment40192).trans <|
  (scan_sound segment40320).trans <|
  (scan_sound segment40448).trans <|
  (scan_sound segment40576).trans <|
  (scan_sound segment40704).trans <|
  scan_sound segment40832

end Domino.Motif.Bind.Rule.Real.Stored
