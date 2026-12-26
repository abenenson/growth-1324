module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment32768 : scan allData 128 32768 = true := by decide +kernel
private theorem segment32896 : scan allData 128 32896 = true := by decide +kernel
private theorem segment33024 : scan allData 128 33024 = true := by decide +kernel
private theorem segment33152 : scan allData 128 33152 = true := by decide +kernel
private theorem segment33280 : scan allData 128 33280 = true := by decide +kernel
private theorem segment33408 : scan allData 128 33408 = true := by decide +kernel
private theorem segment33536 : scan allData 128 33536 = true := by decide +kernel
private theorem segment33664 : scan allData 128 33664 = true := by decide +kernel
private theorem segment33792 : scan allData 128 33792 = true := by decide +kernel
private theorem segment33920 : scan allData 128 33920 = true := by decide +kernel
private theorem segment34048 : scan allData 128 34048 = true := by decide +kernel
private theorem segment34176 : scan allData 128 34176 = true := by decide +kernel
private theorem segment34304 : scan allData 128 34304 = true := by decide +kernel
private theorem segment34432 : scan allData 128 34432 = true := by decide +kernel
private theorem segment34560 : scan allData 128 34560 = true := by decide +kernel
private theorem segment34688 : scan allData 128 34688 = true := by decide +kernel
private theorem segment34816 : scan allData 128 34816 = true := by decide +kernel
private theorem segment34944 : scan allData 128 34944 = true := by decide +kernel
private theorem segment35072 : scan allData 128 35072 = true := by decide +kernel
private theorem segment35200 : scan allData 128 35200 = true := by decide +kernel
private theorem segment35328 : scan allData 128 35328 = true := by decide +kernel
private theorem segment35456 : scan allData 128 35456 = true := by decide +kernel
private theorem segment35584 : scan allData 128 35584 = true := by decide +kernel
private theorem segment35712 : scan allData 128 35712 = true := by decide +kernel
private theorem segment35840 : scan allData 128 35840 = true := by decide +kernel
private theorem segment35968 : scan allData 128 35968 = true := by decide +kernel
private theorem segment36096 : scan allData 128 36096 = true := by decide +kernel
private theorem segment36224 : scan allData 128 36224 = true := by decide +kernel
private theorem segment36352 : scan allData 128 36352 = true := by decide +kernel
private theorem segment36480 : scan allData 128 36480 = true := by decide +kernel
private theorem segment36608 : scan allData 128 36608 = true := by decide +kernel
private theorem segment36736 : scan allData 128 36736 = true := by decide +kernel
/-- The rate test passes at places 32768 through 36863. -/
theorem range8 : Places (Pass allData) 32768 36864 :=
  (scan_sound segment32768).trans <|
  (scan_sound segment32896).trans <|
  (scan_sound segment33024).trans <|
  (scan_sound segment33152).trans <|
  (scan_sound segment33280).trans <|
  (scan_sound segment33408).trans <|
  (scan_sound segment33536).trans <|
  (scan_sound segment33664).trans <|
  (scan_sound segment33792).trans <|
  (scan_sound segment33920).trans <|
  (scan_sound segment34048).trans <|
  (scan_sound segment34176).trans <|
  (scan_sound segment34304).trans <|
  (scan_sound segment34432).trans <|
  (scan_sound segment34560).trans <|
  (scan_sound segment34688).trans <|
  (scan_sound segment34816).trans <|
  (scan_sound segment34944).trans <|
  (scan_sound segment35072).trans <|
  (scan_sound segment35200).trans <|
  (scan_sound segment35328).trans <|
  (scan_sound segment35456).trans <|
  (scan_sound segment35584).trans <|
  (scan_sound segment35712).trans <|
  (scan_sound segment35840).trans <|
  (scan_sound segment35968).trans <|
  (scan_sound segment36096).trans <|
  (scan_sound segment36224).trans <|
  (scan_sound segment36352).trans <|
  (scan_sound segment36480).trans <|
  (scan_sound segment36608).trans <|
  scan_sound segment36736

end Domino.Motif.Bind.Rule.Real.Stored
