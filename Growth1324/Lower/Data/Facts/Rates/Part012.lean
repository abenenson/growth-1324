module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment49152 : scan allData 128 49152 = true := by decide +kernel
private theorem segment49280 : scan allData 128 49280 = true := by decide +kernel
private theorem segment49408 : scan allData 128 49408 = true := by decide +kernel
private theorem segment49536 : scan allData 128 49536 = true := by decide +kernel
private theorem segment49664 : scan allData 128 49664 = true := by decide +kernel
private theorem segment49792 : scan allData 128 49792 = true := by decide +kernel
private theorem segment49920 : scan allData 128 49920 = true := by decide +kernel
private theorem segment50048 : scan allData 128 50048 = true := by decide +kernel
private theorem segment50176 : scan allData 128 50176 = true := by decide +kernel
private theorem segment50304 : scan allData 128 50304 = true := by decide +kernel
private theorem segment50432 : scan allData 128 50432 = true := by decide +kernel
private theorem segment50560 : scan allData 128 50560 = true := by decide +kernel
private theorem segment50688 : scan allData 128 50688 = true := by decide +kernel
private theorem segment50816 : scan allData 128 50816 = true := by decide +kernel
private theorem segment50944 : scan allData 128 50944 = true := by decide +kernel
private theorem segment51072 : scan allData 128 51072 = true := by decide +kernel
private theorem segment51200 : scan allData 128 51200 = true := by decide +kernel
private theorem segment51328 : scan allData 128 51328 = true := by decide +kernel
private theorem segment51456 : scan allData 128 51456 = true := by decide +kernel
private theorem segment51584 : scan allData 128 51584 = true := by decide +kernel
private theorem segment51712 : scan allData 128 51712 = true := by decide +kernel
private theorem segment51840 : scan allData 128 51840 = true := by decide +kernel
private theorem segment51968 : scan allData 128 51968 = true := by decide +kernel
private theorem segment52096 : scan allData 128 52096 = true := by decide +kernel
private theorem segment52224 : scan allData 128 52224 = true := by decide +kernel
private theorem segment52352 : scan allData 128 52352 = true := by decide +kernel
private theorem segment52480 : scan allData 128 52480 = true := by decide +kernel
private theorem segment52608 : scan allData 128 52608 = true := by decide +kernel
private theorem segment52736 : scan allData 128 52736 = true := by decide +kernel
private theorem segment52864 : scan allData 128 52864 = true := by decide +kernel
private theorem segment52992 : scan allData 128 52992 = true := by decide +kernel
private theorem segment53120 : scan allData 128 53120 = true := by decide +kernel
/-- The rate test passes at places 49152 through 53247. -/
theorem range12 : Places (Pass allData) 49152 53248 :=
  (scan_sound segment49152).trans <|
  (scan_sound segment49280).trans <|
  (scan_sound segment49408).trans <|
  (scan_sound segment49536).trans <|
  (scan_sound segment49664).trans <|
  (scan_sound segment49792).trans <|
  (scan_sound segment49920).trans <|
  (scan_sound segment50048).trans <|
  (scan_sound segment50176).trans <|
  (scan_sound segment50304).trans <|
  (scan_sound segment50432).trans <|
  (scan_sound segment50560).trans <|
  (scan_sound segment50688).trans <|
  (scan_sound segment50816).trans <|
  (scan_sound segment50944).trans <|
  (scan_sound segment51072).trans <|
  (scan_sound segment51200).trans <|
  (scan_sound segment51328).trans <|
  (scan_sound segment51456).trans <|
  (scan_sound segment51584).trans <|
  (scan_sound segment51712).trans <|
  (scan_sound segment51840).trans <|
  (scan_sound segment51968).trans <|
  (scan_sound segment52096).trans <|
  (scan_sound segment52224).trans <|
  (scan_sound segment52352).trans <|
  (scan_sound segment52480).trans <|
  (scan_sound segment52608).trans <|
  (scan_sound segment52736).trans <|
  (scan_sound segment52864).trans <|
  (scan_sound segment52992).trans <|
  scan_sound segment53120

end Domino.Motif.Bind.Rule.Real.Stored
