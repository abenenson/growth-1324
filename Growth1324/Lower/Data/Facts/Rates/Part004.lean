module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment16384 : scan allData 128 16384 = true := by decide +kernel
private theorem segment16512 : scan allData 128 16512 = true := by decide +kernel
private theorem segment16640 : scan allData 128 16640 = true := by decide +kernel
private theorem segment16768 : scan allData 128 16768 = true := by decide +kernel
private theorem segment16896 : scan allData 128 16896 = true := by decide +kernel
private theorem segment17024 : scan allData 128 17024 = true := by decide +kernel
private theorem segment17152 : scan allData 128 17152 = true := by decide +kernel
private theorem segment17280 : scan allData 128 17280 = true := by decide +kernel
private theorem segment17408 : scan allData 128 17408 = true := by decide +kernel
private theorem segment17536 : scan allData 128 17536 = true := by decide +kernel
private theorem segment17664 : scan allData 128 17664 = true := by decide +kernel
private theorem segment17792 : scan allData 128 17792 = true := by decide +kernel
private theorem segment17920 : scan allData 128 17920 = true := by decide +kernel
private theorem segment18048 : scan allData 128 18048 = true := by decide +kernel
private theorem segment18176 : scan allData 128 18176 = true := by decide +kernel
private theorem segment18304 : scan allData 128 18304 = true := by decide +kernel
private theorem segment18432 : scan allData 128 18432 = true := by decide +kernel
private theorem segment18560 : scan allData 128 18560 = true := by decide +kernel
private theorem segment18688 : scan allData 128 18688 = true := by decide +kernel
private theorem segment18816 : scan allData 128 18816 = true := by decide +kernel
private theorem segment18944 : scan allData 128 18944 = true := by decide +kernel
private theorem segment19072 : scan allData 128 19072 = true := by decide +kernel
private theorem segment19200 : scan allData 128 19200 = true := by decide +kernel
private theorem segment19328 : scan allData 128 19328 = true := by decide +kernel
private theorem segment19456 : scan allData 128 19456 = true := by decide +kernel
private theorem segment19584 : scan allData 128 19584 = true := by decide +kernel
private theorem segment19712 : scan allData 128 19712 = true := by decide +kernel
private theorem segment19840 : scan allData 128 19840 = true := by decide +kernel
private theorem segment19968 : scan allData 128 19968 = true := by decide +kernel
private theorem segment20096 : scan allData 128 20096 = true := by decide +kernel
private theorem segment20224 : scan allData 128 20224 = true := by decide +kernel
private theorem segment20352 : scan allData 128 20352 = true := by decide +kernel
/-- The rate test passes at places 16384 through 20479. -/
theorem range4 : Places (Pass allData) 16384 20480 :=
  (scan_sound segment16384).trans <|
  (scan_sound segment16512).trans <|
  (scan_sound segment16640).trans <|
  (scan_sound segment16768).trans <|
  (scan_sound segment16896).trans <|
  (scan_sound segment17024).trans <|
  (scan_sound segment17152).trans <|
  (scan_sound segment17280).trans <|
  (scan_sound segment17408).trans <|
  (scan_sound segment17536).trans <|
  (scan_sound segment17664).trans <|
  (scan_sound segment17792).trans <|
  (scan_sound segment17920).trans <|
  (scan_sound segment18048).trans <|
  (scan_sound segment18176).trans <|
  (scan_sound segment18304).trans <|
  (scan_sound segment18432).trans <|
  (scan_sound segment18560).trans <|
  (scan_sound segment18688).trans <|
  (scan_sound segment18816).trans <|
  (scan_sound segment18944).trans <|
  (scan_sound segment19072).trans <|
  (scan_sound segment19200).trans <|
  (scan_sound segment19328).trans <|
  (scan_sound segment19456).trans <|
  (scan_sound segment19584).trans <|
  (scan_sound segment19712).trans <|
  (scan_sound segment19840).trans <|
  (scan_sound segment19968).trans <|
  (scan_sound segment20096).trans <|
  (scan_sound segment20224).trans <|
  scan_sound segment20352

end Domino.Motif.Bind.Rule.Real.Stored
