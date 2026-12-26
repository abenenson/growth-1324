module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment24576 : scan allData 128 24576 = true := by decide +kernel
private theorem segment24704 : scan allData 128 24704 = true := by decide +kernel
private theorem segment24832 : scan allData 128 24832 = true := by decide +kernel
private theorem segment24960 : scan allData 128 24960 = true := by decide +kernel
private theorem segment25088 : scan allData 128 25088 = true := by decide +kernel
private theorem segment25216 : scan allData 128 25216 = true := by decide +kernel
private theorem segment25344 : scan allData 128 25344 = true := by decide +kernel
private theorem segment25472 : scan allData 128 25472 = true := by decide +kernel
private theorem segment25600 : scan allData 128 25600 = true := by decide +kernel
private theorem segment25728 : scan allData 128 25728 = true := by decide +kernel
private theorem segment25856 : scan allData 128 25856 = true := by decide +kernel
private theorem segment25984 : scan allData 128 25984 = true := by decide +kernel
private theorem segment26112 : scan allData 128 26112 = true := by decide +kernel
private theorem segment26240 : scan allData 128 26240 = true := by decide +kernel
private theorem segment26368 : scan allData 128 26368 = true := by decide +kernel
private theorem segment26496 : scan allData 128 26496 = true := by decide +kernel
private theorem segment26624 : scan allData 128 26624 = true := by decide +kernel
private theorem segment26752 : scan allData 128 26752 = true := by decide +kernel
private theorem segment26880 : scan allData 128 26880 = true := by decide +kernel
private theorem segment27008 : scan allData 128 27008 = true := by decide +kernel
private theorem segment27136 : scan allData 128 27136 = true := by decide +kernel
private theorem segment27264 : scan allData 128 27264 = true := by decide +kernel
private theorem segment27392 : scan allData 128 27392 = true := by decide +kernel
private theorem segment27520 : scan allData 128 27520 = true := by decide +kernel
private theorem segment27648 : scan allData 128 27648 = true := by decide +kernel
private theorem segment27776 : scan allData 128 27776 = true := by decide +kernel
private theorem segment27904 : scan allData 128 27904 = true := by decide +kernel
private theorem segment28032 : scan allData 128 28032 = true := by decide +kernel
private theorem segment28160 : scan allData 128 28160 = true := by decide +kernel
private theorem segment28288 : scan allData 128 28288 = true := by decide +kernel
private theorem segment28416 : scan allData 128 28416 = true := by decide +kernel
private theorem segment28544 : scan allData 128 28544 = true := by decide +kernel
/-- The rate test passes at places 24576 through 28671. -/
theorem range6 : Places (Pass allData) 24576 28672 :=
  (scan_sound segment24576).trans <|
  (scan_sound segment24704).trans <|
  (scan_sound segment24832).trans <|
  (scan_sound segment24960).trans <|
  (scan_sound segment25088).trans <|
  (scan_sound segment25216).trans <|
  (scan_sound segment25344).trans <|
  (scan_sound segment25472).trans <|
  (scan_sound segment25600).trans <|
  (scan_sound segment25728).trans <|
  (scan_sound segment25856).trans <|
  (scan_sound segment25984).trans <|
  (scan_sound segment26112).trans <|
  (scan_sound segment26240).trans <|
  (scan_sound segment26368).trans <|
  (scan_sound segment26496).trans <|
  (scan_sound segment26624).trans <|
  (scan_sound segment26752).trans <|
  (scan_sound segment26880).trans <|
  (scan_sound segment27008).trans <|
  (scan_sound segment27136).trans <|
  (scan_sound segment27264).trans <|
  (scan_sound segment27392).trans <|
  (scan_sound segment27520).trans <|
  (scan_sound segment27648).trans <|
  (scan_sound segment27776).trans <|
  (scan_sound segment27904).trans <|
  (scan_sound segment28032).trans <|
  (scan_sound segment28160).trans <|
  (scan_sound segment28288).trans <|
  (scan_sound segment28416).trans <|
  scan_sound segment28544

end Domino.Motif.Bind.Rule.Real.Stored
