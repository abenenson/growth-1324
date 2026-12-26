module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment40960 : scan allData 128 40960 = true := by decide +kernel
private theorem segment41088 : scan allData 128 41088 = true := by decide +kernel
private theorem segment41216 : scan allData 128 41216 = true := by decide +kernel
private theorem segment41344 : scan allData 128 41344 = true := by decide +kernel
private theorem segment41472 : scan allData 128 41472 = true := by decide +kernel
private theorem segment41600 : scan allData 128 41600 = true := by decide +kernel
private theorem segment41728 : scan allData 128 41728 = true := by decide +kernel
private theorem segment41856 : scan allData 128 41856 = true := by decide +kernel
private theorem segment41984 : scan allData 128 41984 = true := by decide +kernel
private theorem segment42112 : scan allData 128 42112 = true := by decide +kernel
private theorem segment42240 : scan allData 128 42240 = true := by decide +kernel
private theorem segment42368 : scan allData 128 42368 = true := by decide +kernel
private theorem segment42496 : scan allData 128 42496 = true := by decide +kernel
private theorem segment42624 : scan allData 128 42624 = true := by decide +kernel
private theorem segment42752 : scan allData 128 42752 = true := by decide +kernel
private theorem segment42880 : scan allData 128 42880 = true := by decide +kernel
private theorem segment43008 : scan allData 128 43008 = true := by decide +kernel
private theorem segment43136 : scan allData 128 43136 = true := by decide +kernel
private theorem segment43264 : scan allData 128 43264 = true := by decide +kernel
private theorem segment43392 : scan allData 128 43392 = true := by decide +kernel
private theorem segment43520 : scan allData 128 43520 = true := by decide +kernel
private theorem segment43648 : scan allData 128 43648 = true := by decide +kernel
private theorem segment43776 : scan allData 128 43776 = true := by decide +kernel
private theorem segment43904 : scan allData 128 43904 = true := by decide +kernel
private theorem segment44032 : scan allData 128 44032 = true := by decide +kernel
private theorem segment44160 : scan allData 128 44160 = true := by decide +kernel
private theorem segment44288 : scan allData 128 44288 = true := by decide +kernel
private theorem segment44416 : scan allData 128 44416 = true := by decide +kernel
private theorem segment44544 : scan allData 128 44544 = true := by decide +kernel
private theorem segment44672 : scan allData 128 44672 = true := by decide +kernel
private theorem segment44800 : scan allData 128 44800 = true := by decide +kernel
private theorem segment44928 : scan allData 128 44928 = true := by decide +kernel
/-- The rate test passes at places 40960 through 45055. -/
theorem range10 : Places (Pass allData) 40960 45056 :=
  (scan_sound segment40960).trans <|
  (scan_sound segment41088).trans <|
  (scan_sound segment41216).trans <|
  (scan_sound segment41344).trans <|
  (scan_sound segment41472).trans <|
  (scan_sound segment41600).trans <|
  (scan_sound segment41728).trans <|
  (scan_sound segment41856).trans <|
  (scan_sound segment41984).trans <|
  (scan_sound segment42112).trans <|
  (scan_sound segment42240).trans <|
  (scan_sound segment42368).trans <|
  (scan_sound segment42496).trans <|
  (scan_sound segment42624).trans <|
  (scan_sound segment42752).trans <|
  (scan_sound segment42880).trans <|
  (scan_sound segment43008).trans <|
  (scan_sound segment43136).trans <|
  (scan_sound segment43264).trans <|
  (scan_sound segment43392).trans <|
  (scan_sound segment43520).trans <|
  (scan_sound segment43648).trans <|
  (scan_sound segment43776).trans <|
  (scan_sound segment43904).trans <|
  (scan_sound segment44032).trans <|
  (scan_sound segment44160).trans <|
  (scan_sound segment44288).trans <|
  (scan_sound segment44416).trans <|
  (scan_sound segment44544).trans <|
  (scan_sound segment44672).trans <|
  (scan_sound segment44800).trans <|
  scan_sound segment44928

end Domino.Motif.Bind.Rule.Real.Stored
