module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment8192 : scan allData 128 8192 = true := by decide +kernel
private theorem segment8320 : scan allData 128 8320 = true := by decide +kernel
private theorem segment8448 : scan allData 128 8448 = true := by decide +kernel
private theorem segment8576 : scan allData 128 8576 = true := by decide +kernel
private theorem segment8704 : scan allData 128 8704 = true := by decide +kernel
private theorem segment8832 : scan allData 128 8832 = true := by decide +kernel
private theorem segment8960 : scan allData 128 8960 = true := by decide +kernel
private theorem segment9088 : scan allData 128 9088 = true := by decide +kernel
private theorem segment9216 : scan allData 128 9216 = true := by decide +kernel
private theorem segment9344 : scan allData 128 9344 = true := by decide +kernel
private theorem segment9472 : scan allData 128 9472 = true := by decide +kernel
private theorem segment9600 : scan allData 128 9600 = true := by decide +kernel
private theorem segment9728 : scan allData 128 9728 = true := by decide +kernel
private theorem segment9856 : scan allData 128 9856 = true := by decide +kernel
private theorem segment9984 : scan allData 128 9984 = true := by decide +kernel
private theorem segment10112 : scan allData 128 10112 = true := by decide +kernel
private theorem segment10240 : scan allData 128 10240 = true := by decide +kernel
private theorem segment10368 : scan allData 128 10368 = true := by decide +kernel
private theorem segment10496 : scan allData 128 10496 = true := by decide +kernel
private theorem segment10624 : scan allData 128 10624 = true := by decide +kernel
private theorem segment10752 : scan allData 128 10752 = true := by decide +kernel
private theorem segment10880 : scan allData 128 10880 = true := by decide +kernel
private theorem segment11008 : scan allData 128 11008 = true := by decide +kernel
private theorem segment11136 : scan allData 128 11136 = true := by decide +kernel
private theorem segment11264 : scan allData 128 11264 = true := by decide +kernel
private theorem segment11392 : scan allData 128 11392 = true := by decide +kernel
private theorem segment11520 : scan allData 128 11520 = true := by decide +kernel
private theorem segment11648 : scan allData 128 11648 = true := by decide +kernel
private theorem segment11776 : scan allData 128 11776 = true := by decide +kernel
private theorem segment11904 : scan allData 128 11904 = true := by decide +kernel
private theorem segment12032 : scan allData 128 12032 = true := by decide +kernel
private theorem segment12160 : scan allData 128 12160 = true := by decide +kernel
/-- The rate test passes at places 8192 through 12287. -/
theorem range2 : Places (Pass allData) 8192 12288 :=
  (scan_sound segment8192).trans <|
  (scan_sound segment8320).trans <|
  (scan_sound segment8448).trans <|
  (scan_sound segment8576).trans <|
  (scan_sound segment8704).trans <|
  (scan_sound segment8832).trans <|
  (scan_sound segment8960).trans <|
  (scan_sound segment9088).trans <|
  (scan_sound segment9216).trans <|
  (scan_sound segment9344).trans <|
  (scan_sound segment9472).trans <|
  (scan_sound segment9600).trans <|
  (scan_sound segment9728).trans <|
  (scan_sound segment9856).trans <|
  (scan_sound segment9984).trans <|
  (scan_sound segment10112).trans <|
  (scan_sound segment10240).trans <|
  (scan_sound segment10368).trans <|
  (scan_sound segment10496).trans <|
  (scan_sound segment10624).trans <|
  (scan_sound segment10752).trans <|
  (scan_sound segment10880).trans <|
  (scan_sound segment11008).trans <|
  (scan_sound segment11136).trans <|
  (scan_sound segment11264).trans <|
  (scan_sound segment11392).trans <|
  (scan_sound segment11520).trans <|
  (scan_sound segment11648).trans <|
  (scan_sound segment11776).trans <|
  (scan_sound segment11904).trans <|
  (scan_sound segment12032).trans <|
  scan_sound segment12160

end Domino.Motif.Bind.Rule.Real.Stored
