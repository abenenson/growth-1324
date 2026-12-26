module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment28672 : scan allData 128 28672 = true := by decide +kernel
private theorem segment28800 : scan allData 128 28800 = true := by decide +kernel
private theorem segment28928 : scan allData 128 28928 = true := by decide +kernel
private theorem segment29056 : scan allData 128 29056 = true := by decide +kernel
private theorem segment29184 : scan allData 128 29184 = true := by decide +kernel
private theorem segment29312 : scan allData 128 29312 = true := by decide +kernel
private theorem segment29440 : scan allData 128 29440 = true := by decide +kernel
private theorem segment29568 : scan allData 128 29568 = true := by decide +kernel
private theorem segment29696 : scan allData 128 29696 = true := by decide +kernel
private theorem segment29824 : scan allData 128 29824 = true := by decide +kernel
private theorem segment29952 : scan allData 128 29952 = true := by decide +kernel
private theorem segment30080 : scan allData 128 30080 = true := by decide +kernel
private theorem segment30208 : scan allData 128 30208 = true := by decide +kernel
private theorem segment30336 : scan allData 128 30336 = true := by decide +kernel
private theorem segment30464 : scan allData 128 30464 = true := by decide +kernel
private theorem segment30592 : scan allData 128 30592 = true := by decide +kernel
private theorem segment30720 : scan allData 128 30720 = true := by decide +kernel
private theorem segment30848 : scan allData 128 30848 = true := by decide +kernel
private theorem segment30976 : scan allData 128 30976 = true := by decide +kernel
private theorem segment31104 : scan allData 128 31104 = true := by decide +kernel
private theorem segment31232 : scan allData 128 31232 = true := by decide +kernel
private theorem segment31360 : scan allData 128 31360 = true := by decide +kernel
private theorem segment31488 : scan allData 128 31488 = true := by decide +kernel
private theorem segment31616 : scan allData 128 31616 = true := by decide +kernel
private theorem segment31744 : scan allData 128 31744 = true := by decide +kernel
private theorem segment31872 : scan allData 128 31872 = true := by decide +kernel
private theorem segment32000 : scan allData 128 32000 = true := by decide +kernel
private theorem segment32128 : scan allData 128 32128 = true := by decide +kernel
private theorem segment32256 : scan allData 128 32256 = true := by decide +kernel
private theorem segment32384 : scan allData 128 32384 = true := by decide +kernel
private theorem segment32512 : scan allData 128 32512 = true := by decide +kernel
private theorem segment32640 : scan allData 128 32640 = true := by decide +kernel
/-- The rate test passes at places 28672 through 32767. -/
theorem range7 : Places (Pass allData) 28672 32768 :=
  (scan_sound segment28672).trans <|
  (scan_sound segment28800).trans <|
  (scan_sound segment28928).trans <|
  (scan_sound segment29056).trans <|
  (scan_sound segment29184).trans <|
  (scan_sound segment29312).trans <|
  (scan_sound segment29440).trans <|
  (scan_sound segment29568).trans <|
  (scan_sound segment29696).trans <|
  (scan_sound segment29824).trans <|
  (scan_sound segment29952).trans <|
  (scan_sound segment30080).trans <|
  (scan_sound segment30208).trans <|
  (scan_sound segment30336).trans <|
  (scan_sound segment30464).trans <|
  (scan_sound segment30592).trans <|
  (scan_sound segment30720).trans <|
  (scan_sound segment30848).trans <|
  (scan_sound segment30976).trans <|
  (scan_sound segment31104).trans <|
  (scan_sound segment31232).trans <|
  (scan_sound segment31360).trans <|
  (scan_sound segment31488).trans <|
  (scan_sound segment31616).trans <|
  (scan_sound segment31744).trans <|
  (scan_sound segment31872).trans <|
  (scan_sound segment32000).trans <|
  (scan_sound segment32128).trans <|
  (scan_sound segment32256).trans <|
  (scan_sound segment32384).trans <|
  (scan_sound segment32512).trans <|
  scan_sound segment32640

end Domino.Motif.Bind.Rule.Real.Stored
