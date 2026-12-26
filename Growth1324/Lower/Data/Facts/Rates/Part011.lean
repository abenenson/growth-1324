module

public import Growth1324.Lower.Data.Facts.Rates.Part000

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

private theorem segment45056 : scan allData 128 45056 = true := by decide +kernel
private theorem segment45184 : scan allData 128 45184 = true := by decide +kernel
private theorem segment45312 : scan allData 128 45312 = true := by decide +kernel
private theorem segment45440 : scan allData 128 45440 = true := by decide +kernel
private theorem segment45568 : scan allData 128 45568 = true := by decide +kernel
private theorem segment45696 : scan allData 128 45696 = true := by decide +kernel
private theorem segment45824 : scan allData 128 45824 = true := by decide +kernel
private theorem segment45952 : scan allData 128 45952 = true := by decide +kernel
private theorem segment46080 : scan allData 128 46080 = true := by decide +kernel
private theorem segment46208 : scan allData 128 46208 = true := by decide +kernel
private theorem segment46336 : scan allData 128 46336 = true := by decide +kernel
private theorem segment46464 : scan allData 128 46464 = true := by decide +kernel
private theorem segment46592 : scan allData 128 46592 = true := by decide +kernel
private theorem segment46720 : scan allData 128 46720 = true := by decide +kernel
private theorem segment46848 : scan allData 128 46848 = true := by decide +kernel
private theorem segment46976 : scan allData 128 46976 = true := by decide +kernel
private theorem segment47104 : scan allData 128 47104 = true := by decide +kernel
private theorem segment47232 : scan allData 128 47232 = true := by decide +kernel
private theorem segment47360 : scan allData 128 47360 = true := by decide +kernel
private theorem segment47488 : scan allData 128 47488 = true := by decide +kernel
private theorem segment47616 : scan allData 128 47616 = true := by decide +kernel
private theorem segment47744 : scan allData 128 47744 = true := by decide +kernel
private theorem segment47872 : scan allData 128 47872 = true := by decide +kernel
private theorem segment48000 : scan allData 128 48000 = true := by decide +kernel
private theorem segment48128 : scan allData 128 48128 = true := by decide +kernel
private theorem segment48256 : scan allData 128 48256 = true := by decide +kernel
private theorem segment48384 : scan allData 128 48384 = true := by decide +kernel
private theorem segment48512 : scan allData 128 48512 = true := by decide +kernel
private theorem segment48640 : scan allData 128 48640 = true := by decide +kernel
private theorem segment48768 : scan allData 128 48768 = true := by decide +kernel
private theorem segment48896 : scan allData 128 48896 = true := by decide +kernel
private theorem segment49024 : scan allData 128 49024 = true := by decide +kernel
/-- The rate test passes at places 45056 through 49151. -/
theorem range11 : Places (Pass allData) 45056 49152 :=
  (scan_sound segment45056).trans <|
  (scan_sound segment45184).trans <|
  (scan_sound segment45312).trans <|
  (scan_sound segment45440).trans <|
  (scan_sound segment45568).trans <|
  (scan_sound segment45696).trans <|
  (scan_sound segment45824).trans <|
  (scan_sound segment45952).trans <|
  (scan_sound segment46080).trans <|
  (scan_sound segment46208).trans <|
  (scan_sound segment46336).trans <|
  (scan_sound segment46464).trans <|
  (scan_sound segment46592).trans <|
  (scan_sound segment46720).trans <|
  (scan_sound segment46848).trans <|
  (scan_sound segment46976).trans <|
  (scan_sound segment47104).trans <|
  (scan_sound segment47232).trans <|
  (scan_sound segment47360).trans <|
  (scan_sound segment47488).trans <|
  (scan_sound segment47616).trans <|
  (scan_sound segment47744).trans <|
  (scan_sound segment47872).trans <|
  (scan_sound segment48000).trans <|
  (scan_sound segment48128).trans <|
  (scan_sound segment48256).trans <|
  (scan_sound segment48384).trans <|
  (scan_sound segment48512).trans <|
  (scan_sound segment48640).trans <|
  (scan_sound segment48768).trans <|
  (scan_sound segment48896).trans <|
  scan_sound segment49024

end Domino.Motif.Bind.Rule.Real.Stored
