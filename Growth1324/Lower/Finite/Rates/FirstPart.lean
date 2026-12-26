module

public import Growth1324.Lower.Data.Rates.Part000
public import Growth1324.Lower.Finite.Rates.RateTest

set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def pilotData := read part0

private theorem segment0 : scan pilotData 256 0 = true := by decide +kernel
private theorem segment256 : scan pilotData 256 256 = true := by decide +kernel
private theorem segment512 : scan pilotData 256 512 = true := by decide +kernel
private theorem segment768 : scan pilotData 256 768 = true := by decide +kernel
private theorem segment1024 : scan pilotData 256 1024 = true := by decide +kernel
private theorem segment1280 : scan pilotData 256 1280 = true := by decide +kernel
private theorem segment1536 : scan pilotData 256 1536 = true := by decide +kernel
private theorem segment1792 : scan pilotData 256 1792 = true := by decide +kernel
private theorem segment2048 : scan pilotData 256 2048 = true := by decide +kernel
private theorem segment2304 : scan pilotData 256 2304 = true := by decide +kernel
private theorem segment2560 : scan pilotData 256 2560 = true := by decide +kernel
private theorem segment2816 : scan pilotData 256 2816 = true := by decide +kernel
private theorem segment3072 : scan pilotData 256 3072 = true := by decide +kernel
private theorem segment3328 : scan pilotData 256 3328 = true := by decide +kernel
private theorem segment3584 : scan pilotData 256 3584 = true := by decide +kernel
private theorem segment3840 : scan pilotData 256 3840 = true := by decide +kernel
/-- The first 4,096 rate records pass the positional tests, combining sixteen scans of 256 records each. -/
theorem range0 : Places (Pass pilotData) 0 4096 :=
  (scan_sound segment0).trans <|
  (scan_sound segment256).trans <|
  (scan_sound segment512).trans <|
  (scan_sound segment768).trans <|
  (scan_sound segment1024).trans <|
  (scan_sound segment1280).trans <|
  (scan_sound segment1536).trans <|
  (scan_sound segment1792).trans <|
  (scan_sound segment2048).trans <|
  (scan_sound segment2304).trans <|
  (scan_sound segment2560).trans <|
  (scan_sound segment2816).trans <|
  (scan_sound segment3072).trans <|
  (scan_sound segment3328).trans <|
  (scan_sound segment3584).trans <|
  scan_sound segment3840

theorem pilot_nil : PackedSite.nilOK (book pilotData) = true := by
  apply root_ok
  decide +kernel

theorem pilot_rows {i : ℕ} (hi : i < 4096) :
    PackedSite.ratesOK (book pilotData) (label i) = true :=
  row_ok (by omega) (range0 i (Nat.zero_le _) hi)

end Domino.Motif.Bind.Rule.Real.Stored
