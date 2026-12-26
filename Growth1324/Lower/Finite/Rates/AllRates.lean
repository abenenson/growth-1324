module

public import Growth1324.Lower.Data.Facts.Rates.Part000
public import Growth1324.Lower.Data.Facts.Rates.Part001
public import Growth1324.Lower.Data.Facts.Rates.Part002
public import Growth1324.Lower.Data.Facts.Rates.Part003
public import Growth1324.Lower.Data.Facts.Rates.Part004
public import Growth1324.Lower.Data.Facts.Rates.Part005
public import Growth1324.Lower.Data.Facts.Rates.Part006
public import Growth1324.Lower.Data.Facts.Rates.Part007
public import Growth1324.Lower.Data.Facts.Rates.Part008
public import Growth1324.Lower.Data.Facts.Rates.Part009
public import Growth1324.Lower.Data.Facts.Rates.Part010
public import Growth1324.Lower.Data.Facts.Rates.Part011
public import Growth1324.Lower.Data.Facts.Rates.Part012
public import Growth1324.Lower.Data.Facts.Rates.Part013
public import Growth1324.Lower.Data.Facts.Rates.Part014

/-! One rate table for all labels, both modes and all sites. The position interface
lets a page use the stored columns without computing a lookup by code. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real
open PackedSite Stored

theorem rate_ranges : Places (Pass allData) 0 60000 :=
  rangeFirst.trans <| range1.trans <|
  range2.trans <|
  range3.trans <|
  range4.trans <|
  range5.trans <|
  range6.trans <|
  range7.trans <|
  range8.trans <|
  range9.trans <|
  range10.trans <|
  range11.trans <|
  range12.trans <|
  range13.trans <|
  range14

/-- Presence of the actual row and of its promotion. Both tags differ from the missing value. -/
theorem rate_present {i : ℕ} (hi : i < 60000) :
    (tag (allData i) = i+1 ∧ tag (allData (parent i)) = parent i+1) ∧
    nameKey (allData i) = key i :=
  identity_of_pass (rate_ranges i (Nat.zero_le _) hi)

theorem rate_label {i : ℕ} (hi : i < 60000) :
    codeKey (Context.code (label i)) = some (nameKey (allData i)) := by
  rw [(rate_present hi).2]
  exact label_key hi

noncomputable def commonRates : RateTable := ratesOf (book allData)
noncomputable def ratePos (b : Bool) (i d : ℕ) : ℕ := wide (rateAt (row (allData i)) b d)
noncomputable def upperPos (i d : ℕ) : ℕ := wide (upperAt (row (allData i)) d)
noncomputable def capPos (i d : ℕ) : ℕ := wide (capAt (row (allData i)) d)
noncomputable def capHeader (i d : ℕ) : ℕ := header7 (allData i) d

theorem common_rate (b : Bool) {i : ℕ} (hi : i < 60000) (d : ℕ) :
    commonRates.rate b (label i) d = (ratePos b i d : ℤ) :=
  congrArg (fun j ↦ (ratePos b j d : ℤ)) (pos_label hi)

theorem common_upper {i : ℕ} (hi : i < 60000) (d : ℕ) :
    commonRates.upper (label i) d = (upperPos i d : ℤ) :=
  congrArg (fun j ↦ (upperPos j d : ℤ)) (pos_label hi)

theorem common_cap {i : ℕ} (hi : i < 60000) (d : ℕ) :
    commonRates.cap (label i) d = (capPos i d : ℤ) :=
  congrArg (fun j ↦ (capPos j d : ℤ)) (pos_label hi)

theorem header_read {i d : ℕ} (hi : i < 60000) (hd : d < 5) :
    capPos i d = wide (capFrom (capHeader i d) d) :=
  congrArg wide (depth_sound (depth_of_pass (rate_ranges i (Nat.zero_le _) hi) hd)).1.1

theorem rate_nil : nilOK (book allData) = true := by
  apply Stored.root_ok
  decide +kernel

theorem common_law : RateLaw menu commonRates := Stored.law rate_ranges rate_nil

theorem common_nil_caps :
    commonRates.cap .nil 0 = 21481458000000000 ∧ commonRates.cap .nil 1 = 14397569000000000 := by
  rw [← label_zero, common_cap (i := 0) (by decide), common_cap (i := 0) (by decide)]
  decide +kernel

theorem common_limits : commonRates.cap .nil 0 ≤ 23270714430183333 ∧
    commonRates.cap .nil 1 ≤ 23270714430183333 := by
  rw [common_nil_caps.1,common_nil_caps.2]
  decide +kernel

theorem common_banded : Banded commonRates := banded_iff.mpr common_limits

theorem common_leaf (b : Bool) : commonRates.rate b Eight.leaf 0 = 15233849765520000 := by
  change commonRates.rate b (.node .nil .nil) 0 = _
  rw [← label_one, common_rate b (i := 1) (by decide)]
  cases b <;> decide +kernel

end Domino.Motif.Bind.Rule.Real
