module

public import Growth1324.Lower.Finite.Sources.EightSiteBlocks
public import Growth1324.Lower.Data.Copies.FirstPage
public import Growth1324.Lower.Data.Sites.Discounts

/-! # The shared list of 2,400 sources: presence and ranges

`Ticks.Real.ps` is the only list. It is read from one word of checked bytes. Here every record of that word is
shown to be there, with nothing after the last one, and every point is inside the range of the scores. The shared
discounts have exactly the indices of this list. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SourceMarks.Shared

theorem size : Ticks.Real.ps.length = 2400 := marks_length Ticks.Real.marksWord 2400

/-- No bit is stored after the last record. -/
theorem nothing_after : Nat.beq (Nat.shiftRight Ticks.Real.marksWord (256*2400)) 0 = true := by decide +kernel

theorem range_pages : markScan 2400 Ticks.Real.marksWord 0 38 (fun _ c ↦ rangeCell c) = true := by
  decide +kernel

/-- Key, budget and both coordinates of every source are stored. -/
theorem held (i : Fin Ticks.Real.ps.length) : Held Ticks.Real.marksWord i.val :=
  (range_sound range_pages (by decide) i).1

/-- **The premise `inside` of `finite80_of_parts`** for the shared list. -/
theorem inside : ∀ i : Fin Ticks.Real.ps.length,
    RangeLaw (Ticks.Real.ps.get i).2.x (Ticks.Real.ps.get i).2.y := by
  rw [show Ticks.Real.ps = Ticks.marksOf Ticks.Real.marksWord 2400 from rfl]
  exact fun i ↦ (range_sound range_pages (by decide) i).2

/-- A stored key is the key of the label that is read from it. -/
def keyCell (c : ℕ) : Bool :=
  Rule.codeKey (Ticks.unkey 19 (chunk c 0 96) []) == some (chunk c 0 96)

theorem key_pages : markScan 2400 Ticks.Real.marksWord 0 38 (fun _ c ↦ keyCell c) = true := by decide +kernel

/-- So no digit of a label is lost when it is read. -/
theorem label_key (i : Fin Ticks.Real.ps.length) :
    Rule.codeKey (Ticks.Real.ps.get i).1 = some (chunk Ticks.Real.marksWord (256*i.val) 96) := by
  have hi : i.val < 2400 := i.2.trans_eq size
  have t := markScan_get key_pages hi (by omega) (by omega)
  rw [keyCell,beq_iff_eq,chunk_chunk _ _ (show 0+96 ≤ 256 by decide),Nat.add_zero] at t
  have e : (Ticks.Real.ps.get i).1 = Ticks.unkey 19 (chunk Ticks.Real.marksWord (256*i.val) 96) [] :=
    congrArg Prod.fst (marks_get Ticks.Real.marksWord 2400 i)
  rw [e]
  exact t

/-! ## The shared discounts -/

/-- **Every discount word is read as the numbers in its lanes.** This is `fee_present`. -/
theorem fees_lanes : Lanes SiteWords.Real.fees.get := fun i z hz a ↦ by
  rcases Nat.lt_or_ge i 2400 with hi|hi
  · obtain ⟨y,hy,lane⟩ := SiteWords.Real.fee_present hi
    obtain rfl := Option.some.inj (hz.symm.trans hy)
    exact (lane a).1.value
  · rw [SiteWords.Real.fee_absent hi] at hz
    contradiction

/-- There is a discount word for every source of the list, and for no other index. -/
theorem fee_index (i : ℕ) : (SiteWords.Real.fees.get i).isSome = true ↔ i < Ticks.Real.ps.length := by
  rw [size]
  rcases Nat.lt_or_ge i 2400 with hi|hi
  · obtain ⟨y,hy,_⟩ := SiteWords.Real.fee_present hi
    simp [hy,hi]
  · simp [SiteWords.Real.fee_absent hi,Nat.not_lt.mpr hi]

end Domino.Motif.Bind.SourceMarks.Shared
