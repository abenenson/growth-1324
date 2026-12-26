module

public import Growth1324.Lower.Finite.Sources.SharedList
meta import Growth1324.Shared.TableCommands

/-! # Block 6: the sites 24 to 27 and 52 to 55, all 2,400 sources paid at power 49

The points and the exponents are read from checked bytes, 153,600 a file: eight columns of 2,400 words, column `s`
for the site `siteAt 6 s`. The menu and the discounts are the shared ones. Each site has two passes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SourceMarks.Block6

noncomputable def points : ℕ := rawNat% "raw/source-points/block6.bin" 19200
noncomputable def expos : ℕ := rawNat% "raw/source-exponents/block6.bin" 19200

/-- Rows `64*P` up to `64*(P+q)` of the shared list at site `s` of this block. -/
noncomputable def pass (s : Fin 8) (P q : ℕ) : Bool :=
  blockScan 49 2400 6 s SiteWords.Real.fees.get Ticks.Real.marksWord points expos P q

theorem first0 : pass 0 0 19 = true := by decide +kernel
theorem second0 : pass 0 19 19 = true := by decide +kernel
theorem first1 : pass 1 0 19 = true := by decide +kernel
theorem second1 : pass 1 19 19 = true := by decide +kernel
theorem first2 : pass 2 0 19 = true := by decide +kernel
theorem second2 : pass 2 19 19 = true := by decide +kernel
theorem first3 : pass 3 0 19 = true := by decide +kernel
theorem second3 : pass 3 19 19 = true := by decide +kernel
theorem first4 : pass 4 0 19 = true := by decide +kernel
theorem second4 : pass 4 19 19 = true := by decide +kernel
theorem first5 : pass 5 0 19 = true := by decide +kernel
theorem second5 : pass 5 19 19 = true := by decide +kernel
theorem first6 : pass 6 0 19 = true := by decide +kernel
theorem second6 : pass 6 19 19 = true := by decide +kernel
theorem first7 : pass 7 0 19 = true := by decide +kernel
theorem second7 : pass 7 19 19 = true := by decide +kernel

/-- No bit is stored after the last column. -/
theorem nothing_after : Nat.beq (Nat.shiftRight points (64*19200)) 0 = true ∧
    Nat.beq (Nat.shiftRight expos (64*19200)) 0 = true := by decide +kernel

/-- **All sources are stored and paid at the eight sites of this block.** -/
theorem all : ∀ (s : Fin 8) (i : Fin Ticks.Real.ps.length),
    Settled Ticks.Real.ps 49 (siteAt 6 s) SiteWords.Real.fees.get (columnOf 2400 points s.val)
      (columnOf 2400 expos s.val) i
  | 0 => fun i ↦ settle Shared.fees_lanes first0 second0 (by decide) i
  | 1 => fun i ↦ settle Shared.fees_lanes first1 second1 (by decide) i
  | 2 => fun i ↦ settle Shared.fees_lanes first2 second2 (by decide) i
  | 3 => fun i ↦ settle Shared.fees_lanes first3 second3 (by decide) i
  | 4 => fun i ↦ settle Shared.fees_lanes first4 second4 (by decide) i
  | 5 => fun i ↦ settle Shared.fees_lanes first5 second5 (by decide) i
  | 6 => fun i ↦ settle Shared.fees_lanes first6 second6 (by decide) i
  | 7 => fun i ↦ settle Shared.fees_lanes first7 second7 (by decide) i

end Domino.Motif.Bind.SourceMarks.Block6
