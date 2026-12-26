module

public import Growth1324.Lower.Finite.Sources.SharedList
public import Growth1324.Lower.Finite.Sources.Ranges

/-! # The older list of sources equals the shared one

`Certificate.sources` is read from its own four columns. This module compares it with `Ticks.Real.ps` record by
record. No other module needs it, and nothing here is production data. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.SourceMarks.Equal
open Checker (Mark)
open Certificate

/-- Label, budget and both coordinates of row `i` agree with the record `c`. -/
def sameCell (C B X Y : Column) (i c : ℕ) : Bool :=
  decide (codeOf 15 (C.raw i) = Ticks.unkey 19 (chunk c 0 96) []) && Nat.beq (B.raw i) (chunk c 96 64) &&
    decide (X.get i = near (chunk c 160 48)) && decide (Y.get i = near (chunk c 208 48))

/-- Four columns and a word of marks that agree in every row give the same menu. -/
theorem same_menu {C B X Y : Column} {M n q : ℕ} (h : markScan n M 0 q (sameCell C B X Y) = true)
    (size : n ≤ 64*q) : packed (fun i ↦ codeOf 15 (C.raw i)) B.raw X Y n = Ticks.marksOf M n := by
  rw [packed,Ticks.marksOf]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.mp hi
  have t := markScan_get h hi (by omega) (by omega)
  rw [sameCell,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,decide_eq_true_eq,
    decide_eq_true_eq,chunk_chunk _ _ (show 0+96 ≤ 256 by decide),chunk_chunk _ _ (show 96+64 ≤ 256 by decide),
    chunk_chunk _ _ (show 160+48 ≤ 256 by decide),chunk_chunk _ _ (show 208+48 ≤ 256 by decide),
    ← mark_x,← mark_y,Nat.add_zero] at t
  obtain ⟨⟨⟨c,b⟩,x⟩,y⟩ := t
  have c : codeOf 15 (C.raw i) = (Ticks.markCell M i).1 := c
  have b : B.raw i = (Ticks.markCell M i).2.budget := b
  rw [c,b,x,y]

theorem same_pages :
    markScan 2400 Ticks.Real.marksWord 0 38 (sameCell codeWords budgetWords xs ys) = true := by decide +kernel

/-- **There is one list.** -/
theorem sources_eq : sources = Ticks.Real.ps := by
  rw [show Ticks.Real.ps = Ticks.marksOf Ticks.Real.marksWord 2400 from rfl,Certificate.sources]
  exact same_menu same_pages (by decide)

end Domino.Motif.Bind.SourceMarks.Equal
