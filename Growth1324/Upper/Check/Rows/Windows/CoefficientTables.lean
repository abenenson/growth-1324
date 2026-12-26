import Growth1324.Upper.Check.Rows.Windows.ChunkSets
import Growth1324.Upper.Check.Rows.Windows.TierTables
import Growth1324.Upper.Check.Production.CoefficientFile

/-! The stored tables of both tiers are those of the coefficient file.

Every row test reads `tables`. `tables_alike` proves that each entry read by a row equals the entry
computed from `PacketJoin.mapsFile`, the one coefficient file of the upper bound. The comparison is
exact and covers both tiers, so nothing about the stored numerals is assumed. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode
open P9Leaf (each)
set_option maxRecDepth 100000

noncomputable section
/-- Files without records over the coefficient file. -/
def coefficients : Files :=
  { filesOf ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ with
    maps := PacketJoin.mapsFile }

/-- The stored rows of slot `s` equal the computed ones. -/
def sameA (t : Bool) (s : Nat) : Bool :=
  each (fun j => Nat.beq ((tablesOf coefficients t).A s j) ((tables t).A s j)) (colsOf t)
/-- The stored extra coefficients of slot `s` equal the computed ones. -/
def sameR (t : Bool) (s : Nat) : Bool :=
  each (fun l => Nat.beq ((tablesOf coefficients t).R s l) ((tables t).R s l)) 48
/-- The stored constant vectors equal the computed ones. -/
def sameC (t : Bool) : Bool :=
  each (fun s => Nat.beq ((tablesOf coefficients t).c s) ((tables t).c s)) 8
/-- The stored square table equals the computed one. -/
def sameH (t : Bool) : Bool :=
  each (fun c => decide ((tablesOf coefficients t).H c = (tables t).H c)) (Nat.mul 8 (colsOf t))
/-- The stored scales equal the computed ones. -/
def sameS (t : Bool) : Bool :=
  each (fun c => decide ((tablesOf coefficients t).a c = (tables t).a c)) (Nat.mul 8 (colsOf t))
end

/-- Fine tier, slot 0. -/
theorem fine_A0 : sameA false 0 = true := by decide +kernel
/-- Fine tier, slot 1. -/
theorem fine_A1 : sameA false 1 = true := by decide +kernel
/-- Fine tier, slot 2. -/
theorem fine_A2 : sameA false 2 = true := by decide +kernel
/-- Fine tier, slot 3. -/
theorem fine_A3 : sameA false 3 = true := by decide +kernel
/-- Fine tier, slot 4. -/
theorem fine_A4 : sameA false 4 = true := by decide +kernel
/-- Fine tier, slot 5. -/
theorem fine_A5 : sameA false 5 = true := by decide +kernel
/-- Fine tier, slot 6. -/
theorem fine_A6 : sameA false 6 = true := by decide +kernel
/-- Fine tier, slot 7. -/
theorem fine_A7 : sameA false 7 = true := by decide +kernel
/-- Coarse tier, all slots. -/
theorem coarse_A : each (sameA true) 8 = true := by decide +kernel
/-- Extra coefficients, fine tier. -/
theorem fine_R : each (sameR false) 8 = true := by decide +kernel
/-- Extra coefficients, coarse tier. -/
theorem coarse_R : each (sameR true) 8 = true := by decide +kernel
/-- Constant vectors, fine tier. -/
theorem fine_C : sameC false = true := by decide +kernel
/-- Constant vectors, coarse tier. -/
theorem coarse_C : sameC true = true := by decide +kernel
/-- Square table, fine tier. -/
theorem fine_H : sameH false = true := by decide +kernel
/-- Square table, coarse tier. -/
theorem coarse_H : sameH true = true := by decide +kernel
/-- Scales, fine tier. -/
theorem fine_S : sameS false = true := by decide +kernel
/-- Scales, coarse tier. -/
theorem coarse_S : sameS true = true := by decide +kernel

/-- The rows of the table, both tiers. -/
theorem all_A : ∀ t s, s < 8 → sameA t s = true
  | true, s, hs => each_iff.mp coarse_A s hs
  | false, 0, _ => fine_A0
  | false, 1, _ => fine_A1
  | false, 2, _ => fine_A2
  | false, 3, _ => fine_A3
  | false, 4, _ => fine_A4
  | false, 5, _ => fine_A5
  | false, 6, _ => fine_A6
  | false, 7, _ => fine_A7
  | false, _+8, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left _ _))
/-- The extra coefficients, both tiers. -/
theorem all_R : ∀ t s, s < 8 → sameR t s = true
  | true, s, hs => each_iff.mp coarse_R s hs
  | false, s, hs => each_iff.mp fine_R s hs
/-- The constant vectors, both tiers. -/
theorem all_C : ∀ t, sameC t = true
  | true => coarse_C
  | false => fine_C
/-- The square table, both tiers. -/
theorem all_H : ∀ t, sameH t = true
  | true => coarse_H
  | false => fine_H
/-- The scales, both tiers. -/
theorem all_S : ∀ t, sameS t = true
  | true => coarse_S
  | false => fine_S

/-- **The stored tables are those of the coefficient file,** at every entry that a row reads. -/
theorem tables_alike {F : Files} (e : F.maps = PacketJoin.mapsFile) (t : Bool) :
    Alike t (tablesOf F t) (tables t) := by
  have m : F.maps = coefficients.maps := e
  rw [tables_same m t]
  exact ⟨fun s hs j hj => Nat.eq_of_beq_eq_true (each_iff.mp (all_A t s hs) j hj),
    fun s hs => Nat.eq_of_beq_eq_true (each_iff.mp (all_C t) s hs),
    fun s hs l hl => Nat.eq_of_beq_eq_true (each_iff.mp (all_R t s hs) l hl),
    fun c hc => of_decide_eq_true (each_iff.mp (all_H t) c hc),
    fun c hc => of_decide_eq_true (each_iff.mp (all_S t) c hc)⟩

end Growth1324.Upper.Check.Rows.Windows
