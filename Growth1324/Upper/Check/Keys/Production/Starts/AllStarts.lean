import Growth1324.Upper.Check.Keys.Production.Starts.Stretches
import Growth1324.Upper.Check.Keys.Production.Starts.WindowFromWords

/-! All 23714 payment starts from 92 stretches of 256 codes and one of 162. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22

variable {f : Nat → Bool}

/-- The test of one code. Code 0 is the empty word and needs no read. -/
def codeTest (f : Nat → Bool) (i : Nat) : Bool := strict i fun i => Nat.beq i 0 || f i

theorem all_codes
    (full : ∀ m, m < 46 → ∀ k, k < 2 → stretch f (512*m+256*k) = true)
    (last : checkRange (fun i => strict i fun i => Nat.beq i 0 || f i) 8 23552 162 = true) :
    ∀ i, i < 23714 → codeTest f i = true := by
  intro i hi
  by_cases h : i < 23552
  · have t := full (i/512) (by omega) (i%512/256) (by omega)
    rw [stretch,checkRange_iff] at t
    exact t.2 i (by omega) (by omega)
  · exact (checkRange_iff.mp last).2 i (by omega) (by omega)

theorem all_sweeps (h : ∀ i, i < 23714 → codeTest f i = true) :
    ∀ j, j < 6 → sweep f j = true := by
  intro j hj
  rw [sweep,checkRange_iff]
  exact ⟨by omega,fun i l u => h i (by omega)⟩

/-- One refused code refuses its window. -/
theorem sweep_refused {i j : Nat} (l : 4096*j ≤ i) (u : i < 4096*j + min 4096 (23714-4096*j))
    (ne : i ≠ 0) (no : f i = false) : sweep f j = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rw [sweep,checkRange_iff] at h
  have t := h.2 i l u
  simp only [strict_eq,Bool.or_eq_true,Nat.beq_eq] at t
  rcases t with e | e
  · exact ne e
  · rw [no] at e
    cases e

/-- Passing `lightM` implies a nonzero source word. -/
theorem light_present {J : Joint} {i : Nat} (h : lightM J i = true) :
    J.one (indexM (codeM i)) ≠ 0 := by
  intro e
  simp only [lightM,strict_eq,e,Nat.zero_testBit,Bool.and_false] at h
  cases h

end PriceKey
