import Growth1324.Upper.Check.Keys.Production.Starts.OneWindow

/-! A window of 4096 codes checked in 16 stretches of 256. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22

variable {f : Nat → Bool} {j k : Nat}

def stretch (f : Nat → Bool) (a : Nat) : Bool :=
  checkRange (fun i => strict i fun i => Nat.beq i 0 || f i) 8 a 256

theorem sweep_of (h : ∀ k, k < 16 → stretch f (4096*j+256*k) = true) : sweep f j = true := by
  rw [sweep,checkRange_iff]
  refine ⟨by omega,fun i l u => ?_⟩
  have t := h ((i-4096*j)/256) (by omega)
  rw [stretch,checkRange_iff] at t
  exact t.2 i (by omega) (by omega)

/-- Each stretch of a full window is needed. -/
theorem sweep_stretch (full : 4096*j+4096 ≤ 23714) (hk : k < 16) (h : sweep f j = true) :
    stretch f (4096*j+256*k) = true := by
  rw [sweep,checkRange_iff] at h
  rw [stretch,checkRange_iff]
  exact ⟨by omega,fun i l u => h.2 i (by omega) (by omega)⟩

end PriceKey
