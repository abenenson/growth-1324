import Growth1324.Upper.Check.Keys.Production.Store.BareWords

/-! Altered bare words for each of the six start windows. The altered word is the one that code
`4096 j + 1234` reads. -/
namespace PriceKey
open Graph.Binding Graph.Binding.KeyPack Word22

/-- Change the word at one address. -/
def alter (T : Nat → Nat) (at' : Nat) (f : Nat → Nat) (b : Nat) : Nat :=
  strict b fun b => strict (T b) fun w => cond (Nat.beq b at') (f w) w

/-- The bare word of code `i` changed by `f`. -/
noncomputable def altered (f : Nat → Nat) (i : Nat) : Joint :=
  { seedJoint with one := alter seedJoint.one (indexM (codeM i)) f }

/-- The unchanged words pass at the six codes, so the refusals below come from the change. -/
theorem sound_code : ∀ j, j < 6 → lightM (altered (fun w => w) (4096*j+1234)) (4096*j+1234) = true := by
  decide +kernel

/-- One bit of the copied mask flipped. -/
theorem flip_code : ∀ j, j < 6 →
    lightM (altered (fun w => Nat.xor w (Nat.pow 2 176)) (4096*j+1234)) (4096*j+1234) = false := by
  decide +kernel

/-- The word absent. The packet reads ones there. -/
theorem gone_code : ∀ j, j < 6 →
    lightM (altered (fun _ => 2^193-1) (4096*j+1234)) (4096*j+1234) = false := by
  decide +kernel

theorem flip_refused : ∀ j, j < 6 →
    light (altered (fun w => Nat.xor w (Nat.pow 2 176)) (4096*j+1234)) j = false :=
  fun j hj => sweep_refused (by omega) (by omega) (by omega) (flip_code j hj)

theorem gone_refused : ∀ j, j < 6 →
    light (altered (fun _ => 2^193-1) (4096*j+1234)) j = false :=
  fun j hj => sweep_refused (by omega) (by omega) (by omega) (gone_code j hj)

end PriceKey
