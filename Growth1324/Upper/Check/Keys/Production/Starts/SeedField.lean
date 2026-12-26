import Growth1324.Upper.Check.Keys.Production.Store.ComputedRows
import Growth1324.Upper.Check.Keys.Production.Starts.AllWindows

/-! The field `seed` over any packet store that holds the bare words of `J7.one`. -/
namespace PriceKey
open Assembly Sharded Graph.Binding Graph.Binding.KeyPack Word22
open PayTab (Tab)

variable {A B : Tab Nat} {E O : Decode.File}

/-- **All six windows.** `Copied` comes from the scans of all key pieces and is a premise here. -/
theorem seed_family (one : Under 19 J7.one A) (cp : Copied (whole A B E O)) (lab : Nat → Bool) :
    ∀ j, j < 6 → window (fun i => PayShard.seedAt (tables (whole A B E O).store)
      ((whole A B E O).plan lab) (PayShard.code i)) j = true :=
  fun j hj => light_seed (bare_sub (f := 2^193-1) one fun i => by simp only [whole,strict_eq])
    cp lab hj (light_all j hj)

/-- Every code but the empty one reads a stored word. -/
theorem seed_present : ∀ i, i < 23714 → i ≠ 0 → seedJoint.one (indexM (codeM i)) ≠ 0 := by
  intro i hi ne
  have t := all_codes (f := lightM seedJoint) seed_full seed_last i hi
  simp only [codeTest,strict_eq,Bool.or_eq_true,Nat.beq_eq] at t
  exact light_present (t.resolve_left ne)

end PriceKey
