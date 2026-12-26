import Growth1324.Upper.Check.Keys.Production.Store.ComputedRows

/-! A missing key word makes the field `keys` false. An absent word reads as ones, as in the
packet's own store, and names no row. -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22
open PayTab (Tab)

theorem key_absent {S : Store} {i : Nat} (out : 392348 ≤ blk S i) :
    keyOK (tables S) i = false := by
  have gone : fetchBlock (tables S) i = none := by
    unfold fetchBlock
    split
    · change (if blk S i < 392348 then some (blk S i) else none) = none
      rw [ite_eq_right (Nat.not_lt.mpr out)]
    · rfl
  unfold keyOK
  rw [gone]

/-- One refused rank refuses its shard. -/
theorem shard_refused {p : Nat → Bool} {i j : Nat} (l : lo j ≤ i) (u : i < lo j + len j)
    (no : p i = false) : shardOK p j = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have t := checkRange_sound (Bool.and_eq_true_iff.mp h).2 i l u
  rw [no] at t
  cases t

variable {A B : Tab Nat} {E O : Decode.File} {i r : Nat}

/-- **A bare key without a record,** at any rank. -/
theorem one_absent (bare : (operands i).saved = []) (gone : A.get (2^193-1) 19 i = 2^193-1) :
    keyOK (tables (whole A B E O).store) i = false := by
  refine key_absent ?_
  rw [blk,bare]
  change 392348 ≤ Word22.field (strict i fun i => A.get (2^193-1) 19 i) 0
  rw [strict_eq,gone]
  decide

/-- **A lane of an octet without a record,** at any rank. -/
theorem oct_absent {y : Forest} {st : Stack} (saved : (operands i).saved = (y,r)::st) (hr : r < 8)
    (gone : B.get (2^312-1) 19 (i-r) = 2^312-1) :
    keyOK (tables (whole A B E O).store) i = false := by
  refine key_absent ?_
  rw [blk,saved]
  change 392348 ≤ Word22.field (strict (i-r) fun a => B.get (2^312-1) 19 a) r
  rw [strict_eq,gone]
  have all : ∀ r, r < 8 → 392348 ≤ Word22.field (2^312-1) r := by decide +kernel
  exact all r hr

end PriceKey
