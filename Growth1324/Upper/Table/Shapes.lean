module

public import Growth1324.Upper.Table.Ranges

@[expose] public section

/-! # The shapes of the trees and the masks of one part

The programs of the gaps go through several trees at the same time. They treat all 256 sites only if the trees are
complete. The first theorem says this for the rows and for the nine trees of upper values. The second theorem says that
the masks of a part are the numbers they should be, for 1153 fields. The kernel proves both by its own calculation. No
number is defined here. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

/-- A tree with `2^n` leaves, all at the same height. -/
def Tree.complete {α : Type} : Nat → Tree α → Bool
  | 0, .leaf _ => true
  | n + 1, .node l r => and (l.complete n) (r.complete n)
  | _, _ => false

theorem shapes_ok : and (rows.complete 8)
    (and (Nat.beq descentBounds.length 9) (descentBounds.all fun t => t.complete 8)) = true := by decide +kernel

theorem part_masks_ok :
    and (and (Nat.beq partMask (repeated 1153 18446744073709551615)) (Nat.beq partOnes (repeated 1153 1)))
      (and (Nat.beq partGuard (repeated 1153 1267650600228229401496703205376))
        (Nat.beq (Nat.add partNonempty 18446744073709551615) partMask)) = true := by decide +kernel

end Growth1324.Upper.Table
