import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryBound

/-! Project a single row or physical lane from its own receipt. No header,
walk or unrelated ticket is needed for these local conclusions. -/
namespace BoundaryParts
open Sharded Signed Assembly

variable {x : Input} {c : Hoist.Cache x} {t : Bool} {j : ℕ}

theorem at_slot (h : Ticket x c t .slots j) (z : Reserve x.data.n)
    (l : Fin (x.data.tiers t).m)
    (inside : (rankSlot (x.data.tiers t) (z,l)).val / 4096 = j) :
    let D := x.data.tiers t
    nearAt D c.values (c.matrices t) z l = true ∧
      placeAt D z l = true ∧ fieldAt D z l = true := by
  have hit := (ticket_iff.mp h).2 _ inside
  simp only [test,onSlots,Equiv.symm_apply_apply] at hit
  exact (combined_iff ..).mp hit

theorem at_row (h : Ticket x c t .rows j) (z : Reserve x.data.n)
    (inside : (rankRow x.data.n z).val / 4096 = j) :
    upAt (x.data.tiers t) c.values (pattern (x.data.tiers t)) z = true := by
  have hit := (ticket_iff.mp h).2 _ inside
  simpa only [test,onRows,Equiv.symm_apply_apply] using hit

theorem owner (h : Complete x c t .slots) (z : Reserve x.data.n)
    (k : Lane (x.data.tiers t).r (x.data.tiers t).k) :
    ∃! j, Ticket x c t .slots j ∧
      (rankSlot (x.data.tiers t) (z,(x.data.tiers t).idx.symm k)).val / 4096 = j := by
  let p := rankLane (x.data.tiers t) (z,k)
  have b := (ownership (j := p.val / 4096)).mpr ⟨p.isLt,rfl⟩
  exact ⟨p.val / 4096,⟨h _ (lt_of_le_of_lt b.1 p.isLt),rfl⟩,fun _ q => q.2.symm⟩

end BoundaryParts
