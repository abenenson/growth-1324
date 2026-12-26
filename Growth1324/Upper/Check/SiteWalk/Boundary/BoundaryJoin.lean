import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryWindows

/-! Join independently produced subintervals by their endpoints. The
intervals are half open and all the indices are proof parameters. -/
namespace BoundaryParts
open Sharded Graph.Binding.Mask

inductive Batch (x : Input) (c : Hoist.Cache x) (t : Bool) (a : Family) : ℕ → ℕ → Prop where
  | empty {i} : Batch x c t a i i
  | one {i} : Ticket x c t a i → Batch x c t a i (i+1)
  | pair {i j k} : Batch x c t a i j → Batch x c t a j k → Batch x c t a i k

variable {x : Input} {c : Hoist.Cache x} {t : Bool} {a : Family} {i j k : ℕ}

theorem bounded (h : Ticket x c t a j) :
    0 < width (size x t a) j ∧ width (size x t a) j ≤ 4096 ∧
      start j + width (size x t a) j ≤ size x t a := by
  have := (ticket_iff.mp h).1
  unfold width
  omega

theorem unique_window (p : Fin (size x t a)) :
    ∃! j, start j ≤ p.val ∧ p.val < start j + width (size x t a) j := by
  exact ⟨p.val / 4096,ownership.mpr ⟨p.isLt,rfl⟩,fun _ b => (ownership.mp b).2.symm⟩

theorem batch_iff :
    Batch x c t a i k ↔ i ≤ k ∧ ∀ j, i ≤ j → j < k → Ticket x c t a j := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨le_rfl,by intros; omega⟩
    | @one i u =>
      refine ⟨by omega,fun j lo hi => ?_⟩
      rwa [show j = i by omega]
    | @pair i m k _ _ l r =>
      refine ⟨l.1.trans r.1,fun j lo hi => ?_⟩
      exact (lt_or_ge j m).elim (fun b => l.2 j lo b) (fun b => r.2 j b hi)
  rintro ⟨le,h⟩
  induction k, le using Nat.le_induction with
  | base => exact .empty
  | succ k le ih =>
    exact .pair (ih fun j lo hi => h j lo (Nat.lt_succ_of_lt hi)) (.one (h k le (by omega)))

def count (N : ℕ) := (N+4095)/4096

theorem live {N : ℕ} : j < count N ↔ start j < N := by
  unfold count start
  omega

theorem join_iff :
    Batch x c t a 0 (count (size x t a)) ↔ Complete x c t a := by
  rw [batch_iff]
  exact ⟨fun h j b => h.2 j (Nat.zero_le _) (live.mpr b),
    fun h => ⟨Nat.zero_le _,fun j _ b => h j (live.mp b)⟩⟩

theorem covered_once (h : Complete x c t a) (p : Fin (size x t a)) :
    ∃! j, Ticket x c t a j ∧ start j ≤ p.val ∧ p.val < start j + width (size x t a) j := by
  obtain ⟨j,b,one⟩ := unique_window p
  exact ⟨j,⟨h j (lt_of_le_of_lt b.1 p.isLt),b⟩,fun _ u => one _ u.2⟩

end BoundaryParts
