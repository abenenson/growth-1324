import Growth1324.Upper.Check.SiteWalk.Population

/-! Independent groups of adjacent windows can be joined in any bracketing.
The middle cursor is a shared index. No comparison of forest contents is needed. -/
namespace TierWalk
open Sharded Folded.Order

inductive Group (x : Input) (t : Bool) (N cap : ℕ) : ℕ → Cursor → ℕ → Cursor → Prop where
  | one {i k out} : Ticket x t N cap i k out → Group x t N cap i k (i+1) out
  | pair {i j l a b c} : Group x t N cap i a j b → Group x t N cap j b l c →
      Group x t N cap i a l c

variable {x : Input} {t : Bool} {N cap i j l : ℕ} {a b : Cursor}

theorem prepend (h : Group x t N cap i a j b) (tail : Chain x t N cap j b) :
    Chain x t N cap i a := by
  induction h with
  | one ticket => exact .link ticket tail
  | pair _ _ left right => exact left (right tail)

theorem group_iff (inside : i*cap < N) :
    Chain x t N cap i a ↔ ∃ j, N ≤ j*cap ∧ Group x t N cap i a j [] := by
  constructor
  · intro h
    induction h with
    | done le => exact False.elim (not_lt_of_ge le inside)
    | @link i k out ticket tail ih =>
      by_cases last : N ≤ (i+1)*cap
      · have done := chain_sound tail
        rw [Nat.sub_eq_zero_of_le last,run,Option.some.injEq] at done
        subst out
        exact ⟨_,last,.one ticket⟩
      obtain ⟨j,stop,g⟩ := ih (lt_of_not_ge last)
      exact ⟨j,stop,.pair (.one ticket) g⟩
  rintro ⟨j,stop,g⟩
  exact prepend g (.done stop)

theorem unique_cut {u v : Cursor} (h : Joined x t N cap j a b) (g : Joined x t N cap j u v) :
    a = u ∧ b = v := by
  have eq := Option.some.inj (h.1.symm.trans g.1)
  subst u
  exact ⟨rfl,Option.some.inj (h.2.result.symm.trans g.2.result)⟩

/-- After an arbitrary cut in a successful subtree, finishing exactly that
subtree restores the original sibling forest and its parent word. -/
theorem deep_return {f : Update} {p : Test} (childWord parentWord : ℕ)
    (children siblings : Forest) (tail : Cursor)
    (pass : Fused.walkAll f p childWord children = true)
    (split : i + l = (keys children).length)
    (first : run f p i (push childWord children (push parentWord siblings tail)) = some a) :
    run f p l a = some (push parentWord siblings tail) := by
  have h := forest_return childWord children (push parentWord siblings tail) pass
  rw [← split,run_add,first,Option.bind_some] at h
  exact h

variable {d : ContourParts.Directory} {cc : ℕ} {ns : List ℕ}

theorem site_coverage (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Chain x t d.size cap 0 (startStack x t)) (s : Fin x.data.n) :
    let D := x.data.tiers t
    let L := trace x.data.tree (fun _ => D.pack.root) (update x t)
    ∃! i : Fin L.length, ((L.get i).1 = Scan.init x.data.e s ∧ (L.get i).2 = D.word s) ∧
      ∃! j, (j*cap ≤ i.val ∧ i.val < j*cap + span d.size cap j) ∧
        ∃ a b, Joined x t d.size cap j a b := by
  have ok := (walk_iff x t r pos).mp h
  obtain ⟨i,hi,only⟩ := Fused.exact_site _ _ _ _ _ (Fused.validated x r) ok s
  have len := congrArg List.length
    (trace_order x.data.tree (fun _ => (x.data.tiers t).pack.root) (next8 (x.data.tiers t).pack))
  rw [List.length_map,population x r] at len
  exact ⟨i,⟨hi,covered h pos ⟨i.val,i.isLt.trans_eq len⟩⟩,fun k hk => only k hk.1⟩

end TierWalk
