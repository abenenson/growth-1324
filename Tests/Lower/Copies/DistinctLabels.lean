module

public import Growth1324.Lower.Data.Copies.FirstPage

/-! # Distinct labels on 4,096 real rows

Only the price of distinct labels is measured here. The rows themselves are not tested. One pass reads each key,
compares it with the one before and checks that the label has this key. No two labels are compared. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks
open Rule (codeKey)

/-- One pass over the keys of `n` rows from row `i` on. -/
def keysOk (w v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, u => Nat.ble u v
  | n+1, i, u => (Nat.ble u (cellAt w i).key && codeKey (cellAt w i).label == some (cellAt w i).key) &&
      keysOk w v n (i+1) ((cellAt w i).key+1)

theorem keysOk_law {w v : ℕ} : ∀ {n i u : ℕ}, keysOk w v n i u = true →
    (∀ j, i ≤ j → j < i+n → u ≤ (cellAt w j).key ∧
      codeKey (cellAt w j).label = some (cellAt w j).key) ∧
    ∀ j k, i ≤ j → j < k → k < i+n → (cellAt w j).key < (cellAt w k).key
  | 0, _, _, _ => ⟨fun _ _ _ ↦ by omega,fun _ _ _ _ _ ↦ by omega⟩
  | n+1, i, u, h => by
    rw [keysOk,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
    obtain ⟨all,up⟩ := keysOk_law h.2
    refine ⟨fun j a b ↦ ?_,fun j k a jk b ↦ ?_⟩
    · rcases a.eq_or_lt with rfl|a
      · exact h.1
      · have := all j a (by omega)
        exact ⟨by omega,this.2⟩
    · rcases a.eq_or_lt with rfl|a
      · have := (all k jk (by omega)).1
        omega
      · exact up j k a jk (by omega)

/-- Distinct labels from the one pass, in the form that a sheet asks for. -/
theorem keys_nodup {w v n u : ℕ} (h : keysOk w v n 0 u = true) :
    ((List.range n).map fun i ↦ (cellAt w i).label).Nodup := by
  obtain ⟨all,up⟩ := keysOk_law h
  have ne (i j : ℕ) (ij : i < j) (hj : j < n) : (cellAt w i).label ≠ (cellAt w j).label := by
    intro e
    have a := (all i (Nat.zero_le _) (by omega)).2
    rw [e,(all j (Nat.zero_le _) (by omega)).2,Option.some.injEq] at a
    exact absurd (up i j (Nat.zero_le _) ij (by omega)) (by omega)
  refine List.Nodup.map_on (fun i hi j hj e ↦ ?_) List.nodup_range
  have hi := List.mem_range.mp hi
  have hj := List.mem_range.mp hj
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact absurd e (ne i j l hj)
  · exact l
  · exact absurd e.symm (ne j i l hi)

namespace Real

theorem sample_keys : keysOk sampleWord (2^96) 4096 0 1 = true := by decide +kernel

/-- **4,096 real labels are distinct.** -/
theorem sample_nodup : ((List.range 4096).map fun i ↦ (cellAt sampleWord i).label).Nodup :=
  keys_nodup sample_keys

end Real
end Domino.Motif.Bind.Ticks
