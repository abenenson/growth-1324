import Growth1324.Upper.Check.Basis.Extra.PacketField
import Growth1324.Upper.Check.Basis.Extra.PackedTestSound

/-! From a run of accepted sites to `Good` at each of its sites. -/

namespace ExtraSites
open ExtraShare
open Decode (force_eq each_iff)

theorem basis_entries (j : ℕ) (r : Fin 8) : Small ((column basisWord j).row r) := by
  rw [column_row]
  exact basis_small _ _

/-- **A run accepts all its sites.** The conclusion is the shared test, all 384 inequalities. -/
theorem run_good {a n : ℕ} (h : run a n = true) {i : Fin 16796} (lo : a ≤ i.val)
    (hi : i.val < a+n) : Good i := by
  unfold run at h
  rw [force_eq,widen_eq] at h
  have k := each_iff.mp h (i.val-a) (by omega)
  unfold packedAt at k
  rw [force_eq] at k
  have e : Fin.ofNat 16796 (Nat.add a (i.val-a)) = i := Fin.ext (by
    change (a+(i.val-a)) % 16796 = i.val
    rw [Nat.add_sub_cancel' lo,Nat.mod_eq_of_lt i.isLt])
  rw [e] at k
  exact wide_sound (fun j _ => basis_entries j) k

/-- `m` runs of `n` sites in a row, from site `a` on. -/
theorem runs_good {a n m : ℕ} (hn : 0 < n) (h : ∀ k, k < m → run (a+n*k) n = true)
    {i : Fin 16796} (lo : a ≤ i.val) (hi : i.val < a+n*m) : Good i := by
  have d := Nat.div_add_mod (i.val-a) n
  have r := Nat.mod_lt (i.val-a) hn
  have k : (i.val-a)/n < m := Nat.div_lt_of_lt_mul (by omega)
  exact run_good (h _ k) (by omega) (by omega)

end ExtraSites
