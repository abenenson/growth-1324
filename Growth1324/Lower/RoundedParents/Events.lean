module

public import Growth1324.Lower.RoundedParents.Encoding

@[expose] public section

/-! Recover the compressed event and the two cuts around its homogeneous run. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
open Growth1324.Forest.Cuts (rank)
variable {d : Runs} {x : Bool} {a i : ℕ}

theorem locate (h : (expand d)[i]? = some x) :
    ∃ p q : Runs, ∃ k j : ℕ, d = p ++ (x,k) :: q ∧
      i = (expand p).length + j ∧ j ≤ k := by
  induction d generalizing i with
  | nil => contradiction
  | cons r d ih =>
    obtain ⟨y,k⟩ := r
    change (List.replicate (k+1) y ++ expand d)[i]? = some x at h
    by_cases le : i ≤ k
    · rw [List.getElem?_append_left (by simp [le])] at h
      have e : y = x := by simpa [le] using h
      subst x
      exact ⟨[], d, k, i, rfl, (Nat.zero_add _).symm, le⟩
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h
    obtain ⟨p,q,m,j,rfl,e,l⟩ := ih h
    refine ⟨(y,k) :: p, q, m, j, rfl, ?_, l⟩
    rw [expand_cons, List.length_cons, List.length_append, List.length_replicate]
    omega

theorem event (h : Occ (expand d) x a i) :
    ∃ t, ∃ u v w r : List ℕ, ∃ k j : ℕ, Occ (bits d) x u.length t ∧
      side x d = u ++ k :: v ∧ a = width u + j ∧ j ≤ k ∧
      side (!x) d = w ++ r ∧ rank (expand d) (!x) i = width w ∧
      rank (bits d) (!x) t = w.length := by
  obtain ⟨p,q,k,j,rfl,rfl,le⟩ := locate (occ_iff.mp h).1
  have e := (occ_iff.mp h).2
  have cut (y : Bool) :
      rank (expand (p ++ (x,k) :: q)) y ((expand p).length + j) =
        width (side y p) + (List.replicate j x).count y := by
    rw [rank, expand_append, List.take_length_add_append]
    change ((expand p ++ (List.replicate (k+1) x ++ expand q).take j).count y) = _
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega), List.count_append, expand_count]
  refine ⟨(bits p).length, side x p, side x q, side (!x) p, side (!x) q, k, j,
    ?_, ?_, ?_, le, ?_, ?_, ?_⟩
  · rw [bits_append]
    exact ⟨bits p, bits q, rfl, bits_count p x, rfl⟩
  · simp [side]
  · rw [← e]
    exact (cut x).trans (by rw [List.count_replicate_self])
  · cases x <;> simp [side]
  · rw [cut]
    cases x <;> simp [List.count_replicate]
  · rw [rank, bits_append, List.take_left, bits_count]

theorem cut_last {u v : List ℕ} (h : 0 < width u) :
    Occ (heads (u ++ v).reverse) true ((u ++ v).length - u.length)
      (width (u ++ v) - width u) := by
  rw [List.reverse_append, List.length_append, width_append,
    show u.length + v.length - u.length = v.reverse.length by rw [List.length_reverse]; omega,
    show width u + width v - width u = width v.reverse by rw [width_rev]; omega]
  apply next_run
  rw [width_append, width_rev, width_rev]
  omega

theorem through_last (u v : List ℕ) {k j : ℕ} (le : j ≤ k) :
    rank (heads (u ++ k :: v).reverse) true
      (width (u ++ k :: v) - (width u + j + 1) + 1) =
        (u ++ k :: v).length - (u.length+1) + 1 := by
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    width_append, List.length_append, List.length_cons]
  change rank _ _ (width u + (k+1 + width v) - (width u + j + 1) + 1) = _
  rw [show width u + (k+1 + width v) - (width u+j+1) = width v.reverse + (k-j) by
        rw [width_rev]; omega, through_run _ _ (by omega), List.length_reverse]
  omega

end Growth1324.Lower.RoundedParents
