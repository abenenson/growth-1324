module

public import Growth1324.Lower.MaskedJoins.Partition

@[expose] public section

/-! Entering a child forest by X at a Y boundary. The enclosing root
cannot witness a crossing, since no close precedes it in this interval. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)

variable {A H F G : Forest} {a z w i t l e : Nat} {b s : Bits} {prev : Bool}

theorem pre_exists (h : a < size F) : ∃ z, Pre F a z := by
  obtain ⟨i, o⟩ := occ_exists (h.trans_eq (row_count F true).symm)
  obtain ⟨j, p⟩ := (row_balanced F).paired.1 _ (occ_iff.mp o).1
  exact ⟨_, i, j, p, (occ_iff.mp o).2, rfl⟩

theorem pre_unique (h : Pre F a z) (g : Pre F a w) : z = w := by
  obtain ⟨i, j, p, e, rfl⟩ := h
  obtain ⟨k, r, q, f, rfl⟩ := g
  have o : Occ (row F) true a i := occ_iff.mpr ⟨p.ends.1, e⟩
  obtain rfl := occ_unique o (occ_iff.mpr ⟨q.ends.1, f⟩)
  rw [p.unique_close q]

theorem pre_context (h : Pre F a z) (L R : Bits) (eq : row G = L ++ row F ++ R) :
    Pre G (L.count true+a) (L.count true+z) := by
  obtain ⟨i, j, p, rfl, rfl⟩ := h
  unfold Pre
  rw [eq]
  exact ⟨_, _, Growth1324.Forest.Cuts.pair_shift L R p, rank_shift _ _ (p.lt.trans p.bound).le,
    rank_shift _ _ p.bound.le⟩

theorem pre_both (h : a < size (A ++ H)) :
    ∃ z, Pre (A ++ H) a z ∧ Pre (node A :: H) (a+1) (z+1) := by
  rw [size_append] at h
  by_cases lt : a < size A
  · obtain ⟨z, p⟩ := pre_exists lt
    have f := pre_context (G := A ++ H) p [] (row H) (row_append _ _)
    have g := pre_context (G := node A :: H) p [true] (false :: row H)
      (by rw [row_cons, show (node A).val = true :: (row A ++ [false]) from rfl]; simp)
    exact ⟨z, by simpa using f, by simpa [Nat.add_comm] using g⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    obtain ⟨z, p⟩ := pre_exists (F := H) (a := k) (by omega)
    have f := pre_context (G := A ++ H) p (row A) [] (by simp [row_append])
    have g := pre_context (G := node A :: H) p (node A).val [] (by simp [row_cons])
    rw [row_count] at f
    rw [(tree_counts _).1, half_node] at g
    exact ⟨size A + z, f, by simpa [Nat.add_right_comm (size A) 1] using g⟩

theorem occ_y_cons : Occ (true :: s) false l (t+1) ↔ Occ s false l t := by
  simp [occ_iff]

theorem occ_x_cons : Occ (true :: s) true (a+1) (i+1) ↔ Occ s true a i := by
  simp [occ_iff]

theorem legal_entry :
    Legal (node A :: H) G (true :: s) ↔ Legal (A ++ H) G s := by
  have j : Join (node A :: H) G (true :: s) ↔ Join (A ++ H) G s := by
    simp [Join, size_cons, size_append, half_node, Nat.add_right_comm (size A) 1]
  constructor
  · intro h
    have k := j.mp (join_iff.mpr h.1)
    apply guard_legal k
    intro q l t post yt a z i pre xi lo hi
    obtain ⟨w, f, g⟩ := pre_both ((lo.trans hi).trans_le pre.bound)
    obtain rfl := pre_unique pre f
    have b := legal_guard h _ _ _ post (occ_y_cons.mpr yt) _ _ _ g (occ_x_cons.mpr xi)
    simpa [rank, lo, hi] using b
  · intro h
    have k := join_iff.mpr h.1
    apply guard_legal (j.mpr k)
    intro q l t post yt a z i pre xi lo hi
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero a lo)
    | succ t =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        have e := (occ_iff.mp xi).2
        simp only [List.take_succ_cons, List.count_cons_self] at e
        subst a
        have x := occ_x_cons.mp xi
        have lt : rank s true i < size (A ++ H) := by
          rw [← k.1]
          exact (earlier (occ_iff.mp x).1 (Nat.lt_succ_self i)).trans_le (rank_bound _ _ _)
        obtain ⟨w, f, g⟩ := pre_both lt
        obtain rfl := pre_unique g pre
        simp only [rank, List.take_succ_cons, List.count_cons_self,
          Nat.add_lt_add_iff_right] at lo hi
        simpa [rank] using legal_guard h _ _ _ post (occ_y_cons.mp yt) _ _ _ f x lo hi

theorem required_active :
    Required (A ++ H) (A.length + e) b ↔
      (∀ k < size A, b[k]? = some true) ∧ Required H e (b.drop (size A)) := by
  induction A generalizing b with
  | nil => simp [size]
  | cons x A ih =>
    rw [List.cons_append, Required, List.length_cons,
      show A.length+1+e-1 = A.length+e by omega, ih, size_cons, List.drop_drop, ← and_assoc]
    apply and_congr_left'
    constructor
    · rintro ⟨p, q⟩ k hk
      by_cases lt : k < half x
      · exact p k lt (.inr (by omega))
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      simpa using q n (by omega)
    · intro p
      refine ⟨fun k hk _ => p _ (by omega), fun k hk => ?_⟩
      simpa using p (half x+k) (by omega)

/-- All children now count as compulsory roots. An incoming Y may
satisfy the removed root, and the following X has no such credit. -/
theorem local_entry :
    Local (node A :: H) G e prev (true :: s) ↔
      (0 < e → prev = true) ∧ Local (A ++ H) G (A.length + (e-1)) false s := by
  unfold Local
  rw [legal_entry, xMask, yMask, Required, half_node, List.drop_succ_cons, required_active]
  constructor
  · rintro ⟨p, ⟨r, t⟩, y⟩
    refine ⟨fun h => Option.some.inj (r 0 (by omega) (.inr h)), p, ⟨?_, t⟩, y⟩
    exact fun k hk => r (k+1) (by omega) (.inl (by omega))
  · rintro ⟨h, p, ⟨r, t⟩, y⟩
    refine ⟨p, ⟨?_, t⟩, y⟩
    rintro (_ | k) hk z
    · rw [h (by omega)]
      rfl
    · exact r k (by omega)

end Growth1324.Lower.MaskedJoins
