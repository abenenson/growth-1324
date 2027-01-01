module

public import Growth1324.Forest.Cuts

@[expose] public section

/-! Localizing witnesses in concatenations of partial contours. -/
namespace Growth1324.Forest.ReflectedEdge
open Trace Bundle Cuts

variable {a b : Triple} {x : Bool} {s t i j : Nat} {u v : Bits}

theorem agree_append (ha : Bundle.Agree a) (hb : Bundle.Agree b) :
    Bundle.Agree (appendTriple a b) := by
  simp only [Bundle.Agree, appendTriple, List.count_append, ha.1, ha.2, hb.1, hb.2, and_self]

theorem aligned_bounds (h : Aligned a x s i) :
    s < a.shuffle.length ∧ i < (track a x).length := by
  obtain ⟨_, p, q⟩ := h
  exact ⟨(List.getElem?_eq_some_iff.mp (occ_iff.mp p).1).choose,
    (List.getElem?_eq_some_iff.mp (occ_iff.mp q).1).choose⟩

theorem aligned_split (ha : Bundle.Agree a) (hb : Bundle.Agree b)
    (h : Aligned (appendTriple a b) x s i) :
    Aligned a x s i ∨ ∃ r k, s = a.shuffle.length + r ∧ i = (track a x).length + k ∧
      Aligned b x r k := by
  have ev : (a.shuffle ++ b.shuffle)[s]? = some x := (occ_iff.mp h.choose_spec.1).1
  have uniq {k : Nat} (hk : Aligned (appendTriple a b) x s k) : i = k :=
    ((agree_append ha hb).align (s := s) (x := x) ev).unique h hk
  have tr : track (appendTriple a b) x = track a x ++ track b x := by cases x <;> rfl
  by_cases hs : s < a.shuffle.length
  · rw [List.getElem?_append_left hs] at ev
    obtain ⟨k, hk, _⟩ := ha.align ev
    have eq : i = k := by
      apply uniq
      obtain ⟨n, p, q⟩ := hk
      refine ⟨n, ?_, ?_⟩
      · simpa [appendTriple] using occ_shift [] b.shuffle p
      · rw [tr]
        simpa using occ_shift [] (track b x) q
    exact Or.inl (eq.symm ▸ hk)
  · rw [List.getElem?_append_right (by omega)] at ev
    obtain ⟨k, hk, _⟩ := hb.align ev
    have e : s = a.shuffle.length + (s - a.shuffle.length) := by omega
    refine Or.inr ⟨_, k, e, uniq ?_, hk⟩
    obtain ⟨n, p, q⟩ := hk
    have c : a.shuffle.count x = (track a x).count x := by
      cases x
      · exact ha.2.symm
      · exact ha.1.symm
    refine ⟨a.shuffle.count x + n, ?_, ?_⟩
    · rw [e]
      simpa only [appendTriple, List.append_nil] using occ_shift a.shuffle [] p
    · rw [tr, c]
      simpa only [List.append_nil] using occ_shift (track a x) [] q

theorem aligned_head (ha : Bundle.Agree a) (hb : Bundle.Agree b)
    (h : Aligned (appendTriple a b) x s i)
    (lt : s < a.shuffle.length ∨ i < (track a x).length) : Aligned a x s i := by
  rcases aligned_split ha hb h with p | ⟨_, _, e, f, _⟩
  · exact p
  · omega

theorem aligned_tail (ha : Bundle.Agree a) (hb : Bundle.Agree b)
    (h : Aligned (appendTriple a b) x s i)
    (le : a.shuffle.length ≤ s ∨ (track a x).length ≤ i) :
    ∃ r k, s = a.shuffle.length + r ∧ i = (track a x).length + k ∧ Aligned b x r k := by
  refine (aligned_split ha hb h).resolve_left fun p => ?_
  obtain ⟨_, _⟩ := aligned_bounds p
  omega

theorem pair_head (e : j < u.length) : Pair (u ++ v) i j ↔ Pair u i j := by
  simpa using pair_factor_iff [] u v (i := i) e

theorem pair_tail :
    Pair (u ++ v) (u.length+i) (u.length+j) ↔ Pair v i j := by
  by_cases h : j < v.length
  · simpa using pair_factor_iff u v [] (i := i) h
  · exact iff_of_false (fun p => by have := p.bound; rw [List.length_append] at this; omega)
      (fun p => h p.bound)

theorem closes (h : Prefix u) (e : u[j]? = some false) : ∃ i, Pair u i j := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp e
  have lo := h (j+1) hj
  have z : height u 0 = 0 := by simp [height, balance]
  have st := (height_step u hj).resolve_left (by simp [e])
  have pos : 0 < j := by by_contra! hn; have := Nat.eq_zero_of_le_zero hn; subst j; omega
  obtain ⟨k, _, p⟩ := close_from e pos (z.le.trans lo)
  exact ⟨k, p⟩

theorem late_head (ha : Bundle.Agree a) (hb : Bundle.Agree b) (ai : Aligned a true s i)
    (l : UnmatchedOpen (appendTriple a b).first i ∨ Late (appendTriple a b) i t) :
    UnmatchedOpen a.first i ∨ Late a i t := by
  by_cases h : ∃ q, Pair a.first i q
  · obtain ⟨q, p⟩ := h
    have pp : Pair (a.first ++ b.first) i q := (pair_head p.bound).mpr p
    rcases l with un | ⟨w, k, q', r, tw, ak, outer, inner, ik, rq⟩
    · exact False.elim (un.2 ⟨_, pp⟩)
    have eq := pp.unique_close outer
    subst q'
    have kr := inner.lt
    have qb := p.bound
    exact Or.inr ⟨w, k, q, r, tw, aligned_head ha hb ak (Or.inr (show k < a.first.length by omega)),
      p, (pair_head (rq.trans qb)).mp inner, ik, rq⟩
  · exact Or.inl ⟨(occ_iff.mp ai.choose_spec.2).1, h⟩

theorem early_head (ha : Bundle.Agree a) (hb : Bundle.Agree b) (hj : j < a.second.length)
    (e : Early (appendTriple a b) j s) : Early a j s := by
  obtain ⟨w, k, p, r, ws, ak, outer, inner, pr, kj⟩ := e
  exact ⟨w, k, p, r, ws, aligned_head ha hb ak (Or.inr (kj.trans hj)),
    (pair_head hj).mp outer, (pair_head (kj.trans hj)).mp inner, pr, kj⟩

theorem late_tail (ha : Bundle.Agree a) (hb : Bundle.Agree b)
    (l : UnmatchedOpen (appendTriple a b).first (a.first.length+i) ∨
      Late (appendTriple a b) (a.first.length+i) (a.shuffle.length+t)) :
    UnmatchedOpen b.first i ∨ Late b i t := by
  rcases l with un | ⟨w, k, q, r, tw, ak, outer, inner, ik, rq⟩
  · have op : (a.first ++ b.first)[a.first.length+i]? = some true := un.1
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at op
    exact Or.inl ⟨op, fun ⟨_, p⟩ => un.2 ⟨_, pair_tail.mpr p⟩⟩
  obtain ⟨w', k', rfl, ek, ak'⟩ := aligned_tail ha hb ak (Or.inl (by omega))
  change k = a.first.length + k' at ek
  subst k
  have kr := inner.lt
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le (show a.first.length ≤ r by omega)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (show a.first.length ≤ q by omega)
  exact Or.inr ⟨w', k', q', r', by omega, ak', pair_tail.mp outer, pair_tail.mp inner,
    by omega, by omega⟩

theorem early_tail (ha : Bundle.Agree a) (hb : Bundle.Agree b) (h : Prefix b.second)
    (e : Early (appendTriple a b) (a.second.length+j) s) :
    a.shuffle.length < s ∧ Early b j (s-a.shuffle.length) := by
  obtain ⟨w, k, p, r, ws, ak, outer, inner, pr, kj⟩ := e
  have cl : (a.second ++ b.second)[a.second.length+j]? = some false := outer.ends.2.1
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at cl
  obtain ⟨p', hp⟩ := closes h cl
  have ep := outer.unique_open ((pair_tail (u := a.second)).mpr hp)
  have rk := inner.lt
  obtain ⟨w', k', rfl, ek, ak'⟩ := aligned_tail ha hb ak
    (Or.inr (show a.second.length ≤ k by omega))
  change k = a.second.length + k' at ek
  subst k
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le (show a.second.length ≤ r by omega)
  exact ⟨by omega, w', k', p', r', by omega, ak', hp, pair_tail.mp inner, by omega, by omega⟩

theorem test_append (ha : PartialTest a) (hb : PartialTest b) (h : Prefix b.second) :
    PartialTest (appendTriple a b) := by
  refine ⟨agree_append ha.1 hb.1, ?_⟩
  rintro s t i j st ai aj ⟨l, e⟩
  rcases aligned_split ha.1 hb.1 aj with aj' | ⟨t', j', rfl, ej, aj'⟩
  · obtain ⟨ht, hj⟩ := aligned_bounds aj'
    have ai' := aligned_head ha.1 hb.1 ai (Or.inl (st.trans ht))
    refine ha.2 s t i j st ai' aj' ⟨late_head ha.1 hb.1 ai' l, ?_⟩
    rcases e with un | early
    · exact Or.inl ⟨(occ_iff.mp aj'.choose_spec.2).1,
        fun ⟨_, p⟩ => un.2 ⟨_, (pair_head hj).mpr p⟩⟩
    · exact Or.inr (early_head ha.1 hb.1 hj early)
  · change j = a.second.length + j' at ej
    subst j
    rcases e with un | early
    · obtain ⟨_, p⟩ := closes h (j := j') (occ_iff.mp aj'.choose_spec.2).1
      exact un.2 ⟨_, pair_tail.mpr p⟩
    obtain ⟨hs, e'⟩ := early_tail ha.1 hb.1 h early
    obtain ⟨s', i', rfl, ei, ai'⟩ := aligned_tail ha.1 hb.1 ai (Or.inl hs.le)
    change i = a.first.length + i' at ei
    subst i
    rw [Nat.add_sub_cancel_left] at e'
    exact hb.2 _ _ _ _ (by omega) ai' aj' ⟨late_tail ha.1 hb.1 l, Or.inr e'⟩

end Growth1324.Forest.ReflectedEdge
