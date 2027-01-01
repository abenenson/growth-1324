module

public import Growth1324.Forest.Plot.Profile

@[expose] public section

/-! The first excluded downward rank completes a 213. After transposing
the remainder the same certificate controls the end of the join. -/

namespace Growth1324.Forest.Plot
open Trace

def Obstruction (g : Graph) (j : ℕ) : Prop :=
  ∃ a b c i k, g a i ∧ g b j ∧ g c k ∧ a < b ∧ b < c ∧ k < i ∧ i < j

def Longest (n : ℕ) (g : Graph) (m : ℕ) : Prop :=
  m ≤ n ∧ (∀ j < m, ¬ Obstruction g j) ∧ (m < n → Obstruction g m)

def Greedy : (p : List ℕ) → Projection p → Prop
  | [], _ => True
  | m :: p, t => Longest (m+p.sum) (draw (m :: p) t) m ∧ Greedy p (rest t)

variable {m n k i j x : ℕ} {w : Bits} {g a h : Graph} {p : List ℕ} {t : Projection p}

theorem longest_exists (g : Graph) (n : ℕ) : ∃ m, Longest n g m := by
  classical
  have ex : ∃ m, m = n ∨ Obstruction g m := ⟨n, Or.inl rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (Or.inl rfl), fun j l b =>
    Nat.find_min ex l (Or.inr b), fun l => (Nat.find_spec ex).resolve_left l.ne⟩

theorem Longest.pos (l : Longest n g m) (hn : 0 < n) : 0 < m := by
  by_contra! e
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, b⟩ := l.2.2 (by omega)
  omega

theorem Longest.unique (l : Longest n g m) (r : Longest n g k) : m = k := by
  rcases lt_trichotomy m k with b | b | b
  · exact (r.2.1 _ b (l.2.2 (b.trans_le r.1))).elim
  · exact b
  · exact (l.2.1 _ b (r.2.2 (b.trans_le l.1))).elim

theorem Split.clean (s : Split m n w a h g) (l : Longest (m+n) g m) : Clean a := by
  intro x y z i j k b c d xy yz ki ij
  obtain ⟨_, u⟩ := occ_exists ((s.top.bounds b).1.trans_eq s.yes.symm)
  obtain ⟨_, v⟩ := occ_exists ((s.top.bounds c).1.trans_eq s.yes.symm)
  obtain ⟨_, r⟩ := occ_exists ((s.top.bounds d).1.trans_eq s.yes.symm)
  exact l.2.1 j (s.top.bounds c).2 ⟨_, _, _, _, _, s.up u b, s.up v c, s.up r d,
    (order u v).mpr xy, (order v r).mpr yz, ki, ij⟩

theorem Split.safe (s : Split m n w a h g) (safe : Safe g) : Safe h := by
  intro x y z r i j k l b c d e xy yz zr lj jk ki
  obtain ⟨_, u⟩ := occ_exists ((s.rest.bounds b).2.trans_eq s.no.symm)
  obtain ⟨_, v⟩ := occ_exists ((s.rest.bounds c).2.trans_eq s.no.symm)
  obtain ⟨_, o⟩ := occ_exists ((s.rest.bounds d).2.trans_eq s.no.symm)
  obtain ⟨_, t⟩ := occ_exists ((s.rest.bounds e).2.trans_eq s.no.symm)
  exact safe (s.down t e) (s.down v c) (s.down o d) (s.down u b)
    ((order t v).mpr lj) ((order v o).mpr jk) ((order o u).mpr ki)
    (by omega) (by omega) (by omega)

theorem Split.firstX (s : Split m n w a h g) (safe : Safe g)
    (l : Longest (m+n) g m) (pos : 0 < m) : w[0]? = some true := by
  obtain ⟨y, e⟩ := s.square.row (show 0 < m+n by omega)
  apply (s.mark e).mpr
  by_contra! bad
  obtain ⟨x, q, z, i, k, b, c, d, xq, qz, ki, im⟩ :=
    l.2.2 (bad.trans_lt (s.square.bounds e).2)
  have my : m < y := bad.lt_of_ne (by
    rintro rfl
    have := s.square.colEq c e
    omega)
  have ox : 0 < x := by
    by_contra! no
    have z0 : x = 0 := by omega
    subst x
    have := s.square.rowEq b e
    omega
  exact safe e b c d ox xq qz ki im my

theorem Split.separate (s : Split m n w a h g) (safe : Safe g)
    (l : Longest n h k) (o : Occ w true i x) : (w.take x).count false ≤ k := by
  by_contra! bad
  obtain ⟨b, c, d, j, r, u, v, f, bc, cd, rj, jk⟩ :=
    l.2.2 ((bad.trans_le (prefixBound w x false)).trans_eq s.no)
  obtain ⟨_, ob⟩ := occ_exists ((s.rest.bounds u).2.trans_eq s.no.symm)
  obtain ⟨_, oc⟩ := occ_exists ((s.rest.bounds v).2.trans_eq s.no.symm)
  obtain ⟨_, od⟩ := occ_exists ((s.rest.bounds f).2.trans_eq s.no.symm)
  obtain ⟨y, p⟩ := s.top.row ((occBound o).1.trans_eq s.yes)
  have := (s.top.bounds p).2
  exact safe (s.down od f) (s.down ob u) (s.down oc v) (s.up o p)
    ((order od ob).mpr rj) ((order ob oc).mpr jk) ((earlier oc).mpr bad)
    (by omega) (by omega) (by omega)

theorem Split.trim (s : Split m n w a h g) (safe : Safe g) (l : Longest n h k) :
    ∃ v : Bits, v.count true = m ∧ v.count false = k ∧
      w = v ++ List.replicate (n-k) false := by
  have kl := l.1
  have len := s.len
  have yes := s.yes
  have ht : (w.take (m+k)).count true = m := by
    have := prefixBound w (m+k) true
    by_contra! bad
    obtain ⟨x, o⟩ := occ_exists (show (w.take (m+k)).count true < w.count true by omega)
    have u := s.separate safe l o
    have z := lengths (w.take x)
    rw [(occ_iff.mp o).2, List.length_take, Nat.min_eq_left (occBound o).2.le] at z
    have := (earlier (q := m+k) o).mp (by omega)
    omega
  have vf := lengths (w.take (m+k))
  rw [ht, List.length_take, Nat.min_eq_left (by omega)] at vf
  refine ⟨w.take (m+k), ht, by omega, ?_⟩
  have em : (w.drop (m+k)).count true = 0 := by
    have e := congrArg (List.count true) (List.take_append_drop (m+k) w)
    rw [List.count_append, ht, yes] at e
    omega
  have eq : w.drop (m+k) = List.replicate (n-k) false := by
    rw [show n-k = (w.drop (m+k)).length by rw [List.length_drop]; omega,
      List.eq_replicate_length]
    intro b hb
    cases b
    · rfl
    · have := List.count_pos_iff.mpr hb
      omega
  rw [← eq, List.take_append_drop]

theorem Greedy.longest (d : Greedy p t) : Longest p.sum (draw p t) (first p) := by
  cases p with
  | nil => simp [Longest, first]
  | cons m p => rw [List.sum_cons]; exact d.1

theorem extend (s : Split m p.sum w a (draw p t) g) (safe : Safe g)
    (l : Longest (m+p.sum) g m) (pos : 0 < m) (c : Complete p t)
    (st : Starts p t) (d : Greedy p t) :
    ∃ q : Projection (m :: p), Complete (m :: p) q ∧ Starts (m :: p) q ∧
      Greedy (m :: p) q ∧ draw (m :: p) q = g := by
  obtain ⟨u, ⟨cu, rfl⟩, _⟩ := traversal s.top (s.clean l)
  obtain ⟨v, yes, no, eq⟩ := s.trim safe d.longest
  change w = v ++ pad p at eq
  subst w
  have seamEq := push_seam yes no u t
  have graphEq : draw (m :: p) (push u v t) = g := by
    rw [draw, seamEq, push_zero, push_rest, ← s.graph]
  refine ⟨push u v t, ?_, ?_, ?_, graphEq⟩
  · rw [Complete, push_zero, seamEq, push_rest]
    exact ⟨cu, yes, no, noCrossing s c.spec.2.2 safe, c⟩
  · rw [Starts, push_rest]
    refine ⟨fun ne => ?_, st⟩
    rw [push_one _ _ _ (List.length_pos_iff.mpr ne)]
    have hv : 0 < v.length := by rw [← lengths, yes]; omega
    have := s.firstX safe l pos
    rwa [List.getElem?_append_left hv] at this
  · rw [Greedy, graphEq, push_rest]
    exact ⟨l, d⟩

theorem greedy_exists (s : Square n g) (safe : Safe g) :
    ∃ (p : List ℕ) (t : Projection p), p.sum = n ∧ (∀ m ∈ p, 0 < m) ∧
      Complete p t ∧ Starts p t ∧ Greedy p t ∧ draw p t = g := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨[], fun i => Fin.elim0 i, rfl, by simp, trivial, trivial, trivial, ?_⟩
      funext x y
      exact propext ⟨False.elim, fun e => Nat.not_lt_zero _ (s.bounds e).1⟩
    obtain ⟨m, l⟩ := longest_exists g n
    have pos := l.pos (by omega)
    have eq := Nat.add_sub_of_le l.1
    obtain ⟨w, a, h, sp⟩ := split_exists (m := m) (n := n-m) (eq.symm ▸ s : Square (m+(n-m)) g)
    obtain ⟨p, t, sum, hp, c, st, d, rfl⟩ :=
      ih (n-m) (by omega) sp.rest (sp.safe safe)
    rw [← sum] at sp
    have total : m+p.sum = n := by omega
    obtain ⟨q, e⟩ := extend sp safe (by rwa [total]) pos c st d
    refine ⟨m :: p, q, by rw [List.sum_cons, total], ?_, e⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact pos
    · exact hp _ hi

end Growth1324.Forest.Plot
