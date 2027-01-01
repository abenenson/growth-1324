module

public import Growth1324.Forest.Plot.Ranks

@[expose] public section

/-! A matched pair is a point with coordinates (preorder, postorder).
The cutoff at a close is one past the rightmost point closed so far. -/

namespace Growth1324.Forest.Plot
open Trace

def Cell (n : ℕ) (w : Bits) : Prop := Balanced w ∧ w.count true = n

def walk (w : Bits) : Graph := fun x y =>
  ∃ p q, Occ w true x p ∧ Occ w false y q ∧ Pair w p q

def Cut (g : Graph) (j k : ℕ) : Prop :=
  (∀ x y, g x y → y < j → x < k) ∧
  ∀ i < k, ∃ x y, g x y ∧ y < j ∧ i ≤ x

variable {w v : Bits} {n i j k p q : ℕ} {g h : Graph}

theorem Cell.count (a : Cell n w) : w.count false = n := a.1.1.symm.trans a.2

theorem Cell.square (a : Cell n w) : Square n (walk w) := by
  constructor
  · rintro _ _ ⟨_, _, b, c, _⟩
    exact ⟨(occBound b).1.trans_eq a.2, (occBound c).1.trans_eq a.count⟩
  · intro x hx
    obtain ⟨p, b⟩ := occ_exists (hx.trans_eq a.2.symm)
    obtain ⟨q, c⟩ := a.1.paired.1 p (occ_iff.mp b).1
    exact ⟨_, p, q, b, occ_iff.mpr ⟨c.ends.2.1, rfl⟩, c⟩
  · intro y hy
    obtain ⟨q, b⟩ := occ_exists (hy.trans_eq a.count.symm)
    obtain ⟨p, c⟩ := a.1.paired.2 q (occ_iff.mp b).1
    exact ⟨_, p, q, occ_iff.mpr ⟨c.ends.1, rfl⟩, b, c⟩
  · rintro _ _ _ ⟨p, q, b, c, d⟩ ⟨r, s, e, f, l⟩
    obtain rfl := occ_unique b e
    obtain rfl := d.unique_close l
    exact (occSame c f).2
  · rintro _ _ _ ⟨p, q, b, c, d⟩ ⟨r, s, e, f, l⟩
    obtain rfl := occ_unique c f
    obtain rfl := d.unique_open l
    exact (occSame b e).2

theorem walk_clean (w : Bits) : Clean (walk w) := by
  rintro _ _ _ _ _ _ ⟨p, q, a, b, c⟩ ⟨r, s, d, e, f⟩ ⟨t, u, l, m, o⟩ ab bc ki ij
  have := (order d l).mpr bc
  have := (order m b).mpr ki
  have := (order b e).mpr ij
  have := c.noncrossing f ((order a d).mpr ab)
  have := o.lt
  omega

theorem Cell.cut (a : Cell n w) (d : Occ w false j q) :
    Cut (walk w) (j+1) ((w.take q).count true) := by
  constructor
  · rintro x y ⟨p, r, b, c, e⟩ hy
    apply (earlier b).mp
    have := order d c
    have := e.lt
    omega
  · intro i hi
    obtain ⟨p, b⟩ := occ_exists (hi.trans_le (prefixBound w q true))
    obtain ⟨r, c⟩ := a.1.paired.1 p (occ_iff.mp b).1
    have e : Occ w false ((w.take r).count false) r := occ_iff.mpr ⟨c.ends.2.1, rfl⟩
    by_cases h : r ≤ q
    · exact ⟨_, _, ⟨_, _, b, e, c⟩, by have := order d e; omega, le_rfl⟩
    obtain ⟨s, f⟩ := a.1.paired.2 q (occ_iff.mp d).1
    have l : Occ w true ((w.take s).count true) s := occ_iff.mpr ⟨f.ends.1, rfl⟩
    refine ⟨_, _, ⟨_, _, l, d, f⟩, Nat.lt_succ_self _, ?_⟩
    by_contra! bad
    have := f.noncrossing c ((order l b).mpr bad)
    have := (earlier b).mpr hi
    omega

theorem Cut.le {r s : ℕ} (a : Cut g i r) (b : Cut g j s) (l : i ≤ j) : r ≤ s := by
  by_contra! bad
  obtain ⟨x, y, e, f, d⟩ := a.2 _ bad
  exact d.not_gt (b.1 x y e (f.trans_le l))

theorem Cell.transfer (a : Cell n w) (b : Cell n v) (e : walk w = walk v)
    (d : w[q]? = some false) : v[q]? = some false := by
  have l : Occ w false ((w.take q).count false) q := occ_iff.mpr ⟨d, rfl⟩
  obtain ⟨p, f⟩ := occ_exists ((occBound l).1.trans_eq (a.count.trans b.count.symm))
  have u := a.cut l
  rw [e] at u
  have t := le_antisymm (u.le (b.cut f) le_rfl) ((b.cut f).le u le_rfl)
  have := occPos f
  have := occPos l
  rw [show q = p by omega]
  exact (occ_iff.mp f).1

theorem Cell.injective (a : Cell n w) (b : Cell n v) (e : walk w = walk v) : w = v := by
  apply closeExt
  · rw [← lengths, ← lengths v, a.2, a.count, b.2, b.count]
  exact fun _ => ⟨a.transfer b e, b.transfer a e.symm⟩

theorem Square.cuts (s : Square n g) : ∃ f : ℕ → ℕ, ∀ j, Cut g j (f j) := by
  classical
  have ex (j : ℕ) : ∃ k, ∀ x y, g x y → y < j → x < k :=
    ⟨n, fun _ _ e _ => (s.bounds e).1⟩
  refine ⟨fun j => Nat.find (ex j), fun j => ⟨Nat.find_spec (ex j), ?_⟩⟩
  intro i hi
  have a := Nat.find_min (ex j) hi
  push Not at a
  obtain ⟨x, y, b, c, d⟩ := a
  exact ⟨x, y, b, c, d⟩

theorem Cut.lower (a : Cut g j k) (s : Square n g) (l : j ≤ n) : j ≤ k := by
  apply capacity (g := fun y x => g x y)
  · intro y hy
    obtain ⟨x, b⟩ := s.col (hy.trans_le l)
    exact ⟨x, a.1 _ _ b hy, b⟩
  · exact fun b c => s.rowEq b c

theorem Clean.step {x z : ℕ} (s : Square n g) (c : Clean g)
    (u : Cut g (j+1) k) (a : g x j) (hz : z < k) (zn : z < n)
    (unused : ∀ t, t < j → ¬ g z t) : z ≤ x := by
  by_contra! bad
  obtain ⟨t, b⟩ := s.row zn
  have jt : j < t := by
    rcases lt_trichotomy t j with l | rfl | l
    · exact (unused _ l b).elim
    · exact (bad.ne (s.colEq a b)).elim
    · exact l
  obtain ⟨w, v, d, l, m⟩ := u.2 _ hz
  have zw : z < w := m.lt_of_ne (by
    rintro rfl
    have := s.rowEq b d
    omega)
  have vj : v < j := by
    by_contra! e
    have : v = j := by omega
    subst v
    have := s.colEq a d
    omega
  exact c a b d bad zw vj jt

theorem cuts_unique (s : Square n g) (t : Square n h) (c : Clean g) (d : Clean h)
    (u : ∀ j, j < n → ∃ k, Cut g (j+1) k ∧ Cut h (j+1) k) : g = h := by
  have same (j : ℕ) : ∀ x z, g x j → h z j → x = z := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro x z a b
      obtain ⟨k, l, m⟩ := u j (s.bounds a).2
      apply le_antisymm
      · apply Clean.step t d m b (l.1 _ _ a (by omega)) (s.bounds a).1
        intro i hi e
        obtain ⟨y, f⟩ := s.col (hi.trans (s.bounds a).2)
        obtain rfl := ih i hi y x f e
        exact hi.ne (s.rowEq f a)
      · apply Clean.step s c l a (m.1 _ _ b (by omega)) (t.bounds b).1
        intro i hi e
        obtain ⟨y, f⟩ := t.col (hi.trans (t.bounds b).2)
        obtain rfl := ih i hi z y e f
        exact hi.ne (t.rowEq f b)
  funext x j
  apply propext
  constructor
  · intro a
    obtain ⟨z, b⟩ := t.col (s.bounds a).2
    rwa [same j x z a b]
  · intro b
    obtain ⟨z, a⟩ := s.col (t.bounds b).2
    rwa [← same j z x a b]

theorem traversal (s : Square n g) (c : Clean g) : ∃! w, Cell n w ∧ walk w = g := by
  obtain ⟨f, hf⟩ := s.cuts
  have mono : Monotone f := fun i j e => (hf i).le (hf j) e
  have z : f 0 = 0 := by
    by_contra! e
    obtain ⟨_, _, _, l, _⟩ := (hf 0).2 0 (by omega)
    omega
  have top : f n = n := by
    apply le_antisymm _ ((hf n).lower s le_rfl)
    by_contra! e
    obtain ⟨_, _, a, _, b⟩ := (hf n).2 _ e
    exact b.not_gt (s.bounds a).1
  obtain ⟨w, a, b, d⟩ := cutWord f mono z n
  have cell : Cell n w := by
    refine ⟨balanceOf ((a.trans top).trans b.symm) ?_, a.trans top⟩
    intro j q l
    rw [d _ _ l]
    exact (hf (j+1)).lower s ((occBound l).1.trans_eq b)
  have e : walk w = g := by
    apply cuts_unique cell.square s (walk_clean _) c
    intro j hj
    obtain ⟨q, l⟩ := occ_exists (hj.trans_eq b.symm)
    have t := cell.cut l
    rw [d _ _ l] at t
    exact ⟨_, t, hf _⟩
  exact ⟨w, ⟨cell, e⟩, fun _ h => h.1.injective cell (h.2.trans e.symm)⟩

end Growth1324.Forest.Plot
