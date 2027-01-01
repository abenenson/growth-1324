module

public import Growth1324.Forest.Plot.Split

@[expose] public section

/-! Each comparison is strict matched containment. The two Y ranks name
closes, inner first. The two X ranks name opens, outer first. -/

namespace Growth1324.Forest.Plot
open Trace

def XPair (u : Bits) (i j : ℕ) : Prop :=
  ∃ p q r s, Nested u p q r s ∧ Occ u true i p ∧ Occ u true j r

def YPair (u : Bits) (i j : ℕ) : Prop :=
  ∃ p q r s, Nested u p q r s ∧ Occ u false i s ∧ Occ u false j q

def Crossing (u v r : Bits) : Prop :=
  ∃ a b c d i j k l, a < b ∧ b < c ∧ c < d ∧
    Occ v false i a ∧ Occ v true j b ∧ Occ v false k c ∧ Occ v true l d ∧
    YPair r i k ∧ XPair u j l

def Front (k : ℕ) (r : Bits) (g : Graph) : Prop :=
  ∃ n w d, Split k n w (walk r) d g

variable {u v w r : Bits} {m n i j k l x y z : ℕ} {g h : Graph}

theorem xPair_iff : XPair u i j ↔
    i < j ∧ ∃ a b, walk u i a ∧ walk u j b ∧ b < a := by
  constructor
  · rintro ⟨p, q, t, s, ⟨a, b, c, d⟩, e, f⟩
    have l : Occ u false ((u.take q).count false) q := occ_iff.mpr ⟨a.ends.2.1, rfl⟩
    have o : Occ u false ((u.take s).count false) s := occ_iff.mpr ⟨b.ends.2.1, rfl⟩
    exact ⟨(order e f).mp c, _, _, ⟨_, _, e, l, a⟩, ⟨_, _, f, o, b⟩, (order o l).mp d⟩
  · rintro ⟨ij, _, _, ⟨p, q, e, l, a⟩, ⟨t, s, f, o, b⟩, d⟩
    exact ⟨p, q, t, s, ⟨a, b, (order e f).mpr ij, (order o l).mpr d⟩, e, f⟩

theorem yPair_iff : YPair r i j ↔
    i < j ∧ ∃ a b, walk r a i ∧ walk r b j ∧ b < a := by
  constructor
  · rintro ⟨p, q, t, s, ⟨a, b, c, d⟩, e, f⟩
    have l : Occ r true ((r.take p).count true) p := occ_iff.mpr ⟨a.ends.1, rfl⟩
    have o : Occ r true ((r.take t).count true) t := occ_iff.mpr ⟨b.ends.1, rfl⟩
    exact ⟨(order e f).mp d, _, _, ⟨_, _, o, e, b⟩, ⟨_, _, l, f, a⟩, (order l o).mp c⟩
  · rintro ⟨ij, _, _, ⟨t, s, o, e, b⟩, ⟨p, q, l, f, a⟩, d⟩
    exact ⟨p, q, t, s, ⟨a, b, (order l o).mpr d, (order e f).mpr ij⟩, e, f⟩

theorem Front.lift (f : Front k r h) (p : YPair r i j) :
    ∃ a b, h a i ∧ h b j ∧ b < a := by
  obtain ⟨_, _, _, s⟩ := f
  obtain ⟨_, a, b, e, l, d⟩ := yPair_iff.mp p
  obtain ⟨x, o⟩ := occ_exists ((s.top.bounds e).1.trans_eq s.yes.symm)
  obtain ⟨y, t⟩ := occ_exists ((s.top.bounds l).1.trans_eq s.yes.symm)
  exact ⟨_, _, s.up o e, s.up t l, (order t o).mpr d⟩

theorem Front.pair (f : Front k r h) (a : h x i) (b : h y j)
    (ij : i < j) (jk : j < k) (yx : y < x) : YPair r i j := by
  obtain ⟨_, _, _, s⟩ := f
  obtain ⟨_, o, p⟩ := s.above a (ij.trans jk)
  obtain ⟨_, t, q⟩ := s.above b jk
  exact yPair_iff.mpr ⟨ij, _, _, p, q, (order t o).mp yx⟩

theorem Front.clean (f : Front k r h) (a : h x i) (b : h y j) (c : h z l)
    (xy : x < y) (yz : y < z) (li : l < i) (ij : i < j) (jk : j < k) : False := by
  obtain ⟨_, _, _, s⟩ := f
  obtain ⟨_, o, p⟩ := s.above a (ij.trans jk)
  obtain ⟨_, t, q⟩ := s.above b jk
  obtain ⟨_, u, d⟩ := s.above c (li.trans (ij.trans jk))
  exact walk_clean r p q d ((order o t).mp xy) ((order t u).mp yz) li ij

theorem noCrossing (s : Split m n (v ++ w) (walk u) h g) (f : Front k r h)
    (safe : Safe g) : ¬ Crossing u v r := by
  rintro ⟨a, b, c, d, _, _, _, _, ab, bc, cd, o, p, q, t, yp, xp⟩
  obtain ⟨x, y, e, l, yx⟩ := f.lift yp
  obtain ⟨_, i, j, b', d', ji⟩ := xPair_iff.mp xp
  have := (s.top.bounds b').2
  exact safe (s.down (occAppend o w) e) (s.up (occAppend p w) b')
    (s.down (occAppend q w) l) (s.up (occAppend t w) d') ab bc cd ji (by omega) (by omega)

theorem occPrefix {b : Bool} (o : Occ (v ++ w) b i x) (l : x < v.length) :
    Occ v b i x := by
  rw [occ_iff, List.getElem?_append_left l, List.take_append_of_le_length l.le] at o
  exact occ_iff.mpr o

theorem inside (e : w.count true = 0) (o : Occ (v ++ w) true i x) : x < v.length := by
  have l := (occBound o).1
  rw [List.count_append, e, Nat.add_zero] at l
  obtain ⟨y, p⟩ := occ_exists l
  rw [occ_unique o (occAppend p w)]
  exact (occBound p).2

theorem safeBlend (s : Split m n (v ++ w) (walk u) h g) (f : Front k r h)
    (no : v.count false = k) (e : w.count true = 0) (tail : Safe h)
    (free : ¬ Crossing u v r) : Safe g := by
  intro a b c d i j l t pa pb pc pd ab bc cd tj jl li
  by_cases lm : l < m
  · obtain ⟨_, ob, qb⟩ := s.above pb (jl.trans lm)
    obtain ⟨_, oc, qc⟩ := s.above pc lm
    obtain ⟨_, od, qd⟩ := s.above pd (tj.trans (jl.trans lm))
    exact walk_clean u qb qc qd ((order ob oc).mp bc) ((order oc od).mp cd) tj jl
  obtain ⟨ia, xa, oa, qa, rfl⟩ := s.below pa (by omega)
  obtain ⟨ic, xc, oc, qc, rfl⟩ := s.below pc (by omega)
  by_cases tm : m ≤ t
  · obtain ⟨_, _, ob, qb, rfl⟩ := s.below pb (by omega)
    obtain ⟨_, _, od, qd, rfl⟩ := s.below pd tm
    exact tail qd qb qc qa (by omega) (by omega) (by omega)
      ((order oa ob).mp ab) ((order ob oc).mp bc) ((order oc od).mp cd)
  obtain ⟨id, od, qd⟩ := s.above pd (by omega)
  have dl := inside e od
  have co := occPrefix oc (cd.trans dl)
  have ck := (occBound co).1.trans_eq no
  by_cases jm : m ≤ j
  · obtain ⟨_, _, ob, qb, rfl⟩ := s.below pb jm
    exact f.clean qb qc qa (by omega) (by omega) ((order oa ob).mp ab)
      ((order ob oc).mp bc) ck
  obtain ⟨ib, ob, qb⟩ := s.above pb (by omega)
  have ac := ab.trans bc
  exact free ⟨a, b, c, d, ia, ib, ic, id, ab, bc, cd,
    occPrefix oa (ac.trans (cd.trans dl)), occPrefix ob (bc.trans (cd.trans dl)), co,
    occPrefix od dl, f.pair qa qc ((order oa oc).mp ac) ck (by omega),
    xPair_iff.mpr ⟨(order ob od).mp (bc.trans cd), _, _, qb, qd, tj⟩⟩

end Growth1324.Forest.Plot
