module

public import Growth1324.Forest.Bundle.Scan
public import Growth1324.Forest.Bundle.Recovery

@[expose] public section

/-! Crossings and the partial test refer only to ranks and pairs in the triple.
The middle X and Y are at shuffle positions s and t, with row positions i and j. -/

namespace Growth1324.Forest.Bundle
open Trace Letter

def Late (z : Triple) (i t : Nat) : Prop :=
  ∃ u k q r, t < u ∧ Aligned z true u k ∧ Nested z.first i q k r

def Early (z : Triple) (j s : Nat) : Prop :=
  ∃ u k p r, u < s ∧ Aligned z false u k ∧ Nested z.second p j r k

def Crossing (z : Triple) : Prop :=
  ∃ s t i j, s < t ∧ Aligned z true s i ∧ Aligned z false t j ∧ Late z i t ∧ Early z j s

def PartialTest (z : Triple) : Prop :=
  Agree z ∧ ∀ s t i j, s < t → Aligned z true s i → Aligned z false t j →
    ¬ ((UnmatchedOpen z.first i ∨ Late z i t) ∧ (UnmatchedClose z.second j ∨ Early z j s))

theorem PartialTest.no_crossing {z : Triple} (h : PartialTest z) : ¬ Crossing z := by
  rintro ⟨s, t, i, j, st, ai, aj, l, e⟩
  exact h.2 s t i j st ai aj ⟨Or.inr l, Or.inr e⟩

variable {w : Letters} {i j : Nat}

theorem alive_of_late (ha : w[i]? = some a) (ij : i < j)
    (h : UnmatchedOpen (row left w) (cut left w i) ∨
      Late (project w) (cut left w i) (cut join w j)) : Alive w i (j+1) := by
  apply (alive_iff_pending ha (by omega : i < j+1)).mpr
  refine ⟨project_at ha rfl, cut_lt (v := true) ha rfl (by omega), ?_⟩
  intro q hq m
  rcases h with un | ⟨u, k, p, r, ju, ak, outer, inner, _, rp⟩
  · exact un.2 ⟨q, m⟩
  obtain ⟨l, _, rfl, rfl⟩ := lift_aligned ak
  have jl : j < l := lt_of_not_ge fun le => (cut_mono join w le).not_gt ju
  have eq := m.unique_close outer
  have lt : cut left w l < r := inner.lt
  have := cut_mono left w (show j+1 ≤ l from jl)
  omega

theorem exposed_of_early
    (h : UnmatchedClose (row right w) (cut right w j) ∨
      Early (project w) (cut right w j) (cut join w i)) : Exposed w i j := by
  intro q hq m
  rcases h with un | ⟨u, k, p, r, ui, ak, outer, inner, pr, _⟩
  · exact un.2 ⟨q, m⟩
  obtain ⟨l, hd, rfl, rfl⟩ := lift_aligned ak
  have li : l < i := lt_of_not_ge fun le => (cut_mono join w le).not_gt ui
  have eq := m.unique_open outer
  have lt : r < cut right w l := inner.lt
  have := cut_mono right w li.le
  omega

theorem Nonreject.partialTest (h : Nonreject w) : PartialTest (project w) := by
  refine ⟨agree_project w, ?_⟩
  rintro s t x y st ax ay ⟨late, early⟩
  obtain ⟨i, ha, rfl, rfl⟩ := lift_aligned ax
  obtain ⟨j, hd, rfl, rfl⟩ := lift_aligned ay
  have ij : i < j := lt_of_not_ge fun le => (cut_mono join w le).not_gt st
  exact nonreject_iff.mp h ⟨i, j, ha, hd, ij, alive_of_late ha ij late, exposed_of_early early⟩

theorem late_of_bad (bnd : Bundled w) (bal : Balanced (row left w)) (bad : Bad w i j) :
    Late (project w) (cut left w i) (cut join w j) := by
  obtain ⟨ha, hd, ij, act, _⟩ := bad
  obtain ⟨q, outer⟩ := bal.paired.1 _ (project_at ha rfl)
  have pend := (alive_iff_pending ha (by omega : i < j+1)).mp act
  have le : cut left w j ≤ q := by
    have bound := cut_mono left w (show j ≤ j+1 by omega)
    exact le_trans bound (le_of_not_gt fun h => pend.2.2 q h outer)
  have op := bnd.next_open hd (le.trans_lt outer.bound)
  have lt : cut left w j < q := lt_of_le_of_ne le fun eq => by
    rw [eq, outer.ends.2.1] at op
    contradiction
  obtain ⟨r, inner⟩ := bal.paired.1 _ op
  obtain ⟨l, x, hx, he, eq⟩ := lift_at op
  have xa : x = a := by cases x <;> simp [left] at he ⊢
  subst x
  have jl : j < l := lt_of_not_ge fun le' => by
    rcases le'.eq_or_lt with rfl | h
    · simp [hd] at hx
    · exact (cut_lt hx he h).ne eq
  refine ⟨_, _, q, r, cut_lt (f := join) (v := false) hd rfl jl, align_a hx, ?_⟩
  change Nested (row left w) _ _ (cut left w l) _
  rw [eq]
  exact (nested_iff outer inner).mpr ⟨cut_lt (v := true) ha rfl ij, lt⟩

theorem early_of_bad (bnd : Bundled w) (bal : Balanced (row right w)) (bad : Bad w i j) :
    Early (project w) (cut right w j) (cut join w i) := by
  obtain ⟨ha, hd, ij, _, ex⟩ := bad
  obtain ⟨p, outer⟩ := bal.paired.2 _ (project_at hd rfl)
  have pi : p < cut right w i := lt_of_not_ge fun le => ex p le outer
  have cl := bnd.prev_close ha (by omega)
  obtain ⟨r, inner⟩ := bal.paired.2 _ cl
  obtain ⟨l, x, hx, he, eq⟩ := lift_at cl
  have xd : x = d := by cases x <;> simp [right] at he ⊢
  subst x
  have li : l < i := lt_of_not_ge fun le => by
    have := cut_mono right w le
    omega
  have kj : cut right w i - 1 < cut right w j := by
    have := cut_mono right w ij.le
    omega
  have pr : p < r := by
    rcases lt_trichotomy p r with h | h | h
    · exact h
    · subst r
      exact False.elim (kj.ne (inner.unique_close outer))
    · rcases inner.noncrossing outer h with e | e <;> omega
  refine ⟨_, _, p, r, cut_lt (f := join) (v := false) hx rfl li, align_d hx, ?_⟩
  change Nested (row right w) _ _ _ (cut right w l)
  rw [eq]
  exact ⟨outer, inner, pr, kj⟩

theorem Bad.crossing (bad : Bad w i j) (bnd : Bundled w) (comp : Complete (project w)) :
    Crossing (project w) := by
  exact ⟨_, _, _, _, cut_lt (f := join) (v := true) bad.1 rfl bad.2.2.1,
    align_a bad.1, align_d bad.2.1, late_of_bad bnd comp.2.1 bad, early_of_bad bnd comp.2.2 bad⟩

theorem scan_iff (bnd : Bundled w) (comp : Complete (project w)) :
    Nonreject w ↔ ¬ Crossing (project w) := by
  refine ⟨fun h => h.partialTest.no_crossing, fun h => nonreject_iff.mpr ?_⟩
  rintro ⟨_, _, bad⟩
  exact h (bad.crossing bnd comp)

end Growth1324.Forest.Bundle
