module

public import Growth1324.Forest.Trace.Path
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-! Count agreement suffices, including on a path with empty tracks. -/

namespace Growth1324.Forest.Trace

theorem bounded_cons {n x : Nat} {w : Word} :
    Bounded n (x :: w) ↔ x < n ∧ Bounded n w := by
  simp [Bounded]

theorem bounded_append {n : Nat} {u v : Word} :
    Bounded n (u ++ v) ↔ Bounded n u ∧ Bounded n v := by
  simp [Bounded, or_imp, forall_and]

theorem bounded_more {n : Nat} {w : Word} (b : Bounded n w) : Bounded (n+1) w :=
  fun x hx => Nat.lt_succ_of_lt (b x hx)

theorem edge_empty {i : Nat} {w : Word} (b : Bounded (i+1) w) (z : w.count i = 0) :
    edge i w = [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨hx, hw⟩ := bounded_cons.mp b
    have ne : x ≠ i := by
      rintro rfl
      simp at z
    have nt : ¬ Touch i x := by unfold Touch; omega
    rw [edge, ite_eq_right nt]
    exact ih hw (by simpa [ne] using z)

/-- Insert a new type i+1 in the gaps of type i. Earlier edges see no change. -/
theorem insert_edge (i : Nat) (v : Bits) (w : Word) (b : Bounded (i+1) w)
    (c : w.count i = v.count (sign i)) :
    ∃ u, Bounded (i+2) u ∧ edge i u = v ∧ ∀ j < i, edge j u = edge j w := by
  induction v generalizing w with
  | nil => exact ⟨w, bounded_more b, edge_empty b c, fun _ _ => rfl⟩
  | cons a v ih =>
    by_cases e : a = sign i
    · subst a
      rw [List.count_cons_self] at c
      obtain ⟨_, l, r, rfl, z, _⟩ := occ_exists (x := i) (w := w) (k := 0) (by omega)
      obtain ⟨bl, br⟩ := bounded_append.mp b
      rw [List.count_append, z, Nat.zero_add, List.count_cons_self] at c
      obtain ⟨u, bu, eu, old⟩ := ih r (bounded_cons.mp br).2 (Nat.succ.inj c)
      refine ⟨l ++ i :: u, bounded_append.mpr ⟨bounded_more bl,
        bounded_cons.mpr ⟨by omega, bu⟩⟩, ?_, ?_⟩
      · rw [edge_append, edge_empty bl z]
        simp [edge, Touch, eu]
      · intro j hj
        simp only [edge_append, edge, old j hj]
    · have ea : a = sign (i+1) := by
        rw [sign_next]
        cases a <;> cases h : sign i <;> simp_all
      obtain ⟨u, bu, eu, old⟩ := ih w b (by simpa [e] using c)
      refine ⟨(i+1) :: u, bounded_cons.mpr ⟨by omega, bu⟩, ?_, ?_⟩
      · simp [edge, Touch, eu, ea]
      · intro j hj
        have nt : ¬ Touch j (i+1) := by unfold Touch; omega
        rw [edge, ite_eq_right nt, old j hj]

def Realizes {h : Nat} (t : Tracks h) (w : Word) : Prop :=
  Bounded (2*h) w ∧ project h w = t

theorem realize_initial {h : Nat} {t : Tracks h} (a : Agree t) (m : Nat)
    (hm : m ≤ 2*h-1) :
    ∃ w, Bounded (m+1) w ∧ (∀ i : Fin (2*h-1), i.val < m → edge i.val w = t i) ∧
      ∀ i : Fin (2*h-1), i.val = m → w.count m = (t i).count (sign m) := by
  induction m with
  | zero =>
    by_cases e : 0 < 2*h-1
    · let k := (t ⟨0,e⟩).count (sign 0)
      refine ⟨List.replicate k 0, ?_, fun _ hi => by omega, ?_⟩
      · intro x hx
        have ex : x = 0 := (List.mem_replicate.mp hx).2
        omega
      · intro i hi
        have ei : i = ⟨0,e⟩ := Fin.ext hi
        rw [ei]
        simp [k]
    · exact ⟨[], by simp [Bounded], fun _ hi => by omega, fun i _ => by omega⟩
  | succ m ih =>
    obtain ⟨w, b, old, next⟩ := ih (by omega)
    let j : Fin (2*h-1) := ⟨m, by omega⟩
    obtain ⟨u, bu, eu, earlier⟩ := insert_edge m (t j) w b (next j rfl)
    refine ⟨u, bu, ?_, ?_⟩
    · intro i hi
      by_cases eq : i.val = m
      · have ei : i = j := Fin.ext eq
        rw [ei]
        exact eu
      · rw [earlier _ (by omega), old _ (by omega)]
    · intro i hi
      have ac := a j i (show m+1 = i.val from hi.symm)
      rw [hi] at ac
      rw [← count_edge (Or.inr rfl : Touch m (m+1)) u, eu]
      exact ac

theorem realization_iff {h : Nat} (t : Tracks h) : (∃ w, Realizes t w) ↔ Agree t := by
  constructor
  · rintro ⟨w, _, rfl⟩
    exact agree_project h w
  · intro a
    by_cases z : h = 0
    · subst h
      exact ⟨[], by simp [Bounded], funext fun i => Fin.elim0 i⟩
    obtain ⟨w, bw, edges, _⟩ := realize_initial a (2*h-1) le_rfl
    rw [show 2*h-1+1 = 2*h by omega] at bw
    exact ⟨w, bw, funext fun i => edges i i.isLt⟩

/-- Every letter belongs to a cell, so even the total length is intrinsic. -/
theorem realized_perm {h : Nat} {t : Tracks h} {u v : Word}
    (a : Realizes t u) (b : Realizes t v) : List.Perm u v := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x < 2*h
  · let i : Fin (2*h-1) := ⟨2*(x/2), by omega⟩
    have touch : Touch i.val x := by change x = 2*(x/2) ∨ x = 2*(x/2)+1; omega
    have e : edge i.val u = edge i.val v := congrFun (a.2.trans b.2.symm) i
    rw [← count_edge touch u, e, count_edge touch v]
  · rw [List.count_eq_zero_of_not_mem (fun hm => hx (a.1 x hm)),
        List.count_eq_zero_of_not_mem (fun hm => hx (b.1 x hm))]

def words (n : Nat) : Nat → List Word
  | 0 => [[]]
  | m+1 => (List.range n).flatMap fun x => (words n m).map (x :: ·)

theorem mem_words {w : Word} {n m : Nat} :
    w ∈ words n m ↔ Bounded n w ∧ w.length = m := by
  induction m generalizing w with
  | zero => cases w <;> simp [words, Bounded]
  | succ m ih =>
    cases w with
    | nil => simp [words]
    | cons x w => simp [words, ih, bounded_cons, and_assoc]

/-- Finite enumeration, allowing repetitions, by total number of original letters. -/
def traces (h m : Nat) : List (Tracks h) := (words (2*h) m).map (project h)

theorem mem_traces {h m : Nat} {t : Tracks h} :
    t ∈ traces h m ↔ ∃ w, Realizes t w ∧ w.length = m := by
  rw [traces, List.mem_map]
  constructor
  · rintro ⟨w, hw, eq⟩
    exact ⟨w, ⟨(mem_words.mp hw).1, eq⟩, (mem_words.mp hw).2⟩
  · rintro ⟨w, ⟨bw, eq⟩, len⟩
    exact ⟨w, mem_words.mpr ⟨bw, len⟩, eq⟩

theorem least_in (p : Word → Prop) (s : List Word) (hp : ∃ w ∈ s, p w) :
    ∃ w, p w ∧ ∀ v ∈ s, p v → w ≤ v := by
  classical
  induction s with
  | nil => simp at hp
  | cons x s ih =>
    by_cases hs : ∃ w ∈ s, p w
    · obtain ⟨w, hw, le⟩ := ih hs
      by_cases h : p x ∧ x ≤ w
      · refine ⟨x, h.1, ?_⟩
        intro v hv pv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_rfl
        · exact le_trans h.2 (le v hv pv)
      · refine ⟨w, hw, ?_⟩
        intro v hv pv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_of_not_ge (fun e => h ⟨pv, e⟩)
        · exact le v hv pv
    · have only : ∀ v ∈ x :: s, p v → v = x := by
        intro v hv pv
        exact (List.mem_cons.mp hv).resolve_right (fun h => hs ⟨v, h, pv⟩)
      obtain ⟨v, hv, pv⟩ := hp
      exact ⟨x, only v hv pv ▸ pv, fun u hu pu => (only u hu pu).symm.le⟩

/-- List order is lexicographic in path order. -/
theorem least_realization {h : Nat} {t : Tracks h} (a : Agree t) :
    ∃ w, Realizes t w ∧ ∀ v, Realizes t v → w ≤ v := by
  obtain ⟨u, hu⟩ := (realization_iff t).mpr a
  obtain ⟨w, hw, le⟩ := least_in (Realizes t) (words (2*h) u.length)
    ⟨u, mem_words.mpr ⟨hu.1, rfl⟩, hu⟩
  exact ⟨w, hw, fun v hv => le v (mem_words.mpr ⟨hv.1, (realized_perm hv hu).length_eq⟩) hv⟩

noncomputable def canonical {h : Nat} (t : Tracks h) (a : Agree t) : Word :=
  Classical.choose (least_realization a)

theorem canonical_spec {h : Nat} (t : Tracks h) (a : Agree t) :
    Realizes t (canonical t a) ∧ ∀ v, Realizes t v → canonical t a ≤ v :=
  Classical.choose_spec (least_realization a)

end Growth1324.Forest.Trace
