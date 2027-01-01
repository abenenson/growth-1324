module

public import Growth1324.Forest.Bundle.Crossing
public import Growth1324.Forest.Bundle.Expansion

@[expose] public section

/-!
# Complete joins and finite factors

Use `Complete.expansion` or `expand` for the unique expansion, and
`expand_iff` for the crossing criterion. The shuffle can start or end on
either side. `concatenate` and `Passing.factor` give the two local rules.
On a factor use `Passing.encode` for the partial test and unique recovery.

Trace orders the path as b,a,d,c. Thus the three tracks at width two
are the first row, the shuffle and the second row, in that order.
-/

namespace Growth1324.Forest.Bundle
open Trace Letter

def code : Letter → Nat
  | a => 1
  | b => 0
  | c => 3
  | d => 2

def toTracks (z : Triple) : Tracks 2 := fun i =>
  match i.val with
  | 0 => z.first
  | 1 => z.shuffle
  | _ => z.second

def ofTracks (t : Tracks 2) : Triple :=
  ⟨t ⟨0, by decide⟩, t ⟨2, by decide⟩, t ⟨1, by decide⟩⟩

theorem of_to (z : Triple) : ofTracks (toTracks z) = z := rfl

theorem to_of (t : Tracks 2) : toTracks (ofTracks t) = t := by
  funext i
  have cases₃ : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
    simp only [Fin.ext_iff]
    omega
  rcases cases₃ with rfl | rfl | rfl <;> rfl

theorem agree_iff (z : Triple) : Agree z ↔ Trace.Agree (toTracks z) := by
  constructor
  · intro h i j ij
    have cases₂ : (i = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩) ∨
        (i = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩) := by
      simp only [Fin.ext_iff]
      omega
    rcases cases₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.1
    · exact h.2.symm
  · intro h
    have h₁ := h ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have h₂ := h ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
    exact ⟨h₁, h₂.symm⟩

theorem trace_project (w : Letters) :
    Bounded 4 (w.map code) ∧ ofTracks (Trace.project 2 (w.map code)) = project w := by
  constructor
  · intro n hn
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
    cases x <;> decide
  · change Triple.mk (edge 0 _) (edge 2 _) (edge 1 _) = _
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [project, Triple.mk.injEq] at ih
      cases x <;> simp [project, row, List.filterMap_cons, left, right, join, code, edge,
        Touch, sign, ih.1, ih.2.1, ih.2.2]

theorem row_factor (f : View) (l w r : Letters) :
    row f (l ++ w ++ r) = row f l ++ row f w ++ row f r := by
  simp only [row, List.filterMap_append]

variable {z : Triple} {w l r : Letters} {i j : Nat}

/-- Only c's in the segment can supply a partner in the second row. -/
theorem exposed_iff : Exposed w i j ↔
    ∀ k, i ≤ k → k < j → w[k]? = some c →
      ¬ Pair (row right w) (cut right w k) (cut right w j) := by
  constructor
  · exact fun h _ ik _ _ => h _ (cut_mono _ _ ik)
  · intro h p ip m
    obtain ⟨k, x, hx, he, rfl⟩ := lift_at m.ends.1
    have e : x = c := by cases x <;> simp [right] at he ⊢
    subst x
    exact h k (le_of_not_gt fun lt => ip.not_gt (cut_lt hx he lt))
      (lt_of_not_ge fun le => (cut_mono right w le).not_gt m.lt) hx m

theorem nonreject_prefix_iff : Nonreject w ↔ ∀ n, Nonreject (w.take n) := by
  constructor
  · intro h n
    apply Nonreject.factor (l := []) (r := w.drop n)
    simpa using h
  · intro h
    simpa using h w.length

theorem expand_rows_eq (h : Complete z) :
    row left (expand z h) = z.first ∧ row right (expand z h) = z.second ∧
      row join (expand z h) = z.shuffle := by
  have e := (expand_spec h).2
  exact ⟨congrArg Triple.first e, congrArg Triple.second e, congrArg Triple.shuffle e⟩

theorem expand_bundled (h : Complete z) : Bundled (expand z h) := (expand_spec h).1.bundled

theorem Expansion.iff_nonreject (e : Expansion z w) (h : Complete z) :
    ¬ Crossing z ↔ Nonreject w := by
  rw [← e.2] at h ⊢
  exact (scan_iff e.1.bundled h).symm

theorem expand_iff (h : Complete z) : ¬ Crossing z ↔ Nonreject (expand z h) :=
  (expand_spec h).iff_nonreject h

def Passing (w : Letters) : Prop := Bundled w ∧ Nonreject w

def LegalExpansion (w : Letters) : Prop := ∃ z, Complete z ∧ ¬ Crossing z ∧ Expansion z w

theorem legal_expand (h : Complete z) (ok : ¬ Crossing z) : LegalExpansion (expand z h) :=
  ⟨z, h, ok, expand_spec h⟩

theorem concatenate_blocks (ws : List Letters) (h : ∀ u ∈ ws, LegalExpansion u) :
    Blocks ws.flatten ∧ Nonreject ws.flatten := by
  induction ws with
  | nil => exact ⟨Blocks.nil, by simp [Nonreject]⟩
  | cons u ws ih =>
    obtain ⟨z, hz, ok, e⟩ := h u (by simp)
    obtain ⟨blocks, pass⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have bal : Balanced (row left u) := by
      rw [← e.2] at hz
      exact hz.2.1
    exact ⟨e.1.append blocks, ((e.iff_nonreject hz).mp ok).append pass bal⟩

theorem concatenate (ws : List Letters) (h : ∀ u ∈ ws, LegalExpansion u) : Passing ws.flatten :=
  ⟨(concatenate_blocks ws h).1.bundled, (concatenate_blocks ws h).2⟩

theorem Passing.factor (h : Passing (l ++ w ++ r)) : Passing w :=
  ⟨h.1.factor, h.2.factor⟩

theorem Passing.encode (h : Passing w) :
    PartialTest (project w) ∧ ∀ v, Bundled v → project v = project w → v = w :=
  ⟨h.2.partialTest, fun _ hv eq => recover hv h.1 eq⟩

theorem factor_test (ws : List Letters) (h : ∀ u ∈ ws, LegalExpansion u)
    (eq : ws.flatten = l ++ w ++ r) : Passing w ∧ PartialTest (project w) := by
  have pass := concatenate ws h
  rw [eq] at pass
  exact ⟨pass.factor, pass.factor.encode.1⟩

end Growth1324.Forest.Bundle
