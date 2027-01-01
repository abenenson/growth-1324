module

public import Growth1324.Lower.TreeGaps

@[expose] public section

/-! Local operations on a free cut. The open marks determine which letters to
erase from the shuffle. Close marks still carry the original pair interiors. -/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps Growth1324.Forest.Bundle Growth1324.Forest.ReflectedEdge
noncomputable section

abbrev Tags := List (Option Bool)

/-- Read the odd track, consulting the next open mark on each X. -/
def read : Bits → Growth1324.Forest.Cuts.Marks → Tags
  | [], _ => []
  | false :: s, a => some false :: read s a
  | true :: s, m :: a => (if m.isSome then some true else none) :: read s a
  | true :: _, [] => []

variable {s u v x y w : Bits} {a : Growth1324.Forest.Cuts.Marks} {F G A C : Forest}

theorem read_plain (h : none ∉ a) (l : a.length = s.count true)
    (v : Bits) (b : Growth1324.Forest.Cuts.Marks) :
    read (s ++ v) (a ++ b) = s.map some ++ read v b := by
  induction s generalizing a with
  | nil =>
    simp at l
    simp [l]
  | cons z s ih =>
    cases z with
    | false =>
      simp only [List.cons_append, read, List.map_cons]
      rw [ih h (by simpa using l)]
    | true =>
      cases a with
      | nil => simp at l
      | cons m a =>
        cases m with
        | none => simp at h
        | some t =>
          simp only [List.cons_append, read, Option.isSome_some, ↓reduceIte, List.map_cons]
          rw [ih (by simpa using h) (by simpa using l)]

def dots (n : ℕ) : Bits := List.replicate n true

theorem dotted_marks (h : none ∉ Growth1324.Forest.Cuts.marks false x) (n : ℕ) :
    Growth1324.Forest.Cuts.marks false (dots n ++ x) = Growth1324.Forest.Cuts.marks false x ∧
    Growth1324.Forest.Cuts.marks true (dots n ++ x) = List.replicate n none ++ Growth1324.Forest.Cuts.marks true x := by
  induction n with
  | zero => simp [dots]
  | succ n ih =>
    have safe := Growth1324.Forest.Cuts.safe_right [true]
      (show none ∉ Growth1324.Forest.Cuts.marks false (dots n ++ x) by rwa [ih.1])
    change Growth1324.Forest.Cuts.marks false ([true] ++ (dots n ++ x)) = _ ∧
      Growth1324.Forest.Cuts.marks true ([true] ++ (dots n ++ x)) = _
    rw [safe.marks_append, safe.marks_append, ih.1, ih.2]
    simp [List.replicate_succ]

theorem read_dots (n : ℕ) (w : Bits) (b : Growth1324.Forest.Cuts.Marks) :
    read (dots n ++ w) (List.replicate n none ++ b) =
      List.replicate n none ++ read w b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change none :: read (dots n ++ w) (List.replicate n none ++ b) =
      none :: (List.replicate n none ++ read w b)
    rw [ih]

theorem plain_test (h : PartialTest ⟨x, row G, w⟩)
    (e : Growth1324.Forest.Cuts.marks false y = Growth1324.Forest.Cuts.marks false (row G)) : PartialTest ⟨x, y, w⟩ := by
  obtain ⟨d, hd⟩ := Growth1324.Forest.Cuts.reads_exists h.1
  have hy : Growth1324.Forest.Cuts.Reads ⟨x, y, w⟩ d := ⟨hd.sh, hd.op, e.trans hd.cl⟩
  exact hy.test.mpr (hd.test.mp h)

theorem dotted_test (h : PartialTest ⟨x, row G, w⟩) (n : ℕ) :
    PartialTest ⟨dots n ++ x, row G, dots n ++ w⟩ := by
  have d : PartialTest ⟨dots n, [], dots n⟩ :=
    Growth1324.Forest.Cuts.no_right _ ⟨rfl, by simp [dots, List.count_replicate]⟩ rfl
  exact test_append d h (Growth1324.Forest.Cuts.prefix_of_plain (Growth1324.Forest.Cuts.plain_balanced (row_balanced G) false))

/-- A drawing concatenates whole legal pieces. Every piece has exactly
one noninitial free cut (its end), and receives one arbitrary run there.
Tags are a specification of what the decoder reads, never an extra track. -/
inductive Drawing : Forest → Forest → Bits → List ℕ → Bits → Bits → Tags → Prop
  | nil : Drawing [] [] [] [] [] [] []
  | step {A C F G : Forest} {u v x w : Bits} {l : List ℕ} {t : Tags}
      (legal : Legal A C u) (one : k A C u = 1) (n : ℕ)
      (tail : Drawing F G v l x w t) :
      Drawing (A ++ F) (C ++ G) (u ++ v) (n :: l)
        (row A ++ (dots n ++ x)) (u ++ (dots n ++ w))
        (u.map some ++ (List.replicate n none ++ t))

structure Sound (F G : Forest) (s : Bits) (l : List ℕ) (x w : Bits) (t : Tags) : Prop where
  test : PartialTest ⟨x, row G, w⟩
  closes : Growth1324.Forest.Cuts.marks false x = Growth1324.Forest.Cuts.marks false (row F)
  opens : Growth1324.Forest.Cuts.clean (Growth1324.Forest.Cuts.marks true x) = Growth1324.Forest.Cuts.marks true (row F)
  length : x.length = 2 * size F + l.sum
  labels : read w (Growth1324.Forest.Cuts.marks true x) = t
  erase : t.filterMap id = s
  start : t.head? ≠ some none

theorem nonempty_piece (h : k A C u = 1) : u ≠ [] := by
  rintro rfl
  simp [k, tally] at h

theorem erase_run (n : ℕ) : (List.replicate n (none : Option Bool)).filterMap id = [] := by
  simp

theorem erase_old (s : Bits) : (s.map some).filterMap id = s := by
  induction s <;> simp_all

theorem Drawing.sound {l : List ℕ} {t : Tags} (d : Drawing F G s l x w t) :
    Sound F G s l x w t := by
  induction d with
  | nil => exact ⟨Growth1324.Forest.Cuts.no_left _ ⟨rfl,rfl⟩ rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | @step A C F G u v x w l t legal one n _ ih =>
    have ha := Growth1324.Forest.Cuts.plain_balanced (row_balanced A) true
    have dl := dotted_marks (x := x) (by
      rw [ih.closes]
      exact Growth1324.Forest.Cuts.plain_balanced (row_balanced F) false) n
    have sa := Growth1324.Forest.Cuts.safe_left ha (dots n ++ x)
    have sb := Growth1324.Forest.Cuts.safe_left ha (row F)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [row_append]
      exact test_append (legal_iff.mp legal) (dotted_test ih.test n)
        (Growth1324.Forest.Cuts.prefix_of_plain (Growth1324.Forest.Cuts.plain_balanced (row_balanced G) false))
    · rw [row_append, sa.marks_append, sb.marks_append, dl.1, ih.closes]
    · rw [row_append, sa.marks_append, sb.marks_append, dl.2, Growth1324.Forest.Cuts.clean_append,
        Growth1324.Forest.Cuts.clean_append, Growth1324.Forest.Cuts.clean_balanced (row_balanced A), ih.opens]
      have e : Growth1324.Forest.Cuts.clean (List.replicate n none) = [] := by
        clear dl sa
        induction n with
        | zero => rfl
        | succ n hn => rw [List.replicate_succ, Growth1324.Forest.Cuts.clean_none, hn]
      rw [e, List.nil_append]
    · have len := Growth1324.Forest.Cuts.binary_length (row A)
      rw [row_count, row_count] at len
      simp only [List.length_append, dots, List.length_replicate, size_append, List.sum_cons]
      have := ih.length
      omega
    · rw [sa.marks_append, dl.2, read_plain ha (by rw [Growth1324.Forest.Cuts.marks_length]; exact legal.1.1),
        read_dots, ih.labels]
    · rw [List.filterMap_append, List.filterMap_append, erase_old, erase_run, ih.erase,
        List.nil_append]
    · have ne := nonempty_piece one
      cases u with
      | nil => exact (ne rfl).elim
      | cons => simp

theorem recover {F' : Forest} {s' : Bits} {l l' : List ℕ} {t t' : Tags}
    (p : Drawing F G s l x w t) {G' : Forest} (q : Drawing F' G' s' l' x w t') :
    F = F' ∧ s = s' ∧ t = t' := by
  have a := p.sound
  have b := q.sound
  have e := a.labels.symm.trans b.labels
  exact ⟨row_injective (Growth1324.Forest.Cuts.recover_row (a.opens.symm.trans b.opens)
    (a.closes.symm.trans b.closes)), a.erase.symm.trans (by rw [e, b.erase]), e⟩

end
end Growth1324.Lower.DecoratedStacks
