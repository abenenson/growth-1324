module

public import Growth1324.Lower.TreeGaps.Forest

@[expose] public section

/-! Joins in the original preorder and postorder, with both contours complete. -/
namespace Growth1324.Lower.TreeGaps
open Growth1324.Forest.Trace

def contour (F G : Forest) (s : Bits) : Growth1324.Forest.Bundle.Triple := ⟨row F, row G, s⟩
def Join (F G : Forest) (s : Bits) : Prop :=
  s.count true = size F ∧ s.count false = size G
def Legal (F G : Forest) (s : Bits) : Prop :=
  Growth1324.Forest.Bundle.Agree (contour F G s) ∧ ¬ Growth1324.Forest.Bundle.Crossing (contour F G s)

variable {F G A B C D : Forest} {s u v : Bits}

theorem join_iff : Join F G s ↔ Growth1324.Forest.Bundle.Agree (contour F G s) := by
  simp only [Join, Growth1324.Forest.Bundle.Agree, contour, row_count, eq_comm]

theorem complete_iff : Growth1324.Forest.Bundle.Complete (contour F G s) ↔ Join F G s :=
  ⟨fun h => join_iff.mpr h.1, fun h => ⟨join_iff.mp h, row_balanced F, row_balanced G⟩⟩

theorem legal_iff : Legal F G s ↔ Growth1324.Forest.Bundle.PartialTest (contour F G s) := by
  refine ⟨?_, fun h => ⟨h.1, h.no_crossing⟩⟩
  rintro ⟨ag, nc⟩
  refine ⟨ag, ?_⟩
  rintro i j x y ij ax ay ⟨late, early⟩
  exact nc ⟨i, j, x, y, ij, ax, ay,
    late.resolve_left (fun h => h.2 ((row_balanced F).paired.1 x h.1)),
    early.resolve_left (fun h => h.2 ((row_balanced G).paired.2 y h.1))⟩

theorem Join.append (h : Join A C u) (g : Join B D v) :
    Join (A ++ B) (C ++ D) (u ++ v) := by
  simp only [Join, List.count_append, size_append, h.1, h.2, g.1, g.2, and_self]

theorem shift_aligned {b : Bool} {i x : Nat} (h : Join A C u)
    (a : Growth1324.Forest.Bundle.Aligned (contour F G s) b i x) (B D : Forest) (v : Bits) :
    Growth1324.Forest.Bundle.Aligned (contour (A ++ F ++ B) (C ++ G ++ D) (u ++ s ++ v))
      b (u.length + i) ((Growth1324.Forest.Bundle.track (contour A C u) b).length + x) := by
  obtain ⟨k, p, q⟩ := a
  refine ⟨u.count b + k, Growth1324.Forest.Cuts.occ_shift u v p, ?_⟩
  cases b
  · change Occ (row (C ++ G ++ D)) false _ ((row C).length + x)
    rw [row_append, row_append, h.2, ← row_count C false]
    exact Growth1324.Forest.Cuts.occ_shift _ _ q
  · change Occ (row (A ++ F ++ B)) true _ ((row A).length + x)
    rw [row_append, row_append, h.1, ← row_count A true]
    exact Growth1324.Forest.Cuts.occ_shift _ _ q

theorem shift_nested {i j x y : Nat} (h : Nested (row F) i j x y) (A B : Forest) :
    Nested (row (A ++ F ++ B)) ((row A).length + i) ((row A).length + j)
      ((row A).length + x) ((row A).length + y) := by
  rw [row_append, row_append]
  exact ⟨Growth1324.Forest.Cuts.pair_shift _ _ h.1, Growth1324.Forest.Cuts.pair_shift _ _ h.2.1,
    Nat.add_lt_add_left h.2.2.1 _, Nat.add_lt_add_left h.2.2.2 _⟩

theorem shift_crossing (h : Join A C u) (p : Growth1324.Forest.Bundle.Crossing (contour F G s))
    (B D : Forest) (v : Bits) :
    Growth1324.Forest.Bundle.Crossing (contour (A ++ F ++ B) (C ++ G ++ D) (u ++ s ++ v)) := by
  obtain ⟨i, j, x, y, ij, ax, ay, ⟨t, z, q, r, jt, az, l⟩, w, k, a, b, wi, ak, e⟩ := p
  exact ⟨_, _, _, _, Nat.add_lt_add_left ij u.length, shift_aligned h ax B D v,
    shift_aligned h ay B D v, ⟨_, _, _, _, Nat.add_lt_add_left jt u.length,
      shift_aligned h az B D v, shift_nested (F := F) l A B⟩,
    ⟨_, _, _, _, Nat.add_lt_add_left wi u.length, shift_aligned h ak B D v,
      shift_nested (F := G) e C D⟩⟩

theorem legal_append_iff (h : Join A C u) (g : Join B D v) :
    Legal (A ++ B) (C ++ D) (u ++ v) ↔ Legal A C u ∧ Legal B D v := by
  constructor
  · intro p
    refine ⟨⟨join_iff.mp h, fun x => p.2 ?_⟩, ⟨join_iff.mp g, fun x => p.2 ?_⟩⟩
    · simpa using shift_crossing (show Join [] [] [] from ⟨rfl, rfl⟩) x B D v
    · simpa using shift_crossing h x [] [] []
  · rintro ⟨p, q⟩
    apply legal_iff.mpr
    unfold contour
    rw [row_append, row_append]
    exact Growth1324.Forest.ReflectedEdge.test_append (legal_iff.mp p) (legal_iff.mp q)
      ((balanced_iff _).mp (row_balanced D)).2

theorem left_join : Join F [] s ↔ s = List.replicate (size F) true := by
  constructor
  · intro h
    have hz : s.count false = 0 := h.2
    have len := Growth1324.Forest.Cuts.binary_length s
    rw [← show s.length = size F by have := h.1; omega]
    apply List.eq_replicate_of_mem
    intro x hx
    cases x
    · exact False.elim (List.count_eq_zero.mp hz hx)
    · rfl
  · rintro rfl
    simp [Join, size, List.count_replicate]

theorem right_join : Join [] G s ↔ s = List.replicate (size G) false := by
  constructor
  · intro h
    have hz : s.count true = 0 := h.1
    have len := Growth1324.Forest.Cuts.binary_length s
    rw [← show s.length = size G by have := h.2; omega]
    apply List.eq_replicate_of_mem
    intro x hx
    cases x
    · rfl
    · exact False.elim (List.count_eq_zero.mp hz hx)
  · rintro rfl
    simp [Join, size, List.count_replicate]

theorem legal_one_side (h : Join F G s) (e : F = [] ∨ G = []) : Legal F G s := by
  refine ⟨join_iff.mp h, ?_⟩
  rintro ⟨_, _, _, _, _, a, b, _⟩
  rcases e with rfl | rfl
  · exact Nat.not_lt_zero _ (Growth1324.Forest.ReflectedEdge.aligned_bounds a).2
  · exact Nat.not_lt_zero _ (Growth1324.Forest.ReflectedEdge.aligned_bounds b).2

end Growth1324.Lower.TreeGaps
