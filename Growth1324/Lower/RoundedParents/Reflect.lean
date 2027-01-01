module

public import Growth1324.Lower.RoundedParents.Project

@[expose] public section

/-! Reflection acts on the whole contour, reversing each sibling list. -/
namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank)
noncomputable section

variable {F G : Forest} {b : Bits} {i j a z : Nat}

theorem mirror_append (u v : Bits) : mirror (u ++ v) = mirror v ++ mirror u := by
  simp [mirror]

theorem mirror_tree (u : Bits) : mirror (Growth1324.Forest.Cuts.tree u) = Growth1324.Forest.Cuts.tree (mirror u) := by
  simp [mirror, Growth1324.Forest.Cuts.tree]

theorem mirror_count (u : Bits) (x : Bool) : (mirror u).count (!x) = u.count x := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    rw [show y :: u = [y] ++ u by rfl, mirror_append, List.count_append, ih,
      List.count_append, Nat.add_comm]
    cases x <;> cases y <;> simp [mirror]

theorem reflected_exists (F : Forest) : ∃ G, row G = mirror (row F) := by
  induction F using (measure size).wf.induction with
  | h F ih =>
    cases F with
    | nil => exact ⟨[], rfl⟩
    | cons t B =>
      obtain ⟨A, rfl⟩ := children t
      obtain ⟨C, hc⟩ := ih A (show size A < size (node A :: B) by rw [size_node]; omega)
      obtain ⟨D, hd⟩ := ih B (show size B < size (node A :: B) by rw [size_node]; omega)
      exact ⟨D ++ [node C], by
        rw [row_append, row_cons, row_cons, hd, mirror_append]
        simp [node, mirror_tree, hc, show row [] = [] by rfl]⟩

def reflect (F : Forest) := Classical.choose (reflected_exists F)

theorem row_reflect (F : Forest) : row (reflect F) = mirror (row F) :=
  Classical.choose_spec (reflected_exists F)

theorem reflect_twice (F : Forest) : reflect (reflect F) = F := by
  apply row_injective
  rw [row_reflect, row_reflect, mirror_mirror]

theorem size_reflect (F : Forest) : size (reflect F) = size F := by
  rw [← row_count (reflect F) (!false), row_reflect, mirror_count, row_count]

theorem reflect_nil : reflect [] = [] := empty_of_size (size_reflect [])

theorem reflect_append (F G : Forest) : reflect (F ++ G) = reflect G ++ reflect F := by
  apply row_injective
  rw [row_reflect, row_append, mirror_append, row_append, row_reflect, row_reflect]

theorem reflect_node (F : Forest) : reflect [node F] = [node (reflect F)] := by
  apply row_injective
  rw [row_reflect, row_cons, row_cons]
  simp [node, mirror_tree, row_reflect, show row [] = [] by rfl]

theorem length_reflect (F : Forest) : (reflect F).length = F.length := by
  induction F with
  | nil => rw [reflect_nil]
  | cons t F ih =>
    obtain ⟨A, rfl⟩ := children t
    rw [show node A :: F = [node A] ++ F by rfl, reflect_append, reflect_node]
    simp [ih]

theorem pair_reflect (hi : i < (row F).length) (hj : j < (row F).length) :
    Pair (row (reflect F)) (revPos (row F) j) (revPos (row F) i) ↔ Pair (row F) i j := by
  rw [row_reflect]
  exact pair_mirror_iff hi hj

theorem rank_mirror {x : Bool} (h : b[i]? = some x) (y : Bool) :
    rank (mirror b) (!y) (revPos b i) + rank b y i + [x].count y = b.count y := by
  obtain ⟨u, v, rfl, _, rfl⟩ := occ_iff.mpr ⟨h, rfl⟩
  have e : revPos (u ++ x :: v) u.length = v.length := by
    simp [revPos]; omega
  have q : mirror (u ++ x :: v) = mirror v ++ (!x) :: mirror u := by simp [mirror]
  rw [e, rank, q, ← mirror_length v, List.take_left, mirror_count, rank, List.take_left,
    List.count_append, show x :: v = [x] ++ v by rfl, List.count_append]
  omega

/-- Postorder offsets count closes before each endpoint. -/
def Post (F : Forest) (a z : Nat) : Prop :=
  ∃ i j, Pair (row F) i j ∧ rank (row F) false i = a ∧ rank (row F) false j = z

theorem post_reflect (h : Post F a z) :
    Pre (reflect F) (size F - (z+1)) (size F - a) := by
  obtain ⟨i, j, p, rfl, rfl⟩ := h
  have u := rank_mirror p.ends.1 false
  have v := rank_mirror p.ends.2.1 false
  rw [row_count] at u v
  simp only [Bool.not_false, show [true].count false = 0 by rfl,
    show [false].count false = 1 by rfl] at u v
  unfold Pre
  rw [row_reflect]
  exact ⟨_, _, p.reflect, by omega, by omega⟩

theorem pre_reflect (h : Pre F a z) :
    Post (reflect F) (size F - z) (size F - (a+1)) := by
  obtain ⟨i, j, p, rfl, rfl⟩ := h
  have u := rank_mirror p.ends.1 true
  have v := rank_mirror p.ends.2.1 true
  rw [row_count] at u v
  simp only [Bool.not_true, show [true].count true = 1 by rfl,
    show [false].count true = 0 by rfl] at u v
  unfold Post
  rw [row_reflect]
  exact ⟨_, _, p.reflect, by omega, by omega⟩

end
end Growth1324.Lower.RoundedParents
