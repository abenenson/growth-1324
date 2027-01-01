module

public import Growth1324.Lower.MaskedJoins.Finite
public import Growth1324.Lower.BlockRenewal

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps BlockRenewal

variable {F G : Forest} {s b : Bits}

theorem x_len (s : Bits) (p : Bool) : (xMask p s).length = s.count true := by
  induction s generalizing p with
  | nil => rfl
  | cons x s ih => cases x <;> simp [xMask, ih]

theorem boundary_after (a : Tree) (F : Forest) (k : ℕ) :
    Boundary (a :: F) (half a + k) ↔ Boundary F k := by
  have := (tree_counts a).2.2
  rw [boundary_cons a F (by omega)]
  simp

theorem req_iff (len : b.length = size F) :
    Required F 0 b ↔ ∀ i, b[i]? = some false → Boundary F i := by
  induction F generalizing b with
  | nil =>
    have e : b = [] := List.length_eq_zero_iff.mp len
    simp [e, Required]
  | cons a F ih =>
    rw [size_cons] at len
    rw [Required, Nat.zero_sub, ih (by rw [List.length_drop]; omega)]
    constructor
    · rintro ⟨h, t⟩ i hi
      by_cases lt : i < half a
      · by_cases z : i = 0
        · rw [z]; exact boundary_zero _
        rw [h i lt (.inl (by omega))] at hi
        contradiction
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      exact (boundary_after _ _ _).mpr (t k (by simpa using hi))
    · intro h
      refine ⟨fun i lt pos => ?_, fun k hk => (boundary_after a F k).mp (h _ (by simpa using hk))⟩
      have hi : i < b.length := by omega
      rw [List.getElem?_eq_getElem hi]
      cases e : b[i] with
      | true => rfl
      | false =>
        obtain ⟨k,hk,_⟩ := (boundary_cons a F (show 0 < i by omega)).mp
          (h i ((List.getElem?_eq_getElem hi).trans (congrArg some e)))
        omega

theorem yreq_iff (len : b.length = size G) :
    YRequired G b ↔ ∀ i, b[i]? = some false → Boundary G (i+1) := by
  induction G generalizing b with
  | nil =>
    have e : b = [] := List.length_eq_zero_iff.mp len
    simp [e, YRequired]
  | cons a G ih =>
    rw [size_cons] at len
    rw [YRequired, ih (by rw [List.length_drop]; omega)]
    constructor
    · rintro ⟨h, t⟩ i hi
      by_cases lt : i+1 < half a
      · have hx : (b.take (half a - 1))[i]? = some false := by
          simp [show i < half a - 1 by omega, hi]
        rw [h] at hx
        simp [show i < half a - 1 by omega] at hx
      by_cases e : i+1 = half a
      · rw [e]
        exact ⟨[a], G, rfl, by simp [size]⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show half a ≤ i by omega)
      rw [Nat.add_assoc, boundary_after]
      exact t k (by simpa using hi)
    · intro h
      refine ⟨?_, fun k hk => (boundary_after a G (k+1)).mp ?_⟩
      · have eq : (b.take (half a - 1)).length = half a - 1 := by rw [List.length_take]; omega
        conv => rhs; rw [← eq]
        apply List.eq_replicate_of_mem
        intro x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        have lt := (List.getElem?_eq_some_iff.mp hi).choose
        rw [List.length_take] at lt
        cases x with
        | true => rfl
        | false =>
          have g : b[i]? = some false := by
            simpa [List.getElem?_take, show i < half a - 1 by omega] using hi
          obtain ⟨k,hk,_⟩ := (boundary_cons a G (Nat.succ_pos i)).mp (h i g)
          omega
      · rw [← Nat.add_assoc]
        exact h _ (by simpa using hk)

theorem xx (p : Bool) (u v : Bits) :
    (xMask p (u ++ true :: true :: v))[u.count true + 1]? = some false := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => cases x <;> simp [xMask, ih]

theorem yy (u v : Bits) :
    (yMask (u ++ false :: false :: v))[u.count false]? = some false := by
  rw [y_split, ← y_length]
  simp [nextX]

theorem xx_inv (p : Bool) (i : ℕ) (h : (xMask p s)[i]? = some false) :
    (p = false ∧ i = 0 ∧ ∃ v, s = true :: v) ∨
      ∃ u v, s = u ++ true :: true :: v ∧ i = u.count true + 1 := by
  induction s generalizing p i with
  | nil => simp [xMask] at h
  | cons x s ih =>
    cases x
    · obtain ⟨u,v,rfl,rfl⟩ := (ih true i h).resolve_left (by simp)
      exact .inr ⟨false :: u, v, rfl, by simp⟩
    cases i with
    | zero => exact .inl ⟨Option.some.inj h,rfl,s,rfl⟩
    | succ i =>
      right
      rcases ih false i h with ⟨_,rfl,v,rfl⟩ | ⟨u,v,rfl,rfl⟩
      · exact ⟨[],v,rfl,rfl⟩
      · exact ⟨true :: u, v, rfl, by simp⟩

theorem yy_inv (i : ℕ) (h : (yMask s)[i]? = some false) :
    i+1 = s.count false ∨ ∃ u v, s = u ++ false :: false :: v ∧ i = u.count false := by
  induction s generalizing i with
  | nil => simp [yMask] at h
  | cons x s ih =>
    cases x
    · cases i with
      | zero =>
        cases s with
        | nil => left; rfl
        | cons x s =>
          cases x
          · exact .inr ⟨[],s,rfl,rfl⟩
          · simp [yMask, nextX] at h
      | succ i =>
        rcases ih i h with e | ⟨u,v,rfl,rfl⟩
        · left; simp [e]
        · exact .inr ⟨false :: u,v,rfl,by simp⟩
    · rcases ih i h with e | ⟨u,v,rfl,rfl⟩
      · left; simp [e]
      · exact .inr ⟨true :: u,v,rfl,by simp⟩

theorem marked_iff (j : Join F G s) :
    Marked (physical F G) s ↔ Required F 0 (xMask false s) ∧ YRequired G (yMask s) := by
  rw [req_iff ((x_len _ _).trans j.1), yreq_iff ((y_length _).trans j.2)]
  constructor
  · intro m
    constructor
    · intro i h
      rcases xx_inv _ _ h with ⟨_,rfl,_⟩ | ⟨u,v,rfl,rfl⟩
      · exact boundary_zero _
      · simpa [physical, ends] using m u true v rfl
    · intro i h
      rcases yy_inv _ h with e | ⟨u,v,rfl,rfl⟩
      · rw [e, j.2]; exact boundary_end _
      · simpa [physical, ends] using m u false v rfl
  · rintro ⟨x,y⟩ u c v rfl
    cases c
    · simpa [physical, ends] using y _ (yy u v)
    · simpa [physical, ends] using x _ (xx false u v)


/-- An interpretation of the projected letters. Multiplicities still
belong to the original indices. No physical selection is postulated. -/
structure ReadingMap (D : Library) where
  tree : D.shape → Tree
  order : ∀ x, half (tree x) = D.order x
  unitShape : ∀ I : Index D, ∀ x ∈ I.val, D.order x = 1 → x = D.single

namespace ReadingMap
variable {D : Library} (L : ReadingMap D)

def forest (J : List D.shape) := J.map L.tree

theorem order_eq (J : List D.shape) : size (L.forest J) = vertices D J := by
  simp [size, forest, vertices, Function.comp_def, L.order]

theorem ends_eq (J : List D.shape) : Boundary (L.forest J) = AtEnd D.order J := by
  rw [at_tree, forest, at_map, show half ∘ L.tree = D.order from funext L.order]

theorem physical_eq (I J : List D.shape) :
    physical (L.forest I) (L.forest J) = treeEnds D I J := by
  rw [physical, L.ends_eq, L.ends_eq, treeEnds]

def test : Test D := fun I J s =>
  ¬ Growth1324.Forest.Bundle.Crossing (contour (L.forest I.val) (L.forest (shapes J)) s)

theorem primitive_iff (I : Index D) (J : List (Index D)) (s : Bits) :
    IsPrimitive L.test I J s ↔
      Local (L.forest I.val) (L.forest (shapes J)) 0 false s ∧ Simple (blockEnds I J) s := by
  constructor
  · intro p
    have j : Join (L.forest I.val) (L.forest (shapes J)) s :=
      ⟨p.left.trans (L.order_eq _).symm, p.right.trans (L.order_eq _).symm⟩
    exact ⟨⟨⟨join_iff.mp j,p.restricted⟩, (marked_iff j).mp (by rw [L.physical_eq]; exact p.marked)⟩,
      p.simple⟩
  · rintro ⟨⟨l,m⟩,a⟩
    have j := join_iff.mpr l.1
    exact ⟨j.1.trans (L.order_eq _), j.2.trans (L.order_eq _),
      by rw [← L.physical_eq]; exact (marked_iff j).mpr m, a, l.2⟩

theorem flat_test (j : Fin D.m) (J : List (Index D)) (s : Bits) :
    L.test (flat j) J s := by
  rintro ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,nest⟩,_⟩
  obtain ⟨A,a,B,i,k,x,y,eq,_,_,_,_,p,r,h,g⟩ :=
    nested_local (F := L.forest (flat j).val) nest
  have mem : a ∈ L.forest (flat j).val := by rw [eq]; simp
  simp [forest, flat] at mem
  have ha : half a = 1 := by rw [mem, L.order, D.one]
  have count := Growth1324.Forest.Cuts.binary_length a.val
  rw [(tree_counts a).1, (tree_counts a).2.1, ha] at count
  have := r.lt
  have := p.bound
  omega

end ReadingMap
end Growth1324.Lower.MaskedJoins
