import Tests.Upper.Layers.MaskRecovery

open StanleyWilf Walk RootCut
namespace Boundary

variable {A : Type}

theorem woven {w} {u j m : List A} (h : Weave w u j m) (x : A) :
    x ∈ m ↔ x ∈ u ∨ x ∈ j := by
  induction h with
  | nil => simp
  | first _ _ ih => simp [ih,or_assoc]
  | second _ _ ih => simp [ih,or_left_comm]

theorem same_points {f l} {r s : List A} (h : Layout f l r s) (x : A) :
    x ∈ r ↔ x ∈ s := by
  induction l generalizing f r s with
  | nil => rw [Layout] at h; exact members h x
  | cons e l ih =>
    obtain ⟨_,_,u,v,j,m,p,q,t,w,rfl,rfl,tail⟩ := h
    rw [List.mem_append,woven w,members t,List.mem_append,ih tail,List.mem_append,or_assoc]

theorem starts_false (e : Edge) (a : e.first = leaf) (pos : 0 < cost e) :
    ∃ w, e.mask = false :: w := by
  have dim := Charge.dimensions (⟨⟨e,a⟩,rfl⟩ : Charge.Fiber leaf e.second)
  change e.mask.count true = 1 ∧ e.mask.count false = cost e at dim
  obtain ⟨one,many⟩ := dim
  rcases e.order.2.2 with nil | endBit
  · simp [nil] at one
  obtain ⟨p,eq⟩ := List.getLast?_eq_some_iff.mp endBit
  cases p with
  | nil =>
    rw [eq] at many
    exact (pos.ne many).elim
  | cons x p =>
    cases x with
    | false => exact ⟨p ++ [true],eq⟩
    | true => simp [eq] at one

/-- The maximum cannot be first for a represented block of length at least two. -/
theorem distinct_heads {e l} {x : A} {r s : List A} (fresh : x ∉ s) :
    ¬ Layout leaf (e::l) (x::r) (x::s) := by
  intro h
  obtain ⟨a,pos,u,v,j,m,p,q,t,w,first,second,tail⟩ := h
  obtain ⟨z,eq⟩ := starts_false e a pos
  obtain ⟨y,hy,jy⟩ := pick w [] false z eq
  change m[0]? = some y at hy
  change j[0]? = some y at jy
  have yx := congrArg (fun l : List A => l[0]?) first
  have ml : 0 < m.length := (List.getElem?_eq_some_iff.mp hy).choose
  change some x = (m ++ q)[0]? at yx
  rw [List.getElem?_append_left ml,hy] at yx
  have mem := (same_points tail y).mpr (List.mem_append.mpr (.inl (List.mem_of_getElem? jy)))
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from track_len t)
  have sp := (List.cons.inj second).2
  exact fresh (by rw [sp,Option.some.inj yx]; exact mem)

theorem stalled_unrepresented (l : List Edge) :
    ¬ Represents ⟨2,CoverageTests.falling⟩ l := by
  intro h
  cases l with
  | nil => exact (show 1 ≠ 2 by decide) (represented_size h).2
  | cons e l =>
    change Layout leaf (e::l) ([0,1] : List (Fin 2)) [0,1] at h
    exact distinct_heads (by decide) h

theorem cannot_drop_indec :
    ¬ ∀ p : Block, 0 < p.1 → ∃ l, Represents p l := by
  intro h
  obtain ⟨l,t⟩ := h ⟨2,CoverageTests.falling⟩ (by decide)
  exact stalled_unrepresented l t

end Boundary
