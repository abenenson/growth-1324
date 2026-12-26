import Growth1324.Upper.Interleavings.Survival

open Placement Frames Contour Floor Crossing Survival StanleyWilf
namespace SourceOrder

/-- In preorder, `i` is a vertex and `j` is any strict descendant in its subtree. -/
def Encloses (f : Word) (i j : ℕ) :=
  ∃ p x q, f = p ++ true :: (x ++ false :: q) ∧ Complete x ∧
    i = p.count true ∧ i < j ∧ j ≤ i + x.count true

/-- Mark four actual occurrences, all distinct by construction. The two
ancestry tests are read on matched subtrees of the respective words. -/
def Four (f g s : Word) :=
  ∃ p l b r q : Word,
    s = p ++ false :: (l ++ true :: (b ++ false :: (r ++ true :: q))) ∧
    Below g (p.count false) ((p ++ false :: l).count false + b.count false) ∧
    Encloses f ((p ++ false :: l).count true)
      ((p ++ false :: l).count true + 1 + b.count true + r.count true)

theorem matching {w : Word} (h : Complete w) {p v : Word} (e : w = p ++ true :: v) :
    ∃ x q, v = x ++ false :: q ∧ Complete x := by
  obtain ⟨_,h⟩ := h
  induction h generalizing p v with
  | empty => simp at e
  | @tree x y xs ys a _ ix iy =>
    rcases List.cons_eq_append_iff.mp e with ⟨_,k⟩ | ⟨t,_,k⟩
    · exact ⟨x,y,(List.cons.inj k).2,_,a⟩
    rcases List.append_eq_append_iff.mp k with ⟨u,_,hu⟩ | ⟨u,hu,he⟩
    · cases u with
      | nil => simp at hu
      | cons c u =>
        obtain ⟨_,w⟩ := List.cons.inj hu
        exact iy w
    cases u with
    | nil => simp at he
    | cons c u =>
      obtain ⟨rfl,hv⟩ := List.cons.inj he
      obtain ⟨z,q,eq,ok⟩ := ix hu
      exact ⟨z,q ++ false :: y,by simp [hv,eq],ok⟩

theorem enclosed {f i j} (full : Complete f) (a : Above f i j) : Encloses f i j := by
  obtain ⟨p,t,r,n,e,d,rfl,rfl⟩ := a
  obtain ⟨x,q,k,c⟩ := matching full e
  refine ⟨p,x,q,by rw [e,k],c,rfl,by omega,?_⟩
  rcases List.append_eq_append_iff.mp k with ⟨u,hu,h⟩ | ⟨u,hu,h⟩
  · cases u with
    | nil => simp at h
    | cons b u =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      rw [hu]
      simp
      omega
  cases u with
  | nil => simp at h
  | cons b u =>
    obtain ⟨rfl,_⟩ := List.cons.inj h
    rw [hu] at d
    have v : Valid [] (x ++ false :: u) := by
      have aux {w m} (a : Depth w m) : Valid [] w := by
        induction a with
        | base b => exact valid b []
        | up _ b ih =>
          rw [validAppend]
          exact ⟨ih,valid b _⟩
      exact aux d
    have z := ((validAppend [] x _).mp v).2
    rw [readComplete c,Valid] at z
    exact (z.1 rfl).elim

theorem occurrence {s : Word} {c i} (h : i < s.count c) :
    ∃ p q, s = p ++ c :: q ∧ p.count c = i := by
  induction s generalizing i with
  | nil => simp at h
  | cons b s ih =>
    by_cases e : b = c
    · subst b
      cases i with
      | zero => exact ⟨[],s,rfl,rfl⟩
      | succ i =>
        obtain ⟨p,q,k,rfl⟩ := ih (i := i) (by simpa using h)
        exact ⟨c::p,q,by rw [k]; rfl,by simp⟩
    have r : (b::s).count c = s.count c := by simp [e]
    rw [r] at h
    obtain ⟨p,q,k,rfl⟩ := ih h
    exact ⟨b::p,q,by rw [k]; rfl,by simp [e]⟩

theorem fourLetters {f g s} (h : Complete f) (a : Cross f g s) : Four f g s := by
  obtain ⟨x,b,y,i,j,rfl,lo,mid,hi,d,u⟩ := a
  have eq : (x ++ true :: (b ++ false :: y)).count true =
      x.count true + (b.count true + y.count true + 1) := by simp
  obtain ⟨p,l,rfl,ei⟩ := occurrence lo
  obtain ⟨r,q,rfl,ej⟩ := occurrence
    (show j - ((p ++ false :: l).count true + 1 + b.count true) < y.count true by omega)
  refine ⟨p,l,b,r,q,by simp,by rw [ei]; exact d,?_⟩
  have k : (p ++ false :: l).count true + 1 + b.count true + r.count true = j := by omega
  rw [k]
  exact enclosed h u

/-- The source is just two ordered tree shapes and a mask. There is no
history predicate or additional choice of labelling in this type. -/
structure Source where
  first : Forest
  second : Forest
  mask : Word
  order : Ordered first second mask
  avoids : ¬ Four first.mirror.path second.mirror.path mask

def run (x : Source) := history x.first x.second x.mask

theorem legal (x : Source) : Legal x.first x.second x.mask :=
  ⟨x.order,fun h ↦ x.avoids (fourLetters (balanced _) h)⟩
/-- The event history determines both ordered forests and their interleaving mask. -/
theorem injective : Function.Injective run := by
  intro x y e
  obtain ⟨f,g,s,h,a⟩ := x
  obtain ⟨i,j,t,k,b⟩ := y
  obtain ⟨rfl,rfl,rfl⟩ := uniqueSource h k e
  rfl

theorem survive (x : Source) :
    TrueRun [0] (run x) [0] ∧ Allowed [7] (run x) [7] ∧
    ∃ r, Allowed [0] (run x) [r] ∧ (r = 0 ∨ r = 7) :=
  ⟨exactRun (legal x),free (legal x),capped (legal x)⟩

def embedding : Source ↪ {es : History // Allowed [7] es [7]} :=
  ⟨fun x ↦ ⟨run x,(survive x).2.1⟩,fun _ _ e ↦ injective (congrArg Subtype.val e)⟩

theorem sumBound {n} (e : Site ≃ Fin n) (b : Scan.Bias) {α : ℚ}
    (ha : 0 ≤ α) (hb : α ≤ 1) (i : Fin n) (a : Finset Source)
    (t : Finset {es : History // Allowed [7] es [7]}) (sub : a.map embedding ⊆ t) :
    (∑ x ∈ a, Bridge.execute e b α (run x) [0] i) ≤
      ∑ y ∈ t, Scan.probability e b α y.val i := by
  have ge := Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun y ↦ Scan.probability e b α y.val i)
    (fun y _ _ ↦ Invariant.positive e b ha hb y.val i)
  rw [Finset.sum_map] at ge
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) ge
  exact fun x _ ↦ (payment (legal x) e b α i).1

end SourceOrder
