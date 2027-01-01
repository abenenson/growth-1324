module

public import Growth1324.Forest.Strip.Order

@[expose] public section

/-! Cut a simultaneous order at multiples of the piece length. The right
suffix is fixed by the length, so equality of codes cancels that suffix
on each projection, including when there is only one row. -/

namespace Growth1324.Forest.Strip
open Trace Bundle Letter

variable {D k t : ℕ} {w z : Events} {u v j u' v' j' : Bits}

/-- The expansion can precede any passing list of blocks. In particular
the continuation may consist entirely of unmatched first-row opens. -/
def Full (u v j : Bits) : Prop :=
  ∃ s, Bundle.project s = ⟨u,v,j⟩ ∧
    ∀ r, Blocks r → Nonreject r → Blocks (s ++ r) ∧ Nonreject (s ++ r)

theorem full_nil : Full [] [] [] := ⟨[],rfl,fun _ b h => ⟨b,h⟩⟩

theorem Full.prepend (h : Full u' v' j') (c : Bundle.Complete ⟨u,v,j⟩)
    (f : ¬ Bundle.Crossing ⟨u,v,j⟩) : Full (u ++ u') (v ++ v') (j ++ j') := by
  obtain ⟨s,e,g⟩ := h
  obtain ⟨l,r,q⟩ := expand_rows_eq c
  simp only [Bundle.project, Triple.mk.injEq] at e
  refine ⟨expand _ c ++ s, ?_, ?_⟩
  · unfold row at l r q e
    simp only [Bundle.project, row, List.filterMap_append, l,r,q,e.1,e.2.1,e.2.2]
  · intro x a b
    rw [List.append_assoc]
    obtain ⟨m,n⟩ := g x a b
    exact ⟨(expand_spec c).1.append m, ((expand_iff c).mp f).append n (l.symm ▸ c.2.1)⟩

def Solid (D : ℕ) (u v : Streams) : Prop :=
  ∀ i, i+1 < D → Full (u i) (u (i+1)) (v i)

def sheet (D : ℕ) (w : Events) := weave D (rows w) (links w)

theorem sheet_append (D : ℕ) (w z : Events) (i : Fin (2*D-1)) :
    sheet D (w ++ z) i = sheet D w i ++ sheet D z i := by
  simp only [sheet, weave, rows, links, row, pairs, List.filterMap_append]
  split <;> rfl

def Pass (D : ℕ) (w : Events) := Within D w ∧ ∀ i, i+1 < D → Passing (pairs w i)

theorem Pass.split (h : Pass D (w ++ z)) : Pass D w ∧ Pass D z := by
  obtain ⟨a,b⟩ := within_append.mp h.1
  have p (i : ℕ) (hi : i+1 < D) : Passing (pairs w i ++ pairs z i) := by
    simpa only [pairs, List.filterMap_append] using h.2 i hi
  refine ⟨⟨a,fun i hi => ?_⟩,⟨b,fun i hi => ?_⟩⟩
  · exact Passing.factor (l := []) (r := pairs z i) (p i hi)
  · apply Passing.factor (l := pairs w i) (r := [])
    simpa using p i hi

theorem Pass.mem (h : Pass D w) (e : w.length = t) : sheet D w ∈ B D t := by
  rw [mem_B]
  constructor
  · rw [← e, ← size_rows h.1]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sheet, cells_weave _ _ (Finset.mem_range.mp hi)]
  · intro i hi
    rw [triple, sheet, cells_weave _ _ (by omega), cells_weave _ _ hi, joins_weave _ _ hi]
    change PartialTest (triple (rows w) (links w) i)
    rw [← pair_project]
    exact (h.2 i hi).encode.1

def fill (k : ℕ) : Events := List.replicate k (0,true)

theorem pair_fill (i k : ℕ) : Blocks (pairs (fill k) i) ∧ Nonreject (pairs (fill k) i) := by
  have eq : pairs (fill k) i = if i = 0 then List.replicate k Letter.a else [] := by
    induction k with
    | zero => simp [fill,pairs]
    | succ k ih =>
      rw [show fill (k+1) = (0,true)::fill k from List.replicate_succ, pairs_cons, ih]
      cases i <;> simp [List.replicate_succ]
  rw [eq]
  clear eq
  split
  · constructor
    · induction k with
      | zero => exact Blocks.nil
      | succ k ih =>
        rw [List.replicate_succ]
        exact Blocks.x 0 ih
    · rw [nonreject_iff]
      rintro ⟨_,j,h⟩
      have := List.mem_of_getElem? h.2.1
      simp at this
  · exact ⟨Blocks.nil,by simp [Nonreject]⟩

theorem order_padded {r s : Streams} (h : Solid D r s) (hd : 0 < D) (k : ℕ) :
    ∃ w, w.length = size D r ∧ sheet D w = weave D r s ∧ Pass D (w ++ fill k) := by
  classical
  have ex : ∀ i : ℕ, ∃ l : Letters, i+1 < D →
      Bundle.project l = triple r s i ∧ Passing (l ++ pairs (fill k) i) := by
    intro i
    by_cases hi : i+1 < D
    · obtain ⟨l,e,g⟩ := h i hi
      obtain ⟨b,n⟩ := pair_fill i k
      obtain ⟨x,y⟩ := g _ b n
      exact ⟨l,fun _ => ⟨e,x.bundled,y⟩⟩
    · exact ⟨[],fun a => False.elim (hi a)⟩
  choose l hl using ex
  obtain ⟨w,b,p,q⟩ := simultaneous D r l (by
    intro i hi
    exact ⟨congrArg Triple.first (hl i hi).1,congrArg Triple.second (hl i hi).1⟩)
  refine ⟨w,?_,?_,within_append.mpr ⟨b,?_⟩,?_⟩
  · rw [← size_rows b]
    apply Finset.sum_congr rfl
    intro i hi
    rw [p i (Finset.mem_range.mp hi)]
  · apply tracks_ext
    · intro i hi
      rw [sheet, cells_weave _ _ hi, cells_weave _ _ hi, p i hi]
    · intro i hi
      rw [sheet, joins_weave _ _ hi, joins_weave _ _ hi, links, q i hi]
      exact congrArg Triple.shuffle (hl i hi).1
  · intro x hx
    obtain rfl := (List.mem_replicate.mp hx).2
    exact hd
  · intro i hi
    rw [show pairs (w ++ fill k) i = pairs w i ++ pairs (fill k) i by
      simp only [pairs,List.filterMap_append], q i hi]
    exact (hl i hi).2

abbrev Pieces (D t k : ℕ) := Fin k → ↥(B D t)

def assemble (p : Pieces D t k) : Tracks D :=
  fun i => (List.ofFn (fun a => (p a).val i)).flatten

theorem cut_order (h : Pass D w) (len : w.length = k*t) :
    ∃ p : Pieces D t k, assemble p = sheet D w := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at len
    subst w
    refine ⟨Fin.elim0,?_⟩
    funext i
    simp [assemble,sheet,weave,rows,links,pairs,row]
  | succ k ih =>
    rw [Nat.succ_mul] at len
    have eq := List.take_append_drop t w
    rw [← eq] at h
    obtain ⟨a,b⟩ := h.split
    obtain ⟨p,e⟩ := ih b (by simp [len])
    let x : ↥(B D t) := ⟨_,a.mem (by rw [List.length_take, min_eq_left (by omega)])⟩
    refine ⟨Fin.cons x p,?_⟩
    funext i
    have y := congrFun e i
    rw [← eq, sheet_append]
    simp only [assemble, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons]
    exact congrArg (sheet D (w.take t) i ++ ·) y

theorem pieces_exist {r s : Streams} (h : Solid D r s) (hd : 0 < D)
    (len : size D r ≤ k*t) :
    ∃ p : Pieces D t k, ∀ i, assemble p i =
      weave D r s i ++ sheet D (fill (k*t - size D r)) i := by
  obtain ⟨w,e,g,f⟩ := order_padded h hd (k*t - size D r)
  obtain ⟨p,q⟩ := cut_order (k := k) (t := t) f (by
    rw [List.length_append, e, fill, List.length_replicate]; omega)
  exact ⟨p,fun i => by rw [q,sheet_append,g]⟩

end Growth1324.Forest.Strip
