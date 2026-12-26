module
prelude
public import Growth1324.Upper.Keys.Words.WordBounds

@[expose] public section
namespace Graph
open Forest

/-- Lexicographic traversal bounded by remaining letters, depth and remaining opens. -/
def pool : Nat → Nat → Nat → List Word
  | 0, _, _ => [[]]
  | fuel+1, d, a =>
    [] :: ((if a = 0 then [] else pool fuel (d+1) (a-1)).map (List.cons false) ++
      (if d = 0 then [] else pool fuel (d-1) a).map (List.cons true))

def lexBefore : Word → Word → Prop := List.Lex (fun b c => b = false ∧ c = true)

def bucket (i : Nat) :=
  (pool 18 0 9).filter (fun w => decide (w.length = 2*i ∧ opens w = i))

def shorts := (List.range 10).flatMap bucket
def longs := (pool 20 0 10).filter (fun w => decide (w.getLast? = some false ∧ opens w = 10))
def letters := (pool 18 0 9).filter (fun w => decide (w.getLast? = some false))
def codes := shorts ++ longs

/-- Short keys use tag 0. The empty child prefix has tag 1, and nonempty prefixes use 2 plus their index in `letters`. -/
def tag : Word → Nat
  | [] => 1
  | b :: w => 2 + letters.idxOf (b :: w)

def shortKey (f : Forest) : Key := ⟨0,f,[]⟩
def longKey (p : Forest) (u : Word) : Key := ⟨tag u,crossing p,[]⟩

def rootKey (w : Word) : Option Key :=
  if w = [] then none else
  if need w = 0 ∧ w.length = 2 * opens w ∧ opens w < 10 then some (shortKey (parse w).front)
  else if need w = 0 ∧ w.getLast? = some false ∧ opens w = 10 then
    some (longKey (parse w).front ((parse w).rest.getD []))
  else none

def roots := codes.filterMap rootKey

theorem pool_mem (w : Word) (fuel d a : Nat) :
    w ∈ pool fuel d a ↔ w.length ≤ fuel ∧ need w ≤ d ∧ opens w ≤ a := by
  induction fuel generalizing w d a with
  | zero => cases w <;> simp [pool, need, opens]
  | succ fuel ih =>
    cases w with
    | nil => simp [pool, need, opens]
    | cons b w =>
      cases b <;> simp [pool, need, opens, ih] <;> omega

theorem pool_order (fuel d a : Nat) : (pool fuel d a).Pairwise lexBefore := by
  induction fuel generalizing d a with
  | zero => exact List.pairwise_singleton _ _
  | succ fuel ih =>
    rw [pool]
    constructor
    · intro y hy
      rcases List.mem_append.mp hy with h | h <;>
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h <;> exact List.Lex.nil
    · refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
      · apply List.Pairwise.map _ (fun _ _ h => List.Lex.cons (a := false) h)
        split
        · constructor
        · apply ih
      · apply List.Pairwise.map _ (fun _ _ h => List.Lex.cons (a := true) h)
        split
        · constructor
        · apply ih
      · intro x hx y hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        exact List.Lex.rel ⟨rfl,rfl⟩

theorem bucket_mem (i : Nat) {w : Word} :
    w ∈ bucket i ↔ Short w ∧ opens w = i := by
  simp only [bucket, List.mem_filter, pool_mem, decide_eq_true_eq, Short]
  omega

theorem shorts_order : shorts.Pairwise
    (fun u v => u.length < v.length ∨ (u.length = v.length ∧ lexBefore u v)) := by
  have lengths {w : Word} {i : Nat} (h : w ∈ bucket i) : w.length = 2*i := by
    obtain ⟨hs,rfl⟩ := (bucket_mem i).mp h
    exact hs.2.1
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    have hp : (bucket i).Pairwise lexBefore := List.Pairwise.filter _ (pool_order 18 0 9)
    exact hp.imp_of_mem fun hx hy h => .inr ⟨(lengths hx).trans (lengths hy).symm,h⟩
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j h x hx y hy
    left
    rw [lengths hx, lengths hy]
    omega

theorem longs_order : longs.Pairwise lexBefore := by
  exact List.Pairwise.filter _ (pool_order 20 0 10)

theorem letters_order : letters.Pairwise lexBefore := by
  exact List.Pairwise.filter _ (pool_order 18 0 9)

theorem shorts_mem {w : Word} : w ∈ shorts ↔ Short w := by
  unfold shorts
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ((bucket_mem i).mp hi).1
  · intro h
    exact ⟨opens w,List.mem_range.mpr h.2.2,(bucket_mem _).mpr ⟨h,rfl⟩⟩

theorem longs_mem {w : Word} : w ∈ longs ↔ Long w := by
  have := word_bound w
  simp only [longs, List.mem_filter, pool_mem, decide_eq_true_eq, Long, LastOpen]
  constructor
  · rintro ⟨⟨_,hn,_⟩,hl,ho⟩
    exact ⟨by omega,hl,ho⟩
  · rintro ⟨hn,hl,ho⟩
    exact ⟨by omega,hl,ho⟩

theorem codes_mem {w : Word} : w ∈ codes ↔ Short w ∨ Long w := by
  rw [codes, List.mem_append, shorts_mem, longs_mem]

theorem codes_unique : codes.Nodup := by
  have irr : ∀ w, ¬lexBefore w w :=
    List.lex_irrefl (r := fun b c : Bool => b = false ∧ c = true) (by simp)
  apply List.nodup_append.mpr
  refine ⟨shorts_order.imp ?_,longs_order.imp ?_,?_⟩
  · rintro x _ (h | ⟨_,h⟩) rfl
    · exact Nat.lt_irrefl _ h
    · exact irr _ h
  · rintro x _ h rfl
    exact irr _ h
  · rintro x hx _ hy rfl
    exact Nat.ne_of_lt (shorts_mem.mp hx).2.2 (longs_mem.mp hy).2.2

theorem letters_mem {u : Word} : u ∈ letters ↔ Legal u ∧ u ≠ [] := by
  have := word_bound u
  simp only [letters, List.mem_filter, pool_mem, decide_eq_true_eq, Legal, LastOpen]
  by_cases e : u = []
  · simp [e]
  · simp only [e, false_or, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨_,hn,ho⟩,hl⟩
      exact ⟨by omega,hl,by omega⟩
    · rintro ⟨hn,hl,ho⟩
      exact ⟨by omega,hl⟩

theorem tag_pos (u : Word) : 0 < tag u := by
  cases u <;> simp only [tag] <;> omega

theorem tag_lookup {u : Word} (hu : Legal u) :
    ([] :: letters)[tag u - 1]? = some u := by
  cases u with
  | nil => rfl
  | cons b w =>
    have hm := letters_mem.mpr ⟨hu,by simp⟩
    have lt := List.idxOf_lt_length_of_mem hm
    rw [tag, Nat.add_comm 2, show letters.idxOf (b::w) + 2 - 1 = letters.idxOf (b::w) + 1 from rfl, List.getElem?_cons_succ,
      List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

theorem tag_inj {u v : Word} (hu : Legal u) (hv : Legal v) (e : tag u = tag v) : u = v := by
  have h := tag_lookup hu
  rw [e, tag_lookup hv] at h
  exact (Option.some.inj h).symm

theorem short_root {f : Forest} (hn : f ≠ z) (hs : vertices f < 10) :
    rootKey (spell f) = some (shortKey f) := by
  obtain ⟨hw,hp⟩ := short_spell hs
  have ne : spell f ≠ [] := by cases f <;> simp_all [spell]
  unfold Short at hw
  rw [rootKey, ite_eq_right ne, ite_eq_left hw, hp]

theorem long_root {p : Forest} {u : Word} (hu : Legal u)
    (he : vertices p + 1 + opens u = 10) :
    rootKey (spell p ++ false :: u) = some (longKey p u) := by
  obtain ⟨⟨hn,hl,ho⟩,hp⟩ := long_spell hu he
  have ne : spell p ++ false :: u ≠ [] := by simp
  have ns : ¬Short (spell p ++ false :: u) := fun h => (Nat.ne_of_lt h.2.2) ho
  unfold Short at ns
  unfold LastOpen at hl
  rw [rootKey, ite_eq_right ne, ite_eq_right ns, ite_eq_left (And.intro hn (And.intro hl ho)), hp]
  rfl

theorem root_iff {w : Word} {k : Key} :
    rootKey w = some k ↔
      (∃ f, f ≠ z ∧ vertices f < 10 ∧ spell f = w ∧ shortKey f = k) ∨
      (∃ p u, Legal u ∧ vertices p + 1 + opens u = 10 ∧
        spell p ++ false :: u = w ∧ longKey p u = k) := by
  constructor
  · intro h
    unfold rootKey at h
    split at h
    · contradiction
    next ne =>
      split at h
      next hs =>
        obtain ⟨f,e,lt,hp⟩ := short_form (w := w) hs
        rw [hp] at h
        exact .inl ⟨f, fun hf => ne (e.symm.trans (hf ▸ rfl)), lt,e,Option.some.inj h⟩
      next =>
        split at h
        next hl =>
          obtain ⟨p,u,e,hu,he,hp⟩ := long_form (w := w) hl
          rw [hp] at h
          exact .inr ⟨p,u,hu,he,e,Option.some.inj h⟩
        next => contradiction
  · rintro (⟨f,hn,hs,rfl,rfl⟩ | ⟨p,u,hu,he,rfl,rfl⟩)
    · exact short_root hn hs
    · exact long_root hu he
/-- The root list contains exactly the keys returned by `rootKey` on some word. -/
theorem root_mem {k : Key} : k ∈ roots ↔ ∃ w, rootKey w = some k := by
  rw [roots, List.mem_filterMap]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    refine ⟨w,codes_mem.mpr ?_,h⟩
    rcases root_iff.mp h with ⟨f,_,hs,rfl,_⟩ | ⟨p,u,hu,he,rfl,_⟩
    · exact .inl (short_spell hs).1
    · exact .inr (long_spell hu he).1

theorem empty_only {w : Word} (h : w ∈ codes) : rootKey w = none ↔ w = [] := by
  constructor
  · intro he
    rcases codes_mem.mp h with hs | hl
    · obtain ⟨f,rfl,hf,_⟩ := short_form hs
      by_cases e : f = z
      · rw [e,spell]
      · rw [short_root e hf] at he
        contradiction
    · obtain ⟨p,u,rfl,hu,hp,_⟩ := long_form hl
      rw [long_root hu hp] at he
      contradiction
  · rintro rfl
    rfl

theorem every_label {u : Word} :
    Legal u ↔ need u = 0 ∧ ∃ p, Long (spell p ++ false :: u) := by
  constructor
  · intro h
    have shapes (i : Nat) : ∃ p, vertices p = i := by
      induction i with
      | zero => exact ⟨z,rfl⟩
      | succ i ih =>
        obtain ⟨p,rfl⟩ := ih
        exact ⟨crossing p,cross_size p⟩
    obtain ⟨p,hp⟩ := shapes (9 - opens u)
    have := h.2.2
    exact ⟨h.1,p,(long_spell h (p := p) (by omega)).1⟩
  · rintro ⟨hn,p,_,hl,ho⟩
    have hx := (sizes p (false :: u)).1
    rw [ho, opens] at hx
    refine ⟨hn,?_,by omega⟩
    cases u with
    | nil => exact .inl rfl
    | cons y ys =>
      right
      simpa [LastOpen, List.getLast?_cons] using hl

end Graph
