module
prelude
public import Growth1324.Upper.Keys.Words.Words

@[expose] public section
namespace Graph

/-- The graph retains the tag, including when a label equals an address. -/
inductive Mark where
  | terminal (label : Nat)
  | jump (address : Nat)
deriving DecidableEq

def mark : Edge → Mark
  | .finish u => .terminal u
  | .link _ _ _ v => .jump v

abbrev Loc := Nat × Nat

structure Item where
  row : Row
  refs : Array (Option Loc)

structure Shard where
  items : Array Item
  count : Nat

def Shard.rows (s : Shard) : List Row := s.items.toList.map Item.row

structure Start where
  key : Key
  block : Nat
  loc : Loc

structure Cell where
  rep : Loc
  sig : List Mark

structure Bundle where
  dict : Index
  parts : Array Shard
  table : Array (Option Cell)
  starts : List Start

def fetch (g : Bundle) (p : Loc) : Option Row := do
  let s ← g.parts[p.1]?
  let i ← s.items[p.2]?
  return i.row

def signature (g : Bundle) (b : Nat) : Option (List Mark) :=
  g.table[b]?.join.map Cell.sig

def points (g : Bundle) (k : Key) (b : Nat) (p : Loc) : Bool :=
  match fetch g p with
  | none => false
  | some x => decide (x.key = k ∧ x.block = b)

def refOK (g : Bundle) (refs : Array (Option Loc)) (e : Edge) (r : Nat) : Bool :=
  match e, refs[r]? with
  | .finish _, some none => true
  | .link k _ b _, some (some p) => points g k b p
  | _, _ => false

def itemOK (g : Bundle) (i : Item) : Bool :=
  decide (signature g i.row.block = some (i.row.edges.map mark) ∧ i.refs.size = 8) &&
  i.row.edges.zipIdx.all (fun er => refOK g i.refs er.1 er.2)

def shardOK (g : Bundle) (s : Shard) : Bool :=
  checked g.dict s.rows s.count && s.items.toList.all (itemOK g)

def cellOK (g : Bundle) (b : Nat) : Option Cell → Bool
  | none => true
  | some c =>
    match fetch g c.rep with
    | none => false
    | some x => decide (x.block = b ∧ x.edges.map mark = c.sig)

def assemble (roots : List Key) (g : Bundle) : Bool :=
  (decide (g.starts.map Start.key = roots) &&
    g.starts.all (fun t => points g t.key t.block t.loc)) &&
  (g.parts.toList.all (shardOK g) &&
    g.table.toList.zipIdx.all (fun cb => cellOK g cb.2 cb.1))

def Live (g : Bundle) (x : Row) : Prop :=
  ∃ s ∈ g.parts, x ∈ s.rows

def Source (g : Bundle) (k : Key) (b : Nat) : Prop :=
  ∃ x, Live g x ∧ x.key = k ∧ x.block = b

def slotAt (g : Bundle) (b r : Nat) : Option Mark :=
  (signature g b).bind (fun ms => ms[r]?)

structure Closed (roots : List Key) (g : Bundle) : Prop where
  counts : ∀ s ∈ g.parts, s.rows.length = s.count
  valid : ∀ x, Live g x → Good x ∧ BoundTo g.dict x
  ordered : ∀ x, Live g x → signature g x.block = some (x.edges.map mark)
  links : ∀ x, Live g x → ∀ (r : Nat) k s a v, x.edges[r]? = some (Edge.link k s a v) → Source g k a
  backed : ∀ b c, g.table[b]? = some (some c) →
    ∃ x, fetch g c.rep = some x ∧ Live g x ∧ x.block = b ∧ x.edges.map mark = c.sig
  prescribed : g.starts.map Start.key = roots
  starts : ∀ t ∈ g.starts, Source g t.key t.block

variable {roots : List Key} {g : Bundle}

theorem fetch_live {p : Loc} {x : Row} (h : fetch g p = some x) : Live g x := by
  cases hs : g.parts[p.1]? with
  | none => simp [fetch, hs] at h
  | some s =>
    cases hi : s.items[p.2]? with
    | none => simp [fetch, hs, hi] at h
    | some i =>
      have e : i.row = x := by simpa [fetch, hs, hi] using h
      exact ⟨s, Array.mem_of_getElem? hs,
        List.mem_map.mpr ⟨i, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi), e⟩⟩

theorem points_source {k : Key} {b : Nat} {p : Loc} (h : points g k b p = true) :
    Source g k b := by
  unfold points at h
  split at h
  · contradiction
  · rename_i x hx
    exact ⟨x, fetch_live hx, of_decide_eq_true h⟩

theorem ref_source {refs : Array (Option Loc)} {k : Key} {r s a v : Nat}
    (h : refOK g refs (.link k s a v) r = true) : Source g k a := by
  cases hp : refs[r]? with
  | none => simp [refOK, hp] at h
  | some p =>
    cases p with
    | none => simp [refOK, hp] at h
    | some l => exact points_source (p := l) (by simpa [refOK, hp] using h)

theorem close (h : assemble roots g = true) : Closed roots g := by
  obtain ⟨hr,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,ht⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hg
  have shards (s : Shard) (mem : s ∈ g.parts) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs s (Array.mem_toList_iff.mpr mem))
  have rows (s : Shard) (mem : s ∈ g.parts) :=
    project g.dict s.rows s.count (shards s mem).1
  have items (x : Row) (hx : Live g x) : ∃ i, i.row = x ∧ itemOK g i = true := by
    obtain ⟨s,mem,hm⟩ := hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    exact ⟨i, he, List.all_eq_true.mp (shards s mem).2 i hi⟩
  refine ⟨fun s m => (rows s m).1, ?_, ?_, ?_, ?_, of_decide_eq_true hk, ?_⟩
  · rintro x ⟨s,m,hx⟩
    exact (rows s m).2 x hx
  · intro x hx
    obtain ⟨i,rfl,hi⟩ := items x hx
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1).1
  · intro x hx r k s a v he
    obtain ⟨i,rfl,hi⟩ := items x hx
    have hm : (Edge.link k s a v,r) ∈ i.row.edges.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr he
    exact ref_source (refs := i.refs) (r := r) (s := s) (v := v)
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).2 _ hm)
  · intro b c hb
    have hm : (some c,b) ∈ g.table.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb)
    have ok : cellOK g b (some c) = true := List.all_eq_true.mp hc _ hm
    cases he : fetch g c.rep with
    | none => simp [cellOK, he] at ok
    | some x =>
      exact ⟨x, rfl, fetch_live he, by simpa [cellOK, he] using ok⟩
  · intro t mt
    exact points_source (p := t.loc) (List.all_eq_true.mp ht t mt)

theorem Closed.shared (h : Closed roots g) {x y : Row}
    (hx : Live g x) (hy : Live g y) (e : x.block = y.block) :
    x.edges.map mark = y.edges.map mark := by
  have ex := h.ordered x hx
  rw [e] at ex
  exact Option.some.inj (ex.symm.trans (h.ordered y hy))

theorem Closed.source_block (h : Closed roots g) {k : Key} {b : Nat}
    (hs : Source g k b) : g.dict (code k) = b := by
  obtain ⟨x,hx,rfl,rfl⟩ := hs
  exact (h.valid x hx).2.1

theorem Closed.root_source (h : Closed roots g) {k : Key} (hk : k ∈ roots) :
    Source g k (g.dict (code k)) := by
  rw [← h.prescribed] at hk
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
  have hs := h.starts t ht
  rw [h.source_block hs]
  exact hs

theorem Closed.complete (h : Closed roots g) {b : Nat} {ms : List Mark}
    (hm : signature g b = some ms) :
    ms.length = 8 ∧ ∀ r : Fin 8, ∃ z, slotAt g b r.val = some z := by
  cases hb : g.table[b]? with
  | none => simp [signature, hb] at hm
  | some c =>
    cases c with
    | none => simp [signature, hb] at hm
    | some c =>
      have he : c.sig = ms := by simpa [signature, hb] using hm
      obtain ⟨x,_,hx,_,ex⟩ := h.backed b c hb
      have len : ms.length = 8 := by
        rw [← he, ← ex, List.length_map]
        exact (h.valid x hx).1.2.2.1
      refine ⟨len, ?_⟩
      intro r
      have lt : r.val < ms.length := len.symm ▸ r.isLt
      refine ⟨ms[r.val], ?_⟩
      simp [slotAt, hm, List.getElem?_eq_getElem lt]

end Graph
