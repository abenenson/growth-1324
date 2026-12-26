module
prelude
public import Growth1324.Upper.Keys.Ranks.Ranges

@[expose] public section
namespace Graph.Binding

/-- One dictionary and one ordered row store shared by every shard. -/
structure Tables where
  blocks : Nat → Option Nat
  rows : Nat → Option (List Int)

/-- Total notation for the specification only. Missing blocks lie outside the domain. -/
def Bv (d : Tables) (i : Nat) := (d.blocks i).getD 392348

def HasBlock (d : Tables) (i : Nat) : Prop :=
  i < 520198 ∧ d.blocks i = some (Bv d i) ∧ Bv d i < 392348

def Tv (d : Tables) (b : Nat) (r : Fin 8) :=
  (d.rows b).bind fun row => row[r.val]?

def fetchBlock (d : Tables) (i : Nat) : Option Nat :=
  if i < 520198 then
    match d.blocks i with
    | none => none
    | some b => if b < 392348 then some b else none
  else none

def fetchRow (d : Tables) (b : Nat) : Option (List Int) :=
  if b < 392348 then
    match d.rows b with
    | none => none
    | some xs => if xs.length = 8 then some xs else none
  else none

def readSpan (d : Tables) : Nat → Nat → Option (List Nat)
  | _, 0 => some []
  | a, n+1 =>
    match fetchBlock d a, readSpan d (a+1) n with
    | some b, some xs => some (b::xs)
    | _, _ => none

def fetchWindow (d : Tables) (w : Win) :=
  if w.width ≤ 8 ∧ w.base + w.width ≤ 520198 then readSpan d w.base w.width
  else none

variable {d : Tables} {i a b n : Nat} {xs : List Nat} {row : List Int}
  {w : Win} {k : Key}

theorem block_spec (h : fetchBlock d i = some b) :
    HasBlock d i ∧ Bv d i = b := by
  unfold fetchBlock at h
  split at h <;> try contradiction
  next hi =>
    cases e : d.blocks i with
    | none => rw [e] at h; contradiction
    | some c =>
      rw [e] at h
      change (if c < 392348 then some c else none) = some b at h
      split at h <;> try contradiction
      next hc =>
        cases h
        have eq : Bv d i = b := by rw [Bv,e]; rfl
        exact ⟨⟨hi,by rw [eq,e],eq.symm ▸ hc⟩,eq⟩

theorem row_spec (h : fetchRow d b = some row) :
    b < 392348 ∧ d.rows b = some row ∧ row.length = 8 := by
  unfold fetchRow at h
  split at h <;> try contradiction
  next hb =>
    cases e : d.rows b with
    | none => rw [e] at h; contradiction
    | some ys =>
      rw [e] at h
      change (if ys.length = 8 then some ys else none) = some row at h
      split at h <;> try contradiction
      next hy => cases h; exact ⟨hb,rfl,hy⟩

theorem span_spec (h : readSpan d a n = some xs) :
    xs.length = n ∧ ∀ x, x < n →
      xs[x]? = some (Bv d (a+x)) ∧ HasBlock d (a+x) := by
  induction n generalizing a xs with
  | zero =>
    rw [readSpan] at h
    cases h
    exact ⟨rfl,fun _ hx => False.elim (Nat.not_lt_zero _ hx)⟩
  | succ n ih =>
    rw [readSpan] at h
    split at h <;> try contradiction
    next b ys hb hy =>
      cases h
      obtain ⟨ok,eq⟩ := block_spec hb
      obtain ⟨size,rest⟩ := ih hy
      refine ⟨congrArg Nat.succ size,?_⟩
      intro x hx
      cases x with
      | zero => exact ⟨congrArg some eq.symm,ok⟩
      | succ x =>
        rw [List.getElem?_cons_succ,show a+x.succ = a+1+x by omega]
        exact rest x (by omega)

theorem window_spec (h : fetchWindow d w = some xs) :
    w.width ≤ 8 ∧ w.base + w.width ≤ 520198 ∧ xs.length = w.width ∧
      ∀ x, x < w.width → xs[x]? = some (Bv d (w.base+x)) ∧ HasBlock d (w.base+x) := by
  unfold fetchWindow at h
  split at h
  · next bounds => exact ⟨bounds.1,bounds.2,span_spec h⟩
  · contradiction

/-- Every fetched position is realized by the actual choice at that offset. -/
theorem slot_read (hk : Valid k) (h : fetchWindow d (win (rank k)) = some xs)
    (hi : i < xs.length) :
    let a := (win (rank k)).base+i
    Valid (unrank a) ∧ HasBlock d a ∧ xs[i]? = some (Bv d a) ∧
      ∃ s, s < 8 ∧ stop k i = .go (unrank a) s := by
  obtain ⟨_,_,e,get⟩ := window_spec h
  rw [e] at hi
  obtain ⟨_,hv,_,hs,lt,_⟩ := slot_spec hk hi
  exact ⟨hv,(get i hi).2,(get i hi).1,_,lt,hs⟩

/-- The fetched ranks are exactly the set of nonterminal destinations. -/
theorem fetched_iff (hk : Valid k) (h : fetchWindow d (win (rank k)) = some xs) :
    (∃ i, i < xs.length ∧ (win (rank k)).base+i = a ∧ xs[i]? = some (Bv d a)) ↔
      ∃ r : Fin 8, ∃ t s, stop k r.val = .go t s ∧ rank t = a := by
  obtain ⟨_,_,e,get⟩ := window_spec h
  rw [window_exact hk a]
  constructor
  · rintro ⟨i,lt,rfl,_⟩
    omega
  · rintro ⟨l,u⟩
    have lt : a - (win (rank k)).base < (win (rank k)).width := by omega
    have eq := Nat.add_sub_of_le l
    refine ⟨_,by rw [e]; exact lt,eq,?_⟩
    have read := (get _ lt).1
    rw [eq] at read
    exact read

end Graph.Binding
