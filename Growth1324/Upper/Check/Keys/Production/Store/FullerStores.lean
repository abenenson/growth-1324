import Growth1324.Upper.Check.Keys.LiteralTables
import Growth1324.Upper.Check.Keys.RowCoverage

/-! A key piece reads few parts of the store. Its verdict carries over to every fuller store.

`thin` reads an address without a record as the zero word. A joined test that passes has read
no zero word (`reads`), so it has read records only, and a store that repeats those records
passes the same test with the same owner count (`scan_sub`). -/
namespace PriceKey
open Graph Graph.Binding Graph.Binding.KeyPack Word22
open PayTab (Tab)
open Tile (Run extent census)

/-! ### Trees -/

/-- For trees of height `h`: a record of the first is the record of the second at the same
address. A leaf above height zero holds no record. -/
inductive Under : Nat → Tab Nat → Tab Nat → Prop
  | hole (h a : Nat) (U : Tab Nat) : Under (h+1) (.leaf a) U
  | same (h : Nat) (T : Tab Nat) : Under h T T
  | node {h : Nat} {l r l' r' : Tab Nat} (left : Under h l l') (right : Under h r r') :
      Under (h+1) (.node l r) (.node l' r')

theorem get_zero (T : Tab Nat) (d h i : Nat) :
    T.get 0 h i = 0 ∨ T.get 0 h i = T.get d h i := by
  induction T generalizing h i with
  | leaf a =>
    cases h with
    | zero =>
      simp only [Tab.get]
      split
      · exact .inr rfl
      · exact .inl rfl
    | succ h => exact .inl rfl
  | node l r left right =>
    cases h with
    | zero => exact .inl rfl
    | succ h =>
      simp only [Tab.get]
      split
      · exact left h i
      · exact right h _

theorem Under.get {h : Nat} {T U : Tab Nat} (e : Under h T U) (d i : Nat) :
    T.get 0 h i = 0 ∨ T.get 0 h i = U.get d h i := by
  induction e generalizing i with
  | hole h a U => exact .inl rfl
  | same h T => exact get_zero T d h i
  | node _ _ left right =>
    simp only [Tab.get]
    split
    · exact left i
    · exact right _

/-! ### Stores -/

/-- A partial store. An address without a record reads as the zero word. -/
def thin (O E W : Tab Nat) : Joint where
  one := fun i => strict i fun i => O.get 0 19 i
  oct := fun a => strict a fun a => E.get 0 19 a
  row := fun b => strict b fun b => W.get 0 19 b

/-- Every nonzero word of the first store is the word of the second. -/
structure Sub (J K : Joint) : Prop where
  one : ∀ i, J.one i = 0 ∨ J.one i = K.one i
  oct : ∀ a, J.oct a = 0 ∨ J.oct a = K.oct a
  row : ∀ b, J.row b = 0 ∨ J.row b = K.row b

/-- The production store `load` over any fuller trees. -/
theorem thin_sub {O E W O' E' W' : Tab Nat} (o : Under 19 O O') (e : Under 19 E E')
    (w : Under 19 W W') : Sub (thin O E W) (load O' E' W') := by
  refine ⟨fun i => ?_,fun a => ?_,fun b => ?_⟩
  · simp only [thin,load,strict_eq]
    exact o.get _ i
  · simp only [thin,load,strict_eq]
    exact e.get _ a
  · simp only [thin,load,strict_eq]
    exact w.get _ b

variable {J K : Joint} {lab lab' : Nat → Bool} {a c i : Nat} {p : List Run}

theorem tag_zero (j : Nat) : tagBits 0 j = 0 := by
  rw [tagBits,Nat.zero_shiftRight,Nat.zero_mod]

theorem src_sub (s : Sub J K) (st : Stack) (i : Nat) :
    src J st i = 0 ∨ src J st i = src K st i := by
  rcases st with _ | ⟨⟨y,r⟩,st⟩
  · exact s.one i
  · exact s.oct (i-r)

/-! ### The target word of a window -/

def aim (J : Joint) : Window → Option Nat
  | .finish _ => none
  | .fixed t => some (src J t.saved (rank t))
  | .entry t _ => some (src J t.saved (rank t))
  | .digit l x y st _ => some (J.oct (rank ⟨l,x,(y,0)::st⟩))

/-- With base below 8, a passing demand makes any target word returned by `aim` nonzero. -/
theorem aim_present {c : Bool} {w : Window} (hs : w.base < 8)
    (h : demandB J lab c w = true) : ∀ v, aim J w = some v → v ≠ 0 := by
  rintro v hv rfl
  have no {j : Nat} : (0 : Nat).testBit j ≠ true := by
    rw [Nat.zero_testBit]
    exact Bool.false_ne_true
  cases w with
  | finish l => cases hv
  | fixed t =>
    have e : src J t.saved (rank t) = 0 := Option.some.inj hv
    change reserveOK c (tagBits (src J t.saved (rank t)) (pos t.saved)) 1 = true at h
    have b := (reserveOK_iff.mp h 0 (one_bit.mpr rfl)).1
    rw [e,tag_zero] at b
    exact no b
  | entry t s =>
    change s < 8 at hs
    have e : src J t.saved (rank t) = 0 := Option.some.inj hv
    change reserveOK c (tagBits (src J t.saved (rank t)) (pos t.saved)) (hi s) = true at h
    have b := (reserveOK_iff.mp h 7 ((hi_bit hs).mpr ⟨by omega,by decide⟩)).1
    rw [e,tag_zero] at b
    exact no b
  | digit l x y st s =>
    change s < 8 at hs
    have e : J.oct (rank ⟨l,x,(y,0)::st⟩) = 0 := Option.some.inj hv
    change lanesOK c (J.oct (rank ⟨l,x,(y,0)::st⟩)) s = true at h
    have b := ((lanesOK_iff hs).mp h 7 (by decide) (by omega)).1
    rw [e,tag_zero] at b
    exact no b

theorem aim_sub (s : Sub J K) {w : Window} (h : ∀ v, aim J w = some v → v ≠ 0) :
    aim J w = aim K w := by
  cases w with
  | finish l => rfl
  | fixed t => exact congrArg some ((src_sub s _ _).resolve_left (h _ rfl))
  | entry t r => exact congrArg some ((src_sub s _ _).resolve_left (h _ rfl))
  | digit l x y st r => exact congrArg some ((s.oct _).resolve_left (h _ rfl))

/-- The store enters the expected row and the demand only through that word. -/
theorem aim_same {c : Bool} {w : Window} (e : aim J w = aim K w) :
    tgt J.store w = tgt K.store w ∧ demandB J lab c w = demandB K lab c w := by
  cases w with
  | finish l => exact ⟨rfl,rfl⟩
  | fixed t =>
    have e : src J t.saved (rank t) = src K t.saved (rank t) := Option.some.inj e
    constructor
    · rw [tgt,tgt,tag_src,tag_src,e]
    · rw [demandB,demandB,laneTag,laneTag,e]
  | entry t r =>
    have e : src J t.saved (rank t) = src K t.saved (rank t) := Option.some.inj e
    constructor
    · rw [tgt,tgt,tag_src,tag_src,e]
    · rw [demandB,demandB,laneTag,laneTag,e]
  | digit l x y st r =>
    have e : J.oct (rank ⟨l,x,(y,0)::st⟩) = K.oct (rank ⟨l,x,(y,0)::st⟩) := Option.some.inj e
    constructor
    · change 6919*ones + 8*slide r (J.oct _) = 6919*ones + 8*slide r (K.oct _)
      rw [e]
    · rw [demandB,demandB,e]

/-! ### One rank -/

/-- The source and row words are nonzero, and so is the target word when there is one. -/
structure Reads (J : Joint) (i : Nat) : Prop where
  source : src J (unrank i).saved i ≠ 0
  row : J.row (blk J.store i) ≠ 0
  target : ∀ v, aim J (window (unrank i)) = some v → v ≠ 0

theorem reads (hi : i < 520198) (h : JoinAt J lab i) : Reads J i := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have tag : laneTag J (unrank i) ≠ 0 := by
    intro e
    have live := h.live
    rw [e] at live
    exact absurd live (by decide)
  refine ⟨fun e => tag ?_,fun e => tag ?_,aim_present (window_bound hk).1 h.need⟩
  · rw [laneTag,eq,e,tag_zero]
  · rw [← h.copy,e,tag_zero]

theorem blk_src (J : Joint) (i : Nat) :
    blk J.store i = field (src J (unrank i).saved i) (pos (unrank i).saved) := by
  rw [blk,shape_unrank,tag_src]
  rfl

/-- A fuller store obeys the joined law at every rank where the partial store does. -/
theorem at_sub (s : Sub J K) (hi : i < 520198) (h : JoinAt J lab i) :
    JoinAt K lab i ∧ ownB K i = ownB J i := by
  obtain ⟨_,eq⟩ := rank_unrank hi
  have r := reads hi h
  have source : src J (unrank i).saved i = src K (unrank i).saved i :=
    (src_sub s _ i).resolve_left r.source
  have block : blk J.store i = blk K.store i := by rw [blk_src,blk_src,source]
  have row : J.row (blk J.store i) = K.row (blk K.store i) := by
    rw [← block]
    exact (s.row _).resolve_left r.row
  have tag : laneTag J (unrank i) = laneTag K (unrank i) := by
    rw [laneTag,laneTag,eq,source]
  have same (c : Bool) := aim_same (lab := lab) (c := c) (aim_sub s r.target)
  refine ⟨⟨⟨?_,h.word.2.1,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [← block]
    exact h.word.1
  · change K.row (blk K.store i) % 2^176 = tgt K.store (window (unrank i))
    rw [← row,← (same false).1]
    exact h.word.2.2
  · rw [← row,← tag]
    exact h.copy
  · rw [← tag]
    exact h.live
  · rw [← tag,← (same _).2]
    exact h.need
  · rw [ownB,ownB,row]

/-! ### One piece -/

/-- For a piece ending at or before rank 520198, a successful scan and its owner count persist in every fuller store. -/
theorem scan_sub (s : Sub J K) (le : a + extent p ≤ 520198)
    (h : joinScan J lab a p = some c) : joinScan K lab a p = some c := by
  rw [joinScan_eq] at h ⊢
  obtain ⟨⟨st,all⟩,own⟩ := (planJ_iff le _).mp h
  refine (planJ_iff le _).mpr
    ⟨⟨st,fun i l u => (at_sub s (by omega) (all i l u)).1⟩,own.trans ?_⟩
  unfold census
  refine total_congr fun i hi => ?_
  rw [(at_sub s (by omega) (all (a+i) (by omega) (by omega))).2]

/-- An accepted piece has read records only. -/
theorem scan_reads (le : a + extent p ≤ 520198) (h : joinScan J lab a p = some c) :
    ∀ i, a ≤ i → i < a + extent p → Reads J i := by
  rw [joinScan_eq] at h
  obtain ⟨⟨_,all⟩,_⟩ := (planJ_iff le _).mp h
  exact fun i l u => reads (by omega) (all i l u)

/-- Adding coarse labels preserves a successful scan of an in-range piece and its owner count.
The scan cannot detect extra marks by turning that success into a failure. -/
theorem scan_free (more : ∀ l, lab l = true → lab' l = true) (le : a + extent p ≤ 520198)
    (h : joinScan J lab a p = some c) : joinScan J lab' a p = some c := by
  rw [joinScan_eq] at h ⊢
  obtain ⟨⟨st,all⟩,own⟩ := (planJ_iff le _).mp h
  refine (planJ_iff le _).mpr ⟨⟨st,fun i l u => ?_⟩,own⟩
  obtain ⟨word,copy,live,need⟩ := all i l u
  refine ⟨word,copy,live,?_⟩
  generalize (laneTag J (unrank i)).testBit 16 = c at need ⊢
  generalize window (unrank i) = w at need ⊢
  cases w with
  | finish l =>
    change (!c || lab l) = true at need
    change (!c || lab' l) = true
    rcases Bool.or_eq_true_iff.mp need with n | n
    · rw [n,Bool.true_or]
    · rw [more l n,Bool.or_true]
  | fixed t => exact need
  | entry t s => exact need
  | digit l x y st s => exact need

end PriceKey
