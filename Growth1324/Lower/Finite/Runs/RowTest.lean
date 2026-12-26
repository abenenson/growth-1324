module

public import Growth1324.Lower.Finite.Runs.StoredTables

/-! # The row tests, on numbers

`rowQ` and `keepQ` compute the sums of `rowOK` and `keepOK` with the reader by keys. Their theorems say that a row that
passes here passes `rowOK` or `keepOK` provided every box record passes `good`. Nothing is said about a row that fails.

For `j < n`, `x/32^(n-j-1)` gives the first `j+1` digits of the search key. Its last digit is the width plus one,
and the available part uses the last `width` digits. The previous record supplies the suffix key. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

variable {t c : Bank} {p : Code}

/-! ## Boxes -/

/-- The positions that are left, with the key of the suffix behind the next one and the two sums so far. -/
noncomputable def loop (t : Bank) (x : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool) (fun _ lo hi ↦ f lo hi) fun rem ih k lo hi ↦
    Matched.force (Nat.div x (Nat.pow 32 rem)) fun y ↦
    Matched.force (Nat.mod y (Nat.pow 32 (Nat.sub (Nat.mod y 32) 1))) fun u ↦
    ask (t.seek u) fun a ↦ ask (t.seek k) fun b ↦
    Matched.force (nextOf b) fun k' ↦
    Matched.force (Nat.add lo (Nat.mul (boxOf a).lo (boxOf b).lo)) fun lo' ↦
    Matched.force (Nat.add hi (Nat.mul (boxOf a).hi (boxOf b).hi)) fun hi' ↦ ih k' lo' hi'

theorem loop_succ (t : Bank) (x : ℕ) (f : ℕ → ℕ → Bool) (rem k lo hi : ℕ) : loop t x f (rem+1) k lo hi =
    Matched.force (Nat.div x (Nat.pow 32 rem)) fun y ↦
    Matched.force (Nat.mod y (Nat.pow 32 (Nat.sub (Nat.mod y 32) 1))) fun u ↦
    ask (t.seek u) fun a ↦ ask (t.seek k) fun b ↦
    Matched.force (nextOf b) fun k' ↦
    Matched.force (Nat.add lo (Nat.mul (boxOf a).lo (boxOf b).lo)) fun lo' ↦
    Matched.force (Nat.add hi (Nat.mul (boxOf a).hi (boxOf b).hi)) fun hi' ↦ loop t x f rem k' lo' hi' := rfl

/-- The two comparisons of `rowOK`. -/
def ends (h : Params) (e : Box) (lo hi : ℕ) : Bool :=
  Nat.ble (e.lo*(grain*unit)) (grain*grain*unit+(h.root.lo-unit)*lo) &&
    Nat.ble (grain*grain*unit+(h.root.hi-unit)*hi) (e.hi*(grain*unit))

/-- One record of a box. -/
noncomputable def rowQ (t : Bank) (h : Params) (x w : ℕ) : Bool :=
  good x w && loop t x (ends h (boxOf w)) (size x) (nextOf w) 0 0

/-- One term of `gather`. -/
private theorem term_eq (ok : t.all good = true) (hp : Small p) (np : Normal p) {rem j : ℕ} (at' : j+(rem+1) = p.length)
    {a b : ℕ} (ha : t.seek (mark p/32^rem%32^(mark p/32^rem%32-1)) = some a)
    (hb : t.seek (mark (suffix p (j+1))) = some b) :
    t.shelf.read (available p (j+1)) = some (boxOf a) ∧ t.shelf.read (suffix p (j+1)) = some (boxOf b) ∧
      nextOf b = mark (suffix (suffix p (j+1)) 1) := by
  have sb := good_seek ok (small_suffix hp _) hb
  refine ⟨?_,sb.2.2,sb.2.1⟩
  have hj : j < p.length := by omega
  have e := mark_take hp.2 (j+1)
  rw [show p.length-(j+1) = rem by omega] at e
  have le := width_le np (show j+1 ≤ p.length by omega)
  have len : (p.take (j+1)).length = j+1 := by rw [List.length_take]; omega
  have small := small_take hp (j+1)
  have m := mark_drop small.2 (j+1-width p (j+1))
  rw [len,show j+1-(j+1-width p (j+1)) = width p (j+1) by omega] at m
  rw [e,mark_last hp.2 hj,Nat.add_sub_cancel,m] at ha
  have sa := good_seek ok (small_drop small _) ha
  have same : available p (j+1) = (p.take (j+1)).drop (j+1-width p (j+1)) := by
    rw [available,part,← List.drop_take]
    exact sa.1
  rw [same]
  exact sa.2.2

/-- The sum of the row test over the positions that were passed. -/
private def step (v : Code → Option Box) (p : Code) (u : Box) (i : ℕ) : Option Box := do
  return Box.add u (← (do return (← v (available p (i+1))).mul (← v (suffix p (i+1))) : Option Box))

private theorem loop_sound (ok : t.all good = true) (hp : Small p) (np : Normal p) {f : ℕ → ℕ → Bool} :
    ∀ (rem j k lo hi : ℕ), j+rem = p.length → (0 < rem → k = mark (suffix p (j+1))) →
      (List.range j).foldlM (step t.shelf.read p) ⟨0,0⟩ = some ⟨lo,hi⟩ → loop t (mark p) f rem k lo hi = true →
      ∃ s, gather t.shelf.read p = some s ∧ f s.lo s.hi = true := by
  intro rem
  induction rem with
  | zero =>
    intro j k lo hi at' _ sum go
    obtain rfl : j = p.length := by omega
    exact ⟨_,sum,go⟩
  | succ rem ih =>
    intro j k lo hi at' key sum go
    rw [key (Nat.succ_pos _)] at go
    rw [loop_succ] at go
    rw [force_eq,force_eq] at go
    obtain ⟨a,ha,go⟩ := ask_eq go
    obtain ⟨b,hb,go⟩ := ask_eq go
    rw [force_eq,force_eq,force_eq] at go
    obtain ⟨u,v,w⟩ := term_eq ok hp np at' ha hb
    refine ih (j+1) _ _ _ (by omega) (fun pos ↦ ?_) ?_ go
    · rw [w,suffix_next]
    rw [List.range_succ,List.foldlM_append,sum]
    simp only [bind,pure,Option.bind_some,List.foldlM_cons,List.foldlM_nil,step,u,v]
    rfl

/-- **A passing box record gives a passing row if the box bank satisfies `all good`.** -/
theorem row_sound (ok : t.all good = true) {h : Params} {x w : ℕ} (pass : rowQ t h x w = true) :
    rowOK h t.shelf.read (codeAt x) (boxOf w) = true := by
  rw [rowQ,Bool.and_eq_true] at pass
  obtain ⟨g,go⟩ := pass
  simp only [good,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at g
  obtain ⟨key,normal,next⟩ := g
  have small := codeAt_small x
  rw [next] at go
  generalize codeAt x = p at key normal small go
  subst key
  rw [size_mark small.2] at go
  obtain ⟨s,sum,test⟩ := loop_sound ok small normal p.length 0 _ 0 0 (Nat.zero_add _) (fun _ ↦ rfl) rfl go
  unfold rowOK
  rw [sum]
  simp only [ends,Bool.and_eq_true,Nat.ble_eq] at test
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact test

/-- **All boxes**, from one pass over the records. -/
theorem shelf_sound {h : Params} (pass : t.all (rowQ t h) = true) : t.shelf.ok h = true := by
  have ok : t.all good = true := Bank.all_mono (fun x w e ↦ by rw [rowQ,Bool.and_eq_true] at e; exact e.1) pass
  exact Bank.shelf_all (Bank.all_mono (fun _ _ ↦ row_sound ok) pass)

theorem shelf_good {h : Params} (pass : t.all (rowQ t h) = true) : t.all good = true :=
  Bank.all_mono (fun x w e ↦ by rw [rowQ,Bool.and_eq_true] at e; exact e.1) pass

/-! ## Kept sums -/

/-- The positions from `j` on, with the key of the suffix behind `j` and the sum so far. Only a complete prefix adds. -/
noncomputable def keepLoop (t c : Bank) (x : ℕ) (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool) (fun _ _ s ↦ f s) fun rem ih k j s ↦
    Matched.force (Nat.div x (Nat.pow 32 (Nat.succ rem))) fun y ↦
    ask (t.seek k) fun b ↦ Matched.force (nextOf b) fun k' ↦
    Bool.rec (motive := fun _ ↦ Bool) (ih k' (Nat.succ j) s)
      (ask (c.seek y) fun a ↦ Matched.force (Nat.add s (Nat.mul a (boxOf b).lo)) fun s' ↦ ih k' (Nat.succ j) s')
      (Nat.beq (Nat.mod y 32) (Nat.succ j))

theorem keepLoop_succ (t c : Bank) (x : ℕ) (f : ℕ → Bool) (rem k j s : ℕ) : keepLoop t c x f (rem+1) k j s =
    Matched.force (Nat.div x (Nat.pow 32 (Nat.succ rem))) fun y ↦
    ask (t.seek k) fun b ↦ Matched.force (nextOf b) fun k' ↦
    Bool.rec (motive := fun _ ↦ Bool) (keepLoop t c x f rem k' (Nat.succ j) s)
      (ask (c.seek y) fun a ↦ Matched.force (Nat.add s (Nat.mul a (boxOf b).lo)) fun s' ↦
        keepLoop t c x f rem k' (Nat.succ j) s')
      (Nat.beq (Nat.mod y 32) (Nat.succ j)) := rfl

/-- One record of a kept sum. -/
noncomputable def keepQ (t c : Bank) (h : Params) (x a : ℕ) : Bool :=
  bif Nat.beq x 0 then Nat.ble (a*unit) ((h.root.lo-unit)*grain) else
    (Nat.beq (mark (codeAt x)) x &&
      (clip (codeAt x) 1 == codeAt x && width (codeAt x) (codeAt x).length == (codeAt x).length)) &&
    Matched.force (mark (suffix (codeAt x) 1)) fun k ↦ ask (t.seek k) fun b ↦ ask (c.seek 0) fun e ↦
    Matched.force (Nat.mul e (boxOf b).lo) fun s ↦
      keepLoop t c x (fun s ↦ Nat.ble (a*(grain*unit)) ((h.root.lo-unit)*(s+a*grain))) (Nat.sub (size x) 1) k 1 s

private def add (v : Code → Option Box) (w : Code → Option ℕ) (p : Code) (s k : ℕ) : Option ℕ :=
  if width p k == k then do
    return s+(← w (p.take k))*(← v (suffix p (max 1 k))).lo
  else some s

private theorem keep_sound_loop (ok : t.all good = true) (hp : Small p) {f : ℕ → Bool} :
    ∀ (rem j k s : ℕ), 1 ≤ j → j+rem = p.length → (0 < rem → k = mark (suffix p j)) →
      (List.range j).foldlM (add t.shelf.read c.rack.read p) 0 = some s → keepLoop t c (mark p) f rem k j s = true →
      ∃ s, keepSum t.shelf.read c.rack.read p = some s ∧ f s = true := by
  intro rem
  induction rem with
  | zero =>
    intro j k s _ at' _ sum go
    obtain rfl : j = p.length := by omega
    exact ⟨_,sum,go⟩
  | succ rem ih =>
    intro j k s one at' key sum go
    rw [key (Nat.succ_pos _)] at go
    rw [keepLoop_succ] at go
    rw [force_eq] at go
    obtain ⟨b,hb,go⟩ := ask_eq go
    rw [force_eq] at go
    obtain ⟨_,next,read⟩ := good_seek ok (small_suffix hp _) hb
    have e : Nat.div (mark p) (Nat.pow 32 (Nat.succ rem)) = mark (p.take j) := by
      rw [← mark_take hp.2 j,show p.length-j = rem+1 by omega]
      rfl
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    have last := mark_last hp.2 (show i < p.length by omega)
    have last' : Nat.mod (mark (p.take (i+1))) 32 = width p (i+1)+1 := last
    rw [e,last'] at go
    have new : 0 < rem → nextOf b = mark (suffix p (i+1+1)) := fun pos ↦ by
      rw [next,suffix_next]
    cases eq : Nat.beq (width p (i+1)+1) (Nat.succ (i+1)) with
    | false =>
      rw [eq] at go
      refine ih (i+1+1) _ s (by omega) (by omega) new ?_ go
      have ne : (width p (i+1) == i+1) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        rw [h] at eq
        exact absurd (Nat.beq_refl _) (by rw [eq]; exact Bool.false_ne_true)
      rw [List.range_succ,List.foldlM_append,sum]
      simp only [bind,pure,Option.bind_some,List.foldlM_cons,List.foldlM_nil,add,ne]
      rfl
    | true =>
      rw [eq] at go
      obtain ⟨a,ha,go⟩ := ask_eq go
      rw [force_eq] at go
      refine ih (i+1+1) _ _ (by omega) (by omega) new ?_ go
      have same : (width p (i+1) == i+1) = true := by
        rw [beq_iff_eq]
        exact Nat.succ.inj (Nat.eq_of_beq_eq_true eq)
      have low := Bank.rack_read (small_take hp (i+1)) ha
      rw [List.range_succ,List.foldlM_append,sum]
      simp only [bind,pure,Option.bind_some,List.foldlM_cons,List.foldlM_nil,add,same,low,ite_true,
        max_eq_right (Nat.le_add_left 1 i),read]
      rfl

/-- **A passing kept sum gives a passing row if the box bank satisfies `all good`.** -/
theorem keep_row (ok : t.all good = true) {h : Params} {x a : ℕ} (pass : keepQ t c h x a = true) :
    keepOK h t.shelf.read c.rack.read (codeAt x) a = true := by
  rw [keepQ] at pass
  cases z : Nat.beq x 0 with
  | true =>
    rw [z,Bool.cond_true] at pass
    obtain rfl := Nat.eq_of_beq_eq_true z
    change (if ([] : Code).isEmpty then decide (a*unit ≤ (h.root.lo-unit)*grain) else _) = true
    rw [ite_eq_left (show ([] : Code).isEmpty = true from rfl),decide_eq_true_eq]
    exact Nat.le_of_ble_eq_true pass
  | false =>
    rw [z,Bool.cond_false] at pass
    simp only [Bool.and_eq_true,Nat.beq_eq] at pass
    obtain ⟨⟨key,normal,wide⟩,go⟩ := pass
    have small := codeAt_small x
    rw [force_eq] at go
    obtain ⟨b,hb,go⟩ := ask_eq go
    obtain ⟨e,he,go⟩ := ask_eq go
    rw [force_eq] at go
    generalize codeAt x = p at key normal wide small hb go
    subst key
    have ne : p ≠ [] := by
      rintro rfl
      exact absurd z (by decide)
    have pos := List.length_pos_iff.mpr ne
    have first : t.shelf.read (suffix p 1) = some (boxOf b) := (good_seek ok (small_suffix small _) hb).2.2
    have top := Bank.rack_read (p := []) ⟨by simp,by simp⟩ he
    rw [size_mark small.2] at go
    obtain ⟨s,sum,test⟩ := keep_sound_loop ok small (p.length-1) 1 _ _ le_rfl (by omega) (fun _ ↦ rfl) (by
      change (List.range (0+1)).foldlM _ 0 = _
      rw [List.range_succ]
      simp only [List.range_zero,List.nil_append,List.foldlM_cons,List.foldlM_nil,bind,pure,add,
        show width p 0 = 0 from rfl,beq_self_eq_true,ite_true,List.take_zero,top,Option.bind_some,
        max_eq_left (Nat.zero_le 1),first,Nat.zero_add]
      rfl) go
    have ie : ¬ p.isEmpty = true := by simpa using ne
    rw [keepOK,ite_eq_right ie,normal,wide,sum]
    simp only [Bool.and_true,Bool.true_and,decide_eq_true_eq]
    exact Nat.le_of_ble_eq_true test

/-- **All kept sums**, from a pass over their records given a box bank satisfying `all good`. -/
theorem rack_sound {h : Params} (ok : t.all good = true) (pass : c.all (keepQ t c h) = true) :
    c.rack.ok h t.shelf.read = true := Bank.rack_all (Bank.all_mono (fun _ _ ↦ keep_row ok) pass)

end Domino.Motif.Bind.KeepStore
