module

public import Growth1324.Lower.Finite.Prices.Packing.SharedPages
public import Growth1324.Lower.Finite.Runs.KeptLowerBounds

/-! # Stored tables of runs and of kept sums, read by numbers

A record is two numbers: the search key of a code and one word. The search key is the `mark` of the code, in base 32
with one added to each digit. `codeAt` recovers `Small` codes. `Bank.shelf` and `Bank.rack` are the tables that the
tests speak about. For a `Small` code, a successful `Bank.seek` yields a word whose box or sum agrees with `read`
(`shelf_read`, `rack_read`), since `codeAt` inverts `mark` on these codes.

The word of a box also has the key of the code without its first position. `good` checks that key once for each record.
A row can then go from one suffix to the next without building the codes. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := by
  cases n <;> rfl

/-! ## Keys -/

/-- Codes that a key can hold. -/
def Small (p : Code) : Prop := p.length ≤ 18 ∧ ∀ d ∈ p, d < 31

/-- The code of a search key, digit by digit from the last one. -/
def codeOf : ℕ → ℕ → Code → Code
  | 0, _, l => l
  | n+1, x, l => bif Nat.beq x 0 then l else codeOf n (Nat.div x 32) (Nat.sub (Nat.mod x 32) 1::l)

def codeAt (x : ℕ) : Code := codeOf 18 x []

variable {p q : Code} {d : ℕ}

theorem mark_snoc : mark (p++[d]) = mark p*32+d+1 := by simp [mark]

theorem mark_append : mark (p++q) = mark p*32^q.length+mark q := by
  induction q using List.reverseRecOn with
  | nil => simp [mark]
  | append_singleton q d ih =>
    rw [← List.append_assoc,mark_snoc,mark_snoc,ih,List.length_append,List.length_singleton,pow_succ]
    ring

theorem mark_lt (h : ∀ d ∈ p, d < 31) : mark p < 32^p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [mark]
  | append_singleton p d ih =>
    have a := ih fun x hx ↦ h x (by simp [hx])
    have b := h d (by simp)
    rw [mark_snoc,List.length_append,List.length_singleton,pow_succ]
    omega

theorem codeOf_mark (h : ∀ d ∈ p, d < 31) : ∀ (n : ℕ) (l : Code), p.length ≤ n → codeOf n (mark p) l = p++l := by
  induction p using List.reverseRecOn with
  | nil => intro n l _; cases n <;> rfl
  | append_singleton p d ih =>
    intro n l hn
    have b := h d (by simp)
    rw [List.length_append,List.length_singleton] at hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have z : Nat.beq (mark (p++[d])) 0 = false := by rw [mark_snoc]; rfl
    have u : Nat.div (mark (p++[d])) 32 = mark p := by
      change mark (p++[d])/32 = mark p
      rw [mark_snoc]
      omega
    have v : Nat.sub (Nat.mod (mark (p++[d])) 32) 1 = d := by
      change mark (p++[d])%32-1 = d
      rw [mark_snoc]
      omega
    rw [codeOf,z,Bool.cond_false,u,v,ih (fun x hx ↦ h x (by simp [hx])) m (d::l) (by omega),List.append_assoc]
    rfl

theorem codeAt_mark (h : Small p) : codeAt (mark p) = p := by
  rw [codeAt,codeOf_mark h.2 18 [] h.1,List.append_nil]

theorem codeOf_small (n x : ℕ) (l : Code) (h : ∀ d ∈ l, d < 31) :
    (codeOf n x l).length ≤ l.length+n ∧ ∀ d ∈ codeOf n x l, d < 31 := by
  induction n generalizing x l with
  | zero => exact ⟨le_rfl,h⟩
  | succ n ih =>
    rw [codeOf]
    cases Nat.beq x 0 with
    | true => exact ⟨Nat.le_add_right _ _,h⟩
    | false =>
      have t := ih (Nat.div x 32) (Nat.sub (Nat.mod x 32) 1::l) fun d hd ↦ by
        rcases List.mem_cons.mp hd with rfl|hd
        · change x%32-1 < 31
          omega
        exact h d hd
      rw [List.length_cons] at t
      exact ⟨t.1.trans (by omega),t.2⟩

theorem codeAt_small (x : ℕ) : Small (codeAt x) := by
  have t := codeOf_small 18 x [] (by simp)
  exact ⟨t.1.trans (by simp),t.2⟩

/-- The number of digits of a key. -/
def size (x : ℕ) : ℕ := bif Nat.beq x 0 then 0 else Nat.succ (Nat.div (Nat.log2 x) 5)

theorem size_mark (h : ∀ d ∈ p, d < 31) : size (mark p) = p.length := by
  cases p with
  | nil => rfl
  | cons a l =>
    have up := mark_lt h
    have low : 32^l.length ≤ mark (a::l) := by
      rw [show a::l = [a]++l from rfl,mark_append]
      have one : 1 ≤ mark [a] := by simp [mark]
      nlinarith [pow_pos (show 0 < 32 by decide) l.length]
    have pos : mark (a::l) ≠ 0 := by
      have := pow_pos (show 0 < 32 by decide) l.length
      omega
    have e (m : ℕ) : 32^m = 2^(5*m) := by rw [pow_mul]; norm_num
    rw [e] at up low
    have x := (Nat.le_log2 pos).mpr low
    have y := (Nat.log2_lt pos).mpr up
    have z : Nat.beq (mark (a::l)) 0 = false := Bool.eq_false_iff.mpr fun h ↦ pos (Nat.eq_of_beq_eq_true h)
    rw [size,z,Bool.cond_false]
    change (mark (a::l)).log2/5+1 = _
    rw [List.length_cons] at y ⊢
    omega

/-! ## Parts of a code -/

theorem clip_le (k : ℕ) : ∀ d ∈ clip p k, ∃ e ∈ p, d ≤ e := by
  induction p generalizing k with
  | nil => simp [clip]
  | cons a p ih =>
    intro d hd
    rw [clip] at hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ⟨a,by simp,Nat.min_le_left _ _⟩
    obtain ⟨e,he,le⟩ := ih (k+1) d hd
    exact ⟨e,by simp [he],le⟩

theorem small_part (h : Small p) (l r : ℕ) : Small (part p l r) := by
  refine ⟨?_,fun d hd ↦ ?_⟩
  · rw [length_part]
    have := h.1
    omega
  obtain ⟨e,he,le⟩ := clip_le 1 d hd
  exact le.trans_lt (h.2 e (List.mem_of_mem_drop (List.mem_of_mem_take he)))

theorem small_take (h : Small p) (n : ℕ) : Small (p.take n) :=
  ⟨by rw [List.length_take]; have := h.1; omega,fun d hd ↦ h.2 d (List.mem_of_mem_take hd)⟩

theorem small_drop (h : Small p) (n : ℕ) : Small (p.drop n) :=
  ⟨by rw [List.length_drop]; have := h.1; omega,fun d hd ↦ h.2 d (List.mem_of_mem_drop hd)⟩

theorem small_suffix (h : Small p) (j : ℕ) : Small (suffix p j) := small_part h _ _

/-- From one suffix to the next. Past the end both sides are empty. -/
theorem suffix_next (j : ℕ) : suffix (suffix p j) 1 = suffix p (j+1) := by
  rcases Nat.lt_or_ge j p.length with h|h
  · have e := Motif.Context.part_part (p := p) (l := j) (i := j+1) (j := p.length) (by omega) h le_rfl
    rw [Nat.add_sub_cancel_left] at e
    rw [suffix,suffix_length]
    exact e
  have e (i : ℕ) (hi : p.length ≤ i) : suffix p i = [] := by
    rw [← List.length_eq_zero_iff,suffix_length]
    omega
  rw [e j h,e (j+1) (by omega)]
  rfl

/-- The first `m` digits, by division. -/
theorem mark_take (h : ∀ d ∈ p, d < 31) (m : ℕ) : mark p/32^(p.length-m) = mark (p.take m) := by
  have e := mark_append (p := p.take m) (q := p.drop m)
  have l := mark_lt fun d hd ↦ h d (List.mem_of_mem_drop (i := m) hd)
  rw [List.take_append_drop,List.length_drop] at e
  rw [List.length_drop] at l
  rw [e,Nat.add_comm,Nat.add_mul_div_right _ _ ((Nat.zero_le _).trans_lt l),Nat.div_eq_of_lt l,Nat.zero_add]

/-- The digits from `m` on, by the remainder. -/
theorem mark_drop (h : ∀ d ∈ p, d < 31) (m : ℕ) : mark p%32^(p.length-m) = mark (p.drop m) := by
  have e := mark_append (p := p.take m) (q := p.drop m)
  have l := mark_lt fun d hd ↦ h d (List.mem_of_mem_drop (i := m) hd)
  rw [List.take_append_drop,List.length_drop] at e
  rw [List.length_drop] at l
  rw [e,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem width_get {j : ℕ} (hj : j < p.length) : width p (j+1) = p[j] := by
  simp [width,hj]

/-- The last base-32 digit of the prefix key is the width there plus one. -/
theorem mark_last (h : ∀ d ∈ p, d < 31) {j : ℕ} (hj : j < p.length) :
    mark (p.take (j+1))%32 = width p (j+1)+1 := by
  have b := h p[j] (List.getElem_mem hj)
  rw [← List.take_append_getElem hj,mark_snoc,width_get hj]
  omega

/-! ## Tables -/

/-- A search tree over keys. Searches for keys at most the pivot go left. -/
inductive Bank
  | leaf (x w : ℕ)
  | fork (x : ℕ) (a b : Bank)

/-- A box has 128 bits, the low end first. -/
def boxOf (w : ℕ) : Box := ⟨Nat.mod w (Nat.pow 2 64),Nat.mod (Nat.div w (Nat.pow 2 64)) (Nat.pow 2 64)⟩

/-- Above the box stands the key of the code without its first position. -/
def nextOf (w : ℕ) : ℕ := Nat.div w (Nat.pow 2 128)

namespace Bank

/-- The word under a key. Only numbers are compared. -/
noncomputable def seek (t : Bank) (k : ℕ) : Option ℕ :=
  Bank.rec (motive := fun _ ↦ Option ℕ) (fun x w ↦ Bool.rec (motive := fun _ ↦ Option ℕ) none (some w) (Nat.beq x k))
    (fun x _ _ a b ↦ Bool.rec (motive := fun _ ↦ Option ℕ) b a (Nat.ble k x)) t

theorem seek_leaf (x w k : ℕ) : (leaf x w).seek k = bif Nat.beq x k then some w else none := by
  change Bool.rec (motive := fun _ ↦ Option ℕ) none (some w) (Nat.beq x k) = _
  cases Nat.beq x k <;> rfl

theorem seek_fork (x : ℕ) (a b : Bank) (k : ℕ) :
    (fork x a b).seek k = bif Nat.ble k x then a.seek k else b.seek k := by
  change Bool.rec (motive := fun _ ↦ Option ℕ) (b.seek k) (a.seek k) (Nat.ble k x) = _
  cases Nat.ble k x <;> rfl

def all (f : ℕ → ℕ → Bool) : Bank → Bool
  | .leaf x w => f x w
  | .fork _ a b => a.all f && b.all f

/-- The table of boxes that the row tests read. -/
def shelf : Bank → Shelf
  | .leaf x w => .tip (codeAt x) (boxOf w)
  | .fork x a b => .fork (x+1) a.shelf b.shelf

/-- The table of kept sums. -/
def rack : Bank → Rack
  | .leaf x c => .tip (codeAt x) c
  | .fork x a b => .fork (x+1) a.rack b.rack

variable {t : Bank} {k w : ℕ} {f : ℕ → ℕ → Bool}

theorem both {x : ℕ} {a b : Bank} (ha : a.all f = true) (hb : b.all f = true) : (fork x a b).all f = true := by
  rw [all,ha,hb]
  rfl

theorem all_mono {g : ℕ → ℕ → Bool} (h : ∀ x w, f x w = true → g x w = true) (ok : t.all f = true) :
    t.all g = true := by
  induction t with
  | leaf x w => exact h x w ok
  | fork x a b ha hb =>
    rw [all,Bool.and_eq_true] at ok ⊢
    exact ⟨ha ok.1,hb ok.2⟩

theorem seek_all (ok : t.all f = true) (h : t.seek k = some w) : f k w = true := by
  induction t with
  | leaf x v =>
    rw [seek_leaf] at h
    cases e : Nat.beq x k with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e,Bool.cond_true,Option.some.injEq] at h
      rw [← Nat.eq_of_beq_eq_true e,← h]
      exact ok
  | fork x a b ha hb =>
    rw [all,Bool.and_eq_true] at ok
    rw [seek_fork] at h
    cases e : Nat.ble k x with
    | false => rw [e] at h; exact hb ok.2 h
    | true => rw [e] at h; exact ha ok.1 h

theorem shelf_all {g : Code → Box → Bool} (h : t.all (fun x w ↦ g (codeAt x) (boxOf w)) = true) :
    t.shelf.all g = true := by
  induction t with
  | leaf x w => exact h
  | fork x a b ha hb =>
    rw [all,Bool.and_eq_true] at h
    rw [shelf,Shelf.all,ha h.1,hb h.2]
    rfl

theorem rack_all {g : Code → ℕ → Bool} (h : t.all (fun x c ↦ g (codeAt x) c) = true) : t.rack.all g = true := by
  induction t with
  | leaf x w => exact h
  | fork x a b ha hb =>
    rw [all,Bool.and_eq_true] at h
    rw [rack,Rack.all,ha h.1,hb h.2]
    rfl

/-- **`Shelf.read` finds the same box.** -/
theorem shelf_read (hp : Small p) (h : t.seek (mark p) = some w) : t.shelf.read p = some (boxOf w) := by
  unfold Shelf.read
  induction t with
  | leaf x v =>
    rw [seek_leaf] at h
    cases e : Nat.beq x (mark p) with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e,Bool.cond_true,Option.some.injEq] at h
      rw [shelf,Shelf.find,Nat.eq_of_beq_eq_true e,codeAt_mark hp,h]
      simp
  | fork x a b ha hb =>
    rw [seek_fork] at h
    rw [shelf,Shelf.find]
    cases e : Nat.ble (mark p) x with
    | false =>
      rw [e] at h
      have lt : ¬ mark p < x+1 := fun c ↦ by
        rw [Nat.ble_eq.mpr (Nat.le_of_lt_succ c)] at e
        contradiction
      rw [ite_eq_right lt]
      exact hb h
    | true =>
      rw [e] at h
      rw [ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e))]
      exact ha h

/-- **`Rack.read` finds the same kept sum.** -/
theorem rack_read (hp : Small p) (h : t.seek (mark p) = some w) : t.rack.read p = some w := by
  unfold Rack.read
  induction t with
  | leaf x v =>
    rw [seek_leaf] at h
    cases e : Nat.beq x (mark p) with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e,Bool.cond_true,Option.some.injEq] at h
      rw [rack,Rack.find,Nat.eq_of_beq_eq_true e,codeAt_mark hp,h]
      simp
  | fork x a b ha hb =>
    rw [seek_fork] at h
    rw [rack,Rack.find]
    cases e : Nat.ble (mark p) x with
    | false =>
      rw [e] at h
      have lt : ¬ mark p < x+1 := fun c ↦ by
        rw [Nat.ble_eq.mpr (Nat.le_of_lt_succ c)] at e
        contradiction
      rw [ite_eq_right lt]
      exact hb h
    | true =>
      rw [e] at h
      rw [ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e))]
      exact ha h

end Bank

/-- A record of a box: its key is the key of its code, the code is normal, and the next key is right. -/
def good (x w : ℕ) : Bool :=
  Nat.beq (mark (codeAt x)) x && (clip (codeAt x) 1 == codeAt x && Nat.beq (nextOf w) (mark (suffix (codeAt x) 1)))

/-- What one search in a good table gives. -/
theorem good_seek {t : Bank} (ok : t.all good = true) (hq : Small q) {w : ℕ} (h : t.seek (mark q) = some w) :
    Normal q ∧ nextOf w = mark (suffix q 1) ∧ t.shelf.read q = some (boxOf w) := by
  have g := Bank.seek_all ok h
  simp only [good,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq,codeAt_mark hq] at g
  exact ⟨g.2.1,g.2.2,Bank.shelf_read hq h⟩

/-- Go on with a stored word. A missing one fails. -/
noncomputable def ask (o : Option ℕ) (f : ℕ → Bool) : Bool := Option.rec (motive := fun _ ↦ Bool) false f o

theorem ask_eq {o : Option ℕ} {f : ℕ → Bool} (h : ask o f = true) : ∃ w, o = some w ∧ f w = true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some w => exact ⟨w,rfl,h⟩

/-! ## The grid and the root -/

/-- The grid is `Join.grid`, and the root box has one unit. -/
def params : Params := ⟨11000001*10^18,⟨1112517793481346381433349,1112517793481346381433350⟩⟩

theorem root_ok : rootOK params 48 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
