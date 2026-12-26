module

public import Growth1324.Lower.Finite.Walks.ReadsByPlace

/-! # The walk over places in natural numbers

Every number that a walk computes is nonnegative: ceilings, heights, slacks, and both entries of a charge. The
kernel computes with natural numbers directly, and with integers through their constructors. So the walk is
written here a second time, over natural numbers, and `Plot.walkN_sound` shows that `Plot.walk` accepts whatever
it accepts. The statements about the walk over integers do not change.

A difference is cut off at zero here. This is harmless in a height, which is at least the stored value. For the
slacks, `NatTable.Agrees` asks that they are the ones of the integer table. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f
private theorem unit_eq : unit16 = ((10000000000000000 : ℕ) : ℤ) := by norm_num [unit16]
private theorem base_eq : baseN = ((13962428658110000 : ℕ) : ℤ) := rfl

/-! ## Numbers -/

def maxN (x y : ℕ) : ℕ := Matched.force x fun x ↦ Matched.force y fun y ↦ bif Nat.ble x y then y else x
def minN (x y : ℕ) : ℕ := Matched.force x fun x ↦ Matched.force y fun y ↦ bif Nat.ble x y then x else y

theorem maxN_eq (x y : ℕ) : maxN x y = max x y := by
  rw [maxN,force_eq,force_eq]
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h,Bool.cond_true,max_eq_right h]
  rw [Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),Bool.cond_false,max_eq_left (not_le.mp h).le]

theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  rw [minN,force_eq,force_eq]
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h,Bool.cond_true,min_eq_left h]
  rw [Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),Bool.cond_false,min_eq_right (not_le.mp h).le]

/-- The quotient of one chain step, before the unit is taken off. -/
def stepN (a b q s : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul a 10000000000000000) (Nat.mul b s)) q

theorem stepN_eq {C : ChainTable} {a b : ℕ} (ha : C.a = a) (hb : C.b = b) (q s : ℕ) :
    nextSlack C q s = (stepN a b q s : ℤ)-(10000000000000000 : ℕ) := by
  rw [nextSlack,ha,hb,unit_eq]
  change _ = (((a*10000000000000000+b*s)/q : ℕ) : ℤ)-_
  rw [Int.natCast_div,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]

/-- The slack at depth `d` from that at depth zero, cut off at zero. -/
def fillN (a b : ℕ) (q : ℕ → ℕ) (s d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) s (fun d r ↦ Nat.sub (stepN a b (q (Nat.succ d)) r) 10000000000000000) d

theorem fillN_eq {C : ChainTable} {a b : ℕ} (ha : C.a = a) (hb : C.b = b) (q : ℕ → ℕ) (s : ℕ) {d : ℕ}
    (nn : ∀ e ≤ d, 0 ≤ fill C (fun d ↦ (q d : ℤ)) s e) : fill C (fun d ↦ (q d : ℤ)) s d = (fillN a b q s d : ℕ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have x := nn (d+1) le_rfl
    have e : fill C (fun d ↦ (q d : ℤ)) s (d+1) = (stepN a b (q (d+1)) (fillN a b q s d) : ℤ)-(10000000000000000 : ℕ) := by
      rw [fill,ih fun e he ↦ nn e (by omega),stepN_eq ha hb]
    change _ = ((stepN a b (q (d+1)) (fillN a b q s d)-10000000000000000 : ℕ) : ℤ)
    rw [e] at x ⊢
    omega

/-! ## Passes -/

abbrev Pairs := List (ℕ × ℕ)

def signed (t : Pairs) : List (ℤ × ℤ) := t.map fun e ↦ ((e.1 : ℤ),(e.2 : ℤ))

def runN (c : Pairs) : Pairs → ℕ :=
  List.rec (motive := fun _ ↦ Pairs → ℕ) (fun _ ↦ 0) (fun e _ ih t ↦ List.casesOn (motive := fun _ ↦ ℕ) t 0 fun x t ↦
    Nat.add (Nat.add e.2 (Nat.div (Nat.mul (ih t) 10000000000000000) x.1))
      (Nat.div (Nat.mul e.1 x.2) 10000000000000000)) c

theorem runN_eq (c t : Pairs) : runPass (signed c) (signed t) = (runN c t : ℕ) := by
  induction c generalizing t with
  | nil => cases t <;> rfl
  | cons e c ih => cases t with
    | nil => rfl
    | cons x t =>
      change (e.2 : ℤ)+runPass (signed c) (signed t)*unit16/(x.1 : ℤ)+(e.1 : ℤ)*(x.2 : ℤ)/unit16 =
        ((e.2+runN c t*10000000000000000/x.1+e.1*x.2/10000000000000000 : ℕ) : ℤ)
      rw [ih t,unit_eq,Nat.cast_add,Nat.cast_add,Int.natCast_div,Int.natCast_div,Nat.cast_mul,Nat.cast_mul]

def heightN (a b cap stored : ℕ) (kid t : Pairs) : ℕ :=
  List.casesOn (motive := fun _ ↦ ℕ) t stored fun x r ↦ maxN (Nat.sub (List.casesOn (motive := fun _ ↦ ℕ) kid
    (stepN a b cap x.2) fun e c ↦ Nat.div (Nat.mul (runN (e::c) (x::r)) 10000000000000000) cap)
      10000000000000000) stored

private theorem cut_max (x y : ℕ) : max ((x : ℤ)-(10000000000000000 : ℕ)) y =
    ((maxN (Nat.sub x 10000000000000000) y : ℕ) : ℤ) := by
  rw [maxN_eq]
  change _ = ((max (x-10000000000000000) y : ℕ) : ℤ)
  omega

theorem heightN_eq (a b cap stored : ℕ) (kid t : Pairs) :
    height (a : ℤ) (b : ℤ) ⟨cap,stored,signed kid⟩ (signed t) = (heightN a b cap stored kid t : ℕ) := by
  cases t with
  | nil => rfl
  | cons x r => cases kid with
    | nil =>
      refine Eq.trans ?_ (cut_max (stepN a b cap x.2) stored)
      rw [← stepN_eq (C := ⟨a,b,fun _ ↦ 0⟩) rfl rfl]
      rfl
    | cons e c =>
      refine Eq.trans ?_ (cut_max (runN (e::c) (x::r)*10000000000000000/cap) stored)
      rw [Int.natCast_div,Nat.cast_mul,← runN_eq,← unit_eq]
      rfl

/-! ## Charges -/

/-- `own` is the sum of `keep` and `due`, which is not negative where the plan rule applies. -/
def chargeN (a b : ℕ) (keep own : ℕ → ℕ) (last : Bool) (i : ℕ) : ℕ × ℕ :=
  (bif last then Nat.add b (keep i) else keep i,bif last then Nat.add a (own i) else own i)

def suffixesN (a b : ℕ) (keep own drop : ℕ → ℕ) (n : ℕ) : ℕ → Pairs → Pairs :=
  Nat.rec (motive := fun _ ↦ ℕ → Pairs → Pairs) (fun _ acc ↦ acc) (fun _ ih i acc ↦
    bif Nat.beq i 0 then acc else Matched.force (drop i) fun k ↦
      ih k (chargeN a b keep own (Nat.beq k 0) i::acc)) n

theorem suffixesN_eq {C : ChainTable} {a b : ℕ} (ha : C.a = a) (hb : C.b = b) {keep own : ℕ → ℕ} {due : ℕ → ℤ}
    (owns : ∀ i, (keep i : ℤ)+due i = own i) (drop : ℕ → ℕ) (n i : ℕ) (acc : Pairs) :
    suffixesTo C (fun i ↦ (keep i : ℤ)) due drop n i (signed acc) = signed (suffixesN a b keep own drop n i acc) := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    change _ = signed (bif Nat.beq i 0 then acc else Matched.force (drop i) fun k ↦
      suffixesN a b keep own drop n k (chargeN a b keep own (Nat.beq k 0) i::acc))
    rw [suffixesTo]
    cases Nat.beq i 0 with
    | true => rfl
    | false =>
      rw [Bool.cond_false,Bool.cond_false,force_eq,force_eq,← ih]
      have e (last : Bool) : chargeAt C (fun i ↦ (keep i : ℤ)) due last i =
          (((chargeN a b keep own last i).1 : ℤ),((chargeN a b keep own last i).2 : ℤ)) := by
        rw [chargeAt,owns,ha,hb]
        cases last with
        | true => exact Prod.ext (Nat.cast_add _ _).symm (Nat.cast_add _ _).symm
        | false => exact Prod.ext (zero_add _) (zero_add _)
      rw [e]
      rfl

/-! ## One step -/

structure NatTable where
  a : ℕ
  b : ℕ
  z : ℕ → ℕ
  /-- The caps of the empty label. -/
  cap : ℕ → ℕ
  /-- The floor of the empty label at depth zero. -/
  empty : ℕ
  rate : Bool → ℕ → ℕ → ℕ
  upper : ℕ → ℕ → ℕ
  slack : Bool → ℕ → ℕ → ℕ
  lower : ℕ → ℕ → ℕ
  charge : ℕ → Pairs

/-- The same numbers as the integer tables, wherever a walk over stored places reads them. -/
structure NatTable.Agrees (N : NatTable) (size : ℕ) (R : RateTable) (S : FloorTable) (C : ChainTable)
    (Q : PlaceTable) : Prop where
  a : C.a = N.a
  b : C.b = N.b
  z : ∀ d ≤ 4, C.z d = N.z d
  cap : ∀ d ≤ 4, R.cap .nil d = N.cap d
  empty : S.lower .nil 0 = N.empty
  rate : ∀ b, ∀ i < size, ∀ d ≤ 4, Q.rate b i d = N.rate b i d
  upper : ∀ i < size, ∀ d ≤ 4, Q.upper i d = N.upper i d
  slack : ∀ b, ∀ i < size, ∀ d ≤ 4, Q.slack b i d = N.slack b i d
  lower : ∀ i < size, ∀ d ≤ 4, Q.lower i d = N.lower i d
  charge : ∀ i < size, Q.charge i = signed (N.charge i)

abbrev NatState := Option Spot × Pairs

def NatState.int (x : NatState) : SpotState := (x.1,signed x.2)

section Step
variable (N : NatTable) (mode : Bool)

def capAtN : Spot → ℕ
  | .initial d => bif Nat.ble d 4 then N.cap d else 13962428658110000
  | .seen b i d => bif Nat.ble d 4 then (bif b then N.upper i d else N.rate false i d) else 13962428658110000

def storedAtN : Spot → ℕ
  | .initial d => bif Nat.beq d 0 then minN (N.z 1) N.empty else bif Nat.ble d 4 then N.z d else N.z 4
  | .seen b i d => bif Nat.ble d 4 then
      (bif Nat.beq d 0 then (bif b then N.lower i d else N.slack false i d)
        else maxN (bif b then N.lower i d else N.slack false i d) (N.z d)) else N.z 4

def growN (x : NatState) (top : Bool) (k : ℕ) (next : NatState → Bool) : Bool :=
  (Spot.next mode x.1 top k).hold fun h ↦ Matched.force (capAtN N h) fun u ↦
    Matched.force (heightN N.a N.b u (storedAtN N h) (N.charge k) x.2) fun y ↦ next (some h,(u,y)::x.2)

def payN (p : ℕ) (x : NatState) : Bool :=
  Nat.ble (Nat.mul (Nat.add 10000000000000000 (N.slack mode p 0)) (N.rate mode p 0))
    (Nat.mul (runN (N.charge p) x.2) 10000000000000000)

end Step

section Step
variable {size : ℕ} {R : RateTable} {S : FloorTable} {C : ChainTable} {Q : PlaceTable} {N : NatTable} {mode : Bool}

theorem capAtN_eq (A : N.Agrees size R S C Q) {h : Spot} (hh : Spot.Valid size (some h)) :
    capAt R Q h = (capAtN N h : ℕ) := by
  rcases h with d|⟨b,i,d⟩ <;> rw [capAt,capAtN] <;> cases e : Nat.ble d 4
  · exact base_eq
  · exact A.cap d (Nat.ble_eq.mp e)
  · exact base_eq
  cases b
  exacts [A.rate false i hh d (Nat.ble_eq.mp e),A.upper i hh d (Nat.ble_eq.mp e)]

theorem storedAtN_eq (A : N.Agrees size R S C Q) {h : Spot} (hh : Spot.Valid size (some h)) :
    storedAt S C Q h = (storedAtN N h : ℕ) := by
  rcases h with d|⟨b,i,d⟩ <;> rw [storedAt,storedAtN]
  · cases Nat.beq d 0 with
    | true =>
      rw [Bool.cond_true,Bool.cond_true,minN_eq,Nat.cast_min,A.z 1 (by omega),A.empty]
    | false =>
      rw [Bool.cond_false,Bool.cond_false]
      cases e : Nat.ble d 4 with
      | true => rw [Bool.cond_true,min_eq_left (Nat.ble_eq.mp e),A.z d (Nat.ble_eq.mp e)]
      | false =>
        have : ¬d ≤ 4 := fun l ↦ by rw [Nat.ble_eq.mpr l] at e; exact absurd e (by decide)
        rw [Bool.cond_false,min_eq_right (by omega),A.z 4 le_rfl]
  cases e : Nat.ble d 4 with
  | false => exact A.z 4 le_rfl
  | true =>
    have hd := Nat.ble_eq.mp e
    have x : (bif b then Q.lower i d else Q.slack false i d) =
        ((bif b then N.lower i d else N.slack false i d : ℕ) : ℤ) := by
      cases b
      exacts [A.slack false i hh d hd,A.lower i hh d hd]
    rw [Bool.cond_true,Bool.cond_true,x]
    cases Nat.beq d 0 with
    | true => rfl
    | false => rw [Bool.cond_false,Bool.cond_false,maxN_eq,Nat.cast_max,min_eq_left hd,A.z d hd]

/-- Both steps reach the same state. -/
theorem growN_eq (A : N.Agrees size R S C Q) {x : NatState} (hx : Spot.Valid size x.1) {top : Bool} {k : ℕ}
    (hk : k < size) : ∃ y : NatState, Spot.Valid size y.1 ∧ (∀ f, growN N mode x top k f = f y) ∧
      ∀ f, growAt R S C Q mode x.int top k f = f y.int := by
  have v := Spot.next_valid (mode := mode) (top := top) hx hk
  refine ⟨_,v,fun f ↦ by simp only [growN,Spot.hold_eq,force_eq]; rfl,fun f ↦ ?_⟩
  simp only [growAt,Spot.hold_eq,Shard.forceInt_eq]
  change f (some (Spot.next mode x.1 top k),(capAt R Q (Spot.next mode x.1 top k),height C.a C.b
    ⟨capAt R Q (Spot.next mode x.1 top k),storedAt S C Q (Spot.next mode x.1 top k),Q.charge k⟩ (signed x.2))::
      signed x.2) = _
  rw [capAtN_eq A v,storedAtN_eq A v,A.charge k hk,A.a,A.b,heightN_eq]
  rfl

theorem payN_sound (A : N.Agrees size R S C Q) {x : NatState} {p : ℕ} (hp : p < size)
    (h : payN N mode p x = true) : payAt Q mode p x.int = true := by
  rw [payN,Nat.ble_eq] at h
  change (10000000000000000+N.slack mode p 0)*N.rate mode p 0 ≤ runN (N.charge p) x.2*10000000000000000 at h
  rw [payAt,decide_eq_true_eq,A.slack mode p hp 0 (by omega),A.rate mode p hp 0 (by omega),A.charge p hp]
  change _ ≤ runPass (signed (N.charge p)) (signed x.2)*unit16
  rw [runN_eq,unit_eq]
  exact_mod_cast h

end Step

/-! ## The walk -/

def samePairs : Pairs → Pairs → Bool
  | [], [] => true
  | a::s, b::t => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && samePairs s t
  | _, _ => false

theorem samePairs_eq {s t : Pairs} (h : samePairs s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons => exact absurd h (by simp [samePairs])
  | cons a s ih => cases t with
    | nil => exact absurd h (by simp [samePairs])
    | cons b t =>
      rw [samePairs,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
      rw [Prod.ext h.1.1 h.1.2,ih h.2]

namespace Plot

def walkN (N : NatTable) (mode : Bool) (entry : ℕ → NatState) : NatState → Plot → Bool
  | _, .nil => true
  | x, .part i => sameSpot x.1 (entry i).1 && samePairs x.2 (entry i).2
  | x, .node own p top k kids next => growN N mode x top k (fun y ↦
      (bif own then payN N mode p y else true) && walkN N mode entry y kids) && walkN N mode entry x next

variable {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} {R : RateTable} {S : FloorTable} {C : ChainTable}
variable {Q : PlaceTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool} {N : NatTable} {entry : ℕ → NatState}

/-- For agreeing tables, an in-range plot and a valid starting spot, `walkN` acceptance implies `Plot.walk` acceptance. -/
theorem walkN_sound (A : N.Agrees size R S C Q) {g : Plot} (h : g.inside size = true) {x : NatState}
    (hx : Spot.Valid size x.1) (ok : g.walkN N mode entry x = true) :
    g.walk R S C Q mode (fun i ↦ (entry i).int) x.int = true := by
  induction g generalizing x with
  | nil => rfl
  | part i =>
    rw [walkN,Bool.and_eq_true] at ok
    have same : samePast (signed x.2) (signed (entry i).2) = true := by
      rw [samePairs_eq ok.2]
      exact (Bool.and_eq_true_iff.mp (sameState_self (none,signed (entry i).2))).2
    rw [walk,Bool.and_eq_true]
    exact ⟨ok.1,same⟩
  | node own p top k kids next ih₁ ih₂ =>
    simp only [inside,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hk⟩,down⟩,side⟩ := h
    obtain ⟨y,hy,e,e'⟩ := growN_eq (mode := mode) (top := top) A hx (Nat.blt_eq.mp hk)
    rw [walkN,e,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [walk,e',Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,ih₁ down hy ok.1.2⟩,ih₂ side hx ok.2⟩
    cases own with
    | false => rfl
    | true => exact payN_sound A (Nat.blt_eq.mp hp) ok.1.1

/-- The two premises of `finite80_of_records` about one site and mode: the walk of the top and of every part. -/
theorem walkN_parts (names : Suffixes label drop size n) (B : Q.Agrees label size R S ch) (A : N.Agrees size R S C Q)
    {top : Plot} {part : ℕ → Plot} (up : top.inside size = true) (down : ∀ i ∈ top.cuts, (part i).inside size = true)
    (first : top.walkN N mode entry (none,[]) = true)
    (rest : ∀ i ∈ top.cuts, (part i).walkN N mode entry (entry i) = true) :
    top.walk R S C Q mode (fun i ↦ (entry i).int) (none,[]) = true ∧
      ∀ i ∈ top.cuts, (part i).walk R S C Q mode (fun i ↦ (entry i).int) (entry i).int = true := by
  have a := walkN_sound A up (x := (none,[])) trivial first
  have v := (walk_crown names B up (x := (none,[])) trivial a).2
  exact ⟨a,fun i hi ↦ walkN_sound A (down i hi) (v i hi) (rest i hi)⟩

end Plot

end Domino.Motif.Bind.Rule
