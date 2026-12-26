module

public import Growth1324.Lower.Finite.Sites.Packing.LaneArithmetic
public import Growth1324.Lower.Finite.Walks.NaturalWalk

/-! # One walk for eighty sites

The tree, the rates, the caps, the hints and the charges' first numbers are the same at all sites. What depends on
the site is a slack, a height, a floor, or the second number of a charge, and a walk only adds these, compares them, or
multiplies and divides them by a shared number. So one walk over packed words does the work of eighty.

A packed table is a `NatTable` whose numbers of a site are words of eighty lanes. `Agrees` says that lane `i` of it is
the table `N i`. `walkP_sound` says that an accepted packed walk is an accepted `Plot.walkN` for every site. It holds
for plots inside the table bounds with agreeing tables and a valid initial state. The tree shape is arbitrary. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes
open Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-- One in the unit of the tables. -/
abbrev unit : ℕ := 10000000000000000
def units : ℕ := all unit

/-! ## Passes -/

/-- The packed pass. The first number of a charge and the cap in a state are shared, the second numbers are words. -/
def runP (c : Pairs) : Pairs → ℕ :=
  List.rec (motive := fun _ ↦ Pairs → ℕ) (fun _ ↦ 0) (fun e _ ih t ↦ List.casesOn (motive := fun _ ↦ ℕ) t 0 fun x t ↦
    Nat.add (Nat.add e.2 (share (recip 124 unit x.1) (ih t))) (share (recip 124 e.1 unit) x.2)) c

/-- A quotient of a chain step in every lane, before the unit is taken off. -/
def stepP (a b q s : ℕ) : ℕ := divide (recip 172 1 q) (Nat.add (Nat.mul a unit) (Nat.mul s b))

def heightP (a b cap stored : ℕ) (kid t : Pairs) : ℕ :=
  List.casesOn (motive := fun _ ↦ ℕ) t stored fun x r ↦ Matched.force stored fun stored ↦
    Nat.add stored (above (Nat.add stored units) (List.casesOn (motive := fun _ ↦ ℕ) kid (stepP a b cap x.2)
      fun e c ↦ share (recip 124 unit cap) (runP (e::c) (x::r))))

/-- The numbers of site `i`. -/
def pairs (i : ℕ) (t : Pairs) : Pairs := t.map fun e ↦ (e.1,lane 192 e.2 i)

/-- The charges of a packed table. -/
def ChargesFit (c : Pairs) : Prop := ∀ e ∈ c, e.1 ≤ 2^56 ∧ Fits (2^61) e.2
/-- The caps and heights of a packed state. -/
def PastFit (t : Pairs) : Prop := ∀ e ∈ t, unit ≤ e.1 ∧ Fits (2^56-1) e.2

private theorem zero_is (B : ℕ) : Is B 0 fun _ ↦ 0 := ⟨by decide +kernel,fun _ _ ↦ Nat.zero_le _⟩

theorem runP_is {c t : Pairs} (hc : ChargesFit c) (ht : PastFit t) (caps : ∀ e ∈ t, e.1 ≤ 2^55) (len : c.length ≤ 32) :
    Is (c.length*2^62) (runP c t) fun i ↦ runN (pairs i c) (pairs i t) := by
  induction c generalizing t with
  | nil => exact zero_is _
  | cons e c ih => cases t with
    | nil => exact zero_is _
    | cons x t =>
      rw [List.length_cons] at len ⊢
      obtain ⟨small,own⟩ := hc e (List.mem_cons_self ..)
      obtain ⟨low,past⟩ := ht x (List.mem_cons_self ..)
      have high := caps x (List.mem_cons_self ..)
      have rest := ih (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) (fun e he ↦ ht e (List.mem_cons_of_mem _ he))
        (fun e he ↦ caps e (List.mem_cons_of_mem _ he)) (by omega)
      unfold unit at low
      have r₁ : recip 124 unit x.1 ≤ 2^(124+0)+1 := recip_le (by unfold unit; omega)
      have r₂ : recip 124 e.1 unit ≤ 2^(124+3)+1 := recip_le (by unfold unit; omega)
      have m : c.length*2^62 ≤ 2^67 := by omega
      have a := rest.share (Q := c.length*2^62) (c := unit) (u := x.1) (by omega)
        ((Nat.mul_le_mul m high).trans_lt (by norm_num)) ((Nat.mul_le_mul m r₁).trans_lt (by norm_num))
        (Nat.mul_le_mul_left _ low)
      have b := past.share (Q := 2^59) (c := e.1) (u := unit) (by unfold unit; omega) (by unfold unit; norm_num)
        ((Nat.mul_le_mul_left _ r₂).trans_lt (by norm_num)) (by unfold unit; omega)
      refine (((own.add a).add b).mono (by omega : _ ≤ (c.length+1)*2^62)).congr fun i _ ↦ ?_
      rw [Nat.mul_comm (lane 192 x.2 i)]
      rfl

theorem stepP_is {a b q s : ℕ} (ha : Fits (2^54) a) (hb : b ≤ 2^54) (lq : unit ≤ q) (hq : q ≤ 2^55)
    (hs : Fits (2^56-1) s) : Is (2^64) (stepP a b q s) fun i ↦ stepN (lane 192 a i) b q (lane 192 s i) := by
  have n := (ha.mul unit).add (hs.mul b)
  have le : 2^54*unit+(2^56-1)*b ≤ 2^112 := by unfold unit; omega
  have m := n.mono le
  have r : recip 172 1 q ≤ 2^(172+0)+1 := recip_le (by unfold unit at lq; omega)
  refine (m.divide (Q := 2^64) (by norm_num) (by unfold unit at lq; omega)
    ((Nat.mul_le_mul_left _ hq).trans_lt (by norm_num)) ((Nat.mul_le_mul_left _ r).trans_lt (by decide +kernel))
    (by unfold unit at lq; omega) (by norm_num)).congr fun i _ ↦ ?_
  change _ = (lane 192 a i*10000000000000000+b*lane 192 s i)/q
  rw [Nat.mul_comm b]

theorem heightP_is {a b cap stored : ℕ} {kid t : Pairs} (ha : Fits (2^54) a) (hb : b ≤ 2^54) (lq : unit ≤ cap)
    (hq : cap ≤ 2^55) (hs : Fits (2^56-1) stored) (hc : ChargesFit kid) (len : kid.length ≤ 32) (ht : PastFit t)
    (caps : ∀ e ∈ t, e.1 ≤ 2^55) :
    Is (2^68) (heightP a b cap stored kid t) fun i ↦ heightN (lane 192 a i) b cap (lane 192 stored i) (pairs i kid)
      (pairs i t) := by
  cases t with
  | nil =>
    have e : heightP a b cap stored kid [] = stored := rfl
    rw [e]
    exact (hs.mono (by norm_num : 2^56-1 ≤ 2^68)).congr fun i _ ↦ rfl
  | cons x r =>
    have unfold_max (v s : ℕ) : s+(v-(s+unit)) = maxN (Nat.sub v 10000000000000000) s := by
      rw [maxN_eq]
      change _ = max (v-10000000000000000) s
      unfold unit
      omega
    have plus := hs.add (Is.const unit)
    have done {v : ℕ} {f : ℕ → ℕ} (h : Is (2^67) v f) : Is (2^68) (Nat.add stored (above (Nat.add stored units) v))
        fun i ↦ maxN (Nat.sub (f i) 10000000000000000) (lane 192 stored i) :=
      ((hs.add (plus.above h (by unfold unit; norm_num) (by norm_num))).mono (by norm_num)).congr
        fun i _ ↦ unfold_max _ _
    cases kid <;> simp only [heightP,force_eq]
    case nil => exact done ((stepP_is ha hb lq hq (ht x (List.mem_cons_self ..)).2).mono (by norm_num))
    case cons e c =>
      have run := (runP_is hc ht caps len).mono (B := 2^67) (by omega)
      have rq : recip 124 unit cap ≤ 2^(124+0)+1 := recip_le (by unfold unit at *; omega)
      exact done (run.share (Q := 2^67) (by unfold unit at lq; omega) ((Nat.mul_le_mul_left _ hq).trans_lt (by norm_num))
        ((Nat.mul_le_mul_left _ rq).trans_lt (by norm_num)) (Nat.mul_le_mul_left _ lq))

/-! ## Tables -/

/-- Lane `i` of the packed table `T` is the table `N i`, wherever a walk over stored places reads them. -/
structure Agrees (T : NatTable) (N : ℕ → NatTable) (size : ℕ) : Prop where
  a : Fits (2^54) T.a ∧ ∀ i < 80, (N i).a = lane 192 T.a i
  b : T.b ≤ 2^54 ∧ ∀ i < 80, (N i).b = T.b
  z : ∀ d ≤ 4, Fits (2^56-1) (T.z d) ∧ ∀ i < 80, (N i).z d = lane 192 (T.z d) i
  cap : ∀ d ≤ 4, ∀ i < 80, (N i).cap d = T.cap d
  empty : Fits (2^56-1) T.empty ∧ ∀ i < 80, (N i).empty = lane 192 T.empty i
  rate : ∀ b, ∀ p < size, ∀ d ≤ 4, ∀ i < 80, (N i).rate b p d = T.rate b p d
  upper : ∀ p < size, ∀ d ≤ 4, ∀ i < 80, (N i).upper p d = T.upper p d
  slack : ∀ b, ∀ p < size, ∀ d ≤ 4, Fits (2^56-1) (T.slack b p d) ∧
    ∀ i < 80, (N i).slack b p d = lane 192 (T.slack b p d) i
  lower : ∀ p < size, ∀ d ≤ 4, Fits (2^56-1) (T.lower p d) ∧ ∀ i < 80, (N i).lower p d = lane 192 (T.lower p d) i
  charge : ∀ p < size, ChargesFit (T.charge p) ∧ (T.charge p).length ≤ 32 ∧
    ∀ i < 80, (N i).charge p = pairs i (T.charge p)

/-! ## Steps -/

/-- The state of site `i`. -/
def site (i : ℕ) (x : NatState) : NatState := (x.1,pairs i x.2)

/-- What the walk keeps true of its state. -/
structure StateFit (size : ℕ) (x : NatState) : Prop where
  spot : Spot.Valid size x.1
  past : PastFit x.2
  caps : ∀ e ∈ x.2, e.1 ≤ 2^55

theorem StateFit.start (size : ℕ) : StateFit size (none,[]) :=
  ⟨trivial,fun _ h ↦ absurd h List.not_mem_nil,fun _ h ↦ absurd h List.not_mem_nil⟩

section Step
variable (T : NatTable) (mode : Bool)

def storedP : Spot → ℕ
  | .initial d => bif Nat.beq d 0 then smaller (T.z 1) T.empty else bif Nat.ble d 4 then T.z d else T.z 4
  | .seen b i d => bif Nat.ble d 4 then
      (bif Nat.beq d 0 then (bif b then T.lower i d else T.slack false i d)
        else larger (bif b then T.lower i d else T.slack false i d) (T.z d)) else T.z 4

def growP (x : NatState) (top : Bool) (k : ℕ) (next : NatState → Bool) : Bool :=
  (Spot.next mode x.1 top k).hold fun h ↦ Matched.force (capAtN T h) fun u ↦ (Nat.ble unit u && Nat.ble u (2^55)) &&
    Matched.force (heightP T.a T.b u (storedP T h) (T.charge k) x.2) fun y ↦ narrow 56 y && next (some h,(u,y)::x.2)

def payP (p : ℕ) (x : NatState) : Bool := Nat.ble (T.rate mode p 0) (2^55) &&
  within (Nat.mul (Nat.add units (T.slack mode p 0)) (T.rate mode p 0)) (Nat.mul (runP (T.charge p) x.2) unit)

end Step

section Step
variable {size : ℕ} {T : NatTable} {N : ℕ → NatTable} {mode : Bool}

theorem capAtP_eq (A : Agrees T N size) {h : Spot} (hh : Spot.Valid size (some h)) {i : ℕ} (hi : i < 80) :
    capAtN (N i) h = capAtN T h := by
  rcases h with d|⟨b,p,d⟩ <;> rw [capAtN,capAtN] <;> cases e : Nat.ble d 4
  · rfl
  · exact A.cap d (Nat.ble_eq.mp e) i hi
  · rfl
  cases b
  exacts [A.rate false p hh d (Nat.ble_eq.mp e) i hi,A.upper p hh d (Nat.ble_eq.mp e) i hi]

theorem storedP_is (A : Agrees T N size) {h : Spot} (hh : Spot.Valid size (some h)) :
    Fits (2^56-1) (storedP T h) ∧ ∀ i < 80, storedAtN (N i) h = lane 192 (storedP T h) i := by
  have big : 2^56-1 < 2^192 := by norm_num
  rcases h with d|⟨b,p,d⟩ <;> simp only [storedP,storedAtN]
  · cases Nat.beq d 0 with
    | true =>
      have m := (A.z 1 (by omega)).1.smaller A.empty.1 (by norm_num)
      refine ⟨m.fits big,fun i hi ↦ ?_⟩
      simp only [Bool.cond_true]
      rw [m.lane big hi,minN_eq,(A.z 1 (by omega)).2 i hi,A.empty.2 i hi]
    | false => cases e : Nat.ble d 4 with
      | true => exact A.z d (Nat.ble_eq.mp e)
      | false => exact A.z 4 le_rfl
  cases e : Nat.ble d 4 with
  | false => exact A.z 4 le_rfl
  | true =>
    have hd := Nat.ble_eq.mp e
    have own : Fits (2^56-1) (bif b then T.lower p d else T.slack false p d) ∧ ∀ i < 80,
        (bif b then (N i).lower p d else (N i).slack false p d) = lane 192 (bif b then T.lower p d else T.slack false p d) i := by
      cases b
      exacts [A.slack false p hh d hd,A.lower p hh d hd]
    cases Nat.beq d 0 with
    | true => exact own
    | false =>
      have m := own.1.larger (A.z d hd).1 (by norm_num)
      refine ⟨m.fits big,fun i hi ↦ ?_⟩
      simp only [Bool.cond_true,Bool.cond_false]
      rw [m.lane big hi,maxN_eq,own.2 i hi,(A.z d hd).2 i hi]

/-- **One packed step is a step at every site.** -/
theorem growP_sound (A : Agrees T N size) {x : NatState} (hx : StateFit size x) {top : Bool} {k : ℕ} (hk : k < size)
    {next : NatState → Bool} (h : growP T mode x top k next = true) : ∃ y, next y = true ∧ StateFit size y ∧
      ∀ i < 80, ∀ f, growN (N i) mode (site i x) top k f = f (site i y) := by
  have v := Spot.next_valid (mode := mode) (top := top) hx.spot hk
  simp only [growP,Spot.hold_eq,force_eq,Bool.and_eq_true,Nat.ble_eq] at h
  generalize hs : Spot.next mode x.1 top k = s at h v
  obtain ⟨⟨low,high⟩,thin,ok⟩ := h
  obtain ⟨fit,stored⟩ := storedP_is A v
  obtain ⟨charges,len,own⟩ := A.charge k hk
  have y := heightP_is A.a.1 A.b.1 low high fit charges len hx.past hx.caps
  have y' := y.narrow (m := 56) (by norm_num) (by norm_num) thin
  refine ⟨_,ok,⟨v,fun e he ↦ ?_,fun e he ↦ ?_⟩,fun i hi f ↦ ?_⟩
  · rcases List.mem_cons.mp he with rfl|he
    exacts [⟨low,y'.fits (by norm_num)⟩,hx.past e he]
  · rcases List.mem_cons.mp he with rfl|he
    exacts [high,hx.caps e he]
  simp only [growN,Spot.hold_eq,force_eq]
  rw [show (site i x).1 = x.1 from rfl,hs,capAtP_eq A v hi,stored i hi,own i hi,A.a.2 i hi,A.b.2 i hi]
  change f (some s,(_,heightN _ _ _ _ _ (pairs i x.2))::pairs i x.2) = f (some s,(_,lane 192 _ i)::pairs i x.2)
  rw [y'.lane (by norm_num) hi]

/-- **One packed payment pays every site.** -/
theorem payP_sound (A : Agrees T N size) {x : NatState} (hx : StateFit size x) {p : ℕ} (hp : p < size)
    (h : payP T mode p x = true) : ∀ i < 80, payN (N i) mode p (site i x) = true := by
  rw [payP,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨charges,len,own⟩ := A.charge p hp
  obtain ⟨fit,slack⟩ := A.slack mode p hp 0 (by omega)
  have run := ((runP_is charges hx.past hx.caps len).mono (B := 2^67) (by omega)).mul unit
  have need := ((Is.const unit).add fit).mul (T.rate mode p 0)
  have le := within_sound need run ((Nat.mul_le_mul_left _ h.1).trans_lt (by unfold unit; norm_num))
    (by unfold unit; norm_num) h.2
  intro i hi
  rw [payN,own i hi,slack i hi,A.rate mode p hp 0 (by omega) i hi]
  exact Nat.ble_eq.mpr (le i hi)

end Step

/-! ## The walk -/

/-- `Plot.walkN` over packed words. -/
def walkP (T : NatTable) (mode : Bool) (entry : ℕ → NatState) : NatState → Plot → Bool
  | _, .nil => true
  | x, .part c => sameSpot x.1 (entry c).1 && samePairs x.2 (entry c).2
  | x, .node own p top k kids next => growP T mode x top k (fun y ↦
      (bif own then payP T mode p y else true) && walkP T mode entry y kids) && walkP T mode entry x next

variable {size : ℕ} {T : NatTable} {N : ℕ → NatTable} {mode : Bool} {entry : ℕ → NatState}

private theorem spot_same {a b : Option Spot} (h : sameSpot a b = true) : a = b := by
  rcases a with _|⟨d|⟨b₁,i,d⟩⟩ <;> rcases b with _|⟨e|⟨b₂,j,e⟩⟩ <;> simp_all [sameSpot]

private theorem spot_self (a : Option Spot) : sameSpot a a = true := by
  rcases a with _|⟨d|⟨b,i,d⟩⟩ <;> simp [sameSpot]

private theorem pairs_self (a : Pairs) : samePairs a a = true := by
  induction a with
  | nil => rfl
  | cons e t ih => rw [samePairs,ih,Nat.beq_refl,Nat.beq_refl]; rfl

/-- For agreeing tables, an in-range plot and a valid start, packed acceptance gives acceptance at every site and bounded cut states. -/
theorem walkP_sound (A : Agrees T N size) {g : Plot} (h : g.inside size = true) {x : NatState}
    (hx : StateFit size x) (ok : walkP T mode entry x g = true) :
    (∀ i < 80, g.walkN (N i) mode (fun c ↦ site i (entry c)) (site i x) = true) ∧
      ∀ c ∈ g.cuts, StateFit size (entry c) := by
  induction g generalizing x with
  | nil => exact ⟨fun _ _ ↦ rfl,fun _ h ↦ absurd h List.not_mem_nil⟩
  | part c =>
    rw [walkP,Bool.and_eq_true] at ok
    have e : x = entry c := Prod.ext (spot_same ok.1) (samePairs_eq ok.2)
    subst e
    refine ⟨fun i _ ↦ ?_,fun j hj ↦ ?_⟩
    · rw [Plot.walkN,spot_self,pairs_self]
      rfl
    rw [List.mem_singleton.mp hj]
    exact hx
  | node own p top k kids next ih₁ ih₂ =>
    simp only [Plot.inside,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hk⟩,down⟩,side⟩ := h
    rw [walkP,Bool.and_eq_true] at ok
    obtain ⟨y,ok',hy,step⟩ := growP_sound A hx (Nat.blt_eq.mp hk) ok.1
    rw [Bool.and_eq_true] at ok'
    obtain ⟨a,va⟩ := ih₁ down hy ok'.2
    obtain ⟨b,vb⟩ := ih₂ side hx ok.2
    refine ⟨fun i hi ↦ ?_,fun c hc ↦ (List.mem_append.mp hc).elim (va c) (vb c)⟩
    rw [Plot.walkN,step i hi,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,a i hi⟩,b i hi⟩
    cases own with
    | false => rfl
    | true => exact payP_sound A hy (Nat.blt_eq.mp hp) ok'.1 i hi

/-- **The two premises about walks, at every site**: the walk of a trunk, and that of each part from its entry. -/
theorem walkP_parts (A : Agrees T N size) {top : Plot} {part : ℕ → Plot} (up : top.inside size = true)
    (down : ∀ c ∈ top.cuts, (part c).inside size = true) (first : walkP T mode entry (none,[]) top = true)
    (rest : ∀ c ∈ top.cuts, walkP T mode entry (entry c) (part c) = true) :
    ∀ i < 80, top.walkN (N i) mode (fun c ↦ site i (entry c)) (none,[]) = true ∧
      ∀ c ∈ top.cuts, (part c).walkN (N i) mode (fun c ↦ site i (entry c)) (site i (entry c)) = true := by
  obtain ⟨a,v⟩ := walkP_sound A up (StateFit.start size) first
  exact fun i hi ↦ ⟨a i hi,fun c hc ↦ (walkP_sound A (down c hc) (v c hc) (rest c hc)).1 i hi⟩

end Domino.Motif.Bind.Rule.Lanes
