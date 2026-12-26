module

public import Growth1324.Lower.Finite.Walks.WalkInParts
public import Growth1324.Lower.Finite.Labels.KeptRows

/-! # Charges and walks that read by places

The tables of a site are stored in the order of the labels. `chargesOf` starts from a forest, so it computes
the code of every suffix and searches for it, for `keep`, for the picks and for `lo`. Here a suffix is known by
its place. The place of the next suffix is the promotion pointer `drop`, which is stored once for all sites.

* `chargesAt` reads the charges by places. It is `chargesOf` at every label (`chargesAt_eq`).
* A `Plot` is a tree of labels whose nodes name them by places. Its walk reads the rates, the slacks and the
  charges by places. With valid suffixes, agreeing tables and in-range indices, acceptance of the top and its parts implies `Grove.walk` acceptance (`Plot.walk_tree`).

So an accepted walk over places gives the premise `walks` as it stands. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

/-! ## Suffixes by places -/

/-- What the readers ask of a list of labels. `n` bounds the number of vertices. -/
structure Suffixes (label : ℕ → Forest) (drop : ℕ → ℕ) (size n : ℕ) : Prop where
  zero : label 0 = .nil
  live : ∀ i, 0 < i → i < size → label i ≠ .nil
  down : ∀ i, 0 < i → i < size → drop i < size ∧ promote (label i) = label (drop i)
  small : ∀ i < size, nodes (label i) ≤ n

/-- The charge of the label at place `i`. `last` marks the suffix with one vertex. `due` is the lower end of the
bill, or zero for a label that is not picked. -/
def chargeAt (C : ChainTable) (keep due : ℕ → ℤ) (last : Bool) (i : ℕ) : ℤ × ℤ :=
  ((bif last then C.b else 0)+keep i,(bif last then C.a else 0)+(keep i+due i))

def suffixesTo (C : ChainTable) (keep due : ℕ → ℤ) (drop : ℕ → ℕ) :
    ℕ → ℕ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, acc => acc
  | n+1, i, acc => bif Nat.beq i 0 then acc else Matched.force (drop i) fun k ↦
      suffixesTo C keep due drop n k (chargeAt C keep due (Nat.beq k 0) i::acc)

/-- The charges of the label at place `i`, along its promotion pointers. -/
def chargesAt (C : ChainTable) (keep due : ℕ → ℤ) (drop : ℕ → ℕ) (n i : ℕ) : List (ℤ × ℤ) :=
  suffixesTo C keep due drop n i []

/-- The two columns hold what `chargesOf` finds through the codes. -/
structure Dues (label : ℕ → Forest) (size : ℕ) (codes : Forest → Code) (paid : Code → Bool) (T : RunTable)
    (D : BillTable) (keep due : ℕ → ℤ) : Prop where
  keep : ∀ i < size, keep i = T.keep (codes (label i))
  due : ∀ i < size, due i = bif paid (codes (label i)) then D.lo (codes (label i)) else 0

section Charges
variable {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} {codes : Forest → Code} {paid : Code → Bool}
variable {T : RunTable} {C : ChainTable} {D : BillTable} {keep due : ℕ → ℤ}

theorem Suffixes.zero_iff (N : Suffixes label drop size n) {i : ℕ} (hi : i < size) :
    label i = .nil ↔ i = 0 :=
  ⟨fun e ↦ (Nat.eq_zero_or_pos i).elim id fun p ↦ absurd e (N.live i p hi),fun e ↦ e ▸ N.zero⟩

private theorem suffixesTo_eq (N : Suffixes label drop size n) (V : Dues label size codes paid T D keep due)
    {k i : ℕ} (hi : i < size) (hk : nodes (label i) ≤ k) (acc : List (ℤ × ℤ)) :
    suffixesTo C keep due drop k i acc =
      chargesTo (charge codes paid T C D) (nodes (label i)) (label i) acc := by
  induction k generalizing i acc with
  | zero => rw [Nat.le_zero.mp hk]; rfl
  | succ k ih =>
    by_cases z : i = 0
    · subst z
      rw [N.zero]
      rfl
    have pos := Nat.pos_of_ne_zero z
    have ne := N.live i pos hi
    obtain ⟨lt,pro⟩ := N.down i pos hi
    have one : nodes (label i) = nodes (promote (label i))+1 := by
      have a := Context.trim_nodes 1 (label i)
      have b : 0 < nodes (label i) := by cases e : label i <;> simp_all [nodes]
      rw [show Context.trim 1 (label i) = promote (label i) from rfl] at a
      omega
    have last : Nat.beq (drop i) 0 = Nat.beq (nodes (promote (label i))+1) 1 := by
      rw [Bool.eq_iff_iff,Nat.beq_eq,Nat.beq_eq,pro,← N.zero_iff lt]
      cases label (drop i) <;> simp [nodes]
    rw [suffixesTo,show Nat.beq i 0 = false from Bool.eq_false_iff.mpr fun e ↦ z (Nat.beq_eq.mp e),
      Bool.cond_false,force_eq,ih lt (by rw [← pro]; omega),one,chargesTo,← pro]
    refine congrArg _ (congrArg (·::acc) ?_)
    rw [chargeAt,charge,V.keep i hi,V.due i hi,last]

/-- With `Suffixes` and `Dues`, the indexed reader equals `chargesOf` at each place `i < size`. -/
theorem chargesAt_eq (N : Suffixes label drop size n) (V : Dues label size codes paid T D keep due) {i : ℕ}
    (hi : i < size) : chargesAt C keep due drop n i = chargesOf codes paid T C D (label i) :=
  suffixesTo_eq N V hi (N.small i hi) []

/-- The same reader for a forest whose place is found first. -/
def chargesBy (C : ChainTable) (keep due : ℕ → ℤ) (drop : ℕ → ℕ) (n : ℕ) (place : Forest → Option ℕ)
    (f : Forest) : List (ℤ × ℤ) := match place f with
  | some i => chargesAt C keep due drop n i
  | none => []

theorem chargesBy_eq (N : Suffixes label drop size n) (V : Dues label size codes paid T D keep due)
    {place : Forest → Option ℕ} (found : ∀ i < size, place (label i) = some i) {i : ℕ} (hi : i < size) :
    chargesBy C keep due drop n place (label i) = chargesOf codes paid T C D (label i) := by
  rw [chargesBy,found i hi]
  exact chargesAt_eq N V hi

/-- On a tree whose reads are listed labels, the walk with the indexed reader is the walk with `chargesOf`. -/
theorem walk_charges (N : Suffixes label drop size n) (V : Dues label size codes paid T D keep due)
    {place : Forest → Option ℕ} (found : ∀ i < size, place (label i) = some i) {R : RateTable} {S : FloorTable}
    {mode : Bool} {g : Grove} (listed : ∀ f ∈ g.reads, ∃ i < size, label i = f) (x : State) :
    g.walk R S C (chargesBy C keep due drop n place) mode x =
      g.walk R S C (chargesOf codes paid T C D) mode x :=
  Grove.walk_congr (fun f hf ↦ by
    obtain ⟨i,hi,rfl⟩ := listed f hf
    exact chargesBy_eq N V found hi) x

end Charges

/-! ## Tables by places -/

structure PlaceTable where
  rate : Bool → ℕ → ℕ → ℤ
  upper : ℕ → ℕ → ℤ
  slack : Bool → ℕ → ℕ → ℤ
  lower : ℕ → ℕ → ℤ
  charge : ℕ → List (ℤ × ℤ)

/-- The tables agree at the labels and at the five stored depths. -/
structure PlaceTable.Agrees (Q : PlaceTable) (label : ℕ → Forest) (size : ℕ) (R : RateTable) (S : FloorTable)
    (ch : Forest → List (ℤ × ℤ)) : Prop where
  rate : ∀ b, ∀ i < size, ∀ d ≤ 4, Q.rate b i d = R.rate b (label i) d
  upper : ∀ i < size, ∀ d ≤ 4, Q.upper i d = R.upper (label i) d
  slack : ∀ b, ∀ i < size, ∀ d ≤ 4, Q.slack b i d = S.slack b (label i) d
  lower : ∀ i < size, ∀ d ≤ 4, Q.lower i d = S.lower (label i) d
  charge : ∀ i < size, Q.charge i = ch (label i)

section Floors
variable (C : ChainTable) (rate : Bool → ℕ → ℕ → ℤ) (col : Bool → ℕ → ℤ) (t : KeptIndex) (word : ℕ → ℤ)

/-- The slack of a place. Place zero is the empty label, which has its own row. -/
def slackAt (b : Bool) (i d : ℕ) : ℤ := bif Nat.beq i 0 then word d else fill C (rate b i) (col b i) d

/-- The floor row of a place: its kept row, or the smaller of its own two slacks. -/
def lowerAt (i d : ℕ) : ℤ := bif Nat.beq i 0 then word d else match t.slot i with
  | 0 => min (slackAt C rate col word false i d) (slackAt C rate col word true i d)
  | k+1 => word (5*k+d)

end Floors

section Floors
variable {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} {C : ChainTable} {R : RateTable}
variable {rate : Bool → ℕ → ℕ → ℤ} {col : Bool → ℕ → ℤ} {t : KeptIndex} {word : ℕ → ℤ}
variable {s : Bool → Forest → ℤ} {place : Forest → Option ℕ}

private theorem fill_congr {q q' : ℕ → ℤ} (h : ∀ d ≤ 4, q d = q' d) (x : ℤ) {d : ℕ} (hd : d ≤ 4) :
    fill C q x d = fill C q' x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fill,fill,h _ hd,ih (by omega)]

theorem slackAt_eq (N : Suffixes label drop size n)
    (rates : ∀ b, ∀ i < size, ∀ d ≤ 4, rate b i d = R.rate b (label i) d)
    (cols : ∀ b, ∀ i < size, 0 < i → col b i = s b (label i)) (low : Forest → Option (ℕ → ℤ)) (b : Bool)
    {i : ℕ} (hi : i < size) {d : ℕ} (hd : d ≤ 4) :
    slackAt C rate col word b i d = (floorsBy C R s word low).slack b (label i) d := by
  by_cases z : i = 0
  · subst z
    rw [N.zero]
    rfl
  have pos := Nat.pos_of_ne_zero z
  rw [slackAt,show Nat.beq i 0 = false from Bool.eq_false_iff.mpr fun e ↦ z (Nat.beq_eq.mp e),
    Bool.cond_false,cols b i hi pos,fill_congr (rates b i hi) _ hd]
  cases e : label i with
  | nil => exact absurd e (N.live i pos hi)
  | node c f => rfl

/-- The floors of a site, read by places. -/
theorem lowerAt_eq (N : Suffixes label drop size n)
    (rates : ∀ b, ∀ i < size, ∀ d ≤ 4, rate b i d = R.rate b (label i) d)
    (cols : ∀ b, ∀ i < size, 0 < i → col b i = s b (label i)) (found : ∀ i < size, place (label i) = some i)
    {i : ℕ} (hi : i < size) {d : ℕ} (hd : d ≤ 4) :
    lowerAt C rate col t word i d = (t.floors C R s place word).lower (label i) d := by
  by_cases z : i = 0
  · subst z
    rw [N.zero]
    rfl
  have pos := Nat.pos_of_ne_zero z
  have own (b : Bool) := slackAt_eq (C := C) (word := word) N rates cols (t.rowAt place word) b hi hd
  have row : t.rowAt place word (label i) = match t.slot i with
      | 0 => none
      | k+1 => some fun d ↦ word (5*k+d) := by
    simp only [KeptIndex.rowAt,found i hi]
    cases t.slot i <;> rfl
  rw [lowerAt,show Nat.beq i 0 = false from Bool.eq_false_iff.mpr fun e ↦ z (Nat.beq_eq.mp e),
    Bool.cond_false,own,own]
  rw [KeptIndex.floors]
  change _ = lowBy C R s word (t.rowAt place word) (label i) d
  cases e : label i with
  | nil => exact absurd e (N.live i pos hi)
  | node c f =>
    rw [e] at row
    rw [lowBy,row]
    cases t.slot i <;> rfl

end Floors

/-! ## A hint by its place -/

inductive Spot where
  | initial (d : ℕ)
  | seen (hidden : Bool) (i d : ℕ)

namespace Spot

def hint (label : ℕ → Forest) : Spot → Hint
  | .initial d => .initial d
  | .seen b i d => .seen b (label i) d

def advance : Spot → Spot
  | .initial d => .initial (d+1)
  | .seen b i d => .seen b i (d+1)

/-- One step along a trace. `k` is the place of the gap and `top` its root flag. -/
def next (mode : Bool) (x : Option Spot) (top : Bool) (k : ℕ) : Spot := match x with
  | none => .initial (bif mode then 0 else 1)
  | some h => bif Nat.beq k 0 then h.advance else .seen (mode && top) k 0

/-- The place is one of the stored ones. -/
def Valid (size : ℕ) : Option Spot → Prop
  | some (.seen _ i _) => i < size
  | _ => True

def hold (h : Spot) (k : Spot → Bool) : Bool := match h with
  | .initial d => Matched.force d fun d ↦ k (.initial d)
  | .seen true i d => Matched.force i fun i ↦ Matched.force d fun d ↦ k (.seen true i d)
  | .seen false i d => Matched.force i fun i ↦ Matched.force d fun d ↦ k (.seen false i d)

theorem hold_eq (h : Spot) (k : Spot → Bool) : h.hold k = k h := by
  rcases h with d|⟨_|_,i,d⟩ <;> simp only [hold,force_eq]

theorem next_valid {size : ℕ} {mode top : Bool} {x : Option Spot} {k : ℕ} (hx : Valid size x)
    (hk : k < size) : Valid size (some (next mode x top k)) := by
  rcases x with _|h
  · trivial
  rw [next]
  cases Nat.beq k 0 with
  | false => exact hk
  | true => cases h <;> exact hx

theorem next_hint {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} (N : Suffixes label drop size n)
    {mode top : Bool} (x : Option Spot) {k : ℕ} (hk : k < size) :
    (next mode x top k).hint label = stepHint mode (x.map (hint label)) (top,label k) := by
  rcases x with _|h
  · cases mode <;> rfl
  rw [next,Option.map_some,stepHint,hintNext]
  by_cases z : k = 0
  · subst z
    rw [N.zero]
    cases h <;> rfl
  rw [show Nat.beq k 0 = false from Bool.eq_false_iff.mpr fun e ↦ z (Nat.beq_eq.mp e),Bool.cond_false]
  cases e : label k with
  | nil => exact absurd e (N.live k (Nat.pos_of_ne_zero z) hk)
  | node c f => rw [hint,e]

end Spot

/-! ## One step by places -/

section Step
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (Q : PlaceTable) (mode : Bool)

/-- `capN` at a place. The empty label's caps are still read directly. -/
def capAt : Spot → ℤ
  | .initial d => bif Nat.ble d 4 then R.cap .nil d else baseN
  | .seen b i d => bif Nat.ble d 4 then (bif b then Q.upper i d else Q.rate false i d) else baseN

/-- `storedN` at a place. -/
def storedAt : Spot → ℤ
  | .initial d => bif Nat.beq d 0 then min (C.z 1) (S.lower .nil 0) else C.z (min d 4)
  | .seen b i d => bif Nat.ble d 4 then
      (bif Nat.beq d 0 then (bif b then Q.lower i d else Q.slack false i d)
        else max (bif b then Q.lower i d else Q.slack false i d) (C.z (min d 4))) else C.z 4

abbrev SpotState := Option Spot × List (ℤ × ℤ)

def growAt (x : SpotState) (top : Bool) (k : ℕ) (next : SpotState → Bool) : Bool :=
  (Spot.next mode x.1 top k).hold fun h ↦ Shard.forceInt (capAt R Q h) fun u ↦
    Shard.forceInt (height C.a C.b ⟨u,storedAt S C Q h,Q.charge k⟩ x.2) fun y ↦ next (some h,(u,y)::x.2)

/-- `payOk` at a place. -/
def payAt (p : ℕ) (x : SpotState) : Bool :=
  decide ((unit16+Q.slack mode p 0)*Q.rate mode p 0 ≤ runPass (Q.charge p) x.2*unit16)

end Step

/-- The state with the labels in place of their places. -/
def SpotState.read (label : ℕ → Forest) (x : SpotState) : State := (x.1.map (Spot.hint label),x.2)

section Step
variable {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} {R : RateTable} {S : FloorTable} {C : ChainTable}
variable {Q : PlaceTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool}

private theorem cond_le {α : Type} (d : ℕ) (a b : α) : (bif Nat.ble d 4 then a else b) = if d ≤ 4 then a else b := by
  by_cases h : d ≤ 4
  · rw [Nat.ble_eq.mpr h,Bool.cond_true,ite_eq_left h]
  rw [show Nat.ble d 4 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),Bool.cond_false,
    ite_eq_right h]

private theorem cond_zero {α : Type} (d : ℕ) (a b : α) : (bif Nat.beq d 0 then a else b) = if d = 0 then a else b := by
  cases d <;> rfl

theorem capAt_eq (A : Q.Agrees label size R S ch) {h : Spot} (hh : Spot.Valid size (some h)) :
    capAt R Q h = capN R (h.hint label) := by
  rcases h with d|⟨b,i,d⟩
  · rw [capAt,cond_le]; rfl
  rw [capAt,cond_le,Spot.hint,capN]
  by_cases le : d ≤ 4
  · rw [ite_eq_left le,ite_eq_left le,A.upper i hh d le,A.rate false i hh d le]
    cases b <;> rfl
  rw [ite_eq_right le,ite_eq_right le]

theorem storedAt_eq (A : Q.Agrees label size R S ch) {h : Spot} (hh : Spot.Valid size (some h)) :
    storedAt S C Q h = storedN S C (h.hint label) := by
  rcases h with d|⟨b,i,d⟩
  · rw [storedAt,cond_zero]; rfl
  rw [storedAt,cond_le,Spot.hint,storedN]
  by_cases le : d ≤ 4
  · rw [ite_eq_left le,ite_eq_left le,cond_zero,A.lower i hh d le,A.slack false i hh d le]
    cases b <;> rfl
  rw [ite_eq_right le,ite_eq_right le]
  rfl

theorem growAt_eq (N : Suffixes label drop size n) (A : Q.Agrees label size R S ch) {x : SpotState}
    (hx : Spot.Valid size x.1) {top : Bool} {k : ℕ} (hk : k < size) (next : SpotState → Bool) :
    ∃ y : SpotState, growAt R S C Q mode x top k next = next y ∧ Spot.Valid size y.1 ∧
      y.read label = grow R S C ch mode (x.read label) (top,label k) := by
  have v := Spot.next_valid (mode := mode) (top := top) hx hk
  refine ⟨_,by simp only [growAt,Spot.hold_eq,Shard.forceInt_eq]; rfl,v,?_⟩
  have e := Spot.next_hint N (mode := mode) (top := top) x.1 hk
  simp only [SpotState.read,Option.map_some,grow,slotOf]
  rw [capAt_eq A v,storedAt_eq A v,A.charge k hk,e]

theorem payAt_eq (A : Q.Agrees label size R S ch) (x : SpotState) {p : ℕ} (hp : p < size) :
    payAt Q mode p x = payOk R S ch mode (label p) (x.read label) := by
  rw [payAt,payOk,topValue,A.slack mode p hp 0 (by omega),A.rate mode p hp 0 (by omega),A.charge p hp]
  rfl

end Step

/-! ## The tree by places, with its cuts -/

def sameSpot : Option Spot → Option Spot → Bool
  | none, none => true
  | some (.initial d), some (.initial e) => Nat.beq d e
  | some (.seen b i d), some (.seen c j e) => (b == c) && Nat.beq i j && Nat.beq d e
  | _, _ => false

private theorem spot_eq {a b : Option Spot} (h : sameSpot a b = true) : a = b := by
  rcases a with _|⟨d|⟨b₁,i,d⟩⟩ <;> rcases b with _|⟨e|⟨b₂,j,e⟩⟩ <;> simp_all [sameSpot]

/-- First child and next sibling, as `Grove`. `p` is the place of the label and `k` that of its last gap, whose
root flag is `top`. A node that is not a listed label has `own = false`, and its `p` is not read by the walk.
`part i` stands where part `i` was cut out. -/
inductive Plot where
  | nil : Plot
  | part (i : ℕ) : Plot
  | node (own : Bool) (p : ℕ) (top : Bool) (k : ℕ) (kids next : Plot) : Plot

namespace Plot

/-- The numbers at the cuts. -/
def cuts : Plot → List ℕ
  | .nil => []
  | .part i => [i]
  | .node _ _ _ _ kids next => cuts kids++cuts next

/-- The same tree over the labels themselves. -/
def crown (label : ℕ → Forest) : Plot → Crown
  | .nil => .nil
  | .part i => .part i
  | .node own p top k kids next => .node own (label p) (top,label k) (crown label kids) (crown label next)

/-- The tree of a part. Whatever is cut out of a part is missing here, and with it its labels. -/
def grove (label : ℕ → Forest) (g : Plot) : Grove := (g.crown label).fill fun _ ↦ .nil

/-- **The whole tree** of the labels: the top with all its parts. -/
def tree (label : ℕ → Forest) (top : Plot) (part : ℕ → Plot) : Grove :=
  (top.crown label).fill fun i ↦ (part i).grove label

/-- Every place that is read is one of the stored ones. This is tested once for all sites. -/
def inside (size : ℕ) : Plot → Bool
  | .nil => true
  | .part _ => true
  | .node own p _ k kids next =>
    (bif own then Nat.blt p size else true) && Nat.blt k size && inside size kids && inside size next

/-- The walk by places. At a cut it compares the state with the stored one. -/
def walk (R : RateTable) (S : FloorTable) (C : ChainTable) (Q : PlaceTable) (mode : Bool)
    (entry : ℕ → SpotState) : SpotState → Plot → Bool
  | _, .nil => true
  | x, .part i => sameSpot x.1 (entry i).1 && samePast x.2 (entry i).2
  | x, .node own p top k kids next => growAt R S C Q mode x top k (fun y ↦
      (bif own then payAt Q mode p y else true) && walk R S C Q mode entry y kids) &&
        walk R S C Q mode entry x next

variable {label : ℕ → Forest} {drop : ℕ → ℕ} {size n : ℕ} {R : RateTable} {S : FloorTable} {C : ChainTable}
variable {Q : PlaceTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool} {entry : ℕ → SpotState}

theorem crown_parts (g : Plot) : (g.crown label).parts = g.cuts := by
  induction g with
  | nil => rfl
  | part i => rfl
  | node own p top k kids next ih₁ ih₂ => rw [crown,Crown.parts,ih₁,ih₂,cuts]

/-- With `Suffixes`, agreeing tables, in-range reads and a valid start, acceptance transfers to the crown. The entry states at the cuts are then
states over stored places. -/
theorem walk_crown (N : Suffixes label drop size n) (A : Q.Agrees label size R S ch) {g : Plot}
    (h : g.inside size = true) {x : SpotState} (hx : Spot.Valid size x.1)
    (ok : g.walk R S C Q mode entry x = true) :
    (g.crown label).walk R S C ch mode (fun i ↦ (entry i).read label) (x.read label) = true ∧
      ∀ i ∈ g.cuts, Spot.Valid size (entry i).1 := by
  induction g generalizing x with
  | nil => exact ⟨rfl,by simp [cuts]⟩
  | part i =>
    rw [walk,Bool.and_eq_true] at ok
    have e : x = entry i := Prod.ext (spot_eq ok.1) (samePast_eq ok.2)
    subst e
    refine ⟨sameState_self _,fun j hj ↦ ?_⟩
    rw [List.mem_singleton.mp hj]
    exact hx
  | node own p top k kids next ih₁ ih₂ =>
    simp only [inside,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hk⟩,down⟩,side⟩ := h
    obtain ⟨y,e,hy,ey⟩ := growAt_eq (C := C) (mode := mode) (top := top) N A hx (Nat.blt_eq.mp hk) fun y ↦
      (bif own then payAt Q mode p y else true) && walk R S C Q mode entry y kids
    rw [walk,e,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨⟨pay,low⟩,rest⟩ := ok
    obtain ⟨a,va⟩ := ih₁ down hy low
    obtain ⟨b,vb⟩ := ih₂ side hx rest
    refine ⟨?_,fun i hi ↦ (List.mem_append.mp hi).elim (va i) (vb i)⟩
    rw [crown,Crown.walk,growWith_eq,← ey,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,a⟩,b⟩
    cases own with
    | false => rfl
    | true =>
      rw [Bool.cond_true] at pay ⊢
      rwa [← payAt_eq A y (Nat.blt_eq.mp hp)]

/-- One part, walked on its own. -/
theorem walk_grove (N : Suffixes label drop size n) (A : Q.Agrees label size R S ch) {g : Plot}
    (h : g.inside size = true) {x : SpotState} (hx : Spot.Valid size x.1)
    (ok : g.walk R S C Q mode entry x = true) :
    (g.grove label).walk R S C ch mode (x.read label) = true :=
  Crown.walk_fill (walk_crown N A h hx ok).1 fun _ _ ↦ rfl

/-- **The premise `walks` from walks over places**: the top once, and every part from its entry state. -/
theorem walk_tree (N : Suffixes label drop size n) (A : Q.Agrees label size R S ch) {top : Plot}
    {part : ℕ → Plot} (up : top.inside size = true) (down : ∀ i ∈ top.cuts, (part i).inside size = true)
    (first : top.walk R S C Q mode entry (none,[]) = true)
    (rest : ∀ i ∈ top.cuts, (part i).walk R S C Q mode entry (entry i) = true) :
    (tree label top part).walk R S C ch mode (none,[]) = true := by
  obtain ⟨a,v⟩ := walk_crown N A up (x := (none,[])) trivial first
  refine Crown.walk_fill a fun i hi ↦ ?_
  rw [crown_parts] at hi
  exact walk_grove N A (down i hi) (v i hi) (rest i hi)

/-- Every forest whose charges are read is a listed label. -/
theorem reads_listed {g : Plot} (h : g.inside size = true) :
    ∀ f ∈ (g.grove label).reads, ∃ i < size, label i = f := by
  induction g with
  | nil => simp [grove,crown,Crown.fill,Grove.reads]
  | part i => simp [grove,crown,Crown.fill,Grove.reads]
  | node own p top k kids next ih₁ ih₂ =>
    simp only [inside,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hk⟩,down⟩,side⟩ := h
    intro f hf
    simp only [grove,crown,Crown.fill,Grove.reads,List.mem_append,List.mem_cons] at hf
    rcases hf with hf|rfl|hf|hf
    · cases own with
      | false => simp at hf
      | true =>
        rw [Bool.cond_true,List.mem_singleton] at hf
        exact ⟨p,Nat.blt_eq.mp hp,hf.symm⟩
    · exact ⟨k,Nat.blt_eq.mp hk,rfl⟩
    · exact ih₁ down f hf
    exact ih₂ side f hf

end Plot

end Domino.Motif.Bind.Rule
