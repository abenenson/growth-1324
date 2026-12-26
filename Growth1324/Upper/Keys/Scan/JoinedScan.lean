import Growth1324.Upper.Keys.Scan.RowWord
import Growth1324.Upper.Keys.Masks.Demand

/-! The key check (`Graph.Binding.check`) and graph row check (`Mask.blocksOK`) from one row lookup.

`Joint` stores, next to each block, the mask of that block. The row word of a block also
holds its mask and one owner rank. For each rank the scan reads its row word once and tests on it

* the row equality of the key check,
* the mask copied into the source word,
* the demand of the graph row check at that row, on the target words that the key check has read,
* whether this rank is the owner.

For a row reached by a key, the non-strict graph check needs no separate row lookup. A successful scan
returns the number of owners it saw. `Growth1324.Upper.Check.Keys.RowCoverage` turns the total into
coverage of all 392348 rows together with a separately checked list of remaining rows. -/
namespace Graph.Binding.KeyPack
open Forest Word22
open Packed (digits digits_lt)
open Tile (Run Good Laid Starts Bare extent depth depth_ok census census_succ census_add)

structure Joint where
  /-- The block and mask of a bare rank, in lane 0. -/
  one : Nat → Nat
  /-- Eight blocks and eight masks. -/
  oct : Nat → Nat
  /-- Row, mask and owner of one block. -/
  row : Nat → Nat

/-- The store that `slim` and `accept_slim` read. No table is stored twice. -/
def Joint.store (J : Joint) : Store :=
  ⟨fun i => field (J.one i) 0,J.oct,fun b => J.row b % 2^176⟩

variable {J : Joint} {lab : Nat → Bool} {p : Mask.Plan} {k t : Key} {a b i l n r s v : Nat}

/-- The one word that holds a key's block, and its lane. -/
def src (J : Joint) (st : Stack) (i : Nat) : Nat :=
  match st with
  | [] => J.one i
  | (_,r)::_ => J.oct (i-r)

def pos : Stack → Nat
  | [] => 0
  | (_,r)::_ => r

theorem tag_src (J : Joint) (st : Stack) (i : Nat) :
    tagAt J.store st i = field (src J st i) (pos st) := by
  rcases st with _ | ⟨⟨y,r⟩,st⟩ <;> rfl

/-- The mask stored next to the block of key `k`. -/
def laneTag (J : Joint) (k : Key) : Nat := tagBits (src J k.saved (rank k)) (pos k.saved)

theorem laneTag_digit (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    laneTag J ⟨l,x,(y,r)::st⟩ = tagBits (J.oct (rank ⟨l,x,(y,0)::st⟩)) r := by
  change tagBits (J.oct (rank ⟨l,x,(y,r)::st⟩ - r)) r = _
  rw [rank_digit l x y st r,Nat.add_sub_cancel]

/-! ### The demand of the graph row check on a window -/

/-- `Ended` bounds the label. `EndOK` already does, so only the flag is left. -/
def demandB (J : Joint) (lab : Nat → Bool) (c : Bool) : Window → Bool
  | .finish l => !c || lab l
  | .fixed t => reserveOK c (laneTag J t) 1
  | .entry t s => reserveOK c (laneTag J t) (hi s)
  | .digit l x y st s => lanesOK c (J.oct (rank ⟨l,x,(y,0)::st⟩)) s

/-- The plan reads the masks out of the row words. -/
structure Linked (p : Mask.Plan) (J : Joint) : Prop where
  use : ∀ b, b < 392348 → p.use b = tagBits (J.row b) 0 % 2^8
  usc : ∀ b, b < 392348 → p.usc b = (tagBits (J.row b) 0 >>> 8) % 2^8
  coarse : ∀ b, b < 392348 → p.coarse b = (tagBits (J.row b) 0).testBit 16

/-- A plan defined as a view of the row words. Its link is definitional. -/
def Joint.plan (J : Joint) (lab : Nat → Bool) : Mask.Plan :=
  ⟨fun b => tagBits (J.row b) 0 % 2^8,fun b => (tagBits (J.row b) 0).testBit 16,
    fun b => (tagBits (J.row b) 0 >>> 8) % 2^8,lab⟩

theorem linked_plan (J : Joint) (lab : Nat → Bool) : Linked (J.plan lab) J :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem required_iff (h : Linked p J) (hb : b < 392348) (hs : s < 8) {c : Bool} :
    Mask.Required p c b s ↔ Allows c (tagBits (J.row b) 0) s := by
  have u := h.use b hb
  have v := h.usc b hb
  have t := h.coarse b hb
  generalize tagBits (J.row b) 0 = m at u v t ⊢
  have lu : m % 2^8 < 256 := Nat.mod_lt _ (by decide)
  have lv : (m >>> 8) % 2^8 < 256 := Nat.mod_lt _ (by decide)
  have bu : (m % 2^8).testBit s = m.testBit s := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hs,Bool.true_and]
  have bv : ((m >>> 8) % 2^8).testBit s = m.testBit (8+s) := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hs,Bool.true_and,Nat.testBit_shiftRight]
  constructor
  · rintro ⟨⟨_,_,_,x⟩,g⟩
    rw [u,bu] at x
    refine ⟨x,fun hc fine => ?_⟩
    have y := (g hc (t.trans fine)).2
    rw [v,bv] at y
    exact y
  · rintro ⟨x,g⟩
    refine ⟨⟨hb,hs,?_,?_⟩,fun hc fine => ⟨?_,?_⟩⟩
    · rw [u]; exact lu
    · rw [u,bu]; exact x
    · rw [v]; exact lv
    · rw [v,bv]; exact g hc (t.symm.trans fine)

/-- Every source word carries the mask that the row word of its block carries. -/
def Copied (J : Joint) : Prop := ∀ i, i < 520198 →
  tagBits (J.row (blk J.store i)) 0 = laneTag J (unrank i)

theorem copied_at (h : Copied J) (ht : Valid t) :
    tagBits (J.row (blk J.store (rank t))) 0 = laneTag J t := by
  have e := h _ (rank_lt ht)
  rw [unrank_rank ht] at e
  exact e

/-- One step: the demand on the code of a destination is the demand on its lane. -/
theorem step_need (h : Linked p J) (cp : Copied J) (small : Small J.store) (ht : Valid t)
    (hs : s < 8) {c : Bool} :
    Mask.need p c (code (tables J.store) (.go t s)) = true ↔ Allows c (laneTag J t) s := by
  have e : Bv (tables J.store) (rank t) = blk J.store (rank t) := rfl
  rw [code,Mask.need_jump hs,e,required_iff h (small _ (rank_lt ht)) hs,copied_at cp ht]

/-- The word tests of `demandB` are exactly the eight slot tests of the graph row check. -/
theorem demand_iff (h : Linked p J) (cp : Copied J) (small : Small J.store) (hk : Valid k)
    (fin : EndOK (window k)) {c : Bool} :
    demandB J p.labc c (window k) = true ↔
      ∀ q : Fin 8, Mask.need p c (code (tables J.store) (stop k q.val)) = true := by
  obtain ⟨hb,step⟩ := window_bound hk
  have dest : (∀ q : Fin 8, Mask.need p c (code (tables J.store) (stop k q.val)) = true) ↔
      ∀ q : Fin 8, Mask.need p c (code (tables J.store) ((window k).atReserve q)) = true := by
    simp only [window_stop]
  rw [dest]
  generalize window k = w at hb step fin ⊢
  cases w with
  | finish l =>
    change (!c || p.labc l) = true ↔ ∀ _ : Fin 8, Mask.need p c (finish l) = true
    simp only [Mask.need_finish]
    have bound : l ≤ 6918 := fin
    cases c with
    | false => exact iff_of_true rfl fun _ => ⟨bound,fun a => absurd a Bool.false_ne_true⟩
    | true => exact ⟨fun a _ => ⟨bound,fun _ => a⟩,fun a => (a 0).2 rfl⟩
  | fixed t =>
    have ht : Valid t := (step 0).1
    change reserveOK c (laneTag J t) 1 = true ↔
      ∀ _ : Fin 8, Mask.need p c (code (tables J.store) (.go t 0)) = true
    rw [reserveOK_iff]
    simp only [step_need h cp small ht (show 0 < 8 by decide)]
    exact ⟨fun a _ => a 0 (one_bit.mpr rfl),fun a s hs => by rw [one_bit.mp hs]; exact a 0⟩
  | entry t s =>
    have ht : Valid t := (step 0).1
    change s < 8 at hb
    change reserveOK c (laneTag J t) (hi s) = true ↔
      ∀ q : Fin 8, Mask.need p c (code (tables J.store) (.go t (min 7 (s+q.val)))) = true
    rw [reserveOK_iff]
    constructor
    · intro a q
      have lt : min 7 (s+q.val) < 8 := by omega
      exact (step_need h cp small ht lt).mpr (a _ ((hi_bit hb).mpr ⟨by omega,lt⟩))
    · intro a u hu
      obtain ⟨le,lt⟩ := (hi_bit hb).mp hu
      have x := a ⟨u-s,by omega⟩
      have e : min 7 (s+(u-s)) = u := by omega
      change Mask.need p c (code (tables J.store) (.go t (min 7 (s+(u-s))))) = true at x
      rw [e] at x
      exact (step_need h cp small ht lt).mp x
  | digit l x y st s =>
    change s < 8 at hb
    change lanesOK c (J.oct (rank ⟨l,x,(y,0)::st⟩)) s = true ↔ ∀ q : Fin 8,
      Mask.need p c (code (tables J.store) (.go ⟨l,x,(y,min 7 (s+q.val))::st⟩ 0)) = true
    have valid (j : Nat) (lt : j < 8) (le : s ≤ j) : Valid ⟨l,x,(y,j)::st⟩ := by
      have g : Valid ⟨l,x,(y,min 7 (s+(j-s)))::st⟩ := (step ⟨j-s,by omega⟩).1
      rw [show min 7 (s+(j-s)) = j by omega] at g
      exact g
    have one (j : Nat) (lt : j < 8) (le : s ≤ j) :
        Mask.need p c (code (tables J.store) (.go ⟨l,x,(y,j)::st⟩ 0)) = true ↔
          Allows c (tagBits (J.oct (rank ⟨l,x,(y,0)::st⟩)) j) 0 := by
      rw [step_need h cp small (valid j lt le) (by decide),laneTag_digit]
    rw [lanesOK_iff hb]
    constructor
    · intro a q
      exact (one _ (by omega) (by omega)).mpr (a _ (by omega) (by omega))
    · intro a j lt le
      have needJ := a ⟨j-s,by omega⟩
      change Mask.need p c
        (code (tables J.store) (.go ⟨l,x,(y,min 7 (s+(j-s)))::st⟩ 0)) = true at needJ
      rw [show min 7 (s+(j-s)) = j by omega] at needJ
      exact (one j lt le).mp needJ

/-! ### The law at one rank -/

structure JoinAt (J : Joint) (lab : Nat → Bool) (i : Nat) : Prop where
  word : WordAt J.store i
  copy : tagBits (J.row (blk J.store i)) 0 = laneTag J (unrank i)
  live : 0 < laneTag J (unrank i) % 2^8
  need : demandB J lab ((laneTag J (unrank i)).testBit 16) (window (unrank i)) = true

/-- Rank `i` is the owner named by the row word of its own block. -/
def ownB (J : Joint) (i : Nat) : Bool := Nat.beq (J.row (blk J.store i) >>> 193) i

/-! ### Counting scans -/

def plus : Option Nat → Option Nat → Option Nat
  | some x, some y => some (x+y)
  | _, _ => none

theorem plus_iff {x y : Option Nat} :
    plus x y = some v ↔ ∃ m n, x = some m ∧ y = some n ∧ v = m+n := by
  cases x with
  | none => exact iff_of_false (by simp [plus]) (by rintro ⟨_,_,h,_⟩; cases h)
  | some x =>
    cases y with
    | none => exact iff_of_false (by simp [plus]) (by rintro ⟨_,_,_,h,_⟩; cases h)
    | some y =>
      rw [plus,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨x,y,rfl,rfl,rfl⟩
      · rintro ⟨_,_,h,g,rfl⟩
        cases h
        cases g
        rfl

def gather (f : Nat → Option Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => plus (gather f n) (f n)

theorem gather_iff {f : Nat → Option Nat} {P : Nat → Prop} {g : Nat → Nat}
    (h : ∀ i, i < n → ∀ v, f i = some v ↔ P i ∧ v = g i) :
    ∀ v, gather f n = some v ↔ (∀ i, i < n → P i) ∧ v = total g n := by
  induction n with
  | zero =>
    intro v
    rw [gather,Option.some.injEq]
    exact ⟨fun e => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),e.symm⟩,fun e => e.2.symm⟩
  | succ n ih =>
    intro v
    have left := ih fun i hi => h i (by omega)
    have last := h n (Nat.lt_succ_self n)
    have sum : total g (n+1) = total g n + g n := rfl
    rw [gather,plus_iff,sum]
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨a,rfl⟩ := (left x).mp hx
      obtain ⟨b,rfl⟩ := (last y).mp hy
      refine ⟨fun i hi => ?_,rfl⟩
      by_cases e : i = n
      · exact e.symm ▸ b
      · exact a i (by omega)
    · rintro ⟨a,rfl⟩
      exact ⟨_,_,(left _).mpr ⟨fun i hi => a i (by omega),rfl⟩,
        (last _).mpr ⟨a n (Nat.lt_succ_self n),rfl⟩,rfl⟩

/-- A balanced sum. Its depth is the fuel, not the number of keys. -/
def sumRange (f : Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, a, n => if n = 0 then some 0 else if n = 1 then f a else none
  | d+1, a, n => plus (sumRange f d a (n/2)) (sumRange f d (a+n/2) (n-n/2))

theorem total_split (g : Nat → Nat) (m n : Nat) :
    total g (m+n) = total g m + total (fun i => g (m+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : total g (m+(n+1)) = total g (m+n) + g (m+n) := rfl
    have r : total (fun i => g (m+i)) (n+1) = total (fun i => g (m+i)) n + g (m+n) := rfl
    rw [e,r,ih,Nat.add_assoc]

theorem sumRange_iff {f : Nat → Option Nat} {P : Nat → Prop} {g : Nat → Nat} {d : Nat}
    (h : ∀ i, a ≤ i → i < a+n → ∀ v, f i = some v ↔ P i ∧ v = g i) :
    ∀ v, sumRange f d a n = some v ↔
      n ≤ 2^d ∧ (∀ i, a ≤ i → i < a+n → P i) ∧ v = total (fun i => g (a+i)) n := by
  induction d generalizing a n with
  | zero =>
    intro v
    rw [sumRange]
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left rfl,Option.some.injEq]
      exact ⟨fun e => ⟨by decide,fun _ _ _ => by omega,e.symm⟩,fun e => e.2.2.symm⟩
    · rw [ite_eq_right h0]
      by_cases h1 : n = 1
      · subst h1
        have t : total (fun i => g (a+i)) 1 = g a := by
          change 0 + g (a+0) = g a
          rw [Nat.zero_add,Nat.add_zero]
        rw [ite_eq_left rfl,h a (Nat.le_refl _) (Nat.lt_succ_self _),t]
        constructor
        · rintro ⟨x,e⟩
          exact ⟨by decide,fun i l u => (show a = i by omega) ▸ x,e⟩
        · rintro ⟨_,x,e⟩
          exact ⟨x a (Nat.le_refl _) (Nat.lt_succ_self _),e⟩
      · rw [ite_eq_right h1]
        refine iff_of_false (fun e => by cases e) ?_
        rintro ⟨le,_⟩
        rw [Nat.pow_zero] at le
        omega
  | succ d ih =>
    intro v
    have left := ih (a := a) (n := n/2) fun i l u => h i l (by omega)
    have right := ih (a := a+n/2) (n := n-n/2) fun i l u => h i (by omega) (by omega)
    have sum : total (fun i => g (a+i)) n = total (fun i => g (a+i)) (n/2) +
        total (fun i => g (a+n/2+i)) (n-n/2) := by
      have e := total_split (fun i => g (a+i)) (n/2) (n-n/2)
      rw [show n/2+(n-n/2) = n by omega] at e
      simp only [← Nat.add_assoc] at e
      exact e
    have pow : 2^(d+1) = 2*2^d := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [sumRange,plus_iff,sum]
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨la,pa,rfl⟩ := (left x).mp hx
      obtain ⟨lb,pb,rfl⟩ := (right y).mp hy
      refine ⟨by omega,fun i l u => ?_,rfl⟩
      by_cases e : i < a+n/2
      · exact pa i l e
      · exact pb i (by omega) (by omega)
    · rintro ⟨le,all,rfl⟩
      exact ⟨_,_,(left _).mpr ⟨by omega,fun i l u => all i l (by omega),rfl⟩,
        (right _).mpr ⟨by omega,fun i l u => all i (by omega) (by omega),rfl⟩,rfl⟩

/-! ### Executable tests

A test sees the tier bit of the source mask and the low 176 bits of the row word. -/

variable (D : Nat → Key) (R : Key → Nat)

abbrev Test := Bool → Nat → Bool

/-- The only row lookup. `w` is reduced once, then all four facts are read from it. -/
def lane (J : Joint) (i b m : Nat) (f : Test) : Option Nat :=
  strict (J.row b) fun w =>
    if (Nat.blt b 392348 && (Nat.beq (tagBits w 0) m && (Nat.blt 0 (m % 2^8) &&
        f (m.testBit 16) (w % 2^176)))) = true
    then some (if Nat.beq (w >>> 193) i = true then 1 else 0) else none

/-- What a test must decide for key `k`. -/
def goal (J : Joint) (lab : Nat → Bool) (k : Key) : Test := fun c x =>
  Nat.beq x (tgt J.store (window k)) && demandB J lab c (window k)

/-- The four shapes, as in `lanes`. Each target word is read once per octet, or once per
lane in the last shape, and gives both the expected blocks and their masks. -/
def lanesJ (J : Joint) (start l : Nat) (y : Forest) (st : Stack) (x : Forest)
    (K : (Nat → Test) → Option Nat) : Option Nat :=
  match x with
  | .z => none
  | .n .z .z => strict (src J st (start + R ⟨l,y,st⟩)) fun h =>
      strict (field h (pos st)) fun b => strict (tagBits h (pos st)) fun m =>
        K fun r c w => Nat.beq w ((6919+8*b)*ones + ramp r) && reserveOK c m (hi r)
  | .n .z (.n u v) => strict (J.oct (start + R ⟨l,.n u v,(y,0)::st⟩)) fun h =>
      K fun r c w => Nat.beq w ((6919+8*field h r)*ones + ramp 0) &&
        reserveOK c (tagBits h r) (hi 0)
  | .n (.n u v) .z => strict (J.oct (start + R ⟨l,.n u v,(y,0)::st⟩)) fun h =>
      K fun r c w => Nat.beq w (6919*ones + 8*slide r h) && lanesOK c h r
  | .n (.n u v) (.n e f) =>
      strict (start + R ⟨l,.n u v,(.n e f,0)::(y,0)::st⟩) fun T =>
        strict (8*catalan (vertices (.n u v))) fun h =>
          K fun r c w => strict (J.oct (T+h*r)) fun g =>
            Nat.beq w (6919*ones + 8*slide 0 g) && lanesOK c g 0

/-- One decode, one source word and eight row words. -/
def octetJ (J : Joint) (a : Nat) : Option Nat :=
  match D a with
  | ⟨l,x,(y,0)::st⟩ =>
    strict (a - R ⟨l,x,(y,0)::st⟩) fun start => strict (J.oct a) fun g =>
      lanesJ R J start l y st x fun f =>
        gather (fun r => strict (field g r) fun b => lane J (a+r) b (tagBits g r) (f r)) 8
  | _ => none

/-- The demand of a bare key. Its window reads at most one word. -/
def bareTest (J : Joint) (lab : Nat → Bool) (i start : Nat) : Window → Test
  | .finish _ => fun c w => strict (unrank i).label fun l =>
      Nat.ble l 6918 && (Nat.beq w ((6918-l)*ones) && (!c || lab l))
  | .fixed t => fun c w => strict (src J t.saved (start + R t)) fun h =>
      Nat.beq w ((6919+8*field h (pos t.saved))*ones) &&
        reserveOK c (tagBits h (pos t.saved)) 1
  | .entry t s => fun c w => strict (src J t.saved (start + R t)) fun h =>
      Nat.beq w ((6919+8*field h (pos t.saved))*ones + ramp s) &&
        reserveOK c (tagBits h (pos t.saved)) (hi s)
  | .digit l x y st s => fun c w => strict (J.oct (start + R ⟨l,x,(y,0)::st⟩)) fun h =>
      Nat.beq w (6919*ones + 8*slide s h) && lanesOK c h s

def singleJ (J : Joint) (lab : Nat → Bool) (i : Nat) : Option Nat :=
  let k := D i
  strict (i - R k) fun start => strict (src J k.saved i) fun h =>
    lane J i (field h (pos k.saved)) (tagBits h (pos k.saved))
      (bareTest R J lab i start (window k))

/-! ### Correctness of one lane -/

/-- Stated for any test that decides the word of the key check, the end bound and the demand. -/
theorem lane_iff {f : Test} (_hi : i < 520198) {m : Nat}
    (hb : b = blk J.store i) (hm : m = laneTag J (unrank i))
    (hf : ∀ c x, f c x = true ↔ EndOK (window (unrank i)) ∧
      x = tgt J.store (window (unrank i)) ∧ demandB J lab c (window (unrank i)) = true) :
    ∀ v, lane J i b m f = some v ↔ JoinAt J lab i ∧ v = if ownB J i = true then 1 else 0 := by
  intro v
  subst hb
  subst hm
  have row : J.store.row (blk J.store i) = J.row (blk J.store i) % 2^176 := rfl
  rw [lane,strict_eq,show ownB J i = Nat.beq (J.row (blk J.store i) >>> 193) i from rfl]
  generalize (if Nat.beq (J.row (blk J.store i) >>> 193) i = true then 1 else 0 : Nat) = q
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,hf] at h
    obtain ⟨lt,cp,lv,fin,eq,dm⟩ := h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨⟨⟨lt,fin,row.trans eq⟩,cp,lv,dm⟩,e.symm⟩,fun e => e.2.symm⟩
  next h =>
    refine iff_of_false (fun e => by cases e) ?_
    rintro ⟨⟨⟨lt,fin,eq⟩,cp,lv,dm⟩,_⟩
    apply h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,hf]
    exact ⟨lt,cp,lv,fin,row.symm.trans eq,dm⟩

/-- Each shape hands its continuation the goal test of every lane. -/
theorem lanesJ_eq (L : Nat) (y : Forest) (st : Stack) {x : Forest} (hx : x ≠ .z)
    (K : (Nat → Test) → Option Nat) :
    lanesJ within J (offset L) (kind L) y st x K =
      K fun r => goal J lab ⟨L,x,(y,r)::st⟩ := by
  have at' (tl : Stack) (i : Nat) : field (src J tl i) (pos tl) = tagAt J.store tl i :=
    (tag_src J tl i).symm
  cases x with
  | z => exact absurd rfl hx
  | n u v =>
    cases u with
    | z =>
      cases v with
      | z =>
        simp only [lanesJ,strict_eq,within_kind]
        refine congrArg K (funext fun r => funext fun c => funext fun w => ?_)
        change (Nat.beq w ((6919+8*field (src J st (rank ⟨L,y,st⟩)) (pos st))*ones + ramp r) &&
          reserveOK c (tagBits (src J st (rank ⟨L,y,st⟩)) (pos st)) (hi r)) = _
        rw [at']
        rfl
      | n e f =>
        simp only [lanesJ,strict_eq,within_kind]
        refine congrArg K (funext fun r => funext fun c => funext fun w => ?_)
        change (Nat.beq w ((6919+8*field (J.oct (rank ⟨L,.n e f,(y,0)::st⟩)) r)*ones + ramp 0) &&
          reserveOK c (tagBits (J.oct (rank ⟨L,.n e f,(y,0)::st⟩)) r) (hi 0)) =
          (Nat.beq w ((6919+8*tagAt J.store ((y,r)::st) (rank ⟨L,.n e f,(y,r)::st⟩))*ones +
            ramp 0) && reserveOK c (laneTag J ⟨L,.n e f,(y,r)::st⟩) (hi 0))
        rw [tagAt_digit,laneTag_digit]
        rfl
    | n a b =>
      cases v with
      | z =>
        simp only [lanesJ,strict_eq,within_kind]
        rfl
      | n e f =>
        simp only [lanesJ,strict_eq,within_kind]
        refine congrArg K (funext fun r => funext fun c => funext fun w => ?_)
        change (Nat.beq w (6919*ones + 8*slide 0 (J.oct (rank ⟨L,.n a b,(.n e f,0)::(y,0)::st⟩ +
            8*catalan (vertices (.n a b))*r))) && lanesOK c (J.oct
              (rank ⟨L,.n a b,(.n e f,0)::(y,0)::st⟩ + 8*catalan (vertices (.n a b))*r)) 0) = _
        rw [← stride]
        rfl

/-- One octet: its head, the law at its eight ranks, and the number of owners. -/
theorem octetJ_iff (ha : a < 520198) : ∀ v, octetJ operands within J a = some v ↔
    (Head a ∧ ∀ r, r < 8 → JoinAt J lab (a+r)) ∧ v = census (ownB J) a 8 := by
  intro v
  obtain ⟨hk,eq⟩ := rank_unrank ha
  obtain ⟨k,e⟩ : ∃ k, unrank a = k := ⟨_,rfl⟩
  rw [e] at hk eq
  rw [octetJ,shape_unrank,e,Head,e]
  rcases k with ⟨L,x,st⟩
  cases st with
  | nil => simp [shape]
  | cons fr st =>
    obtain ⟨y,s⟩ := fr
    cases s with
    | succ s => simp [shape]
    | zero =>
      have hx : x ≠ .z := proper_active hk.1
      have start : a - within ⟨kind L,x,(y,0)::st⟩ = offset L := by
        have h := eq
        change offset L + within ⟨L,x,(y,0)::st⟩ = a at h
        rw [within_kind]
        omega
      have key (r : Nat) (hr : r < 8) :
          Valid ⟨L,x,(y,r)::st⟩ ∧ unrank (a+r) = ⟨L,x,(y,r)::st⟩ := by
        have v : Valid ⟨L,x,(y,r)::st⟩ := (vary_digit hk ⟨r,hr⟩).1
        have u := unrank_rank v
        rw [rank_digit,eq] at u
        exact ⟨v,u⟩
      have small (r : Nat) (hr : r < 8) : a+r < 520198 := by
        have lt := rank_lt (key r hr).1
        rw [rank_digit,eq] at lt
        exact lt
      have block (r : Nat) (hr : r < 8) : field (J.oct a) r = blk J.store (a+r) := by
        rw [blk,shape_unrank,(key r hr).2]
        change _ = field (J.oct (a+r-r)) r
        rw [Nat.add_sub_cancel]
      have mask (r : Nat) (hr : r < 8) : tagBits (J.oct a) r = laneTag J (unrank (a+r)) := by
        rw [(key r hr).2,laneTag_digit,eq]
      have each (r : Nat) (hr : r < 8) (v : Nat) :
          lane J (a+r) (field (J.oct a) r) (tagBits (J.oct a) r)
              (goal J lab ⟨L,x,(y,r)::st⟩) = some v ↔
            JoinAt J lab (a+r) ∧ v = if ownB J (a+r) = true then 1 else 0 := by
        refine lane_iff (small r hr) (block r hr) (mask r hr) (fun c w => ?_) v
        rw [(key r hr).2,goal,Bool.and_eq_true,Nat.beq_eq]
        exact (and_iff_right (end_frame hx L r y st)).symm
      change (strict (a - within ⟨kind L,x,(y,0)::st⟩) fun start => strict (J.oct a) fun g =>
        lanesJ within J start (kind L) y st x fun f => gather (fun r =>
          strict (field g r) fun b => lane J (a+r) b (tagBits g r) (f r)) 8) = some v ↔ _
      simp only [strict_eq,start]
      rw [lanesJ_eq (lab := lab) L y st hx,gather_iff each v]
      have head : ∃ l x' y' st', (⟨L,x,(y,0)::st⟩ : Key) = ⟨l,x',(y',0)::st'⟩ :=
        ⟨L,x,y,st,rfl⟩
      rw [and_iff_right head]
      exact Iff.rfl

/-- One bare rank, or any other rank read on its own. -/
theorem singleJ_iff (hi : i < 520198) : ∀ v, singleJ operands within J lab i = some v ↔
    JoinAt J lab i ∧ v = if ownB J i = true then 1 else 0 := by
  intro v
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have start : i - within (shape (unrank i)) = offset (unrank i).label := by
    rw [shape_within]
    change offset (unrank i).label + within (unrank i) = i at eq
    omega
  have block : field (src J (shape (unrank i)).saved i) (pos (shape (unrank i)).saved) =
      blk J.store i := by rw [← tag_src,blk,shape_unrank]
  have mask : tagBits (src J (shape (unrank i)).saved i) (pos (shape (unrank i)).saved) =
      laneTag J (unrank i) := by
    rw [laneTag,eq]
    rfl
  rw [singleJ]
  simp only [strict_eq,shape_unrank,start]
  refine lane_iff hi block mask (fun c w => ?_) v
  exact bareTest_iff hk rfl c w
where
  /-- `fast_key` for the joined words. -/
  bareTest_iff {k : Key} (h : Valid k) (e : unrank i = k) (c : Bool) (w : Nat) :
      bareTest within J lab i (offset k.label) (window (shape k)) c w = true ↔
        EndOK (window k) ∧ w = tgt J.store (window k) ∧
          demandB J lab c (window k) = true := by
    have at' (tl : Stack) (i : Nat) : field (src J tl i) (pos tl) = tagAt J.store tl i :=
      (tag_src J tl i).symm
    rcases k with ⟨l,f,st⟩
    cases f with
    | z => exact absurd rfl (proper_active h.1)
    | n x y =>
      cases y with
      | n a b =>
        cases x <;> simp [shape,window,bareTest,tgt,demandB,laneTag,strict_eq,within_kind,
          rank,EndOK,at',Joint.store]
      | z =>
        cases st with
        | nil =>
          cases x <;> simp [shape,window,bareTest,tgt,demandB,laneTag,strict_eq,within_kind,
            rank,EndOK,at',Joint.store,e]
        | cons fr st =>
          obtain ⟨y,s⟩ := fr
          cases x <;> simp [shape,window,bareTest,tgt,demandB,laneTag,strict_eq,within_kind,
            rank,EndOK,at',Joint.store]

/-! ### Runs and plans -/

def runJ (J : Joint) (lab : Nat → Bool) (a : Nat) (r : Run) : Option Nat :=
  plus (sumRange (fun i => strict i (singleJ D R J lab)) (depth r.ones) a r.ones)
    (sumRange (fun j => strict (a+r.ones+8*j) (octetJ D R J)) (depth r.octs) 0 r.octs)

def planJ (J : Joint) (lab : Nat → Bool) : Nat → List Run → Option Nat
  | _, [] => some 0
  | a, r::rs => plus (runJ D R J lab a r) (planJ J lab (a+r.len) rs)

theorem census_eq (f : Nat → Bool) (a n : Nat) :
    census f a n = total (fun i => if f (a+i) = true then 1 else 0) n := rfl

theorem census_octets (f : Nat → Bool) (a n : Nat) :
    total (fun j => census f (a+8*j) 8) n = census f a (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : total (fun j => census f (a+8*j) 8) (n+1) =
        total (fun j => census f (a+8*j) 8) n + census f (a+8*n) 8 := rfl
    rw [e,ih,Nat.mul_succ,census_add]

/-- A run passes exactly when its octets start at reserve zero and every rank obeys the
joined law. The value is the number of owners in the run. -/
theorem runJ_iff {r : Run} (le : a + r.len ≤ 520198) :
    ∀ v, runJ operands within J lab a r = some v ↔
      ((∀ j, j < r.octs → Head (a+r.ones+8*j)) ∧
        ∀ i, a ≤ i → i < a+r.len → JoinAt J lab i) ∧ v = census (ownB J) a r.len := by
  intro v
  have len : r.len = r.ones + 8*r.octs := rfl
  have one := sumRange_iff (d := depth r.ones) (a := a) (n := r.ones)
    (f := fun i => strict i (singleJ operands within J lab)) (P := JoinAt J lab)
    (g := fun i => if ownB J i = true then 1 else 0) fun i _ u v => by
      rw [strict_eq]
      exact singleJ_iff (by omega) v
  have eight := sumRange_iff (d := depth r.octs) (a := 0) (n := r.octs)
    (f := fun j => strict (a+r.ones+8*j) (octetJ operands within J))
    (P := fun j => Head (a+r.ones+8*j) ∧ ∀ q, q < 8 → JoinAt J lab (a+r.ones+8*j+q))
    (g := fun j => census (ownB J) (a+r.ones+8*j) 8) fun j _ u v => by
      rw [strict_eq]
      exact octetJ_iff (by omega) v
  have sum : census (ownB J) a r.len =
      total (fun i => if ownB J (a+i) = true then 1 else 0) r.ones +
        total (fun j => census (ownB J) (a+r.ones+8*(0+j)) 8) r.octs := by
    simp only [Nat.zero_add]
    rw [census_octets,len,census_add,census_eq]
  rw [runJ,plus_iff,sum]
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨_,p,rfl⟩ := (one x).mp hx
    obtain ⟨_,q,rfl⟩ := (eight y).mp hy
    refine ⟨⟨fun j hj => (q j (Nat.zero_le _) (by omega)).1,fun i l u => ?_⟩,rfl⟩
    by_cases c : i < a+r.ones
    · exact p i l c
    · have t := (q ((i-(a+r.ones))/8) (Nat.zero_le _) (by omega)).2
        ((i-(a+r.ones))%8) (by omega)
      rw [show a+r.ones+8*((i-(a+r.ones))/8)+(i-(a+r.ones))%8 = i by omega] at t
      exact t
  · rintro ⟨⟨hh,all⟩,rfl⟩
    exact ⟨_,_,(one _).mpr ⟨depth_ok _,fun i l u => all i l (by omega),rfl⟩,
      (eight _).mpr ⟨depth_ok _,fun j _ u => ⟨hh j (by omega),
        fun q hq => all _ (by omega) (by omega)⟩,rfl⟩,rfl⟩
/-- Within the rank range, success means aligned octets and `JoinAt` at each rank, with the result equal to the owner count. -/
theorem planJ_iff {ps : List Run} (le : a + extent ps ≤ 520198) :
    ∀ v, planJ operands within J lab a ps = some v ↔
      (Starts a ps ∧ ∀ i, a ≤ i → i < a+extent ps → JoinAt J lab i) ∧
        v = census (ownB J) a (extent ps) := by
  induction ps generalizing a with
  | nil =>
    intro v
    rw [planJ,Option.some.injEq]
    refine ⟨fun e => ⟨⟨True.intro,fun i l u => ?_⟩,e.symm⟩,fun e => e.2.symm⟩
    change i < a+0 at u
    omega
  | cons r rs ih =>
    intro v
    rw [extent] at le ⊢
    have first := runJ_iff (J := J) (lab := lab) (a := a) (r := r) (by omega)
    have rest := ih (a := a+r.len) (by omega)
    rw [planJ,plus_iff,Starts,census_add]
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨⟨hh,p⟩,rfl⟩ := (first x).mp hx
      obtain ⟨⟨st,q⟩,rfl⟩ := (rest y).mp hy
      refine ⟨⟨⟨hh,st⟩,fun i l u => ?_⟩,rfl⟩
      by_cases c : i < a+r.len
      · exact p i l c
      · exact q i (by omega) (by omega)
    · rintro ⟨⟨⟨hh,st⟩,all⟩,rfl⟩
      exact ⟨_,_,(first _).mpr ⟨⟨hh,fun i l u => all i l (by omega)⟩,rfl⟩,
        (rest _).mpr ⟨⟨st,fun i l u => all i (by omega) (by omega)⟩,rfl⟩,rfl⟩

end Graph.Binding.KeyPack
