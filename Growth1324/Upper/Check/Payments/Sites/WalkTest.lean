import Growth1324.Upper.Check.Payments.Sites.WalkStates
import Growth1324.Upper.Check.Production.Premises.Presence
import Growth1324.Upper.Codec.Routing

/-! The walk test of a site on stored bytes, for any tables.

`Raw` holds three banks of checked bytes: the rank of each state number, the record of each rank,
and the walks. `siteOK` reads the letters of a site, computes the number and the closing site of
each of the eleven states, and looks the weight up as the packet does, from the number to the rank
to entry 0 of the record. The stored walk is only compared, so no weight comes from it. Every
record is asked for by name before it is used. `walk_ok` gives the unchanged `walkOK` of the
packet, and `walk_here` the unchanged test of presence. -/

namespace PaySites
open Contour SiteIndex
open P9Leaf (force each field)
open Decode (force_eq)
open PayTab (Tab)

noncomputable section

/-! ### Two small index tables -/

/-- `left a h` at field `10*a+h` of 16 bits, for `a + h ≤ 9`. -/
def leftT : ℕ := 0x12fe0000000000000000000000000000000012fe059600000000000000000000000000000d68059601ad00000000000000000000000007d203e901ad00840000000000000000000003e9023c01290084002a000000000000000001ad011300a5005a002a000e000000000000009a006e004b0030001c000e000500000000002c0023001b0014000e00090005000200000009000800070006000500040003000200010000
/-- `rise a a h` at the same place. -/
def riseT : ℕ := 0x419200000000000000000000000000000000419212f500000000000000000000000000002e9412f5058e0000000000000000000000001b960d5f058e01a6000000000000000000000e2e07c903e101a6007e0000000000000000065c03e002340122007e0025000000000000027301a4010b009e00540025000a0000000000c6009100660044002a0017000a00020000002c0023001b0014000e00090005000200000000000000000000000000000000000000000000

def leftAt (a h : ℕ) : ℕ := field 16 leftT (Nat.add (Nat.mul 10 a) h)
def climb (t a h : ℕ) : ℕ :=
  Nat.sub (field 16 riseT (Nat.add (Nat.mul 10 a) h))
    (field 16 riseT (Nat.add (Nat.mul 10 (Nat.sub a t)) (Nat.add h t)))

theorem left_at {a h : ℕ} (b : a+h ≤ 9) : leftAt a h = left a h := by
  have all : ∀ a h : Fin 10, a.val+h.val ≤ 9 → leftAt a.val h.val = left a.val h.val := by
    decide +kernel
  exact all ⟨a,by omega⟩ ⟨h,by omega⟩ b

theorem climb_rise {t a h : ℕ} (b : a+h ≤ 9) (c : t ≤ a) : climb t a h = rise t a h := by
  have all : ∀ t a h : Fin 10, a.val+h.val ≤ 9 → t.val ≤ a.val →
      climb t.val a.val h.val = rise t.val a.val h.val := by decide +kernel
  exact all ⟨t,by omega⟩ ⟨a,by omega⟩ ⟨h,by omega⟩ b c

/-! ### Letters, frames and states, with every number reduced once -/

def lettersK (f : ℕ) : ℕ → ℕ → ℕ → (Word → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (Word → Bool) → Bool) (fun _ _ _ K => K [])
    (fun _ go a h i K => cond (Nat.beq i 0) (K []) (and (Nat.ble (Nat.add a h) 9)
      (force (leftAt a h) fun k => cond (Nat.ble i k)
        (force (Nat.pred h) fun h => force (Nat.pred i) fun i => go a h i fun w => K (false::w))
        (force (Nat.pred a) fun a => force (Nat.succ h) fun h => force (Nat.sub i k) fun i =>
          go a h i fun w => K (true::w))))) f

theorem letters_sound {f a h i : ℕ} {K : Word → Bool} (ok : lettersK f a h i K = true) :
    K (readIndex f a h i) = true := by
  induction f generalizing a h i K with
  | zero => exact ok
  | succ f ih =>
    change cond (Nat.beq i 0) (K []) (and (Nat.ble (a+h) 9)
      (force (leftAt a h) fun k => cond (Nat.ble i k)
        (force (h-1) fun h => force (i-1) fun i => lettersK f a h i fun w => K (false::w))
        (force (a-1) fun a => force (h+1) fun h => force (i-k) fun i =>
          lettersK f a h i fun w => K (true::w)))) = true at ok
    simp only [force_eq] at ok
    rw [readIndex]
    by_cases z : i = 0
    · rw [ite_eq_left z]
      rw [z] at ok
      exact ok
    · rw [ite_eq_right z]
      have nz : Nat.beq i 0 = false := Bool.eq_false_iff.mpr fun c => z (Nat.eq_of_beq_eq_true c)
      rw [nz,Bool.cond_false,Bool.and_eq_true] at ok
      obtain ⟨b,ok⟩ := ok
      rw [left_at (Nat.le_of_ble_eq_true b)] at ok
      dsimp only
      by_cases c : i ≤ left a h
      · rw [Nat.ble_eq_true_of_le c,Bool.cond_true] at ok
        rw [ite_eq_left c]
        exact ih ok
      · have n : Nat.ble i (left a h) = false :=
          Bool.eq_false_iff.mpr fun d => c (Nat.le_of_ble_eq_true d)
        rw [n,Bool.cond_false] at ok
        rw [ite_eq_right c]
        exact ih ok

def collectK (w : Word) : (ℕ → List Word → Bool) → Bool :=
  List.rec (motive := fun _ => (ℕ → List Word → Bool) → Bool) (fun K => K 0 [])
    (fun b w go K => go fun d xs => cond b
      (cond (Nat.beq d 0) (K 0 (w::xs)) (force (Nat.pred d) fun d => K d xs))
      (force (Nat.succ d) fun d => K d xs)) w

theorem collect_eq (w : Word) (K : ℕ → List Word → Bool) :
    collectK w K = K (collect w).1 (collect w).2 := by
  induction w generalizing K with
  | nil => rfl
  | cons b w ih =>
    change collectK w (fun d xs => cond b
      (cond (Nat.beq d 0) (K 0 (w::xs)) (force (d-1) fun d => K d xs))
      (force (d+1) fun d => K d xs)) = _
    rw [ih,collect]
    simp only [force_eq]
    generalize collect w = c
    obtain ⟨d,xs⟩ := c
    cases b
    · rfl
    · cases d <;> rfl

def framesK (w : Word) (K : List Word → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (K [])
    (fun b w _ => collectK (b::w) fun _ xs => K ((b::w)::xs)) w

theorem frames_eq (w : Word) (K : List Word → Bool) : framesK w K = K (frames w) := by
  cases w with
  | nil => rfl
  | cons b w => exact collect_eq (b::w) fun _ xs => K ((b::w)::xs)

def runK (K : ℕ → ℕ → ℕ → ℕ → Bool) (w : Word) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) K
    (fun b _ go x a h n => cond b
      (and (Nat.ble (Nat.add a h) 9) (force (Nat.succ (Nat.mul 2 x)) fun x =>
        force (Nat.add n (leftAt a h)) fun n => force (Nat.pred a) fun a =>
          force (Nat.succ h) fun h => go x a h n))
      (force (Nat.mul 2 x) fun x => force (Nat.succ n) fun n => force (Nat.pred h) fun h =>
        go x a h n)) w

theorem run_sound {K : ℕ → ℕ → ℕ → ℕ → Bool} {w : Word} {x a h n : ℕ}
    (ok : runK K w x a h n = true) :
    K (w.foldl (fun x b => 2*x + b.toNat) x) (run w a h n).1 (run w a h n).2.1
      (run w a h n).2.2 = true := by
  induction w generalizing x a h n with
  | nil => exact ok
  | cons b w ih =>
    cases b
    · change force (2*x) (fun x => force (n+1) fun n => force (h-1) fun h =>
        runK K w x a h n) = true at ok
      simp only [force_eq] at ok
      exact ih ok
    · change and (Nat.ble (a+h) 9) (force (2*x+1) fun x => force (n+leftAt a h) fun n =>
        force (a-1) fun a => force (h+1) fun h => runK K w x a h n) = true at ok
      simp only [force_eq] at ok
      rw [Bool.and_eq_true] at ok
      rw [left_at (Nat.le_of_ble_eq_true ok.1)] at ok
      exact ih ok.2

def encK (F : List Word) : (Frames → Bool) → Bool :=
  List.rec (motive := fun _ => (Frames → Bool) → Bool) (fun K => K .nil)
    (fun f _ go K => runK (fun x a h n => go fun r => K (.cons x a h n r)) f 3 9 0 0) F

theorem enc_sound {F : List Word} {K : Frames → Bool} (ok : encK F K = true) :
    K (enc F) = true := by
  induction F generalizing K with
  | nil => exact ok
  | cons f F ih => exact ih (run_sound ok)

def pickK (t : ℕ) (K : ℕ → ℕ → Bool) (R : Frames) : Bool :=
  Frames.rec (motive := fun _ => Bool)
    (K (Nat.pred (Nat.pow 2 (Nat.succ t)))
      (cond (Nat.ble t 1) 0 (Nat.succ (climb (Nat.pred t) 9 0))))
    (fun x a h n r go => cond (Nat.ble t a) (and (Nat.ble (Nat.add a h) 9)
      (K (Nat.pred (Nat.mul (Nat.pow 2 t) (Nat.succ x)))
        (cond (and (Nat.beq t 0) r.none) 0 (Nat.succ (Nat.add n (climb t a h)))))) go) R

theorem pick_sound {t : ℕ} (h : t ≤ 10) {K : ℕ → ℕ → Bool} {R : Frames}
    (ok : pickK t K R = true) : pick t K R = true := by
  induction R with
  | nil =>
    change K (2^(t+1)-1) (cond (Nat.ble t 1) 0 (climb (t-1) 9 0 + 1)) = true at ok
    rw [climb_rise (by decide) (by omega)] at ok
    rw [pick]
    by_cases c : t ≤ 1
    · rw [ite_eq_left c]
      rwa [Nat.ble_eq_true_of_le c] at ok
    · rw [ite_eq_right c]
      have n : Nat.ble t 1 = false := Bool.eq_false_iff.mpr fun d => c (Nat.le_of_ble_eq_true d)
      rwa [n] at ok
  | cons x a h n r ih =>
    change cond (Nat.ble t a) (and (Nat.ble (a+h) 9) (K (2^t*(x+1)-1)
      (cond (and (Nat.beq t 0) r.none) 0 (n + climb t a h + 1)))) (pickK t K r) = true at ok
    rw [pick]
    by_cases c : t ≤ a
    · rw [ite_eq_left c]
      rw [Nat.ble_eq_true_of_le c,Bool.cond_true,Bool.and_eq_true] at ok
      obtain ⟨b,ok⟩ := ok
      rw [climb_rise (Nat.le_of_ble_eq_true b) c] at ok
      by_cases z : t = 0 ∧ r.none = true
      · rw [ite_eq_left z]
        rw [z.2,z.1] at ok
        rw [z.1]
        exact ok
      · rw [ite_eq_right z]
        have f : and (Nat.beq t 0) r.none = false := Bool.eq_false_iff.mpr fun d => by
          rw [Bool.and_eq_true] at d
          exact z ⟨Nat.eq_of_beq_eq_true d.1,d.2⟩
        rwa [f] at ok
    · have f : Nat.ble t a = false := Bool.eq_false_iff.mpr fun d => c (Nat.le_of_ble_eq_true d)
      rw [f,Bool.cond_false] at ok
      rw [ite_eq_right c]
      exact ih ok

/-! ### Stored bytes -/

/-- Three banks. A missing chunk is 0. -/
structure Raw where
  /-- By state number in chunks of 1024: the rank plus one, 16 bits. -/
  ranks : Route.Bank
  /-- By rank in chunks of 128: eleven fields of 64 bits. -/
  nodes : Route.Bank
  /-- By site in chunks of 128: eleven pairs of site and weight, 32 bits each. -/
  walks : Route.Bank

variable (B : Raw)

def rankAt (x : ℕ) : ℕ := field 16 (B.ranks.get 0 (Nat.div x 1024)) (Nat.mod x 1024)
def nodeAt (r : ℕ) : ℕ := field 704 (B.nodes.get 0 (Nat.div r 128)) (Nat.mod r 128)
def walkRec (i : ℕ) : ℕ := field 704 (B.walks.get 0 (Nat.div i 128)) (Nat.mod i 128)

/-- The record of rank `r` is stored, its weight is in range, and `v` is that weight. -/
def weighs (r v : ℕ) : Bool :=
  and (Nat.blt r 23714) (force (nodeAt B r) fun w => and (Nat.ble 1 w)
    (force (field 64 w 0) fun q => and (Nat.blt q 805306368) (Nat.beq v q)))

/-- Cell `t` stores closing site `c` followed by the weight looked up for state number `x`. -/
def cell (w t x c : ℕ) : Bool :=
  and (Nat.beq (field 32 w (Nat.mul 2 t)) c) (force x fun x => and (Nat.blt x 1048576)
    (force (rankAt B x) fun v => and (Nat.ble 1 v)
      (weighs B (Nat.pred v) (field 32 w (Nat.succ (Nat.mul 2 t))))))

/-- **One site:** its walk is stored, and all eleven cells are the ones of its own letters. -/
def siteOK (i : ℕ) : Bool :=
  force (walkRec B i) fun w => and (Nat.ble 1 w)
    (lettersK 18 9 0 i fun u => framesK u fun F => encK F fun R =>
      each (fun t => pickK t (cell B w t) R) 11)

theorem site_sound (i : Fin 16796) (ok : siteOK B i.val = true) : 1 ≤ walkRec B i.val ∧
    ∀ t, t ≤ 10 → cell B (walkRec B i.val) t
      (Base.number (suffix (advance^[t] (Scan.init numbering i)).val))
      (numbering (finish (advance^[t] (Scan.init numbering i)))).val = true := by
  unfold siteOK at ok
  rw [force_eq,Bool.and_eq_true] at ok
  refine ⟨Nat.le_of_ble_eq_true ok.1,fun t h => ?_⟩
  have a := letters_sound ok.2
  rw [frames_eq] at a
  have b := Decode.each_iff.mp (enc_sound a) t (by omega)
  have c := pick_sound h b
  rwa [trail i h] at c

/-! ### Tables from the bytes -/

/-- A tree over `2^h` keys from `a`. A key without a record has no leaf. -/
def sprout {α : Type} (d : α) (f : ℕ → Option α) : ℕ → ℕ → Tab α
  | 0, a => match f a with
    | some w => .leaf w
    | none => .node (.leaf d) (.leaf d)
  | h+1, a => .node (sprout d f h a) (sprout d f h (a+2^h))

theorem find_sprout {α : Type} (d : α) (f : ℕ → Option α) (h a i : ℕ) :
    PacketJoin.find (sprout d f h a) h i = if i < 2^h then f (a+i) else none := by
  induction h generalizing a i with
  | zero =>
    rw [sprout]
    cases e : f a with
    | none =>
      by_cases z : i = 0
      · subst z
        exact (e.symm.trans (ite_eq_left (by decide)).symm)
      · rw [ite_eq_right (by omega)]
        rfl
    | some w =>
      by_cases z : i = 0
      · subst z
        exact (e.symm.trans (ite_eq_left (by decide)).symm)
      · rw [ite_eq_right (by omega)]
        exact ite_eq_right z
  | succ h ih =>
    rw [sprout]
    change (if i < 2^h then PacketJoin.find (sprout d f h a) h i
      else PacketJoin.find (sprout d f h (a+2^h)) h (i-2^h)) = _
    rw [ih,ih,pow_succ]
    by_cases c : i < 2^h
    · rw [ite_eq_left c,ite_eq_left c,ite_eq_left (by omega)]
    · rw [ite_eq_right c]
      by_cases e : i < 2^h*2
      · rw [ite_eq_left (by omega),ite_eq_left e]
        exact congrArg f (by omega)
      · rw [ite_eq_right (by omega),ite_eq_right e]

def rankO (x : ℕ) : Option ℕ := if rankAt B x = 0 then none else some (rankAt B x - 1)

def nodeO (r : ℕ) : Option (List ℕ) :=
  if nodeAt B r = 0 then none else some ((List.range 11).map fun j => field 64 (nodeAt B r) j)

/-- Decode eleven cells, mapping out-of-range destinations to 0. For an in-range site `siteOK` checks the raw destinations. -/
def walkOf (i : Fin 16796) (w : ℕ) : PayWalk.Walk 16796 :=
  ⟨i,Vector.ofFn fun t => (if h : field 32 w (2*t.val) < 16796 then ⟨_,h⟩ else ⟨0,by decide⟩,
    (field 32 w (2*t.val+1) : ℤ))⟩

def walkO (i : ℕ) : Option (PayWalk.Walk 16796) :=
  if h : i < 16796 then
    if walkRec B i = 0 then none else some (walkOf ⟨i,h⟩ (walkRec B i))
  else none

/-- **What a packet has to share with the bytes.** Any tables with these reads will do. -/
structure Loaded (X : PacketJoin.Tables) : Prop where
  rank : ∀ x, x < 2^20 → X.stateRank.get X.stateCount 20 x = (rankO B x).getD X.stateCount
  node : ∀ r, r < 23714 → X.stateNode.get [] 15 r = (nodeO B r).getD []
  walk : ∀ i, i < 16796 → PacketJoin.find X.walks 15 i = walkO B i

/-- Replace the three trees from the bytes and set `stateCount` to 23714. Keep the other fields of `Y`. -/
def load (Y : PacketJoin.Tables) : PacketJoin.Tables :=
  { Y with
    walks := sprout ⟨⟨0,by decide⟩,Vector.replicate 11 (⟨0,by decide⟩,0)⟩ (walkO B) 15 0
    stateRank := sprout 0 (rankO B) 20 0
    stateNode := sprout [] (nodeO B) 15 0
    stateCount := 23714 }

theorem loaded (Y : PacketJoin.Tables) : Loaded B (load B Y) where
  rank x h := by
    rw [PacketJoin.get_find]
    change (PacketJoin.find (sprout 0 (rankO B) 20 0) 20 x).getD _ = _
    rw [find_sprout,ite_eq_left h,Nat.zero_add]
  node r h := by
    rw [PacketJoin.get_find]
    change (PacketJoin.find (sprout [] (nodeO B) 15 0) 15 r).getD _ = _
    rw [find_sprout,ite_eq_left (by omega),Nat.zero_add]
  walk i h := by
    change PacketJoin.find (sprout _ (walkO B) 15 0) 15 i = _
    rw [find_sprout,ite_eq_left (by omega),Nat.zero_add]

/-! ### The tests of the packet -/

variable {B} {X : PacketJoin.Tables} (L : Loaded B X)
include L

theorem find_walk (i : Fin 16796) (here : 1 ≤ walkRec B i.val) :
    PacketJoin.find X.walks 15 i.val = some (walkOf i (walkRec B i.val)) := by
  rw [L.walk _ i.isLt,walkO,dite_eq_left i.isLt,ite_eq_right (by omega)]

/-- **Presence:** the walk of the site is stored under its own key. -/
theorem walk_here (i : Fin 16796) (here : 1 ≤ walkRec B i.val) :
    PacketJoin.walkHere X.walks 15 i = true := by
  unfold PacketJoin.walkHere
  rw [find_walk L i here]
  exact decide_eq_true rfl

/-- The weight that the packet gives to a state. -/
theorem weight_eq {s : State} {r v : ℕ}
    (at_ : PacketJoin.rank X s = r) (ok : weighs B r v = true) :
    ExactGap.num (PacketJoin.q X) s = v := by
  unfold weighs at ok
  rw [Bool.and_eq_true,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨lt,here,small,same⟩ := ok
  have one : 1 ≤ nodeAt B r := Nat.le_of_ble_eq_true here
  have val : PacketJoin.node X (PacketJoin.rank X s) 0 = field 64 (nodeAt B r) 0 := by
    unfold PacketJoin.node
    rw [at_,L.node r (Nat.blt_eq.mp lt),nodeO,ite_eq_right (by omega)]
    rfl
  have fit : field 64 (nodeAt B r) 0 < 805306368 := Nat.blt_eq.mp small
  rw [Nat.eq_of_beq_eq_true same]
  unfold ExactGap.num PacketJoin.q
  dsimp only
  rw [val,dite_eq_left fit]

/-- One cell of the stored walk against the packet's own site and weight. -/
theorem cell_sound {w t : ℕ} {s : State} {c : ℕ}
    (ok : cell B w t (Base.number (suffix s.val)) c = true) :
    field 32 w (2*t) = c ∧ ExactGap.num (PacketJoin.q X) s = (field 32 w (2*t+1) : ℤ) := by
  unfold cell at ok
  rw [Bool.and_eq_true,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨site,lt,here,weight⟩ := ok
  refine ⟨Nat.eq_of_beq_eq_true site,weight_eq L ?_ weight⟩
  have one : 1 ≤ rankAt B (Base.number (suffix s.val)) := Nat.le_of_ble_eq_true here
  unfold PacketJoin.rank
  exact (L.rank _ (Nat.blt_eq.mp lt)).trans (by rw [rankO,ite_eq_right (by omega)]; rfl)

/-- **The unchanged walk test of the packet, with the weights of the state table.** -/
theorem walk_ok (i : Fin 16796) (ok : siteOK B i.val = true) :
    PayTab.walkOK (PacketJoin.input X) (PacketJoin.cache X) i = true := by
  obtain ⟨here,cells⟩ := site_sound B i ok
  obtain ⟨w,e,_,same⟩ := PacketJoin.walk_stored (walk_here L i here)
  rw [find_walk L i here] at e
  obtain rfl := Option.some.inj e
  change PayWalk.walkOK numbering (PacketJoin.q X) i
    (PayTab.walkAt (PacketJoin.input X) (PacketJoin.cache X) i) = true
  rw [same,PayWalk.walkOK,Bool.and_eq_true,decide_eq_true_eq,PayWalk.scan_iff]
  refine ⟨rfl,fun u hu => ?_⟩
  obtain ⟨site,weight⟩ := cell_sound L (cells u hu)
  simp only [walkOf,Vector.getElem_ofFn,Nat.zero_add]
  have lt : field 32 (walkRec B i.val) (2*u) < 16796 := by
    rw [site]
    exact Fin.isLt _
  rw [dite_eq_left lt]
  exact Prod.ext (Fin.ext site) weight.symm

omit L

/-! ### Windows -/

/-- `p` on `2^k` numbers from `a`. -/
def sweep (p : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) p
    (fun k go a => and (go a) (force (Nat.add a (Nat.pow 2 k)) go)) k

theorem sweep_succ (p : ℕ → Bool) (k a : ℕ) :
    sweep p (k+1) a = (sweep p k a && sweep p k (a+2^k)) := by
  change and (sweep p k a) (force (a+2^k) (sweep p k)) = _
  rw [force_eq]

theorem sweep_sound {p : ℕ → Bool} {k a : ℕ} (ok : sweep p k a = true) {i : ℕ} (lo : a ≤ i)
    (hi : i < a+2^k) : p i = true := by
  induction k generalizing a with
  | zero =>
    obtain rfl : i = a := by omega
    exact ok
  | succ k ih =>
    rw [sweep_succ,Bool.and_eq_true] at ok
    by_cases c : i < a+2^k
    · exact ih ok.1 lo c
    · exact ih ok.2 (by omega) (by rw [pow_succ] at hi; omega)

/-- Numbers past the end are skipped, and only those. -/
def upto (n : ℕ) (p : ℕ → Bool) (i : ℕ) : Bool := or (Nat.ble n i) (p i)

/-- **One full window** of the packet's form from a sweep of 4096 numbers. -/
theorem window_of {n : ℕ} {f : Fin n → Bool} {p : ℕ → Bool}
    (sound : ∀ i : Fin n, p i.val = true → f i = true) {j : ℕ} (live : 4096*j < n)
    (ok : sweep (upto n p) 12 (4096*j) = true) : Sharded.window f j = true := by
  refine (Sharded.window_iff f).mpr ⟨live,fun i hi => sound i ?_⟩
  have g := sweep_sound ok (i := i.val) (by omega) (by omega)
  unfold upto at g
  have no : Nat.ble n i.val = false :=
    Bool.eq_false_iff.mpr fun c => absurd (Nat.le_of_ble_eq_true c) (Nat.not_le.mpr i.isLt)
  rwa [no] at g

/-- Production form of `Checks.walks`, window `j`. -/
theorem walks_window (L : Loaded B X) {j : ℕ} (live : 4096*j < 16796)
    (ok : sweep (upto 16796 (siteOK B)) 12 (4096*j) = true) :
    Sharded.window (PayTab.walkOK (PacketJoin.input X) (PacketJoin.cache X)) j = true :=
  window_of (n := 16796) (walk_ok L) live ok

/-- The part of `Present.walks` that window `j` covers. -/
def hereOK (B : Raw) (i : ℕ) : Bool := Nat.ble 1 (walkRec B i)

theorem here_window (L : Loaded B X) {j : ℕ} (live : 4096*j < 16796)
    (ok : sweep (upto 16796 (hereOK B)) 12 (4096*j) = true) :
    Sharded.window (PacketJoin.walkHere X.walks 15) j = true :=
  window_of (n := 16796) (fun i h => walk_here L i (Nat.le_of_ble_eq_true h)) live ok

end

end PaySites
