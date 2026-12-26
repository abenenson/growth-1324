import Growth1324.Upper.Check.Payments.Sites.SiteBlocks
import Growth1324.Upper.Check.Contours.Production.StateSide

/-! The walk test of the packet from three facts that are weaker than `PaySites.Loaded`.

`Loaded` compares the rank table at every number below `2^20` and all eleven entries of a record.
A walk needs less: the rank at the number of a state that the bank stores, and entry 0 of a record.
`Supplied` asks for these two and for the stored walks as in `Loaded`. The tests and their windows
stay the ones of `PaySites`. `of_loaded` proves that `Supplied` asks for nothing new. -/

namespace RealTables
open Contour SiteIndex PaySites
open P9Leaf (force field)
open Decode (force_eq)

noncomputable section

/-- **What the walk tests read from a packet.** -/
structure Supplied (B : Raw) (X : PacketJoin.Tables) : Prop where
  /-- A rank that the bank stores at the number of a state is the rank of the packet. -/
  rank : ∀ (s : State) (r : ℕ), rankAt B (Base.number (suffix s.val)) = r+1 →
    PacketJoin.rank X s = r
  /-- The weight of a record. -/
  weight : ∀ r, r < 23714 → PacketJoin.node X r 0 = field 64 (nodeAt B r) 0
  /-- The stored walks, as in `Loaded`. -/
  walk : ∀ i, i < 16796 → PacketJoin.find X.walks 15 i = walkO B i

variable {B : Raw} {X : PacketJoin.Tables}

theorem of_loaded (L : Loaded B X) : Supplied B X where
  rank s r h := by
    have l := (Sites.decode s.property).2
    have lt : Base.number (suffix s.val) < 2^20 :=
      (RealPacket.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    unfold PacketJoin.rank
    rw [L.rank _ lt,rankO,ite_eq_right (by omega),h]
    rfl
  weight r h := by
    unfold PacketJoin.node
    rw [L.node r h,nodeO]
    split
    · next z => rw [z]; rfl
    · rfl
  walk := L.walk

variable (S : Supplied B X)
include S

theorem find_walk (i : Fin 16796) (here : 1 ≤ walkRec B i.val) :
    PacketJoin.find X.walks 15 i.val = some (walkOf i (walkRec B i.val)) := by
  rw [S.walk _ i.isLt,walkO,dite_eq_left i.isLt,ite_eq_right (by omega)]

/-- Presence of one walk under its own key. -/
theorem walk_here (i : Fin 16796) (here : 1 ≤ walkRec B i.val) :
    PacketJoin.walkHere X.walks 15 i = true := by
  unfold PacketJoin.walkHere
  rw [find_walk S i here]
  exact decide_eq_true rfl

theorem weight_eq {s : State} {r v : ℕ}
    (at_ : PacketJoin.rank X s = r) (ok : weighs B r v = true) :
    ExactGap.num (PacketJoin.q X) s = v := by
  unfold weighs at ok
  rw [Bool.and_eq_true,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨lt,_,small,same⟩ := ok
  have val : PacketJoin.node X (PacketJoin.rank X s) 0 = field 64 (nodeAt B r) 0 := by
    rw [at_,S.weight r (Nat.blt_eq.mp lt)]
  have fit : field 64 (nodeAt B r) 0 < 805306368 := Nat.blt_eq.mp small
  rw [Nat.eq_of_beq_eq_true same]
  unfold ExactGap.num PacketJoin.q
  dsimp only
  rw [val,dite_eq_left fit]

theorem cell_sound {w t : ℕ} {s : State} {c : ℕ}
    (ok : cell B w t (Base.number (suffix s.val)) c = true) :
    field 32 w (2*t) = c ∧ ExactGap.num (PacketJoin.q X) s = (field 32 w (2*t+1) : ℤ) := by
  unfold cell at ok
  rw [Bool.and_eq_true,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨site,_,here,weight⟩ := ok
  have one : 1 ≤ rankAt B (Base.number (suffix s.val)) := Nat.le_of_ble_eq_true here
  exact ⟨Nat.eq_of_beq_eq_true site,
    weight_eq S (S.rank s _ (Nat.succ_pred (by omega)).symm) weight⟩

/-- The unchanged walk test of the packet at one site. -/
theorem walk_ok (i : Fin 16796) (ok : siteOK B i.val = true) :
    PayTab.walkOK (PacketJoin.input X) (PacketJoin.cache X) i = true := by
  obtain ⟨here,cells⟩ := site_sound B i ok
  obtain ⟨w,e,_,same⟩ := PacketJoin.walk_stored (walk_here S i here)
  rw [find_walk S i here] at e
  obtain rfl := Option.some.inj e
  change PayWalk.walkOK numbering (PacketJoin.q X) i
    (PayTab.walkAt (PacketJoin.input X) (PacketJoin.cache X) i) = true
  rw [same,PayWalk.walkOK,Bool.and_eq_true,decide_eq_true_eq,PayWalk.scan_iff]
  refine ⟨rfl,fun u hu => ?_⟩
  obtain ⟨site,weight⟩ := cell_sound S (cells u hu)
  simp only [walkOf,Vector.getElem_ofFn,Nat.zero_add]
  have lt : field 32 (walkRec B i.val) (2*u) < 16796 := by
    rw [site]
    exact Fin.isLt _
  rw [dite_eq_left lt]
  exact Prod.ext (Fin.ext site) weight.symm

/-- **The field `walks` of `Checks`** at window `j`, from the unchanged blocks of `PaySites`. -/
theorem walks_blocks {j : ℕ} (live : 4096*j < 16796) (ok : Blocks (walkBlock B) j) :
    Sharded.window (PayTab.walkOK (PacketJoin.input X) (PacketJoin.cache X)) j = true := by
  refine (Sharded.window_iff (n := 16796) _).mpr ⟨live,fun i hi => walk_ok S i ?_⟩
  have lt := i.isLt
  have b := ok (i.val/512) (by omega) (by omega) (by omega)
  unfold walkBlock at b
  rw [force_eq] at b
  have lo : Nat.mul 512 (i.val/512) ≤ i.val := by
    change 512*(i.val/512) ≤ i.val
    omega
  have hi : i.val < Nat.mul 512 (i.val/512) + 2^9 := by
    change i.val < 512*(i.val/512) + 2^9
    omega
  exact within lt (sweep_sound b lo hi)

/-- **The field `walks` of `Present`** at window `j`, from the unchanged test of `PaySites`. -/
theorem here_window {j : ℕ} (live : 4096*j < 16796)
    (ok : sweep (upto 16796 (hereOK B)) 12 (4096*j) = true) :
    Sharded.window (PacketJoin.walkHere X.walks 15) j = true :=
  window_of (n := 16796) (fun i h => walk_here S i (Nat.le_of_ble_eq_true h)) live ok

omit S

/-! ### One test for each state and each site -/

/-- Record `r` of the packed table against the payment bank: the weight, and the rank that the bank
stores at the number of the state. The number is computed from the letters of the site. -/
def stateOK (B : Raw) (r : ℕ) : Bool :=
  force (RealWalk.real.node r) fun w =>
    and (Nat.beq (RealWalk.qOf w) (field 64 (nodeAt B r) 0))
      (and (Nat.ble (RealWalk.kOf w) 10)
        (force (RealWalk.rOf w) fun a => force (RealWalk.kOf w) fun k =>
          lettersK 18 9 0 a fun u => framesK u fun F => encK F fun R =>
            pickK k (fun x _ => Nat.beq (rankAt B x) (Nat.succ r)) R))

theorem state_sound {r : ℕ} (site : RealWalk.rOf (RealWalk.real.node r) < 16796)
    (ok : stateOK B r = true) :
    RealWalk.qOf (RealWalk.real.node r) = field 64 (nodeAt B r) 0 ∧
      rankAt B (Base.number (suffix (RealWalk.read RealWalk.real r).val)) = r+1 := by
  unfold stateOK at ok
  rw [force_eq,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨weight,small,ok⟩ := ok
  have a := letters_sound ok
  rw [frames_eq] at a
  have k10 := Nat.le_of_ble_eq_true small
  have c := pick_sound k10 (enc_sound a)
  have t := trail ⟨_,site⟩ k10 fun x _ => Nat.beq (rankAt B x) (Nat.succ r)
  dsimp only at t
  rw [t] at c
  refine ⟨Nat.eq_of_beq_eq_true weight,?_⟩
  have e : RealWalk.read RealWalk.real r = advance^[RealWalk.kOf (RealWalk.real.node r)]
      (Scan.init numbering ⟨_,site⟩) := by
    rw [RealWalk.read,TableCodec.st,dite_eq_left site]
    rfl
  rw [e]
  exact Nat.eq_of_beq_eq_true c

/-- The cells of a walk against the pairs of 32 bits of a record, from cell `t`. -/
def cellsOK (w : ℕ) : List (Fin 16796 × ℤ) → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) fun c _ go t =>
    and (Nat.beq c.1.val (field 32 w (Nat.mul 2 t)))
      (and (Int.rec (motive := fun _ => Bool)
          (fun n => Nat.beq n (field 32 w (Nat.succ (Nat.mul 2 t)))) (fun _ => false) c.2)
        (force (Nat.succ t) go))

theorem cells_sound {w : ℕ} {l : List (Fin 16796 × ℤ)} {t : ℕ} (ok : cellsOK w l t = true)
    {u : ℕ} (hu : u < l.length) :
    l[u].1.val = field 32 w (2*(t+u)) ∧ l[u].2 = (field 32 w (2*(t+u)+1) : ℤ) := by
  induction l generalizing t u with
  | nil => exact absurd hu (Nat.not_lt_zero u)
  | cons c l ih =>
    obtain ⟨x,n⟩ := c
    change and (Nat.beq x.val (field 32 w (Nat.mul 2 t))) (and (Int.rec (motive := fun _ => Bool)
      (fun n => Nat.beq n (field 32 w (Nat.succ (Nat.mul 2 t)))) (fun _ => false) n)
      (force (Nat.succ t) (cellsOK w l))) = true at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,force_eq] at ok
    obtain ⟨a,b,rest⟩ := ok
    cases u with
    | zero =>
      refine ⟨Nat.eq_of_beq_eq_true a,?_⟩
      cases n with
      | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true b)
      | negSucc n => exact absurd b Bool.false_ne_true
    | succ u =>
      have g := ih rest (u := u) (Nat.lt_of_succ_lt_succ hu)
      rw [show t+(u+1) = Nat.succ t + u by omega]
      exact g

/-- The walk that the packet stores under `i` against the record of the payment bank. -/
def pathOK (B : Raw) (W : PayTab.Tab (PayWalk.Walk 16796)) (i : ℕ) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun w => and (Nat.beq w.origin.val i) (force (walkRec B i) fun a =>
      and (Nat.ble 1 a) (cellsOK a w.cells.toList 0))) (PacketJoin.find W 15 i)

theorem path_sound {W : PayTab.Tab (PayWalk.Walk 16796)} {i : ℕ} (hi : i < 16796)
    (ok : pathOK B W i = true) : PacketJoin.find W 15 i = walkO B i := by
  unfold pathOK at ok
  cases e : PacketJoin.find W 15 i with
  | none =>
    rw [e] at ok
    exact absurd ok Bool.false_ne_true
  | some w =>
    rw [e] at ok
    change and (Nat.beq w.origin.val i) (force (walkRec B i) fun a =>
      and (Nat.ble 1 a) (cellsOK a w.cells.toList 0)) = true at ok
    rw [Bool.and_eq_true,force_eq,Bool.and_eq_true] at ok
    obtain ⟨own,here,cells⟩ := ok
    have one := Nat.le_of_ble_eq_true here
    rw [walkO,dite_eq_left hi,ite_eq_right (by omega)]
    refine congrArg some ?_
    obtain ⟨o,v⟩ := w
    have eo : o = ⟨i,hi⟩ := Fin.ext (Nat.eq_of_beq_eq_true own)
    subst eo
    refine congrArg (PayWalk.Walk.mk _) (Vector.ext fun u hu => ?_)
    have g := cells_sound cells (u := u) (by rw [Vector.length_toList]; exact hu)
    rw [Vector.getElem_toList,Nat.zero_add] at g
    rw [Vector.getElem_ofFn]
    dsimp only
    have lt : field 32 (walkRec B i) (2*u) < 16796 := g.1 ▸ Fin.isLt _
    rw [dite_eq_left lt]
    exact Prod.ext (Fin.ext g.1) g.2

/-- Blocks of 512 numbers below `n`. -/
def block (n : ℕ) (p : ℕ → Bool) (m : ℕ) : Bool :=
  force (Nat.mul 512 m) fun a => sweep (upto n p) 9 a

theorem block_sound {n : ℕ} {p : ℕ → Bool} {i : ℕ} (lt : i < n)
    (ok : block n p (i/512) = true) : p i = true := by
  unfold block at ok
  rw [force_eq] at ok
  have lo : Nat.mul 512 (i/512) ≤ i := by
    change 512*(i/512) ≤ i
    omega
  have hi : i < Nat.mul 512 (i/512) + 2^9 := by
    change i < 512*(i/512) + 2^9
    omega
  exact within lt (sweep_sound ok lo hi)

end

end RealTables
