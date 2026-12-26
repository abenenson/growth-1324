import Growth1324.Upper.Check.Contours.Tiers.BoundaryStates
import Growth1324.Upper.Check.Contours.Tiers.WordMasks
import Growth1324.Upper.Check.Guards.TierTest

/-! Move the state-dependent clauses of every channel into the checkpoint walk.
All lanes of one tier share the same whole word. -/
namespace Fused
open Contour Folded Folded.Order Folded.Order.Arithmetic Signed Assembly

variable {n : ℕ} (P : Plan) (e : Site ≃ Fin n) (B : Book) (T : Tree)

def rootOK : Bool :=
  decide (offsetsOK P (width P) = true ∧
    (P.zero : ℤ) = Packed.pack (30+P.a) P.w (fun _ => 0 + P.bias) ∧
    (0 ≤ P.bias ∧ P.bias < Packed.base P.a) ∧ maskedWord P.a (width P) P.root = true)

def startOK (l : ℕ) (m : Packed.Mode) (F : Reserve n → ℤ) : Bool :=
  decide (l < P.w ∧ (∀ r, P.modes (index P l r) = m) ∧
    ∀ r, digit P P.root (index P l r) = initial m (B.q ao) (Y8 e F ao) r)

def closeOK (l : ℕ) (F : Reserve n → ℤ) (s : State) (x : Literal) (v : ℕ) : Bool :=
  decide (∀ t : Fin 7, digit P v (P.w*t.val+l) = Y8 e F s (source x t.val))

theorem inputs_split :
    inputs8OK P B T = true ↔ rootOK P = true ∧
      ∀ s ∈ order T, maskedWord P.a (P.w*7) (P.close s (expected B s)) = true := by
  simp only [inputs8OK,rootOK,decide_eq_true_eq,masked_iff,and_assoc]

theorem channel_split (l : ℕ) (m : Packed.Mode) (F : Reserve n → ℤ) :
    channel8 P e B T l m F = true ↔ startOK P e B l m F = true ∧
      ∀ s ∈ order T, closeOK P e l F s (expected B s) (P.close s (expected B s)) = true := by
  simp only [channel8,startOK,closeOK,decide_eq_true_eq,and_assoc]

variable (D : Tier n)

def laneCore (k : Lane D.r D.k) : Bool :=
  let l := (D.idx.symm k).val
  let C := weightedTable D.H D.Z D.dual D.z back8
  startOK D.pack e B l .nearest (fun z => result (D.R k z) 60) &&
    decide (∀ i : Fin n, ∀ r : Fin 8,
      readOK (D.R k (r,i)) 60 (rawClose e D.pick B D.A C (30+D.z) k (fun j => (r,j)) i) = true ∧
      boundaryOK (D.S k (r,i)) (rawDirect e D.pick B D.A C (30+D.z) k (fun j => (r,j)) i)
        (digit D.pack (D.word i) (index D.pack l r)) (D.X (r,i) k) = true)

def upCore : Bool :=
  startOK D.pack e B (2*D.m) .up (fun z => amount D.t (D.rows z)) &&
    decide (∀ i : Fin n, ∀ a : Fin 8, rowOK D.idx D.pack D.t D.w (numerator e B (D.c a) i)
      (digit D.pack (D.word i) (index D.pack (2*D.m) a)) (D.X (a,i)) (D.rows (a,i)) = true)

def atLane (k : Lane D.r D.k) :=
  closeOK D.pack e (D.idx.symm k).val (fun z => result (D.R k z) 60)

def atUp := closeOK D.pack e (2*D.m) (fun z => amount D.t (D.rows z))

def stateWith (top padding : ℕ) (s : State) : Bool :=
  let x := expected B s
  let v := D.pack.close s x
  decide (v < top ∧ (v &&& padding) = 0) &&
    decide (∀ k, atLane e D k s x v = true) && atUp e D s x v

/-- Specification with the masked-word check written directly. -/
def stateOK (s : State) : Bool :=
  let x := expected B s
  let v := D.pack.close s x
  maskedWord D.pack.a (D.pack.w*7) v &&
    decide (∀ k, atLane e D k s x v = true) && atUp e D s x v

theorem stateOK_eq (s : State) :
    stateWith e B D (limit D.pack.a (D.pack.w*7)) (highMask D.pack.a (D.pack.w*7)) s =
    stateOK e B D s := by
  rfl

/-- Compute the expected mask and bound before passing the state test to the walk. -/
def packed : Bool :=
  decide (rootOK D.pack = true ∧ positiveOK D.a D.dual = true ∧
    Fintype.card (Fin D.r) + 8 * Fintype.card (Fin D.k) ≤ 174 ∧
    (∀ k, laneCore e B D k = true) ∧
    (∀ i, placement D.idx D.pack (fun k => D.S k i) (D.rows i) = true) ∧
    upCore e B D = true ∧ walkCheck e D.word D.pack T (next8 D.pack)
      (stateWith e B D (limit D.pack.a (D.pack.w*7)) (highMask D.pack.a (D.pack.w*7))) = true)

def Points : Prop :=
  ∀ i, checkpoint D.pack e T (next8 D.pack) i (D.word i) = true

def Along (test : State → Literal → ℕ → Bool) : Prop :=
  ∀ s ∈ order T, test s (expected B s) (D.pack.close s (expected B s)) = true

theorem check8_iff (k : Lane D.r D.k) :
    check8 D.pack e D.pick B T D.A (weightedTable D.H D.Z D.dual D.z back8)
      (30+D.z) k (D.idx.symm k).val (D.R k) (D.S k) D.word (fun i => D.X i k) = true ↔
    laneCore e B D k = true ∧ Points e T D ∧ Along B T D (atLane e D k) := by
  simp only [check8,decide_eq_true_eq,channel_split,laneCore,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨root,all⟩,r⟩
    exact ⟨⟨root,fun i => (r i).2⟩,fun i => (r i).1,all⟩
  rintro ⟨⟨root,r⟩,cp,all⟩
  exact ⟨⟨root,all⟩,fun i => ⟨cp i,r i⟩⟩

theorem gate8_iff :
    gate8 D.idx D.pack e B T D.t D.w D.c D.X D.word D.rows = true ↔
    upCore e B D = true ∧ Points e T D ∧ Along B T D (atUp e D) := by
  simp only [gate8,decide_eq_true_eq,channel_split,upCore,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨root,all⟩,r⟩
    exact ⟨⟨root,fun i => (r i).2⟩,fun i => (r i).1,all⟩
  rintro ⟨⟨root,r⟩,cp,all⟩
  exact ⟨⟨root,all⟩,fun i => ⟨cp i,r i⟩⟩

variable {B : Book} {T : Tree}

theorem packed_iff (h : check B T = true) :
    packed e B T D = true ↔ packedOK e B T D = true := by
  simp only [packed,packedOK,decide_eq_true_eq,fun test => walkCheck_iff e D.word D.pack (next8 D.pack) test h,
    inputs_split,check8_iff,gate8_iff,stateOK_eq,stateOK,Bool.and_eq_true]
  constructor
  · rintro ⟨root,pos,dim,lanes,place,up,cp,tests⟩
    exact ⟨⟨root,fun s hs => (tests s hs).1.1⟩,pos,dim,
      fun k => ⟨lanes k,cp,fun s hs => (tests s hs).1.2 k⟩,place,
      up,cp,fun s hs => (tests s hs).2⟩
  rintro ⟨⟨root,mask⟩,pos,dim,lanes,place,up,cp,cl⟩
  exact ⟨root,pos,dim,fun k => (lanes k).1,place,up,cp,fun s hs =>
    ⟨⟨mask s hs,fun k => (lanes k).2.2 s hs⟩,cl s hs⟩⟩

theorem originalChecks (h : check B T = true) (ok : packed e B T D = true) :
    inputs8OK D.pack B T = true ∧
    (∀ k, check8 D.pack e D.pick B T D.A (weightedTable D.H D.Z D.dual D.z back8)
      (30+D.z) k (D.idx.symm k).val (D.R k) (D.S k) D.word (fun i => D.X i k) = true) ∧
    gate8 D.idx D.pack e B T D.t D.w D.c D.X D.word D.rows = true := by
  have accepted := (packed_iff e D h).mp ok
  rw [packedOK,decide_eq_true_eq] at accepted
  exact ⟨accepted.1,accepted.2.2.2.1,accepted.2.2.2.2.2⟩

end Fused
