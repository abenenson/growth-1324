import Growth1324.Upper.Check.Contours.Production.Checkpoints.CheckpointWalk
import Growth1324.Upper.Check.Contours.Production.SharedFacts
import Growth1324.Upper.Check.Contours.Production.Checkpoints.FineCheckpoints
import Growth1324.Upper.Check.Contours.Production.Windows.SampleFolds
import Growth1324.Upper.Data.Sites.Fine.Plan.AllConstants
import Growth1324.Upper.Check.Contours.Close.TierOrders

/-! The step and the site test of the fine walk, in the form that the kernel evaluates.

The close word of a state comes from the feature row of its finish site and the packed constants. No
close word is stored. A feature is read through a chunk of 8192 fields, 45056 bytes. The checkpoint of
a site comes from its fold record. -/
namespace RealPacket
open Word22 RealWalk
open TableCodec (Bank)

/-! ## Features through small chunks -/

noncomputable def bit44 (p c : ℕ) : ℕ :=
  (_root_.Tables.phi.parts.get 0 2 p >>> (44*8192*c)) % 2^(44*8192)

noncomputable def feat (a : ℕ) : ℕ :=
  if a < 436696 then strict (a/190650) fun p => strict (a%190650) fun o =>
    strict (o/8192) fun c => strict (o%8192) fun d => (bit44 p c >>> (44*d)) % 2^44
  else 0

theorem feat_eq (a : ℕ) : feat a = _root_.Tables.phi.nat a := by
  have e : _root_.Tables.phi.nat a = if a < 436696 then
      (_root_.Tables.phi.parts.get 0 2 (a/190650) >>> (44*(a%190650))) % 2^44 else 0 := rfl
  rw [feat,e]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  simp only [strict_eq]
  rw [bit44]
  generalize _root_.Tables.phi.parts.get 0 2 (a/190650) = w
  generalize a%190650 = o
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < 44
  · rw [decide_eq_true (show 44*(o%8192)+b < 44*8192 by omega),Bool.true_and,
      show 44*8192*(o/8192)+(44*(o%8192)+b) = 44*o+b by omega]
  · simp only [hb,decide_false,Bool.false_and]

theorem dot_congr {x y g : ℕ → ℕ} (h : ∀ j, x j = y j) (n : ℕ) :
    CloseRule.dot x g n = CloseRule.dot y g n := by rw [show x = y from funext h]

/-- The close word of a fine site, computed. -/
noncomputable def closeF (i : ℕ) : ℕ :=
  strict (CloseRule.raw _root_.Tables.fineKit 26 fun j => feat (26*i+j)) fun p =>
    (p - (p &&& _root_.Tables.fineKit.mask)) >>> 60 + _root_.Tables.fineKit.lift

theorem closeF_eq (i : ℕ) :
    closeF i = CloseRule.rule _root_.Tables.fineKit _root_.Tables.phi i := by
  have e : (fun j => feat (26*i+j)) = CloseRule.feature _root_.Tables.phi i :=
    funext fun j => feat_eq _
  rw [closeF,strict_eq,e]
  rfl

/-! ## One step -/

/-- Bits of one reserve: 349 lanes of 192 bits. -/
def laneBits : ℕ := (30+162)*(2*174+1)

noncomputable def stepF (i u : ℕ) : ℕ :=
  strict (qOf (RealWalk.real.node i)) fun q => strict (siteOf (RealWalk.real.node i)) fun s =>
    strict (q * Packed.saturate laneBits 7 u +
      (Packed.Q - q) * Packed.insertZero laneBits WalkTables.fineBlank (closeF s) +
      WalkTables.fineOffsets) fun p => (p - (p &&& WalkTables.fineMask)) >>> 30

/-- The step is the original token step on the record of state `i`. -/
theorem stepF_eq (i u : ℕ) : stepF i u =
    Packed.token ((30+162)*(2*174+1)) 7 (qOf (RealWalk.real.node i)) u
      (CloseRule.rule _root_.Tables.fineKit _root_.Tables.phi (siteOf (RealWalk.real.node i)))
      WalkTables.fineBlank WalkTables.fineOffsets WalkTables.fineMask := by
  rw [stepF,strict_eq,strict_eq,strict_eq,closeF_eq]
  rfl

/-! ## The test of a boundary state -/

/-- `P` gives the parts of the fold bank by number. -/
noncomputable def goodP (P : ℕ → ℕ) (i v : ℕ) : Bool :=
  strict (RealWalk.real.node i) fun w =>
    cond (Nat.beq (kOf w) 0) (Nat.beq v (point P (2792*rOf w))) true
/-- At a boundary state, passing goodP identifies the word with the fine checkpoint selected by the record. -/
theorem goodP_read {P : ℕ → ℕ} {i v : ℕ} (h : goodP P i v = true)
    (k : kOf (RealWalk.real.node i) = 0) : v = point P (2792*rOf (RealWalk.real.node i)) := by
  rw [goodP,strict_eq,k] at h
  exact Nat.eq_of_beq_eq_true h

/-- At a boundary state, check that window 25 lists the parts containing the first and last fields of its record. Other states pass automatically. -/
noncomputable def covered (i : ℕ) : Bool :=
  strict (RealWalk.real.node i) fun w => cond (Nat.beq (kOf w) 0)
    (strict (2792*rOf w) fun a => WalkTables.foldList25.any (Nat.beq (a/65536)) &&
      WalkTables.foldList25.any (Nat.beq ((a+2791)/65536))) true

/-- The word of the root. -/
noncomputable abbrev rootF : ℕ := WalkTables.fineRoot

/-- The cursor before state `i` of the fine walk. -/
noncomputable def cutF (i : ℕ) : Pending := cutW RealWalk.real stepF rootF i

noncomputable def walkF (n i : ℕ) (k : Pending) : Option Pending :=
  hopW RealWalk.real stepF (goodP WalkTables.fold25) n i k

end RealPacket
