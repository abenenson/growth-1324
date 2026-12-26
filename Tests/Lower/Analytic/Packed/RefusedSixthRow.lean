module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.SixthRow

/-! # Controls: what the sixth anchor row refuses

Requires `autoImplicit = false`. Four cases: a flag that is set, the anchor of another label, a radius that is one unit
too small, and one order too many. One kernel evaluation of the packed evaluator on two small labels, and one of small
numbers. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Set Filter Topology Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400

/-- The sixth anchor of a label, with the uses that the statement needs and nothing else. -/
def entryOf (E : Env) (u : Forest) : Pk :=
  (label E ⟨true,true,false,false⟩ ⟨false,false,false,false⟩ ⟨false,true,false,false⟩ ⟨false,false,false,false⟩
    ⟨[],[],[]⟩ u).table.marks.getLastD .nil

/-- The environment with a flag set on the inverse divisor of the promoted block. -/
def flagged : Env := {env with f := {env.f with none := {env.f.none with inv := {env.f.none.inv with b := 1}}}}

def pair : Forest := .node .nil leaf

/-- Two readings without a common number. -/
def apart (a b : Pk) : Bool :=
  Nat.beq a.b 0 && (Nat.beq b.b 0 && (decide (mid1 a+a.r < mid1 b-b.r) || decide (mid1 b+b.r < mid1 a-a.r)))

theorem controls : (apart (entryOf env leaf) (entryOf env pair) &&
    (!Nat.beq (entryOf flagged pair).b 0 && Nat.beq (entryOf env pair).b 0)) = true := by decide +kernel

theorem apart_sound {s v : ℝ} {a b : Pk} (e : apart a b = true) (ha : Rel 1 1 s a fun _ ↦ v) :
    ¬Rel 1 1 s b fun _ ↦ v := by
  intro hb
  simp only [apart,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  obtain ⟨za,zb,e⟩ := e
  have p := abs_le.mp (mid1_read ha (Nat.eq_of_beq_eq_true za))
  have q := abs_le.mp (mid1_read hb (Nat.eq_of_beq_eq_true zb))
  rcases e with e|e
  · have i : (mid1 a : ℝ)+a.r < mid1 b-b.r := by exact_mod_cast e
    linarith only [i,p.2,q.1]
  have i : (mid1 b : ℝ)+b.r < mid1 a-a.r := by exact_mod_cast e
  linarith only [i,p.1,q.2]

/-- Assuming `SixthAnchor env 18`, neither the pair nor the leaf entry represents the other label's anchor. -/
theorem other_refused (A : SixthAnchor env 18) :
    (¬Rel 1 1 redAt (entryOf env pair) fun _ ↦ anchored none true leaf τ) ∧
      ¬Rel 1 1 redAt (entryOf env leaf) fun _ ↦ anchored none true pair τ := by
  have g := controls
  rw [Bool.and_eq_true] at g
  refine ⟨apart_sound g.1 (A _ _ _ _ _ _ rfl rfl rfl (by simp [leaf]) (by decide)),fun h ↦ ?_⟩
  exact apart_sound g.1 h (A _ _ _ _ _ _ rfl rfl rfl (by simp [pair]) (by decide))

/-- REFUSED: a flag on one constant of the block reaches the entry of the pair, so that `sixth_read` does not apply. -/
theorem flag_refused : (entryOf flagged pair).b ≠ 0 ∧ (entryOf env pair).b = 0 := by
  have g := controls
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at g
  exact ⟨fun z ↦ Bool.false_ne_true (g.2.1.symm.trans (by rw [z]; rfl)),Nat.eq_of_beq_eq_true g.2.2⟩

/-- A flag makes the relation empty of content: any number passes. -/
theorem flag_silent {b : Pk} (z : b.b ≠ 0) (s v : ℝ) : Rel 1 1 s b fun _ ↦ v :=
  ⟨analyticAt_const,fun e ↦ (z e).elim⟩

/-- Small numbers. The cell from -1 to 1 needs the radius `2^112`. The shift of zero is zero. -/
theorem small_numbers : (covers 1 1 (fun _ ↦ ⟨⟨-10^31,10^31,true⟩⟩) ⟨0,2^112,0,0⟩ = true ∧
    covers 1 1 (fun _ ↦ ⟨⟨-10^31,10^31,true⟩⟩) ⟨0,2^112-1,0,0⟩ = false) ∧
      (Pk.nil.shift (par 1)).x = 0 ∧ (Pk.nil.shift (par 1)).r = 0 ∧ (Pk.nil.shift (par 1)).b = 0 := by
  decide +kernel

/-- REFUSED: a radius that is one unit smaller than the cell needs. -/
theorem narrow_refused : covers 1 1 (fun _ ↦ ⟨⟨-10^31,10^31,true⟩⟩) ⟨0,2^112-1,0,0⟩ = false := small_numbers.1.2

/-- The same for the relation. The number 1 has the reading `2^112`. -/
theorem narrow_false (s : ℝ) : ¬Rel 1 1 s ⟨0,2^112-1,0,0⟩ fun _ ↦ 1 := by
  intro h
  have q := (abs_le.mp (mid1_read h rfl)).2
  norm_num [mid1] at q

/-- REFUSED: one order too many. The shift by a simple zero keeps one order less. Here one order is known before it and
none after it, and the claim of one order after it is false. So the order `S.nf-j` of a prefix of `j` roots cannot be
replaced by `S.nf` in the step. -/
theorem order_refused (s : ℝ) : ∃ (a : Pk) (f h : ℝ → ℝ), Rel 1 1 s a f ∧ AnalyticAt ℝ h s ∧ f = (fun y ↦ (y-s)*h y) ∧
    (∀ k, tay h s k = tay f s (k+1)) ∧ ¬Rel 1 1 s (a.shift (par 1)) h := by
  refine ⟨.nil,fun y ↦ y-s,fun _ ↦ 1,⟨analyticAt_id.sub analyticAt_const,fun _ ↦ ?_⟩,analyticAt_const,
    funext fun y ↦ (mul_one _).symm,fun k ↦ ?_,fun h ↦ ?_⟩
  · refine ⟨fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,⟨?_,?_,?_,?_,?_,?_⟩,fun k hk ↦ ?_⟩
    · simp [Pk.nil,sig]
    · simp [Pk.nil]
    · simp [Pk.nil,dig]
    · simp [Pk.nil,dig]
    · simp
    · simp
    rw [tay_line]
    simp [Nat.lt_one_iff.mp hk]
  · rw [tay_line]
    cases k with
    | zero => simp [tay_zero]
    | succ k => simp [tay,iteratedDeriv_const]
  obtain ⟨-,x,r,b⟩ := small_numbers
  have q := (abs_le.mp (mid1_read h b)).2
  have m : mid1 (Pk.nil.shift (par 1)) = 0 := by
    rw [mid1,x]
    norm_num
  rw [m,r] at q
  norm_num at q

end
end Domino.Motif.Eight.Arith.Pack
