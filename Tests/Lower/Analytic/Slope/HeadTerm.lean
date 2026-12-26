module

public import Tests.Support.Lower.HalfFromTurn

/-! # Controls for the guard and the head

The rate tables below are invented, and each one that serves as a countermodel satisfies `RateLaw` on the
smallest menu. So no refusal here comes from a table that the law excludes already. -/
@[expose] public section
namespace Domino.Motif.Bind.HeadControls
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section
set_option maxRecDepth 4096

/-- The empty label and the single leaf. -/
def small : Menu where
  labels := {.nil,Eight.leaf}
  empty := by decide
  singleton := by decide
  closed := by decide
  internal := by decide

/-! ## 1. The band -/

/-- Positive and hostile. The largest rate that the guard accepts against the base, and the
next integer. -/
theorem edge : ratioGuard capLimit baseN = true ∧ ratioGuard baseN capLimit = true ∧
    ratioGuard (capLimit+1) baseN = false ∧ ratioGuard baseN (capLimit+1) = false := by
  decide +kernel

/-- The comparison in `Banded` changes at the same integer. -/
theorem edge_band : 3*capLimit ≤ 5*baseN ∧ ¬ 3*(capLimit+1) ≤ 5*baseN := by
  decide +kernel

/-- One leaf rate at depth `k`, in both modes, with caps of that depth. -/
def spike (k : ℕ) (r : ℤ) : RateTable where
  rate _ u d := if u = Eight.leaf ∧ d = k then r else baseN
  upper _ d := if d = k then r else baseN
  cap _ d := if d = k then r else baseN

/-- Hostile. A lawful table that passes at depth one and fails the guard at depth zero. -/
theorem depth_zero_needed : RateLaw small (spike 0 (2*baseN)) ∧
    3*(spike 0 (2*baseN)).cap .nil 1 ≤ 5*baseN ∧ ¬ Banded (spike 0 (2*baseN)) ∧
    rowGuard (spike 0 (2*baseN)).rate 0 Eight.leaf = false ∧
    rowGuard (spike 0 (2*baseN)).rate 1 Eight.leaf = true := by
  decide +kernel

/-- Hostile. A lawful table that passes at depth zero and fails the guard at depth one. -/
theorem depth_one_needed : RateLaw small (spike 1 (2*baseN)) ∧
    3*(spike 1 (2*baseN)).cap .nil 0 ≤ 5*baseN ∧ ¬ Banded (spike 1 (2*baseN)) ∧
    rowGuard (spike 1 (2*baseN)).rate 0 Eight.leaf = true ∧
    rowGuard (spike 1 (2*baseN)).rate 1 Eight.leaf = false := by
  decide +kernel

/-- Two steps of ratio 3/2, from the empty label to the masked leaf and on to the exact leaf. -/
def stairs : RateTable where
  rate b u d := if u = Eight.leaf ∧ d = 0 then
    (if b then 20943642987165000 else 31415464480747500) else baseN
  upper _ d := if d = 0 then 31415464480747500 else baseN
  cap _ d := if d = 0 then 31415464480747500 else baseN

/-- Hostile. `readyTicks` does not give the leaf guard: this lawful table passes every row and fails
against the base. The band is therefore sufficient and not necessary for `readyTicks`. -/
theorem leaf_guard_apart : RateLaw small stairs ∧ readyTicks small stairs.rate = true ∧
    ratioGuard (stairs.rate false Eight.leaf 0) baseN = false ∧ ¬ Banded stairs := by
  decide +kernel

/-- The same at the level of packets. No proof of `LeafReady` from `readyTicks` can exist. -/
def stairPacket : LawPacket small where
  rates := stairs
  floors := ⟨fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  rate_ok := leaf_guard_apart.1
  floor_ok := by decide +kernel

theorem leaf_not_ready : readyTicks small stairPacket.rates.rate = true ∧
    ¬ stairPacket.LeafReady := by
  refine ⟨leaf_guard_apart.2.1,fun h ↦ ?_⟩
  have e : ratioGuard (stairs.rate false Eight.leaf 0) baseN = true := h
  exact Bool.false_ne_true (leaf_guard_apart.2.2.1.symm.trans e)

/-! ## 2. The logarithms -/

/-- Hostile. Two of the eight weights cannot be priced against one with `logTicks`. -/
theorem direct_refused : ratioGuard 5161 10000 = false ∧ ratioGuard 5684 10000 = false := by
  decide +kernel

/-- Positive. All eleven ratios that `restCell` and `headTerms` use pass. -/
theorem ratios_pass : (∀ n ∈ ([5161,5684,6471,6539,7651,7489,6224] : List ℤ),
      ratioGuard 7265 n = true) ∧
    ∀ n ∈ ([7265,7651,7489,6224] : List ℤ), ratioGuard n 10000 = true := by
  decide +kernel

/-! ## 3. The head formula -/

/-- At size zero this combination of unit vectors has empty coordinate β. -/
theorem zero_size (β k : ℝ) :
    ((((unitSix.scale chosen.x).plus (Six.withStart (1-chosen.x) 0 zeroSix)).scale k).plus
      (unitSix.scale (β-k))).empty = β := by
  simp only [unitSix,zeroSix,Six.plus,Six.scale,Six.withStart]
  ring

/-- `headSix` without its last summand. -/
def bareSix (β J : ℝ) (z : Point) : Six :=
  ((fullQ z).scale (β-Real.log chosen.x)).plus
    ((((fullA z).cat (lastLocal (headRest β J) z.1 z.2.1)).plus
      (wholeLocal (headRest β J) z.1 z.2.1)).scale z.2.1)

/-- Hostile. Without the unit vector the head is too large at every point, by `-log x` in the empty and
in the value coordinate. -/
theorem unit_needed (β J : ℝ) (z : Point) :
    (headSix β J z).empty = (bareSix β J z).empty+Real.log chosen.x ∧
    (headSix β J z).val = (bareSix β J z).val+Real.log chosen.x ∧
    (headSix β J z).empty < (bareSix β J z).empty ∧ (headSix β J z).val < (bareSix β J z).val := by
  have n : Real.log chosen.x < 0 := Real.log_neg (by norm_num [chosen]) (by norm_num [chosen])
  have e : (headSix β J z).empty = (bareSix β J z).empty+Real.log chosen.x :=
    congrArg ((bareSix β J z).empty+·) (mul_one _)
  have v : (headSix β J z).val = (bareSix β J z).val+Real.log chosen.x :=
    congrArg ((bareSix β J z).val+·) (mul_one _)
  exact ⟨e,v,by linarith only [e,n],by linarith only [v,n]⟩

/-- Hostile. The leaf charge moves one weight, with the factor `chosen.b`, which is negative. -/
theorem leaf_moves (β J : ℝ) : (headRest β J).b-(headRest β 0).b = chosen.b*J := by
  simp only [headRest]
  ring

section Refused
variable {m : Menu} {P Q : LawPacket m} {N : Finset Forest} {z : Arith.Site (SJet (12+8))}

example (w : Banded P.rates) (j : JetFacts N z) :
    TermFacts (headCells P z) (tickHead P.rates.rate) := by
  with_reducible exact head_facts P w j

/-- error: Type mismatch
  head_facts Q v j
-/
#guard_msgs (substring := true) in
/-- Head cells of another packet. -/
example (v : Banded Q.rates) (j : JetFacts N z) :
    TermFacts (headCells P z) (tickHead P.rates.rate) := by
  with_reducible exact head_facts Q v j

/-- error: Application type mismatch: The argument
  v
-/
#guard_msgs (substring := true) in
/-- The band of another packet. -/
example (v : Banded Q.rates) (j : JetFacts N z) :
    TermFacts (headCells P z) (tickHead P.rates.rate) := by
  with_reducible exact head_facts P v j

example (w : Banded P.rates) {B : Compact.Cell (12+8)} (hb : Bound B (betaV P.law actual.point.2.1))
    {a : Det.AnchorTable} (c : Det.AnchorCells m.labels a)
    (ok : passes (lineOf m P.rates.rate B (turnSite a) (stoppedOf (turnSite a))
      (headCells P (turnSite a))) = true) : Join.Rising P.law := by
  with_reducible exact (LineHalf.ofTurn w hb c ok).rising

/-- error: Application type mismatch: The argument
  hb
-/
#guard_msgs (substring := true) in
/-- The one anchor cell of another law. -/
example (w : Banded P.rates) {B : Compact.Cell (12+8)} (hb : Bound B (betaV Q.law actual.point.2.1))
    {a : Det.AnchorTable} (c : Det.AnchorCells m.labels a)
    (ok : passes (lineOf m P.rates.rate B (turnSite a) (stoppedOf (turnSite a))
      (headCells P (turnSite a))) = true) : Join.Rising P.law := by
  with_reducible exact (LineHalf.ofTurn w hb c ok).rising

/-- error: Application type mismatch: The argument
  ok
-/
#guard_msgs (substring := true) in
/-- An accepted test for another anchor cell. -/
example (w : Banded P.rates) {B C : Compact.Cell (12+8)}
    (hb : Bound B (betaV P.law actual.point.2.1)) {a : Det.AnchorTable}
    (c : Det.AnchorCells m.labels a)
    (ok : passes (lineOf m P.rates.rate C (turnSite a) (stoppedOf (turnSite a))
      (headCells P (turnSite a))) = true) : Join.Rising P.law := by
  with_reducible exact (LineHalf.ofTurn w hb c ok).rising
end Refused

/-! ## 4. The written number -/

/-- The contracted head at the turn for any leaf cell. -/
def numberAt (J : LogCell) : Compact.Cell (12+8) := contract6 SeenJoin.seenFactors (turnHead J)

/-- No common point. -/
def apart (a b : Compact.Cell (12+8)) : Bool := decide (a.hi < b.lo ∨ b.hi < a.lo)

/-- Hostile. The number is negative, so the head alone never passes the final test. -/
theorem head_negative : headNumber.hi < 0 ∧ passes headNumber = false := by
  decide +kernel

/-- Hostile. The leaf rate of depth one gives a valid cell that has no common point with `headNumber`. -/
theorem leaf_depth_needed : (numberAt (logTicks 13983518318540000 baseN)).ok = true ∧
    apart (numberAt (logTicks 13983518318540000 baseN)) headNumber = true := by
  decide +kernel

/-- Hostile. The same with no leaf charge. -/
theorem leaf_charge_needed : (numberAt Compact.Cell.zero).ok = true ∧
    apart (numberAt Compact.Cell.zero) headNumber = true := by
  decide +kernel

/-- Hostile. A leaf rate outside the guard gives a cell whose flag is false, so it proves nothing. -/
theorem wild_leaf_refused : (numberAt (logTicks (2*baseN) baseN)).ok = false := by
  decide +kernel

/-- The head cells with the unit term dropped. -/
def bareTerms (J : LogCell) : Terms 8 :=
  termsOf (headVec (turnSite fun _ _ _ ↦ 0) (still (offsetCell-logTicks 7265 10000))
    (still Compact.Cell.zero) (restJet J))

/-- Hostile. Without the unit term the cell is valid and has no common point with `headNumber`. -/
theorem unit_cell_needed : (contract6 SeenJoin.seenFactors (bareTerms leafCell)).ok = true ∧
    apart (contract6 SeenJoin.seenFactors (bareTerms leafCell)) headNumber = true := by
  decide +kernel

/-- Hostile. A number that is narrower by one unit at either end is not the computed one. -/
theorem no_slack : contract6 SeenJoin.seenFactors headCell ≠ ⟨headNumber.lo+1,headNumber.hi,true⟩ ∧
    contract6 SeenJoin.seenFactors headCell ≠ ⟨headNumber.lo,headNumber.hi-1,true⟩ := by
  decide +kernel

section Written
variable {m : Menu} {P Q : LawPacket m}

example (e : P.rates.rate false Eight.leaf 0 = leafRate) :
    TermFacts headCell (tickHead P.rates.rate) := by
  with_reducible exact head_cell_facts (P := P) e

/-- error: Application type mismatch: The argument
  e
-/
#guard_msgs (substring := true) in
/-- The leaf rate of another packet. -/
example (e : Q.rates.rate false Eight.leaf 0 = leafRate) :
    TermFacts headCell (tickHead P.rates.rate) := by
  with_reducible exact head_cell_facts (P := P) e

/-- error: Application type mismatch: The argument
  e
-/
#guard_msgs (substring := true) in
/-- The leaf rate of depth one. -/
example (e : P.rates.rate false Eight.leaf 1 = leafRate) :
    TermFacts headCell (tickHead P.rates.rate) := by
  with_reducible exact head_cell_facts (P := P) e

/-- error: Application type mismatch: The argument
  e
-/
#guard_msgs (substring := true) in
/-- The leaf rate of the masked mode. -/
example (e : P.rates.rate true Eight.leaf 0 = leafRate) :
    TermFacts headCell (tickHead P.rates.rate) := by
  with_reducible exact head_cell_facts (P := P) e
end Written

end
end Domino.Motif.Bind.HeadControls
