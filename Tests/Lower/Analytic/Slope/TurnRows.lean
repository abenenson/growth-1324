module

public import Growth1324.Lower.Analytic.Slope.Turn.TurnTable
public import Tests.Support.Lower.LabelSlopes
public import Tests.Lower.Analytic.RoundedTable

/-! # Controls for the turn site and its rows

Section 1 states what holds without any table premise. Section 2 shows what the remaining premises of
the slope half are. Sections 3 and 4 hold small numbers and terms that must be refused. Each refusal
in section 4 pins part of the error message. The positive controls there use the same transparency.

No number below is an anchor, a label of a table or a rate. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.TurnControls
open Forest Station Spatial Arith Filter Topology
noncomputable section

/-! ## 1. Statements without a table premise

`Det.seedTable` rounds the true anchors by floor and ceiling. It is not computable, so these statements
show that the premises of `turnFacts` can be met on every menu. They give no digits. -/

theorem seedFacts (m : Menu) : JetFacts m.labels (turnSite Det.seedTable) :=
  turnFacts (Bind.needs_labels m) (Det.seed_cells m.labels) turn_ok

theorem seedStopped (m : Menu) {d : ℕ} {u : Forest} (hd : d < 5) (hu : u ∈ m.labels) :
    TermFacts (stoppedOf (turnSite Det.seedTable) d u) (eventSource false u d) :=
  stoppedTerms (seedFacts m) hd hu

theorem seedPromoted (m : Menu) {d : ℕ} {u : Forest} (hd : d < 5) (hu : u ∈ m.labels) :
    TermFacts (promotedOf (turnSite Det.seedTable) d u) (eventSource true u d) :=
  promotedTerms (seedFacts m) hd hu

theorem seedNumber (m : Menu) {d : ℕ} {u : Forest} (hd : d < 5) (hu : u ∈ m.labels)
    (ne : u ≠ .nil) :
    Bound (stoppedNumber (turnSite Det.seedTable) d u) (stoppedSlope d u) :=
  stoppedNumberBound (seedFacts m) hd hu ne

/-- The jets for any computed table that encloses the anchors. -/
theorem tableFacts (m : Menu) {a : Det.AnchorTable} (ha : Det.AnchorCells m.labels a) :
    JetFacts m.labels (turnSite a) :=
  turnFacts (Bind.needs_labels m) ha turn_ok

/-! ## 2. What the slope half still needs

With the closed test proved, the premises are the ones listed here: the ratio guard, one cell around the
anchor total, the anchor data and its check for the largest label, the head, and the accepted test. -/

section Half
variable {m : Menu} {P : Bind.LawPacket m}

def halfOfData (ready : readyTicks m P.rates.rate = true)
    (B : Compact.Cell (12+8)) (anchorFacts : Bound B (betaV P.law actual.point.2.1))
    {j : ℕ} {D : Det.Data} (check : D.check j = true)
    (small : ∀ u ∈ m.labels, Checker.Direct.Cuts.nodes u ≤ j)
    (head : Terms 8) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (Bind.lineOf m P.rates.rate B (turnSite (fedTable j D))
      (stoppedOf (turnSite (fedTable j D))) head) = true) : Bind.LineHalf P :=
  Bind.LineHalf.ofCells ready B anchorFacts (fedTable j D) (fedCells check small) turn_ok
    head headFacts accepted

/-- The accepted test of `ofCells` reads each stopped row through one number. -/
theorem one_number (t : Ticks) (B : Compact.Cell (12+8)) (a : Det.AnchorTable) (k : Terms 8) :
    Bind.lineOf m t B (turnSite a) (stoppedOf (turnSite a)) k =
      SeenJoin.lineCell B
          (sumTerms (seenRows m) (fun j ↦ (fromTicks t j.1 j.2).toll)
            fun j ↦ rowAt (turnSite a) 0 j.1 j.2)
          (termsOf (gammaOf (turnSite a)))+
        numberSum m t (stoppedNumber (turnSite a))+contract6 SeenJoin.seenFactors k := rfl
end Half

/-! ## 3. Small numbers

### The closed test refuses bad inputs -/

/-- A cell that touches zero, or contains it, is refused as a divisor. A negative one is accepted. -/
example : jetTest ⟨flat ⟨0,1,true⟩⟩ = false ∧ jetTest ⟨flat ⟨-1,1,true⟩⟩ = false ∧
    jetTest ⟨flat ⟨-2,-1,true⟩⟩ = true := by decide +kernel

/-- A marker cell that contains zero does not pass the frame test. -/
example : Det.frameTest fixedJet ⟨coordinate ⟨-1,1,true⟩ true⟩ jetTest = false := by decide +kernel

/-- A value cell from -100 to 100 does not pass the elimination test. -/
example : turnFrame.solves jetTest
    ⟨coordinate ⟨-100*Compact.scale (12+8),100*Compact.scale (12+8),true⟩ false⟩ = false := by
  decide +kernel

/-! ### Price times stopped number, at scale ten, for four strict sign pairs and two intervals spanning zero

Left factor: the adjustment. Right factor: the one number of the row. Rounding is outward. -/

example : ((⟨2,3,true⟩ : Compact.Cell 1)*⟨4,5,true⟩) = ⟨0,2,true⟩ := by decide +kernel
example : ((⟨2,3,true⟩ : Compact.Cell 1)*⟨-5,-4,true⟩) = ⟨-2,0,true⟩ := by decide +kernel
example : ((⟨-3,-2,true⟩ : Compact.Cell 1)*⟨4,5,true⟩) = ⟨-2,0,true⟩ := by decide +kernel
example : ((⟨-3,-2,true⟩ : Compact.Cell 1)*⟨-5,-4,true⟩) = ⟨0,2,true⟩ := by decide +kernel
example : ((⟨-1,2,true⟩ : Compact.Cell 1)*⟨-3,4,true⟩) = ⟨-1,1,true⟩ := by decide +kernel
/-- A rejected input flag stays rejected. -/
example : ((⟨2,3,false⟩ : Compact.Cell 1)*⟨4,5,true⟩).ok = false := by decide +kernel

/-! ### Stored numbers must contain the computed ones -/

example : ((⟨1,4,true⟩ : Compact.Cell 1).ok && decide ((1:ℤ) ≤ 2 ∧ (3:ℤ) ≤ 4)) = true := by
  decide +kernel
/-- A stored cell with one end inside the computed cell is refused, and so is a false flag. -/
example : ((⟨1,2,true⟩ : Compact.Cell 1).ok && decide ((1:ℤ) ≤ 2 ∧ (3:ℤ) ≤ 2)) = false ∧
    ((⟨1,4,false⟩ : Compact.Cell 1).ok && decide ((1:ℤ) ≤ 2 ∧ (3:ℤ) ≤ 4)) = false := by
  decide +kernel

/-! ### No missing row and no repeated row -/

/-- Two rows on two pages. -/
example : Pages ({0,1} : Finset ℕ) ({0,1} : Finset ℕ) (fun k ↦ {k}) where
  cover := by decide
  apart := by
    intro i _ j _ h
    exact Finset.disjoint_singleton.mpr h

/-- One row on two pages is refused by `apart`. -/
example : ¬ Pages ({0} : Finset ℕ) ({0,1} : Finset ℕ) (fun _ ↦ {0}) := by
  intro h
  have e := h.apart (show (0:ℕ) ∈ (({0,1} : Finset ℕ) : Set ℕ) by simp)
    (show (1:ℕ) ∈ (({0,1} : Finset ℕ) : Set ℕ) by simp) (by decide)
  exact absurd (Finset.disjoint_singleton.mp e) (by decide)

/-- A dropped row is refused by `cover`. -/
example : ¬ Pages ({0,1} : Finset ℕ) ({0} : Finset ℕ) (fun k ↦ {k}) := by
  intro h
  exact absurd h.cover (by decide)

/-- Why it matters. Stopped numbers `4,2`, adjustments `-1/16,1/16`, promoted part `9/8`, head `-1`.
The true total is zero. Counting the second row twice, or dropping the first, gives a false positive. -/
example : (9/8:ℚ)+((-1/16)*4+(1/16)*2)-1 = 0 ∧ 0 < (9/8:ℚ)+((-1/16)*4+2*((1/16)*2))-1 ∧
    0 < (9/8:ℚ)+(1/16)*2-1 := by norm_num

/-- Both partials. `F(r,y) = 3r-ry` at `(1,2)` along slope `3`. The vertical partial changes the
sign. -/
example : (3-2:ℚ)+3*(-1) = -2 ∧ 0 < (3-2:ℚ) := by norm_num

/-! ## 4. Refused terms -/

section Refused
variable {q : ℕ} {N M : Finset Forest} {z : Arith.Site (SJet (12+q))} {d : ℕ} {u : Forest}

example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (stoppedOf z d u) (eventSource false u d) := by
  with_reducible exact stoppedTerms h hd hu

/-- The slot `K`, written out. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (termsOf (states z u (some d)).K) (eventSource false u d) := by
  have v : TermFacts (termsOf (states z u (some d)).K) (eventSource false u d) :=
    stoppedTerms h hd hu
  with_reducible exact v

/-- error: Type mismatch
  v
-/
#guard_msgs (substring := true) in
/-- The slot `W` in place of `K`. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (termsOf (states z u (some d)).W) (eventSource false u d) := by
  have v : TermFacts (termsOf (states z u (some d)).K) (eventSource false u d) :=
    stoppedTerms h hd hu
  with_reducible exact v

/-- error: Type mismatch
  stoppedTerms h hd hu
-/
#guard_msgs (substring := true) in
/-- A stopped row as a promoted one. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (stoppedOf z d u) (eventSource true u d) := by
  with_reducible exact stoppedTerms h hd hu

/-- The outer anchor of a promoted row, written out. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (termsOf (rowAt z (z.anchor (some d) true u) d u)) (eventSource true u d) := by
  have v : TermFacts (termsOf (rowAt z (z.anchor (some d) true u) d u)) (eventSource true u d) :=
    promotedTerms h hd hu
  with_reducible exact v

/-- error: Type mismatch
  v
-/
#guard_msgs (substring := true) in
/-- The unpromoted anchor as the outer anchor of a promoted row. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (termsOf (rowAt z (z.anchor (some d) false u) d u)) (eventSource true u d) := by
  have v : TermFacts (termsOf (rowAt z (z.anchor (some d) true u) d u)) (eventSource true u d) :=
    promotedTerms h hd hu
  with_reducible exact v

/-- error: Application type mismatch: The argument
  hu
-/
#guard_msgs (substring := true) in
/-- Membership is supplied in `M` when the jets require membership in `N`. -/
example (h : JetFacts N z) (hd : d < 5) (hu : u ∈ M) :
    TermFacts (stoppedOf z d u) (eventSource false u d) := by
  with_reducible exact stoppedTerms h hd hu

example (n : Needs N) {a : Det.AnchorTable} (ha : Det.AnchorCells N a) :
    JetFacts N (turnSite a) := by
  with_reducible exact turnFacts n ha turn_ok

/-- error: Application type mismatch: The argument
  ha
-/
#guard_msgs (substring := true) in
/-- Anchor cells on another label set. -/
example (n : Needs N) {a : Det.AnchorTable} (ha : Det.AnchorCells M a) :
    JetFacts N (turnSite a) := by
  with_reducible exact turnFacts n ha turn_ok

/-- error: Application type mismatch: The argument
  ha
has type
  Det.AnchorCells N a
but is expected to have type
  Det.AnchorCells N b
-/
#guard_msgs (substring := true) in
/-- The site of another table. -/
example (n : Needs N) {a b : Det.AnchorTable} (ha : Det.AnchorCells N a) :
    JetFacts N (turnSite b) := by
  with_reducible exact turnFacts n ha turn_ok
end Refused

end
end Domino.Motif.Eight.Trajectory.TurnControls
