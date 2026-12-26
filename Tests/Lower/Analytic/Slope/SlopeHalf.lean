module

public import Growth1324.Lower.Analytic.Slope.PositiveSlope

/-! # Controls for the second slope test

Sections 1 and 2 are proved statements. Section 3 holds terms that must be refused. Each refusal
pins part of the error message, so an unknown name or a timeout does not count. Where a refusal
runs at reducible transparency, the twins use it too.

The cells in section 1 are invented small numbers. None comes from a table. -/
@[expose] public section

namespace Domino.Motif.Bind.LineControls
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

/-! ## 1. The two cells, with free factor cells -/

/-- The promoted part of the old total, at any factor cells. -/
def oldPart (F : Factors 8) (B : Compact.Cell (12+8)) (z g : Terms 8) : Compact.Cell (12+8) :=
  contract6 F (joinTerms B z g)

/-- The promoted part of the new total, at any factor cells. -/
def newPart (F : Factors 8) (B : Compact.Cell (12+8)) (z g : Terms 8) : Compact.Cell (12+8) :=
  contract6 F z+B*contract6 F g

section Tie
variable (m : Menu) (t : Ticks) (B : Compact.Cell (12+8)) (z g : Terms 8)
  (e : ℕ → Forest → Terms 8) (k : Terms 8)

/-- `oldPart` at the actual factor cells is the promoted part of `seenTotal`. -/
theorem old_tie : SeenJoin.seenTotal m t (joinTerms B z g) e k =
    oldPart SeenJoin.seenFactors B z g+SeenJoin.stoppedCell m t SeenJoin.seenFactors e+
      contract6 SeenJoin.seenFactors k := rfl

/-- `newPart` at the actual factor cells is the promoted part of `lineTotal`. The other two parts
are the same as in `old_tie`. -/
theorem new_tie : SeenJoin.lineTotal m t B z g e k =
    newPart SeenJoin.seenFactors B z g+SeenJoin.stoppedCell m t SeenJoin.seenFactors e+
      contract6 SeenJoin.seenFactors k := rfl

end Tie

/-- The cell from `a` to `b` in whole units of the scale. -/
def units (a b : ℤ) : Compact.Cell (12+8) :=
  ⟨a*Compact.scale (12+8),b*Compact.scale (12+8),true⟩

/-- `c` in the first coordinate and zero in the other five. -/
def lone (c : Compact.Cell (12+8)) (i : Fin 6) : Compact.Cell (12+8) :=
  if i = 0 then c else Compact.Cell.zero

/-- Factor cells with value `c`, marker derivative `n` and no vertical derivative. -/
def factors (c n : Compact.Cell (12+8)) : Factors 8 :=
  ⟨lone c,lone n,fun _ ↦ Compact.Cell.zero⟩

def terms (v s : Compact.Cell (12+8)) : Terms 8 := ⟨lone v,lone s⟩

theorem times_zero {p : ℕ} {c : Compact.Cell p} (h : c.ok = true) :
    c*Compact.Cell.zero = Compact.Cell.zero := by
  change Compact.Cell.times c Compact.Cell.zero = Compact.Cell.zero
  simp [Compact.Cell.times,Compact.Cell.zero,Compact.Cell.constant,h]

theorem plus_zero {p : ℕ} (c : Compact.Cell p) : c+Compact.Cell.zero = c := by
  change Compact.Cell.plus c Compact.Cell.zero = c
  simp [Compact.Cell.plus,Compact.Cell.zero,Compact.Cell.constant]

/-- Without a vertical derivative the line speed drops out. -/
theorem contract_factors (c n : Compact.Cell (12+8)) (a : Terms 8) :
    contract6 (factors c n) a = addSix fun i ↦ lone n i*a.val i+lone c i*a.slope i := by
  unfold contract6 factors
  simp only [times_zero (scaledSpeed 8).ok,plus_zero]

/-- The old test accepts and the new one refuses. Marker derivative from 1 to 3, value -1 at
anchor zero, value 1 on the fixed line, anchor 1, and 1 for the remaining parts. -/
theorem old_only :
    oldPart (factors (units 0 0) (units 1 3)) (units 1 1) (terms (units (-1) (-1)) (units 0 0))
        (terms (units 1 1) (units 0 0))+units 1 1 = units 1 1 ∧
      newPart (factors (units 0 0) (units 1 3)) (units 1 1) (terms (units (-1) (-1)) (units 0 0))
        (terms (units 1 1) (units 0 0))+units 1 1 = units (-1) 3 := by
  unfold oldPart newPart
  simp only [contract_factors]
  constructor <;> decide +kernel

/-- The new test accepts and the old one refuses. Value 1 and value slope 1 on the fixed line
cancel through the factors 1 and -1, and the anchor runs from 1 to 2. -/
theorem new_only :
    oldPart (factors (units (-1) (-1)) (units 1 1)) (units 1 2) (terms (units 0 0) (units 0 0))
        (terms (units 1 1) (units 1 1))+units 1 1 = units 0 2 ∧
      newPart (factors (units (-1) (-1)) (units 1 1)) (units 1 2) (terms (units 0 0) (units 0 0))
        (terms (units 1 1) (units 1 1))+units 1 1 = units 1 1 := by
  unfold oldPart newPart
  simp only [contract_factors]
  constructor <;> decide +kernel

/-- What the integer test says about the four cells above. -/
theorem verdicts : passes (units 1 1) = true ∧ passes (units (-1) 3) = false ∧
    passes (units 0 2) = false := by
  decide +kernel

/-- All cells of `old_only` and `new_only` contain 1. The refusals are losses of width. They do
not say that the number is not positive. -/
theorem same_number : (units 1 1).Holds 1 ∧ (units (-1) 3).Holds 1 ∧ (units 0 2).Holds 1 := by
  norm_num [Compact.Cell.Holds,units,Compact.scale]

/-! ## 2. Sign, flag and premises -/

/-- A cell and its negative never both pass. -/
theorem wrong_sign {p : ℕ} {c : Compact.Cell p} (h : passes c = true) : passes (-c) = false := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  change (c.ok && decide (0 < -c.hi ∧ -c.hi ≤ -c.lo)) = false
  rw [Bool.and_eq_false_iff]
  right
  exact decide_eq_false fun k ↦ by omega

section Law
variable {m : Menu} {P Q : LawPacket m}

/-- A total cell below zero refutes the conclusion of `LineHalf.rising`. -/
theorem below_zero {f : Frozen m} {t : Ticks} (hf : Binds f t) (g : readyTicks m t = true)
    {B : Compact.Cell (12+8)} {z l k : Terms 8} {e : ℕ → Forest → Terms 8}
    (p : Bound (SeenJoin.lineCell B z l)
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (e d u) (eventSource false u d))
    (h : TermFacts k (tickHead t)) (low : (SeenJoin.lineTotal m t B z l e k).hi < 0) :
    ¬ Join.Rising f := by
  intro up
  have b := (SeenJoin.lineTotalBound f hf g p s h).mem.2
  have c : ((SeenJoin.lineTotal m t B z l e k).hi : ℝ) < 0 := by exact_mod_cast low
  exact absurd (b.trans_lt c) (mul_pos up (Compact.Cell.pos _)).le.not_gt

/-- An anchor cell that is marked invalid is never accepted, whatever the numbers are. -/
theorem invalid_anchor {t : Ticks} {B : Compact.Cell (12+8)} {z l k : Terms 8}
    {e : ℕ → Forest → Terms 8} (h : B.ok = false) :
    passes (SeenJoin.lineTotal m t B z l e k) = false := by
  have o : (SeenJoin.lineTotal m t B z l e k).ok = false := by
    change ((((contract6 SeenJoin.seenFactors z).ok &&
      (B.ok && (contract6 SeenJoin.seenFactors l).ok)) &&
      (SeenJoin.stoppedCell m t SeenJoin.seenFactors e).ok) &&
      (contract6 SeenJoin.seenFactors k).ok) = false
    simp [h]
  simp [passes,o]

/-- The facts of `SeenHalf` and an accepted new test suffice. -/
def ofSeen (h : SeenHalf P)
    (ok : passes (lineOf m P.rates.rate (sliceCell m P.rates.rate h.low h.near h.far)
      h.jets h.stopped h.head) = true) : LineHalf P :=
  LineHalf.ofSlices h.ready h.slices h.menu h.jetFacts h.stoppedFacts h.headFacts ok

/-- The three-slice route tests the three-slice cell. -/
theorem ofSeen_anchor (h : SeenHalf P)
    (ok : passes (lineOf m P.rates.rate (sliceCell m P.rates.rate h.low h.near h.far)
      h.jets h.stopped h.head) = true) :
    (ofSeen h ok).anchor = sliceCell m P.rates.rate h.low h.near h.far := rfl

/-- The other direction needs three slice tables, because `LineHalf` does not store them. -/
def toSeen (h : LineHalf P) {low near far : SliceTable 20} (slices : TwelveFacts m low near far)
    (ok : passes (SeenJoin.seenTotal m P.rates.rate
      (seenTerms m P.rates.rate low near far h.jets) h.stopped h.head) = true) :
    SeenHalf P where
  ready := h.ready
  low := low
  near := near
  far := far
  slices := slices
  N := h.N
  menu := h.menu
  jets := h.jets
  jetFacts := h.jetFacts
  stopped := h.stopped
  stoppedFacts := h.stoppedFacts
  head := h.head
  headFacts := h.headFacts
  accepted := ok

/-- The conclusion has the type that the heavy half of `Av1324.SplitLaw` takes. -/
theorem heavy (h : LineHalf P) : ¬ P.law.Small Av1324.growthTarget⁻¹ :=
  Av1324.heavy_of_slope h.rising

section Split
variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B}
  {x y : κ → ℝ} {r : ℝ}

/-- `splitAtTarget` with the other slope half. Both halves are premises. -/
def split (F : Finite80 P A x y r) (h : LineHalf P) : Av1324.SplitLaw where
  menu := m
  law := P.law
  light low := by
    rw [← Av1324.reciprocal_eq]
    exact F.small low
  heavy := heavy h

theorem split_law (F : Finite80 P A x y r) (h : LineHalf P) : (split F h).law = P.law := rfl

end Split

/-! ## 3. Refused terms -/

/-! ### Another law on the same menu -/

/--
error: Type mismatch
  LineHalf.rising h
has type
  Join.Rising Q.law
but is expected to have type
  Join.Rising P.law
-/
#guard_msgs in
example (h : LineHalf Q) : Join.Rising P.law := by with_reducible exact h.rising

example (h : LineHalf P) : Join.Rising P.law := by with_reducible exact h.rising

section Split
variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B}
  {x y : κ → ℝ} {r : ℝ}

/-- error: Application type mismatch: The argument
  other
-/
#guard_msgs (substring := true) in
example (F : Finite80 P A x y r) (other : LineHalf Q) : Av1324.SplitLaw := by
  with_reducible exact split F other

example (F : Finite80 P A x y r) (h : LineHalf P) : Av1324.SplitLaw := by
  with_reducible exact split F h

end Split

/-! ### Missing evidence -/

/-- error: Fields missing: `accepted` -/
#guard_msgs (substring := true) in
example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, anchorFacts := h.anchorFacts, N := h.N
    menu := h.menu, jets := h.jets, jetFacts := h.jetFacts, stopped := h.stopped
    stoppedFacts := h.stoppedFacts, head := h.head, headFacts := h.headFacts }

/-- error: Fields missing: `anchorFacts` -/
#guard_msgs (substring := true) in
example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, N := h.N
    menu := h.menu, jets := h.jets, jetFacts := h.jetFacts, stopped := h.stopped
    stoppedFacts := h.stoppedFacts, head := h.head, headFacts := h.headFacts
    accepted := h.accepted }

/-- error: Fields missing: `jetFacts` -/
#guard_msgs (substring := true) in
example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, anchorFacts := h.anchorFacts, N := h.N
    menu := h.menu, jets := h.jets, stopped := h.stopped
    stoppedFacts := h.stoppedFacts, head := h.head, headFacts := h.headFacts
    accepted := h.accepted }

/-- error: Fields missing: `headFacts` -/
#guard_msgs (substring := true) in
example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, anchorFacts := h.anchorFacts, N := h.N
    menu := h.menu, jets := h.jets, jetFacts := h.jetFacts, stopped := h.stopped
    stoppedFacts := h.stoppedFacts, head := h.head, accepted := h.accepted }

/-- error: Fields missing: `stoppedFacts` -/
#guard_msgs (substring := true) in
example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, anchorFacts := h.anchorFacts, N := h.N
    menu := h.menu, jets := h.jets, jetFacts := h.jetFacts, stopped := h.stopped
    head := h.head, headFacts := h.headFacts, accepted := h.accepted }

example (h : LineHalf P) : LineHalf P :=
  { ready := h.ready, anchor := h.anchor, anchorFacts := h.anchorFacts, N := h.N
    menu := h.menu, jets := h.jets, jetFacts := h.jetFacts, stopped := h.stopped
    stoppedFacts := h.stoppedFacts, head := h.head, headFacts := h.headFacts
    accepted := h.accepted }

/-! ### The anchor cell must enclose the total of the packet's own law -/

example (g : readyTicks m P.rates.rate = true) {B : Compact.Cell (12+8)}
    (hb : Bound B (betaV P.law actual.point.2.1)) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    Bound (SeenJoin.lineCell B
        (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
          fun j ↦ rowAt z 0 j.1 j.2)
        (termsOf (gammaOf z)))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal P.law r)) actual.marker) := by
  with_reducible exact anchor_line_slope P g hb j sub

/-- error: Application type mismatch: The argument
  hb
-/
#guard_msgs (substring := true) in
example (g : readyTicks m P.rates.rate = true) {B : Compact.Cell (12+8)}
    (hb : Bound B (betaV Q.law actual.point.2.1)) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    Bound (SeenJoin.lineCell B
        (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
          fun j ↦ rowAt z 0 j.1 j.2)
        (termsOf (gammaOf z)))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal P.law r)) actual.marker) := by
  with_reducible exact anchor_line_slope P g hb j sub

/-! ### The other test, the other sign, other ticks and other events -/

/-- error: Application type mismatch: The argument
  h.accepted
-/
#guard_msgs (substring := true) in
example (h : SeenHalf P) : LineHalf P := by with_reducible exact ofSeen h h.accepted

example (h : SeenHalf P)
    (ok : passes (lineOf m P.rates.rate (sliceCell m P.rates.rate h.low h.near h.far)
      h.jets h.stopped h.head) = true) :
    LineHalf P := by with_reducible exact ofSeen h ok

section Parts
variable {f : Frozen m} {t t' : Ticks} {B : Compact.Cell (12+8)} {z l k : Terms 8}
  {e : ℕ → Forest → Terms 8}
  (hf : Binds f t) (g : readyTicks m t = true)
  (p : Bound (SeenJoin.lineCell B z l)
    (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
  (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
    TermFacts (e d u) (eventSource false u d))
  (h : TermFacts k (tickHead t)) (ok : passes (SeenJoin.lineTotal m t B z l e k) = true)

include hf g p s h ok in
theorem parts : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive f hf g p s h ok

include hf g p s h in
/-- error: Application type mismatch: The argument
  neg
-/
#guard_msgs (substring := true) in
example (neg : passes (-SeenJoin.lineTotal m t B z l e k) = true) : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive f hf g p s h neg

include hf g p s ok in
/-- error: Application type mismatch: The argument
  h'
-/
#guard_msgs (substring := true) in
example (h' : TermFacts k (tickHead t')) : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive f hf g p s h' ok

include hf g p s h ok in
example : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive (t := t) f hf g p s h ok

include g p s h ok in
/-- error: Application type mismatch: The argument
  hf'
-/
#guard_msgs (substring := true) in
example (hf' : Binds f t') : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive (t := t) f hf' g p s h ok

include hf g p h ok in
/-- error: Application type mismatch: The argument
  s'
-/
#guard_msgs (substring := true) in
example (s' : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
    TermFacts (e d u) (eventSource true u d)) : Join.Rising f := by
  with_reducible exact SeenJoin.linePositive f hf g p s' h ok

end Parts
end Law

end
end Domino.Motif.Bind.LineControls
