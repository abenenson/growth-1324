module

public import Growth1324.Lower.Analytic.Slope.PositiveSlope
public import Growth1324.Lower.Analytic.Slope.Turn.TurnData

/-! # Rows from turn jets, and one number per stopped row

Requires `autoImplicit = false`.

* Section 1: `stoppedTerms` and `promotedTerms`, twelve cells of one row from the jets of one site.
* Section 2: each stopped row is contracted to ONE cell. Prices and the sum over rows come after that.
* Section 3: the same sum over disjoint pages, and stored numbers.
* Section 4: `LineHalf` from one anchor table, one cell around the anchor total, and one closed test.

Every table, cell, guard and accepted test is a premise. None is supplied here. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Forest Station Spatial Arith Filter Topology
noncomputable section

/-! ## 1. Terms of one row -/

section Terms
variable {q : ℕ} {N : Finset Forest} {z : Arith.Site (SJet (12+q))} {d : ℕ} {u : Forest}

/-- Twelve cells of the stopped event. The slot is `K`. The slope cell has both partials. -/
def stoppedOf (z : Arith.Site (SJet (12+q))) (d : ℕ) (u : Forest) : Terms q :=
  termsOf (states z u (some d)).K

/-- No stored cell: the stopped row is a component of the exact recursion at the turn. -/
theorem stoppedTerms (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (stoppedOf z d u) (eventSource false u d) := by
  have v := ((jetSound (12+q)).exactRel h.site h.red u hu (some d) hd).K
  rw [exact_point] at v
  exact termsBound (F := fun x ↦ (exactModel x (some d) u).K) v

/-- Twelve cells of the promoted event. The outer anchor is `(some d,true,u)`, the row's own depth. -/
def promotedOf (z : Arith.Site (SJet (12+q))) (d : ℕ) (u : Forest) : Terms q :=
  termsOf (rowAt z (z.anchor (some d) true u) d u)

/-- The size is fixed along the line, so the free outer anchor is the true one. -/
theorem promoted_line (d : ℕ) (r : ℝ) (u : Forest) :
    Eight.pack (rowSix (anchored (some d) true u sizeT) (axisLine r) d u) = eventSource true u d r := by
  cases u with
  | nil => rfl
  | node c a => rfl

theorem promotedTerms (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) :
    TermFacts (promotedOf z d u) (eventSource true u d) := by
  have v := (jetSound (12+q)).rowRel h.site h.red h.common h.depth
    (h.site.anchor (some d) hd true u hu) hd u hu
  change VecRel Follow (rowAt z (z.anchor (some d) true u) d u)
    (rowAt pointSite (fun _ ↦ anchored (some d) true u sizeT) d u) at v
  rw [row_point] at v
  have e : (fun r ↦ Eight.pack (rowSix (anchored (some d) true u sizeT) (axisLine r) d u)) =
      eventSource true u d := funext fun r ↦ promoted_line d r u
  rw [← e]
  exact termsBound (F := fun x ↦ rowSix (anchored (some d) true u sizeT) x d u) v
end Terms

/-! ## 2. One number per stopped row -/

section Laws
variable {m : Menu} (f : Frozen m) {t : Ticks}

theorem rowReady (g : readyTicks m t = true) {d : ℕ} {u : Forest} (hd : d ∈ Finset.range 5)
    (hu : u ∈ m.labels.erase .nil) : rowGuard t d u = true := by
  simp only [readyTicks,decide_eq_true_eq] at g
  exact g d hd u hu

/-- The response slope of one stopped row at the turn. -/
abbrev stoppedSlope (d : ℕ) (u : Forest) : ℝ :=
  deriv (itemAlong axisLine false u d) actual.marker

/-- The contraction over six coordinates and two partials happens inside the row. No price occurs. -/
def stoppedNumber (z : Arith.Site (SJet (12+8))) (d : ℕ) (u : Forest) : Compact.Cell (12+8) :=
  contract6 SeenJoin.seenFactors (stoppedOf z d u)

theorem stoppedNumberBound {N : Finset Forest} {z : Arith.Site (SJet (12+8))} {d : ℕ} {u : Forest}
    (h : JetFacts N z) (hd : d < 5) (hu : u ∈ N) (ne : u ≠ .nil) :
    Bound (stoppedNumber z d u) (stoppedSlope d u) :=
  eventBound completedFactors ne (stoppedTerms h hd hu)

/-- One adjustment times one number, over the nonempty labels at five depths. -/
def numberSum (m : Menu) (t : Ticks) (c : ℕ → Forest → Compact.Cell (12+8)) : Compact.Cell (12+8) :=
  collect (Finset.range 5) fun d ↦ collect (m.labels.erase .nil) fun u ↦
    (fromTicks t d u).adjust*c d u

/-- `stoppedCell` reads its twelve cells per row only through this number. -/
theorem stoppedCell_eq (F : Factors 8) (e : ℕ → Forest → Terms 8) :
    SeenJoin.stoppedCell m t F e = numberSum m t fun d u ↦ contract6 F (e d u) := rfl

/-- So `lineTotal` with the stopped rows of a site sees one number per row. -/
theorem lineTotal_eq (B : Compact.Cell (12+8)) (a g k : Terms 8) (z : Arith.Site (SJet (12+8))) :
    SeenJoin.lineTotal m t B a g (stoppedOf z) k =
      SeenJoin.lineCell B a g+numberSum m t (stoppedNumber z)+
        contract6 SeenJoin.seenFactors k := rfl

theorem numberBound (hf : Binds f t) (g : readyTicks m t = true)
    {c : ℕ → Forest → Compact.Cell (12+8)}
    (h : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil, Bound (c d u) (stoppedSlope d u)) :
    Bound (numberSum m t c) (∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
      (f.rates d).adjust u*stoppedSlope d u) := by
  unfold numberSum
  refine collectBound fun d hd ↦ collectBound fun u hu ↦ ?_
  have l : Listed f d u := ⟨hd,hu⟩
  exact (SeenJoin.adjustBound f l (priceFromTicks hf l (rowReady g hd hu))).mul (h d hd u hu)

/-- The full slope from one cell for the promoted part, one number per stopped row and one head cell.
Each of the three parts of `slope_split` is used once. -/
theorem numberTotal (hf : Binds f t) (g : readyTicks m t = true) {A H : Compact.Cell (12+8)}
    {c : ℕ → Forest → Compact.Cell (12+8)}
    (p : Bound A (deriv (fun r ↦ responseMap (axisLine r,promotedTotal f r)) actual.marker))
    (s : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil, Bound (c d u) (stoppedSlope d u))
    (k : Bound H (deriv (knownAlong f (beta8 f actual.point.2.1) axisLine) actual.marker)) :
    Bound (A+numberSum m t c+H) (endpointSlope f (beta8 f actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) := by
  rw [SeenJoin.slope_split f]
  exact (p.add (numberBound f hf g s)).add k

/-! ## 3. Pages and stored numbers -/

/-- A stored cell around a proved one. The Boolean compares four integers. -/
theorem rowWiden {q : ℕ} {a b : Compact.Cell q} {r : ℝ} (h : Bound a r)
    (w : (b.ok && decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)) = true) : Bound b r := by
  obtain ⟨o,e⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨l,v⟩ := of_decide_eq_true e
  exact ⟨o,((Int.cast_le (R := ℝ)).mpr l).trans h.mem.1,h.mem.2.trans ((Int.cast_le (R := ℝ)).mpr v)⟩

variable {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}

def numberPages (I : Finset ι) (R : ι → Finset (ℕ × Forest)) (t : Ticks)
    (c : ℕ → Forest → Compact.Cell (12+8)) : Compact.Cell (12+8) :=
  pageCell I R fun j ↦ (fromTicks t j.1 j.2).adjust*c j.1 j.2

/-- `Pages` has the two fields that exclude a missing row and a repeated row. -/
theorem numberPagesBound (hf : Binds f t) (g : readyTicks m t = true) (v : Pages (seenRows m) I R)
    {c : ℕ → Forest → Compact.Cell (12+8)}
    (h : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil, Bound (c d u) (stoppedSlope d u)) :
    Bound (numberPages I R t c) (∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil,
      (f.rates d).adjust u*stoppedSlope d u) := by
  have e : (∑ j ∈ seenRows m, (f.rates j.1).adjust j.2*stoppedSlope j.1 j.2) =
      ∑ d ∈ Finset.range 5, ∑ u ∈ m.labels.erase .nil, (f.rates d).adjust u*stoppedSlope d u := by
    unfold seenRows
    exact Finset.sum_product ..
  rw [← e]
  unfold numberPages
  refine pageBound v fun k hk j hj ↦ ?_
  have i : j ∈ seenRows m := by
    rw [v.cover]
    exact Finset.mem_biUnion.mpr ⟨k,hk,hj⟩
  obtain ⟨hd,hu⟩ := Finset.mem_product.mp i
  have l : Listed f j.1 j.2 := ⟨hd,hu⟩
  exact (SeenJoin.adjustBound f l (priceFromTicks hf l (rowReady g hd hu))).mul (h j.1 hd j.2 hu)
end Laws

end
end Domino.Motif.Eight.Trajectory

/-! ## 4. The slope half from one anchor table -/

namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

variable {m : Menu} {P : LawPacket m}

/-- `LineHalf` with the jets and the stopped rows derived. Compared with the fields of `LineHalf`,
`jets`, `jetFacts`, `stopped` and `stoppedFacts` are replaced by one anchor table with `AnchorCells`
and by the closed test `turnTest`. The cell `B` around the anchor total stays a premise. -/
def LineHalf.ofCells (ready : readyTicks m P.rates.rate = true)
    (B : Compact.Cell (12+8)) (anchorFacts : Bound B (betaV P.law actual.point.2.1))
    (a : Eight.Arith.Det.AnchorTable) (cells : Eight.Arith.Det.AnchorCells m.labels a)
    (turn : turnTest = true)
    (head : Terms 8) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (lineOf m P.rates.rate B (turnSite a) (stoppedOf (turnSite a)) head) = true) :
    LineHalf P where
  ready := ready
  anchor := B
  anchorFacts := anchorFacts
  N := m.labels
  menu := Finset.Subset.refl _
  jets := turnSite a
  jetFacts := turnFacts (needs_labels m) cells turn
  stopped := stoppedOf (turnSite a)
  stoppedFacts := fun _ hd _ hu ↦ stoppedTerms (turnFacts (needs_labels m) cells turn)
    (mem_range.mp hd) (mem_erase.mp hu).2
  head := head
  headFacts := headFacts
  accepted := accepted

end
end Domino.Motif.Bind
