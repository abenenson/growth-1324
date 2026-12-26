module

public import Tests.Support.Lower.HalfFromInterval
public import Tests.Support.Lower.FiveCaps

/-! # Controls for the box around the anchor total

Sections 1 to 3 are proved statements about the box, its pages and its flag. Section 4 holds terms that
must be refused. Each refusal pins part of the error message, and the refused applications use reducible
transparency. Section 1 uses one pair of integer rates in both orders. -/
@[expose] public section

namespace Domino.Motif.Bind.BoxControls
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

/-! ## 1. Absolute values -/

/-- A sign change, a positive cell, a negative cell and an invalid cell. -/
theorem absolute : absCell (⟨-5,3,true⟩ : Compact.Cell 20) = ⟨0,5,true⟩ ∧
    absCell (⟨2,3,true⟩ : Compact.Cell 20) = ⟨2,3,true⟩ ∧
    absCell (⟨-3,-2,true⟩ : Compact.Cell 20) = ⟨2,3,true⟩ ∧
    (absCell (⟨2,3,false⟩ : Compact.Cell 20)).ok = false := by
  decide +kernel

/-- The first log cell is unchanged by absolute value. The reversed log cell is negative with positive absolute lower bound. -/
theorem tickPair : absCell (logTicks 15233849765520000 13962428658110000) =
      logTicks 15233849765520000 13962428658110000 ∧
    (logTicks 13962428658110000 15233849765520000).hi < 0 ∧
    0 < (absCell (logTicks 13962428658110000 15233849765520000)).lo := by
  decide +kernel

/-- Signed tolls do not bound a sum of states between 0 and 1. The tolls 1 and -1 add up to 0, the
states 1 and 0 give 1, and the absolute tolls give 2. -/
theorem signed_fails : ∃ (toll state : Fin 2 → ℝ), (∀ i, state i ∈ Set.Icc (0:ℝ) 1) ∧
    ¬ |∑ i, toll i*state i| ≤ (∑ i, toll i)*1 ∧ |∑ i, toll i*state i| ≤ (∑ i, |toll i|)*1 := by
  refine ⟨![1,-1],![1,0],fun i ↦ ?_,?_,?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

/-! ## 2. Pages -/

section Pages
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {rows : Finset α} {I : Finset ι}
  {R : ι → Finset α} {k l : ι}

/-- Leaving out a nonempty page destroys the cover. -/
theorem dropped_page (c : Pages rows I R) (hk : k ∈ I) (ne : (R k).Nonempty) :
    ¬ Pages rows (I.erase k) R := by
  intro e
  obtain ⟨j,hj⟩ := ne
  have r : j ∈ (I.erase k).biUnion R := by
    rw [← e.cover,c.cover]
    exact mem_biUnion.mpr ⟨k,hk,hj⟩
  obtain ⟨n,hn,hm⟩ := mem_biUnion.mp r
  obtain ⟨no,yes⟩ := mem_erase.mp hn
  exact disjoint_left.mp (c.apart yes hk no) hm hj

omit [DecidableEq ι] in
/-- Two equal nonempty pages are never disjoint, so a row cannot be paid twice. -/
theorem repeated_page (hk : k ∈ I) (hl : l ∈ I) (no : k ≠ l) (same : R k = R l)
    (ne : (R k).Nonempty) : ¬ Pages rows I R := by
  intro c
  obtain ⟨j,hj⟩ := ne
  exact disjoint_left.mp (c.apart hk hl no) hj (same ▸ hj)

end Pages

/-! ## 3. The flag and the size of the box -/

/-- An invalid toll cell makes the box invalid. -/
theorem invalid_mass {M : Compact.Cell (12+8)} (h : M.ok = false) : (totalBox M).ok = false := by
  change (true && (M.ok && (fineCell 8 BlockDiv.cutReadCell).ok)) = false
  rw [h]
  rfl

/-- So the slope test refuses it, whatever the numbers are. -/
theorem invalid_refused {m : Menu} {t : Ticks} {M : Compact.Cell (12+8)} {z l k : Terms 8}
    {e : ℕ → Forest → Terms 8} (h : M.ok = false) :
    passes (SeenJoin.lineTotal m t (totalBox M) z l e k) = false := by
  have o : (SeenJoin.lineTotal m t (totalBox M) z l e k).ok = false := by
    change ((((contract6 SeenJoin.seenFactors z).ok &&
      ((totalBox M).ok && (contract6 SeenJoin.seenFactors l).ok)) &&
      (SeenJoin.stoppedCell m t SeenJoin.seenFactors e).ok) &&
      (contract6 SeenJoin.seenFactors k).ok) = false
    simp [invalid_mass h]
  simp [passes,o]

/-- The lower end of the box is 0. The box alone never shows that the anchor total is positive. -/
theorem never_positive (M : Compact.Cell (12+8)) : passes (totalBox M) = false := by
  change ((totalBox M).ok && decide ((0:ℤ) < 0 ∧ (0:ℤ) ≤ (totalBox M).hi)) = false
  simp

/-! ## 4. Refused terms -/

section Law
variable {m : Menu} {P Q : LawPacket m} {ι : Type} {I : Finset ι} {R : ι → Finset (ℕ × Forest)}

example (g : readyTicks m P.rates.rate = true) (c : Pages (seenRows m) I R) :
    Bound (totalBox (massCell P.rates.rate I R)) (betaV P.law actual.point.2.1) := by
  with_reducible exact boxFacts g c

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (g : readyTicks m P.rates.rate = true) (c : Pages (seenRows m) I R) :
    Bound (totalBox (massCell P.rates.rate I R)) (betaV Q.law actual.point.2.1) := by
  with_reducible exact boxFacts g c

/-- error: Application type mismatch: The argument
  c
-/
#guard_msgs (substring := true) in
example (g : readyTicks m P.rates.rate = true) {rows : Finset (ℕ × Forest)} (c : Pages rows I R) :
    Bound (totalBox (massCell P.rates.rate I R)) (betaV P.law actual.point.2.1) := by
  with_reducible exact boxFacts g c

/-- Everything that `LineHalf.ofBox` needs, and the conclusion of the slope half from it. -/
theorem halfOfBox (ready : readyTicks m P.rates.rate = true) (pages : Pages (seenRows m) I R)
    {N : Finset Forest} (menu : m.labels ⊆ N) {jets : Arith.Site (SJet (12+8))}
    (jetFacts : JetFacts N jets) {stopped : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (stopped d u) (eventSource false u d))
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (lineOf m P.rates.rate (totalBox (massCell P.rates.rate I R))
      jets stopped head) = true) : Join.Rising P.law :=
  (LineHalf.ofBox ready pages menu jetFacts stoppedFacts headFacts accepted).rising

example (ready : readyTicks m P.rates.rate = true) (pages : Pages (seenRows m) I R)
    {N : Finset Forest} (menu : m.labels ⊆ N) {jets : Arith.Site (SJet (12+8))}
    (jetFacts : JetFacts N jets) {stopped : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (stopped d u) (eventSource false u d))
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (lineOf m P.rates.rate (totalBox (massCell P.rates.rate I R))
      jets stopped head) = true) : Join.Rising P.law := by
  with_reducible exact halfOfBox ready pages menu jetFacts stoppedFacts headFacts accepted

/-- error: Application type mismatch: The argument
  accepted
-/
#guard_msgs (substring := true) in
example (ready : readyTicks m P.rates.rate = true) (pages : Pages (seenRows m) I R)
    {N : Finset Forest} (menu : m.labels ⊆ N) {jets : Arith.Site (SJet (12+8))}
    (jetFacts : JetFacts N jets) {stopped : ℕ → Forest → Terms 8}
    (stoppedFacts : ∀ d ∈ Finset.range 5, ∀ u ∈ m.labels.erase .nil,
      TermFacts (stopped d u) (eventSource false u d))
    {head : Terms 8} (headFacts : TermFacts head (tickHead P.rates.rate))
    {M : Compact.Cell (12+8)}
    (accepted : passes (lineOf m P.rates.rate M jets stopped head) = true) : Join.Rising P.law := by
  with_reducible exact halfOfBox ready pages menu jetFacts stoppedFacts headFacts accepted

end Law

end
end Domino.Motif.Bind.BoxControls
