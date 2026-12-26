module

public import Growth1324.Lower.FiniteHalf
public import Growth1324.Lower.Markers.Cells.FixedLineCells

/-! # Typed clients of the binder

The bound and enclosure theorems are conditional. No table, cell, jet or slope sign is supplied, and nothing
here is an endpoint bound by itself. The clients show that the two halves accept each other's
types at one packet `P`, with the bridge seam proved instead of assumed. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Arith Eight.Trajectory Eight.Spatial
noncomputable section

/-! ## The label closure of a menu -/

theorem labels_promoted (m : Menu) {f g : Forest} (h : Promotes f g) (hf : f ∈ m.labels) :
    g ∈ m.labels := by
  induction h with
  | refl => exact hf
  | step _ ih => exact m.closed _ ih

/-- A proper prefix is the gap before the next root. -/
theorem labels_prefix (m : Menu) {a b : Forest} (h : a.join b ∈ m.labels) : a ∈ m.labels := by
  cases b with
  | nil => rwa [Forest.join_nil] at h
  | node c d => exact m.internal _ h a (by simp [Context.gaps_join,Context.scan])

/-- The labels of every menu already have the closure property that the slices and jets use, so
`N = m.labels` is always allowed. -/
theorem needs_labels (m : Menu) : Needs m.labels where
  empty := m.empty
  kids u hu x hx := by
    cases u with
    | nil => simp [pairOf] at hx
    | node c a =>
      have p : c.join a ∈ m.labels := m.closed _ hu
      simp only [pairOf,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact labels_prefix m p
      exact labels_promoted m (promote_join _ _) p
  parts u hu x hx := by
    have e := (split_iff u x.1 x.2).mp hx
    rw [← e] at hu
    exact ⟨labels_prefix m hu,labels_promoted m (promote_join _ _) hu⟩

variable {m : Menu} (P : LawPacket m)

/-- `promoted_terms` without the seam premise. -/
theorem promoted_client_terms (g : readyTicks m P.rates.rate = true)
    {low near far : SliceTable 20} (h : TwelveFacts m low near far) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    TermFacts (joinTerms
      (tightOf (sourceCell m P.rates.rate low) (sourceCell m P.rates.rate near)
        (sourceCell m P.rates.rate far))
      (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
        fun j ↦ rowAt z 0 j.1 j.2)
      (termsOf (gammaOf z))) (promotedTotal P.law) :=
  promoted_terms P g h j (bridgeShape P.law) sub

/-- The same cells through the bridge's completed factors: an enclosure of the promoted part
of the response slope. It has no sign and it leaves out the debit and stopped channels. -/
theorem promoted_client_slope (g : readyTicks m P.rates.rate = true)
    {low near far : SliceTable 20} (h : TwelveFacts m low near far) {N : Finset Forest}
    {z : Arith.Site (SJet (12+8))} (j : JetFacts N z) (sub : m.labels ⊆ N) :
    Bound (contract6 (completed emptyEntry singleEntry lastEntry)
      (joinTerms
        (tightOf (sourceCell m P.rates.rate low) (sourceCell m P.rates.rate near)
          (sourceCell m P.rates.rate far))
        (sumTerms (seenRows m) (fun j ↦ (fromTicks P.rates.rate j.1 j.2).toll)
          fun j ↦ rowAt z 0 j.1 j.2)
        (termsOf (gammaOf z))))
      (deriv (fun r ↦ responseMap (axisLine r,promotedTotal P.law r)) actual.marker) :=
  contractBound completedFactors (promoted_client_terms P g h j sub) (promotedTotal_diff P.law)

variable {κ : Type} [Fintype κ] {B : Prices κ} {A : Assignment m B}
  {x y : κ → ℝ} {r : ℝ}

/-- Finite half and a positive slope, both at the packet `P`. The slope is a premise. -/
theorem slope_client (F : Finite80 P A x y r)
    (pos : 0 < endpointSlope P.law (beta8 P.law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    (11000001/1000000:ℝ) ≤ stanleyWilf1324 :=
  F.bound_of_heavy (crossing P pos)

/-- Finite half and the library's own finite test, both at the packet `P`. -/
theorem ticks_client (F : Finite80 P A x y r) {a : SourceData}
    (s : SourceFacts m P.rates.rate a) (ok : testTicks m P.rates.rate a = true) :
    (11000001/1000000:ℝ) ≤ stanleyWilf1324 :=
  F.bound_of_heavy (heavyTicks P s ok)

/-- Every site proof of the finite half refers to literally the packet's law. -/
theorem site_client (F : Finite80 P A x y r) (a : Fin 80) :
    SameRates (F.sites a).localTable P.law := (F.sites a).common

end
end Domino.Motif.Bind
