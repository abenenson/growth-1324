module

public import Growth1324.Lower.Finite.Prefixes.LabelPlan

/-! # The common network at all eighty sites

The table, the labels and the rate columns are shared. Discount vectors
and the frozen residual guarantees may vary independently with the site.
-/
@[expose] public section
namespace Domino.Motif
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {g : ℕ} {r : ℝ} {t : Frozen m} {c : Chain t}
variable {A : Assignment m B} {w : κ → ℝ}
open Transport Transport.Gibbs

/-- Only the listed columns through four must agree. The virtual
row determines the common rate of longer runs. -/
def SameRates (s t : Frozen m) : Prop :=
  ∀ b, ∀ p ∈ m.labels, ∀ d ≤ 4, s.rate b p d = t.rate b p d

structure SiteProof (A : Assignment m B) (g : ℕ) (r : ℝ) (t : Frozen m)
    (X : κ → ℝ) (a : Fin 80) where
  localTable : Frozen m
  common : SameRates localTable t
  chain : Chain localTable
  discount : κ → ℝ
  point : κ → ℝ
  feasible : ∀ i, point i ∈ Transport.box
  pay : ∀ i, discount i ≤ Network.trial (X i - site a) (point i)
  ledger : Ledger A discount g r chain
  plans : Plans A discount g r chain

variable {s : Frozen m} (hr : SmallRoot g r) {X : κ → ℝ}
  (hx : ∀ i, X i ∈ scores) {a : Fin 80}

theorem SameRates.actual (h : SameRates s t) (p : Forest) (d : ℕ) :
    s.actual p d = t.actual p d := by
  by_cases small : d ≤ 4
  · exact h _ _ (m.label_spec p).1 _ small
  have v := h false _ m.empty 0 (by decide)
  rw [s.virtual,t.virtual] at v
  rw [Frozen.actual,Frozen.actual,s.tail _ _ (m.label_spec _).1 _ (by omega),
    t.tail _ _ (m.label_spec _).1 _ (by omega),v]

theorem SameRates.prefix (h : SameRates s t) (f : Forest) : s.prefixZ f = t.prefixZ f := by
  have scan (u : List Forest) (a : Record) : s.scanLog a u = t.scanLog a u := by
    induction u generalizing a with
    | nil => rfl
    | cons _ _ ih => rw [Frozen.scanLog,Frozen.scanLog,h.actual,ih]
  funext j
  rw [Frozen.prefixZ,Frozen.prefixZ,scan]

abbrev Assignment.network (A : Assignment m B) (t : Frozen m) (hr : SmallRoot g r)
    (hx : ∀ i, X i ∈ scores) (f : Forest) :=
  t.network hr (A.rows _ _) X hx f

omit [Fintype κ] in
theorem SameRates.network (h : SameRates s t) (A : Assignment m B) (f : Forest) :
    A.network s hr hx f = A.network t hr hx f := by
  unfold Assignment.network Frozen.network
  congr 1
  exact h.prefix f

def SiteProof.rebuilt (E : SiteProof A g r t X a) (f : Forest) :
    (A.network t hr hx f).Rebuilt a := by
  rw [← E.common.network hr hx A f]
  exact E.localTable.rebuild f hr (A.rows _ _) X hx a E.discount E.point E.chain
    E.feasible E.pay (LabelPlan.all E.ledger hr E.plans f)

theorem SiteProof.tests (E : ∀ a, SiteProof A g r t X a) (f : Forest) :
    (A.network t hr hx f).Tests :=
  Network.tests_of_reconstruction (fun a ↦ (E a).rebuilt hr hx f)

open Column
variable (hl : stanleyWilf1324 * Cuts.rate g < 1)
    (test : B.Checked (Cuts.rate g) (den g r))
    (x y : κ → ℝ) (rangeX : ∀ i, project (x i) (y i) ∈ scores)
    (score : ∀ i j, B.score i j = x i*x j + y i*y j)
    (E : ∀ a, SiteProof A g r t (fun i ↦ project (x i) (y i)) a)
include hr hl test rangeX score E

/-- No global table of gap witnesses is an input to the mass bound. -/
theorem SiteProof.mass_bound {i j : ℕ} (ij : 0 < i+j) (u : Finset Pair)
    (sizes : ∀ p ∈ u, nodes p.1 = i ∧ nodes p.2 = j) :
    ∑ p ∈ u, t.finalMass (Cuts.rate g) p ≤ 4 :=
  t.network_bound hr hl test A.empty A.pos (A.rows _ _) (A.first _ _) x y rangeX score
    (SiteProof.tests hr rangeX E) ij u sizes

/-- Transfer with the actual growth constant in the subcritical
hypothesis. The slopes of the marked series are premises of this theorem. -/
theorem SiteProof.excess_nonpos {curve : Curve} {N : ℝ} {ρ : m.Term → ℝ}
    (hp : 0 < N)
    (all : Series curve size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series curve size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N)) :
    t.excess (Cuts.rate g) (curve.T curve.w) ρ ≤ 0 :=
  t.reconstructed_excess hr hl test A.empty A.pos (A.rows _ _) (A.first _ _)
    x y rangeX score (fun f a ↦ (E a).rebuilt hr rangeX f) hp all marks

end
end Domino.Motif
