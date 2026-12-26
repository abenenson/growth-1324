module

public import Growth1324.Lower.Check.SiteTables
public import Growth1324.Lower.Check.CommonReciprocal
public import Growth1324.Lower.Finite.Prices.Bounds.RationalTarget

/-! # The tables at the exact target 11.000001

Nothing here restates the debit or stopped channels. `crossing` and `heavyTicks` prove the premise
`heavy` of `bound_of_heavy`, the first from a positive endpoint slope and the second from a table of
source cells satisfying `SourceFacts` and passing `testTicks`. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs Eight Eight.Trajectory
noncomputable section

/-! ## Fixed inputs at the target -/

def root8 : ℝ := small Join.grid

theorem root_ok : SmallRoot Join.grid root8 :=
  small_ok (by norm_num [Join.grid,Checker.Direct.unit])

theorem rate_frac : Cuts.rate Join.grid = 1000000/11000001 := by
  rw [Join.rate_eq,reciprocal8]

/-! ## The complete finite half -/

variable {κ : Type} [Fintype κ] {m : Menu} {B : Prices κ}
variable {A : Assignment m B} {P : LawPacket m} {x y : κ → ℝ} {r : ℝ}

/-- All premises of the finite half in one record. The law occurs only as `P.law`. -/
structure Finite80 (P : LawPacket m) (A : Assignment m B) (x y : κ → ℝ) (r : ℝ) where
  shared : Shared P A x y Join.grid r
  test : B.Checked (Cuts.rate Join.grid) (den Join.grid r)
  score : ∀ i j, B.score i j = x i*x j+y i*y j
  range : ∀ i, RangeLaw (shared.xN i) (shared.yN i)
  tables : Fin 80 → SiteTable κ
  laws : ∀ a, SiteLaw shared a (tables a)

namespace Finite80
variable (F : Finite80 P A x y r)
include F

omit [Fintype κ] in
theorem rangeX (i : κ) : project (x i) (y i) ∈ scores := by
  rw [F.shared.x_eq i,F.shared.y_eq i]
  exact range_sound (F.range i)

def sites (a : Fin 80) : SiteProof A Join.grid r P.law (fun i ↦ project (x i) (y i)) a :=
  allSites F.shared F.tables F.laws a

/-- This is `SiteProof.mass_bound` with all eighty sites supplied by integer tables. -/
theorem mass (low : stanleyWilf1324 < 11000001/1000000) {i j : ℕ} (ij : 0 < i+j)
    (u : Finset Pair) (sizes : ∀ p ∈ u, nodes p.1 = i ∧ nodes p.2 = j) :
    ∑ p ∈ u, P.law.finalMass (Cuts.rate Join.grid) p ≤ 4 :=
  SiteProof.mass_bound F.shared.root (Join.below low) F.test x y F.rangeX F.score F.sites
    ij u sizes

theorem small (low : stanleyWilf1324 < 11000001/1000000) : P.law.Small reciprocal8 := by
  rw [← Join.rate_eq]
  intro i j ij u sizes
  exact F.mass low ij u sizes

/-- The bound from the premise that the law is not small at the reciprocal target. -/
theorem bound_of_heavy (heavy : ¬ P.law.Small reciprocal8) :
    (11000001/1000000:ℝ) ≤ stanleyWilf1324 :=
  le_of_not_gt fun h ↦ heavy (F.small h)

/-- The same conclusion from a positive endpoint slope. -/
theorem bound_of_slope (pos : 0 < endpointSlope P.law (beta8 P.law actual.point.2.1)
    actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    (11000001/1000000:ℝ) ≤ stanleyWilf1324 :=
  Join.oneLaw F.shared.root F.test x y F.rangeX F.score F.sites pos

end Finite80

/-! ## The analytic half at the same term -/

theorem crossing (P : LawPacket m)
    (pos : 0 < endpointSlope P.law (beta8 P.law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    ¬ P.law.Small reciprocal8 := reciprocalAtActual P.law pos

/-- The table route, applied to the common law. `SourceFacts` stays a premise. -/
theorem heavyTicks (P : LawPacket m) {a : SourceData} (s : SourceFacts m P.rates.rate a)
    (ok : testTicks m P.rates.rate a = true) : ¬ P.law.Small reciprocal8 :=
  tickHeavy P.binds s ok

end
end Domino.Motif.Bind
