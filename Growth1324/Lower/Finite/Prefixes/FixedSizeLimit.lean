module

public import Growth1324.Lower.Finite.Prefixes.FirstDraw
public import Growth1324.Lower.Finite.Renewal.RenewalLink

/-! # Comparing the sampled mass with the forest moment

The word tests apply at every whole profile. Their final values pay
the two credits in the fixed-size comparison. A positive linear
excess would then contradict the bound at one pair of sizes.
-/
@[expose] public section
namespace Domino.Motif.Frozen
open Finset Real Forest Column Transport Transport.Gibbs
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {κ : Type} [Fintype κ] {g a b : ℕ} {r : ℝ} {B : Prices κ} {M : Code → κ → ℝ}
variable {m : Menu} (t : Frozen m)
variable (hr : SmallRoot g r) (hl : stanleyWilf1324*Cuts.rate g < 1)
    {e : κ} (test : B.Checked (Cuts.rate g) (den g r))
    (empty : B.code e = []) (pos : 0 < B.budget e)
    (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
    (first : ∃ i, 0 < M [1] i)
    (x y : κ → ℝ) (hx : ∀ i, project (x i) (y i) ∈ scores)
    (score : ∀ i j, B.score i j = x i*x j + y i*y j)
variable (tests : ∀ f, (t.network hr rows (fun i ↦ project (x i) (y i)) hx f).Tests)
include hr hl test empty pos rows first hx score tests
/-- Under the price, growth and network hypotheses, a finite set of pairs of fixed sizes with positive total size has mass at most four. -/
theorem network_bound (ab : 0 < a+b) (u : Finset Pair)
    (sizes : ∀ p ∈ u, nodes p.1 = a ∧ nodes p.2 = b) :
    ∑ p ∈ u, t.finalMass (Cuts.rate g) p ≤ 4 := by
  let S (f : Forest) := Sample.read (tests f) (Fin.last _)
  have pay (f : Forest) : (S f).Pays (Cuts.rate g) (den g r) M [f] (t.credit f) := by
    unfold credit
    exact (t.prefixZ_end f) ▸ Sample.read_pays hr rows f (t.prefixZ f) (t.prefixZ_pos f)
      (fun i ↦ project (x i) (y i)) hx (tests f)
  rw [← sum_coe_sort]
  exact t.fixed_mass (fun i : ↥u ↦ i.val) (fun i ↦ sizes _ i.property) Subtype.val_injective
    ab hr hl test empty pos rows x y hx score S
    (fun f hf ↦ t.live hr rows (fun i ↦ project (x i) (y i)) hx first f hf (tests f))
    (fun f ↦ Sample.read_correct hr rows f (t.prefixZ f) (t.prefixZ_pos f)
      (fun i ↦ project (x i) (y i)) hx (tests f)) pay

theorem excess_nonpos {c : Curve} {N : ℝ} {ρ : m.Term → ℝ} (hp : 0 < N)
    (all : Series c size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series c size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N)) :
    t.excess (Cuts.rate g) (c.T c.w) ρ ≤ 0 := by
  by_contra! high
  obtain ⟨a,b,ab,u,h,le⟩ := t.heavy_split (Jump.positive hr).1 hp all marks high
  exact le.not_ge (t.network_bound hr hl test empty pos rows first x y hx score tests ab u h)

omit tests in
/-- Site-by-site reconstruction discharges the word tests. -/
theorem reconstructed_excess {c : Curve} {N : ℝ} {ρ : m.Term → ℝ}
    (passes : ∀ f a, (t.network hr rows (fun i ↦ project (x i) (y i)) hx f).Rebuilt a)
    (hp : 0 < N)
    (all : Series c size Twig.reference (fun p ↦ (nodes p.1:ℝ)) N)
    (marks : ∀ i, Series c size Twig.reference (fun p ↦ m.counts i p.1) (ρ i*N)) :
    t.excess (Cuts.rate g) (c.T c.w) ρ ≤ 0 := by
  exact t.excess_nonpos hr hl test empty pos rows first x y hx score
    (fun f ↦ Network.tests_of_reconstruction (passes f)) hp all marks

end
end Domino.Motif.Frozen
