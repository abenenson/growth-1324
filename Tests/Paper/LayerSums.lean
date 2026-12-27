import Growth1324.Upper.Layers.MaskRecovery
import Tests.Paper.Definitions
import Tests.Paper.SkewSums

/-! # Sums over the layers

Section 3.2, (11). Each skew-indecomposable avoider gives a chain of nonempty forests that starts at the one-vertex
forest. The operator T_{t,N} adds one layer with at most N points. -/

open StanleyWilf
noncomputable section
namespace Tests.Paper.LayerSums

/-- (T_{t,N} f)(F), the sum of t^|G| A(F,G) f(G) over the forests G with 1 ≤ |G| ≤ N. -/
def TN (t : ℝ) (N : ℕ) (f : Forest → ℝ) (F : Forest) : ℝ :=
  ∑ G ∈ Walk.outputs N, t^RootCut.vertices G * (PaperUpper.A F G : ℝ) * f G

/-- The index set of T_{t,N}. -/
example (N : ℕ) (G : Forest) :
    G ∈ Walk.outputs N ↔ 0 < RootCut.vertices G ∧ RootCut.vertices G ≤ N := Walk.mem N G

theorem mirror_mem {N : ℕ} {G : Forest} (h : G ∈ Walk.outputs N) : G.mirror ∈ Walk.outputs N := by
  rw [Walk.mem,Charge.reflected]
  exact (Walk.mem N G).mp h

/-- The library stores the mirror images of both forests. -/
theorem TN_eq_op (t : ℝ) (N : ℕ) (f : Forest → ℝ) (F : Forest) :
    TN t N f F = Walk.op t N (fun G ↦ f G.mirror) F.mirror := by
  unfold TN Walk.op
  refine Finset.sum_nbij' Forest.mirror Forest.mirror (fun _ h ↦ mirror_mem h) (fun _ h ↦ mirror_mem h)
    (fun G _ ↦ Forest.mirror_mirror G) (fun G _ ↦ Forest.mirror_mirror G) ?_
  intro G _
  change t^RootCut.vertices G * (Charge.multiplicity F.mirror G.mirror : ℝ) * f G =
    (Charge.multiplicity F.mirror G.mirror : ℝ) * (t^RootCut.vertices G.mirror * f G.mirror.mirror)
  rw [Forest.mirror_mirror,Charge.reflected]
  ring

theorem iterate_eq (t : ℝ) (N j : ℕ) (f : Forest → ℝ) (F : Forest) :
    (TN t N)^[j] f F = (Walk.op t N)^[j] (fun G ↦ f G.mirror) F.mirror := by
  induction j generalizing f with
  | zero => exact congrArg f (Forest.mirror_mirror F).symm
  | succ j ih =>
    have e : (fun G : Forest ↦ TN t N f G.mirror) = Walk.op t N (fun G ↦ f G.mirror) := by
      funext G
      rw [TN_eq_op,Forest.mirror_mirror]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,e]

end Tests.Paper.LayerSums

open Tests.Paper.SkewSums Tests.Paper.LayerSums

/-- (11), (eq:layers): Σ_{i=1}^N I_i tⁱ ≤ t Σ_{j=0}^N (T_{t,N}^j 1)(•) for t ≥ 0. The paper states it for N ≥ 1. For N
= 0 it is also true. -/
theorem PaperUpper.eq_layers {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (Walk.I i : ℝ) * t^i ≤
      t * ∑ j ∈ Finset.range (N+1), (TN t N)^[j] (fun _ ↦ 1) (.node .nil .nil) := by
  have sub : ∀ p ∈ pieces N, Walk.encoding.code p ∈ Walk.chains N N Walk.leaf :=
    fun _ h ↦ Walk.in_chains Walk.encoding (size_le h)
  have bound := Walk.compare_sum Walk.encoding.code Walk.encoding.inj sub
    (fun l ↦ t^Walk.lengthOf l) (fun _ ↦ pow_nonneg ht _)
  have left : ∑ p ∈ pieces N, t^Walk.lengthOf (Walk.encoding.code p) = ∑ p ∈ pieces N, t^size p :=
    Finset.sum_congr rfl fun p _ ↦ congrArg (fun k ↦ t^k) (Walk.encoding.size p)
  have right : ∑ l ∈ Walk.chains N N Walk.leaf, t^Walk.lengthOf l =
      t * ∑ j ∈ Finset.range (N+1), (TN t N)^[j] (fun _ ↦ 1) (.node .nil .nil) := by
    simp only [Walk.lengthOf,pow_add,pow_one,← Finset.mul_sum,Walk.chain_sum]
    rw [Walk.expand]
    refine congrArg (fun s ↦ t * s) (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact (iterate_eq t N j (fun _ ↦ 1) Walk.leaf).symm
  rw [← pieces_sum,← left,← right]
  exact bound

/-- info: 'PaperUpper.eq_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_layers

end
