module

public import Tests.Paper.ShapeSums
public import Tests.Paper.OneLimit

@[expose] public section

/-! # The lower bound, the renewal proposition -/

open Growth1324.Lower TreeGaps RoundedParents
open Growth1324.Lower.DecoratedStacks (B Z Subcritical)
open Domino (stanleyWilf1324)
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m : ℕ} {𝒯 : Finset Tree}

/-! ## Definitions -/

/-- The ways to write F = F₁⋯F_k with blocks F_i and k ≥ 0. -/
abbrev Splitting (m : ℕ) (𝒯 : Finset Tree) (F : Forest) :=
  {l : List (Block m 𝒯) // l.flatMap Subtype.val = F}

theorem splitting_length (l : List (Block m 𝒯)) : l.length ≤ (l.flatMap Subtype.val).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have := List.length_pos_of_ne_nil a.property.1
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

instance splittingFinite {F : Forest} : Finite (Splitting m 𝒯 F) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (BlockRenewal.finite_words (Set.finite_univ : (Set.univ : Set (Block m 𝒯)).Finite) F.length)
  intro l _
  exact ⟨(splitting_length l.val).trans_eq (congrArg List.length l.property),fun _ _ ↦ trivial⟩

instance splittingFintype {F : Forest} : Fintype (Splitting m 𝒯 F) := Fintype.ofFinite _

/-- W_u(F) is the sum of u(F₁)⋯u(F_k) over all ways to write F = F₁⋯F_k with blocks F_i and k ≥ 0. -/
def W (u : Block m 𝒯 → ℝ) (F : Forest) : ℝ := ∑ l : Splitting m 𝒯 F, (l.val.map u).prod

/-- The condition on u and v for the number H: W_u(F) ≤ Z_H(F) for all forests F, and
0 ≤ v(J) ≤ ∑_G u(G) N^Y(G,J) for all shapes J. -/
structure State (H : ℕ) (r : ℝ) (u : Block m 𝒯 → ℝ) (v : Shape m → ℝ) : Prop where
  chains : ∀ F, W u F ≤ Z H F r
  nonneg : ∀ J, 0 ≤ v J
  counts : ∀ J, v J ≤ ∑ G : Block m 𝒯, u G * NY G.val J.val

/-- u'(F) = β_r(F) ∑_I N^X(F,I) a(I). -/
def nextU (r : ℝ) (a : Shape m → ℝ) (F : Block m 𝒯) : ℝ :=
  B r F.val * ∑ I : Shape m, NX F.val I.val * a I

/-- v'(J) = ∑_G u'(G) N^Y(G,J). -/
def nextV (u : Block m 𝒯 → ℝ) (J : Shape m) : ℝ := ∑ G : Block m 𝒯, u G * NY G.val J.val

/-! ## Comparison with the library -/

variable (hm : 2 ≤ m)

theorem moment_eq (u : Block m 𝒯 → ℝ) (J : Shape m) :
    BlockRenewal.moment (D := trees hm 𝒯) u (shapeEquiv hm 𝒯 J) = nextV u J := by
  have a : ∑' G : Block m 𝒯, u G * (NY G.val J.val : ℝ) = nextV u J := tsum_fintype _
  have b : ∑' G : Block m 𝒯, u G * (BlockRenewal.N (D := trees hm 𝒯) false G (shapeEquiv hm 𝒯 J) : ℝ) =
      ∑' G : Block m 𝒯, u G * (NY G.val J.val : ℝ) := tsum_congr fun G ↦
    congrArg (fun n : ℕ ↦ u G * (n : ℝ)) (number_masks (hm := hm) false G (shapeEquiv hm 𝒯 J))
  exact (BlockRenewal.moment_count (D := trees hm 𝒯) u (shapeEquiv hm 𝒯 J)).trans (b.trans a)

theorem update_eq (r : ℝ) (a : Shape m → ℝ) :
    BlockRenewal.update (D := trees hm 𝒯) r (pull hm 𝒯 a) = nextU (𝒯 := 𝒯) r a := by
  funext F
  rw [BlockRenewal.update_count,← (shapeEquiv hm 𝒯).tsum_eq,tsum_fintype]
  refine congrArg (B r F.val * ·) (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [number_masks]
  rfl

theorem splits_eq {u : Block m 𝒯 → ℝ} (hu : 0 ≤ u) (F : Forest) :
    BlockRenewal.R (D := trees hm 𝒯) u F = ENNReal.ofReal (W u F) := by
  have e : ∑' l : Splitting m 𝒯 F, (l.val.map u).prod = W u F := tsum_fintype _
  exact (BlockRenewal.R_real (D := trees hm 𝒯) hu F).trans (congrArg ENNReal.ofReal e)

theorem state_iff {H : ℕ} {r : ℝ} (hr : 0 < r) (small : r < 1) {u : Block m 𝒯 → ℝ} {v : Shape m → ℝ}
    (hu : 0 ≤ u) : State H r u v ↔
      BlockRenewal.Invariant (D := trees hm 𝒯) H r u (pull hm 𝒯 v) := by
  have le (F : Forest) : BlockRenewal.R (D := trees hm 𝒯) u F ≤ ENNReal.ofReal (Z H F r) ↔
      W u F ≤ Z H F r := by
    rw [splits_eq hm hu]
    exact ENNReal.ofReal_le_ofReal_iff (DecoratedStacks.Z_nonneg hr small H F)
  constructor
  · intro s
    exact ⟨hu,fun _ ↦ s.nonneg _,fun F ↦ (le F).mpr (s.chains F),fun J ↦
      (s.counts ((shapeEquiv hm 𝒯).symm J)).trans_eq (moment_eq hm u _).symm⟩
  · intro s
    exact ⟨fun F ↦ (le F).mp (s.major F),fun J ↦ s.projected_nonneg (shapeEquiv hm 𝒯 J),fun J ↦
      (s.moments (shapeEquiv hm 𝒯 J)).trans_eq (moment_eq hm u J)⟩

/-- The renewal proposition. Let 0 < r < p < 1 and L ≤ 1/p², let m ≥ 2 and let 𝒯 be a finite set of trees. For H = 0
the functions u = 0 and v = 0 satisfy the condition `State`. Suppose that u ≥ 0 and v satisfy it for some H.
(i) U(v) ≤ ∑_G u(G) < 1.
(ii) Let a be a real function on shapes with 0 ≤ a(I) ≤ Γ_v(I)/(1-U(v)) for all I, where the right side may be ∞. Then
u'(F) = β_r(F) ∑_I N^X(F,I) a(I) and v'(J) = ∑_G u'(G) N^Y(G,J) satisfy the condition for H+1, and u' ≥ 0. -/
theorem proposition_renewal (hm : 2 ≤ m) {r p : ℝ} (hr : 0 < r) (lt : r < p) (hp : p < 1)
    (rate : stanleyWilf1324 ≤ 1 / p ^ 2) (𝒯 : Finset Tree) :
    State 0 r (0 : Block m 𝒯 → ℝ) 0 ∧
    ∀ (H : ℕ) (u : Block m 𝒯 → ℝ) (v : Shape m → ℝ), 0 ≤ u → State H r u v →
      (U v ≤ ∑ G : Block m 𝒯, u G ∧ ∑ G : Block m 𝒯, u G < 1) ∧
      ∀ a : Shape m → ℝ, 0 ≤ a →
        (∀ I, ENNReal.ofReal (a I) ≤ Gamma p v I / ENNReal.ofReal (1 - U v)) →
        0 ≤ nextU (𝒯 := 𝒯) r a ∧ State (H + 1) r (nextU (𝒯 := 𝒯) r a) (nextV (nextU (𝒯 := 𝒯) r a)) := by
  have sub : Subcritical r p := ⟨hr,lt,hp,limit_eq.trans_le rate⟩
  have small := lt.trans hp
  refine ⟨(state_iff hm hr small le_rfl).mpr (BlockRenewal.initial_state (trees hm 𝒯) r),?_⟩
  intro H u v hu state
  have s := (state_iff hm hr small hu).mp state
  have sum : ∑' G : Block m 𝒯, u G = ∑ G : Block m 𝒯, u G := tsum_fintype _
  have total : ∑' G : BlockRenewal.Block (trees hm 𝒯), u G = ∑ G : Block m 𝒯, u G := sum
  have first := BlockRenewal.flat_bound s.source_nonneg s.projected_nonneg s.moments
  have second := BlockRenewal.terminal s.source_nonneg s.major (DecoratedStacks.Z_summable sub H)
  rw [total] at first second
  rw [← u_eq] at first
  refine ⟨⟨first,second⟩,fun a ha bound ↦ ?_⟩
  have pos : 0 < 1 - U v := sub_pos.mpr (first.trans_lt second)
  have next := BlockRenewal.next_state sub (excludes hm 𝒯 𝒯) s (α := pull hm 𝒯 a)
    (fun _ ↦ ha _) (by
      intro I
      have h := bound ((shapeEquiv hm 𝒯).symm I)
      rw [gamma_eq hm 𝒯 hp.le state.nonneg,div_eq_mul_inv,← ENNReal.ofReal_inv_of_pos pos,u_eq hm 𝒯] at h
      exact h)
  rw [show BlockRenewal.update (D := trees hm 𝒯) r (pull hm 𝒯 a) = nextU (𝒯 := 𝒯) r a from
    update_eq hm r a] at next
  have moment : BlockRenewal.moment (D := trees hm 𝒯) (nextU (𝒯 := 𝒯) r a) =
      pull hm 𝒯 (nextV (nextU (𝒯 := 𝒯) r a)) :=
    funext fun J ↦ moment_eq hm _ ((shapeEquiv hm 𝒯).symm J)
  have nonneg : 0 ≤ nextU (𝒯 := 𝒯) r a := next.source_nonneg
  exact ⟨nonneg,(state_iff hm hr small nonneg).mpr (Eq.mp
    (congrArg (BlockRenewal.Invariant (D := trees hm 𝒯) (H + 1) r (nextU (𝒯 := 𝒯) r a)) moment) next)⟩

end
end PaperLower

/-- info: 'PaperLower.proposition_renewal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_renewal
