module

public import Tests.Paper.BlockStates

@[expose] public section

/-! # The lower bound, the step on vectors and its iterates -/

open Growth1324.Lower TreeGaps RoundedParents
open Growth1324.Lower.DecoratedStacks (B Subcritical)
open Domino (stanleyWilf1324)
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m : ℕ} (hm : 2 ≤ m)
include hm

/-- The transfer lemma. Let r be real, let 𝒯 be a finite set of trees and let a be any real function on shapes. For
the functions u' and v' of the renewal proposition and every shape J = D₁⋯D_t,
v'(J) = ∑_I a(I) τ(D₁,A₁)⋯τ(D_t,A_t) with τ = τ_{𝒯,r}, where I = A₁⋯A_t runs over the shapes with t trees. -/
theorem lemma_transfer (r : ℝ) (𝒯 : Finset Tree) (a : Shape m → ℝ) (J : Shape m) :
    nextV (nextU (𝒯 := 𝒯) r a) J =
      ∑ I : Shape m with I.val.length = J.val.length,
        a I * (List.zipWith (tauS 𝒯 r) J.val I.val).prod := by
  rw [← moment_eq hm,← update_eq hm,AlignedTransfer.moment_update]
  have same : tauS 𝒯 r = AlignedTransfer.T (trees hm 𝒯) r := by
    funext D A
    exact table_eq hm 𝒯 r D A
  rw [same]
  exact kernel_sum hm 𝒯 (AlignedTransfer.T (trees hm 𝒯) r) a J

/-- For v ≥ 0 with U(v) < 1 each Γ_v(I) is finite, and the map Φ_τ is the map of the library. -/
theorem phi_eq {p : ℝ} (hp : MaskedJoins.PriceOK (1 - p)) (𝒯 : Finset Tree)
    [Finite (BlockRenewal.Index (trees hm 𝒯))] (τ : Tree → Tree → ℝ) {v : Shape m → ℝ}
    (hv : 0 ≤ v) (hu : U v < 1) :
    (∀ I, Gamma p v I < ∞) ∧
    pull hm 𝒯 (Phi p τ v) = AlignedTransfer.applyKernel (D := trees hm 𝒯) (AlignedTransfer.tensor τ)
      ((reading hm 𝒯).alpha hp (pull hm 𝒯 v)) := by
  have small : p ≤ 1 := by linarith [hp.1]
  have inside : MaskedJoins.Inside (pull hm 𝒯 v) :=
    ⟨pull_nonneg hm 𝒯 hv,(u_eq hm 𝒯 v).symm.trans_lt hu⟩
  have both (I : Shape m) := (reading hm 𝒯).both_directions hp inside (shapeEquiv hm 𝒯 I)
  have value (I : Shape m) : Gamma p v I =
      ENNReal.ofReal ((reading hm 𝒯).num hp (pull hm 𝒯 v) (shapeEquiv hm 𝒯 I)) :=
    (gamma_eq hm 𝒯 small hv I).trans (both I).2.symm
  refine ⟨fun I ↦ (value I).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have alpha : (reading hm 𝒯).alpha hp (pull hm 𝒯 v) =
      pull hm 𝒯 fun I ↦ (Gamma p v I).toReal * (1 - U v)⁻¹ := by
    funext i
    change (reading hm 𝒯).num hp (pull hm 𝒯 v) (shapeEquiv hm 𝒯 ((shapeEquiv hm 𝒯).symm i)) *
      (1 - BlockRenewal.U (pull hm 𝒯 v))⁻¹ = (Gamma p v _).toReal * _
    rw [value,ENNReal.toReal_ofReal (both _).1,← u_eq]
  rw [alpha]
  funext i
  refine Eq.trans ?_ (kernel_sum hm 𝒯 τ (fun I ↦ (Gamma p v I).toReal * (1 - U v)⁻¹)
    ((shapeEquiv hm 𝒯).symm i)).symm
  change (1 - U v)⁻¹ * _ = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

/-- The corollary on the iterates. Let 0 < r < p < 1 and L ≤ 1/p², let 𝒯 be a finite set of trees and τ = τ_{𝒯,r}.
There are real functions v₀, v₁, … on the shapes with v₀ = 0 such that for every n: v_n ≥ 0, U(v_n) < 1, each Γ(I) for
v_n is finite, and v_{n+1} = Φ_τ(v_n). -/
theorem corollary_iter {r p : ℝ} (hr : 0 < r) (lt : r < p) (hp : p < 1)
    (rate : stanleyWilf1324 ≤ 1 / p ^ 2) (𝒯 : Finset Tree) :
    ∃ v : ℕ → Shape m → ℝ, v 0 = 0 ∧
      ∀ n, 0 ≤ v n ∧ U (v n) < 1 ∧ (∀ I, Gamma p (v n) I < ∞) ∧ v (n + 1) = Phi p (tauS 𝒯 r) (v n) := by
  have sub : Subcritical r p := ⟨hr,lt,hp,limit_eq.trans_le rate⟩
  have price : MaskedJoins.PriceOK (1 - p) := ⟨by linarith,by linarith⟩
  have : Finite (BlockRenewal.Index (trees hm 𝒯)) := index_finite hm 𝒯
  let A := (reading hm 𝒯).alpha price
  let w (n : ℕ) : BlockRenewal.Index (trees hm 𝒯) → ℝ := (AlignedTransfer.fullMap r A)^[n] 0
  have iterates (n : ℕ) := AlignedTransfer.full_iterates sub (excludes hm 𝒯 𝒯)
    ((reading hm 𝒯).admissible price) n
  let v (n : ℕ) (I : Shape m) : ℝ := w n (shapeEquiv hm 𝒯 I)
  have back (n : ℕ) : pull hm 𝒯 (v n) = w n := rfl
  have pos (n : ℕ) : 0 ≤ v n := fun I ↦ (iterates n).1.projected_nonneg (shapeEquiv hm 𝒯 I)
  have less (n : ℕ) : U (v n) < 1 := (u_eq hm 𝒯 (v n)).trans_lt (iterates n).2
  have same : tauS 𝒯 r = AlignedTransfer.T (trees hm 𝒯) r := by
    funext D A
    exact table_eq hm 𝒯 r D A
  refine ⟨v,rfl,fun n ↦ ⟨pos n,less n,(phi_eq hm price 𝒯 (tauS 𝒯 r) (pos n) (less n)).1,?_⟩⟩
  have step := (phi_eq hm price 𝒯 (tauS 𝒯 r) (pos n) (less n)).2
  funext I
  have h := congrFun step (shapeEquiv hm 𝒯 I)
  change Phi p (tauS 𝒯 r) (v n) I = _ at h
  rw [h,back,same]
  change w (n + 1) (shapeEquiv hm 𝒯 I) = AlignedTransfer.fullMap r A (w n) (shapeEquiv hm 𝒯 I)
  rw [show w (n + 1) = AlignedTransfer.fullMap r A (w n) from Function.iterate_succ_apply' _ n 0]

end
end PaperLower

/-- info: 'PaperLower.lemma_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_transfer

/-- info: 'PaperLower.corollary_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.corollary_iter
