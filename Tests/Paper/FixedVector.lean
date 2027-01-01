module

public import Tests.Paper.ShapeTransfer
public import Tests.Paper.TreeLimit

@[expose] public section

/-! # The lower bound, a fixed vector of Φ for the coefficients τ_p

This file proves the proposition on the fixed vector. -/

open Growth1324.Lower TreeGaps RoundedParents
open Domino (stanleyWilf1324)
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m : ℕ}

theorem tensor_congr {A : Type} {K K' : A → A → ℝ} {J I : List A}
    (h : ∀ d ∈ J, ∀ a ∈ I, K d a = K' d a) :
    AlignedTransfer.tensor K J I = AlignedTransfer.tensor K' J I := by
  induction J generalizing I with
  | nil => cases I <;> rfl
  | cons d J ih =>
    cases I with
    | nil => rfl
    | cons a I =>
      rw [AlignedTransfer.tensor,AlignedTransfer.tensor,h d List.mem_cons_self a List.mem_cons_self,
        ih fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

/-- The step of the library with the table of τ_p uses the values of τ_p at all pairs of trees that occur. -/
theorem step_tau (hm : 2 ≤ m) (S : Finset Tree) [Finite (BlockRenewal.Index (trees hm S))] {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2)
    (price : MaskedJoins.PriceOK (1 - p)) (v : BlockRenewal.Index (trees hm S) → ℝ) :
    (reading hm S).step price (TreeCoefficients.table hm S p) v =
      AlignedTransfer.applyKernel (D := trees hm S) (AlignedTransfer.tensor (tau p))
        ((reading hm S).alpha price v) := by
  funext J
  refine tsum_congr fun I ↦ congrArg (· * (reading hm S).alpha price v I) (tensor_congr fun d hd a ha ↦ ?_)
  have used : MaskedJoins.Used (trees hm S) d := ⟨J,hd⟩
  have used' : MaskedJoins.Used (trees hm S) a := ⟨I,ha⟩
  rw [MaskedJoins.entry,dite_eq_left used,dite_eq_left used']
  exact (tau_eq hp hq d a).symm

/-- The proposition on the fixed vector. Let m ≥ 2, 1/4 ≤ p < 1/2 and L ≤ 1/p², and let Φ = Φ_{τ_p}. There is a
vector v on the shapes with v ≥ 0, U(v) < 1 and all Γ_v(I) finite such that Φ(v) = v and v(J) ≥ 2^(-(8+5m)) for every
shape J. Every map G with 0 ≤ G(w) ≤ Φ(w) for all w ≥ 0 with U(w) < 1 satisfies G(v) ≤ v. -/
theorem proposition_fixed (hm : 2 ≤ m) {p : ℝ} (lo : 1 / 4 ≤ p) (hi : p < 1 / 2)
    (rate : stanleyWilf1324 ≤ 1 / p ^ 2) :
    ∃ v : Shape m → ℝ, 0 ≤ v ∧ U v < 1 ∧ (∀ I, Gamma p v I < ∞) ∧
      Phi p (tau p) v = v ∧
      (∀ J, (2 : ℝ) ^ (-((8 + 5 * m : ℕ) : ℤ)) ≤ v J) ∧
      ∀ G : (Shape m → ℝ) → Shape m → ℝ,
        (∀ w, 0 ≤ w → U w < 1 → 0 ≤ G w ∧ G w ≤ Phi p (tau p) w) → G v ≤ v := by
  have pos : 0 < p := by linarith
  have price := MaskedJoins.price_ok lo hi
  have : Finite (BlockRenewal.Index (trees hm ∅)) := index_finite hm ∅
  obtain ⟨d,e,⟨X⟩⟩ := TreeCoefficients.endpoint hm ∅ lo hi
  have ctl := ((d.approx price).endpoint (d.regular price) hi (limit_eq.trans_le rate)).1
  obtain ⟨_,inside,fix⟩ := (d.support price X).fixed ctl (d.regular price) (sub_pos.mp price.1)
    (d.increasing_step price)
  have low := (d.support price X).component ctl lo hi
  let w : BlockRenewal.Index (trees hm ∅) → ℝ := VectorSupport.vector (d.approx price)
  let v (I : Shape m) : ℝ := w (shapeEquiv hm ∅ I)
  have back : pull hm ∅ v = w := rfl
  have ins : MaskedJoins.Inside w := ((reading hm ∅).inside price).mp inside
  have nn : 0 ≤ v := fun I ↦ ins.1 (shapeEquiv hm ∅ I)
  have less : U v < 1 := (u_eq hm ∅ v).trans_lt ins.2
  obtain ⟨fin,step⟩ := phi_eq hm price ∅ (tau p) nn less
  have fixed : Phi p (tau p) v = v := by
    funext I
    have h := congrFun step (shapeEquiv hm ∅ I)
    change Phi p (tau p) v I = _ at h
    rw [h,back,← step_tau hm ∅ pos hi price,← e]
    exact congrFun fix (shapeEquiv hm ∅ I)
  refine ⟨v,nn,less,fin,fixed,fun J ↦ ?_,fun G hG ↦ (hG v nn less).2.trans_eq fixed⟩
  have h := low (shapeEquiv hm ∅ J)
  rw [zpow_neg,zpow_natCast,← inv_pow,← one_div]
  exact h

end
end PaperLower

/-- info: 'PaperLower.proposition_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_fixed
