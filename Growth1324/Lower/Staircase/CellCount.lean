module

public import Growth1324.Lower.Staircase.Staircase
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Catalan many cells by splitting at the minimum -/
@[expose] public section
namespace Domino
noncomputable section
variable {n : ℕ} (i : Fin (n+1)) (p : Cell i.val false) (q : Cell (n-i.val) false)

private def branch (x : Fin (n+1)) : Fin (n+1) :=
  if h : x.val < i.val then
    ⟨(p.val ⟨x.val,h⟩).val + 1, by omega⟩
  else if g : i.val < x.val then
    ⟨i.val + 1 + (q.val ⟨x.val-i.val-1,by omega⟩).val, by omega⟩
  else ⟨0,by omega⟩

private theorem branch_inj : Function.Injective (branch i p q) := by
  intro x y e
  unfold branch at e
  split_ifs at e with a b c d <;> simp only [Fin.mk.injEq] at e <;> try omega
  · have h := p.val.injective (show p.val ⟨x.val,a⟩ = p.val ⟨y.val,b⟩ by omega)
    exact Fin.ext (Fin.mk.inj h)
  · have h := q.val.injective (show
      q.val ⟨x.val-i.val-1,by omega⟩ = q.val ⟨y.val-i.val-1,by omega⟩ by omega)
    simp only [Fin.mk.injEq] at h
    omega

private def grow : Cell (n+1) false := by
  refine ⟨Equiv.ofBijective (branch i p q)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨branch_inj i p q,rfl⟩), ?_, by simp⟩
  intro x y z xy yz _ yv zx
  change branch i p q y < branch i p q z at yv
  change branch i p q z < branch i p q x at zx
  unfold branch at yv zx
  by_cases hz : z.val < i.val
  · have hx : x.val < i.val := by omega
    have hy : y.val < i.val := by omega
    simp only [dite_eq_left hx,dite_eq_left hy,dite_eq_left hz,Fin.lt_def] at yv zx
    exact p.property.1 ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ (by omega) (by omega) hz (by omega) (by omega)
  by_cases hx : i.val < x.val
  · have hy : i.val < y.val := by omega
    have ht : i.val < z.val := by omega
    simp only [dite_eq_right hx.not_gt,dite_eq_right hy.not_gt,dite_eq_right hz,
      dite_eq_left hx,dite_eq_left hy,dite_eq_left ht,Fin.lt_def] at yv zx
    exact q.property.1 ⟨x.val-i.val-1,by omega⟩ ⟨y.val-i.val-1,by omega⟩
      ⟨z.val-i.val-1,by omega⟩ (by simp only [Fin.lt_def]; omega)
      (by simp only [Fin.lt_def]; omega) (by omega) (by omega) (by omega)
  split_ifs at zx yv <;> simp only [Fin.lt_def] at zx yv <;> omega

private theorem growing : Function.Injective
    (fun x : Σ j : Fin (n+1), Cell j.val false × Cell (n-j.val) false ↦
      grow x.1 x.2.1 x.2.2) := by
  rintro ⟨a,p,q⟩ ⟨b,r,s⟩ e
  have E (x : Fin (n+1)) : branch a p q x = branch b r s x :=
    congrArg (fun t : Cell (n+1) false ↦ t.val x) e
  have ab : a = b := by
    apply branch_inj b r s
    rw [← E a]
    simp [branch]
  subst b
  have pr : p = r := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h := E ⟨x.val,by omega⟩
    simp only [branch, dite_eq_left x.isLt,Fin.mk.injEq] at h
    exact Fin.ext (Nat.add_right_cancel h)
  have qs : q = s := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h := E ⟨a.val+1+x.val,by omega⟩
    have h₁ : a.val < a.val+1+x.val := by omega
    simp only [branch, dite_eq_right h₁.not_gt, dite_eq_left h₁,Fin.mk.injEq] at h
    have aux : (⟨a.val+1+x.val-a.val-1,by omega⟩ : Fin (n-a.val)) = x := by
      apply Fin.ext
      simp
      omega
    rw [aux] at h
    omega
  rw [pr,qs]

attribute [local instance] fintypePerm

theorem mono_cell (m : ℕ) (b : Bool) : 1 ≤ Nat.card (Cell m b) := by
  have : Nonempty (Cell m b) :=
    ⟨⟨Equiv.refl _,fun _ _ _ ab bc _ _ ca ↦ (ab.trans bc).asymm ca,
      fun _ _ _ ij _ ↦ ij⟩⟩
  exact Nat.card_pos

/-- The standard split at the minimum yields a Catalan lower bound. -/
theorem catalan_cell (m : ℕ) : catalan m ≤ Nat.card (Cell m false) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa using mono_cell 0 false
    | succ n =>
      refine le_trans ?_ (Nat.card_le_card_of_injective _ (growing (n := n)))
      rw [catalan_succ, Nat.card_sigma]
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.card_prod]
      exact Nat.mul_le_mul (ih _ j.isLt) (ih _ (by omega))

end
end Domino
