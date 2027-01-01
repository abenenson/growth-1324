module

public import Growth1324.Lower.TreeCoefficients.Recurrence

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents BlockRenewal
open scoped Classical
noncomputable section

abbrev Choices (F A D : Forest) := ChildMasks true F A × ChildMasks false F D
abbrev Joint (A D : Forest) := Σ F, Choices F A D
variable {A D : Forest} {p : ℝ}

def drawOf (u : Joint A D) : Draw :=
  ⟨u.1,u.2.1.val,u.2.2.val,u.2.1.property.1,u.2.2.property.1⟩

theorem drawOf_inj : Function.Injective (drawOf (A := A) (D := D)) := by
  rintro ⟨F,x,y⟩ ⟨G,v,w⟩ h
  have hf : F = G := congrArg Draw.forest h
  subst G
  have hx : x = v := Subtype.ext (congrArg Draw.left h)
  have hy : y = w := Subtype.ext (congrArg Draw.right h)
  rw [hx,hy]

theorem sum_joint (hp : 0 < p) (hq : p < 1/2) (A D : Forest) :
    HasSum (fun u : Joint A D => (p^2)^size u.1) (Z p A D) := by
  have hs : ∀ d, d ∉ Set.range (drawOf (A := A) (D := D)) → z p A D d = 0 := by
    intro d hd
    apply ite_eq_right
    rintro ⟨hx,hy⟩
    exact hd ⟨⟨d.forest,⟨d.left,d.hl,hx⟩,⟨d.right,d.hr,hy⟩⟩,rfl⟩
  refine ((drawOf_inj.hasSum_iff hs).mpr (sum_Z hp hq A D)).congr_fun ?_
  intro u
  have hx : (drawOf u).X = A := u.2.1.property.2
  have hy : (drawOf u).Y = D := u.2.2.property.2
  rw [Function.comp_apply, z, term, ite_eq_left (And.intro hx hy)]
  rfl

theorem masks_finite (x : Bool) (F A : Forest) : Finite (ChildMasks x F A) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := fun b : ChildMasks x F A => b.val) ?_
    (fun _ _ _ _ h => Subtype.ext h) (finite_words (Set.finite_univ (α := Bool)) (size F))
  exact fun b _ => ⟨b.property.1.le,fun _ _ => trivial⟩

def count (x : Bool) (F A : Forest) : ℕ := Nat.card (ChildMasks x F A)

theorem sum_counts (hp : 0 < p) (hq : p < 1/2) (A D : Forest) :
    HasSum (fun F => (p^2)^size F * (count true F A : ℝ) * count false F D) (Z p A D) := by
  apply (sum_joint hp hq A D).sigma
  intro F
  let := masks_finite true F A
  let := masks_finite false F D
  let := Fintype.ofFinite (Choices F A D)
  have h := hasSum_fintype (fun _ : Choices F A D => (p^2)^size F)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_prod, nsmul_eq_mul, Nat.cast_mul] at h
  unfold count
  convert h using 1
  ring

/-- Output children D precede input children A in the one-tree table. -/
def T (p : ℝ) (D A : Forest) : ℝ := p^2 / (1-p)^2 * Z p A D

theorem node_weight (p : ℝ) (F : Forest) :
    DecoratedStacks.B p [node F] = p^2 / (1-p)^2 * (p^2)^size F := by
  rw [DecoratedStacks.B, size_node, show size [] = 0 by rfl, Nat.add_zero,
    show [node F].length = 1 by rfl, Nat.mul_one, pow_mul, pow_succ, div_mul_eq_mul_div,
    mul_comm ((p^2)^size F)]

theorem sum_tree (hp : 0 < p) (hq : p < 1/2) (D A : Forest) :
    HasSum (fun F => DecoratedStacks.B p [node F] * (count true F A : ℝ) *
      count false F D) (T p D A) := by
  refine ((sum_counts hp hq A D).mul_left (p^2 / (1-p)^2)).congr_fun ?_
  intro F
  simp only [node_weight, mul_assoc]

end
end Growth1324.Lower.TreeCoefficients
