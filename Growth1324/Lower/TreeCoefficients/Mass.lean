module

public import Growth1324.Lower.TreeCoefficients.Draw
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients.Draw
open TreeGaps RoundedParents Finset
open scoped Classical
noncomputable section

def box : ℕ → Finset Draw
  | 0 => ∅
  | n+1 => insert empty ((univ ×ˢ univ ×ˢ box n ×ˢ box n).image join)

theorem mem_box (n : ℕ) (d : Draw) (h : size d.forest < n) : d ∈ box n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [box]
    rcases cases_draw d with rfl | ⟨⟨x,y,J,H⟩,rfl⟩
    · exact mem_insert_self _ _
    change size (node J.forest :: H.forest) < n+1 at h
    rw [size_node] at h
    exact mem_insert_of_mem (mem_image.mpr ⟨(x,y,J,H),
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr
        ⟨ih J (by omega),ih H (by omega)⟩⟩⟩,rfl⟩)

def degree (d : Draw) := size d.X + size d.Y

theorem degree_cons (x y : Bool) (J H : Draw) :
    (cons x y J H).degree = x.toNat + y.toNat + J.degree + H.degree := by
  have eq (d : Draw) : d.degree = d.left.count true + d.right.count true :=
    congrArg₂ (· + ·) (size_X d.hl) (size_Y d.hr)
  rw [eq, eq, eq]
  cases x <;> cases y <;> simp [cons, List.count_append] <;> omega

/-- Give each retained rank an auxiliary fugacity t. At fixed targets this
changes every weight by the same positive multiplier. -/
def mass (p t : ℝ) (d : Draw) := (p^2)^size d.forest * t^d.degree

theorem mass_join (p t : ℝ) (x y : Bool) (J H : Draw) :
    mass p t (join (x,y,J,H)) =
      (p * t^x.toNat) * ((p * t^y.toNat) * (mass p t J * mass p t H)) := by
  unfold mass join
  rw [degree_cons]
  simp only [cons, size_node, pow_add, pow_one]
  ring

theorem sum_box (p t : ℝ) (n : ℕ) :
    (∑ d ∈ box (n+1), mass p t d) =
      1 + (p*t+p) * ((p*t+p) * ((∑ d ∈ box n, mass p t d) * ∑ d ∈ box n, mass p t d)) := by
  have ne : empty ∉ (univ ×ˢ univ ×ˢ box n ×ˢ box n).image join := by
    intro h
    obtain ⟨s,_,hs⟩ := mem_image.mp h
    have e := congrArg forest hs
    simp [join, cons, empty] at e
  have mt : mass p t empty = 1 := by
    have hd : empty.degree = 0 := by
      unfold degree X Y
      rw [size_X empty.hl, size_Y empty.hr]; rfl
    rw [mass, hd, show size empty.forest = 0 by rfl, pow_zero, pow_zero, one_mul]
  rw [box, sum_insert ne, mt, sum_image join_inj.injOn]
  simp only [sum_product, mass_join, ← mul_sum, ← sum_mul]
  simp [mul_add]

theorem mass_nn {p t : ℝ} (ht : 0 ≤ t) (d : Draw) : 0 ≤ mass p t d := by
  unfold mass
  positivity

theorem bound_mass {p t : ℝ} (ht : 0 ≤ t) (he : p*t+p = 1/2) (s : Finset Draw) :
    (∑ d ∈ s, mass p t d) ≤ 2 := by
  have h (n : ℕ) : (∑ d ∈ box n, mass p t d) ≤ 2 := by
    induction n with
    | zero => simp [box]
    | succ n ih =>
      rw [sum_box, he]
      have nn := sum_nonneg (s := box n) (fun d _ => mass_nn (p := p) ht d)
      nlinarith [mul_le_mul ih ih nn (by norm_num)]
  have hs : s ⊆ box (s.sup (fun d => size d.forest) + 1) := fun d hd =>
    mem_box _ d (Nat.lt_succ_of_le (le_sup (f := fun d => size d.forest) hd))
  exact (sum_le_sum_of_subset_of_nonneg hs fun d _ _ => mass_nn ht d).trans (h _)

end
end Growth1324.Lower.TreeCoefficients.Draw
