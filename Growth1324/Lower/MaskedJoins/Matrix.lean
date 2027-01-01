module

public import Growth1324.Lower.MaskedJoins.Transition

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal TreeGaps
open scoped Classical ENNReal
noncomputable section
variable {B : Library}

theorem total_scale (v : Values B) (x : ℝ≥0∞) (f : Series B) :
    total v (fun J => x * f J) = x * total v f := by
  simp only [total,← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

theorem total_add (v : Values B) (f g : Series B) :
    total v (fun J => f J + g J) = total v f + total v g := by
  simp only [total,mul_add,tsum_add]

namespace ReadingMap
variable (L : ReadingMap B) (v : Values B) {h : ℝ}

def R (h : ℝ) (A H : Forest) : Column := fun S => total v (L.remnant h A H S false)
def P (h : ℝ) (A H : Forest) : Column := fun S => total v (L.remnant h A H S true)
def Y (h : ℝ) (A H : Forest) : Column := fun S => total v (L.close h A H S)

theorem y_inside (hh : 0 < h) (A H D S : Forest) :
    L.Y v h A H (node D::S) = ENNReal.ofReal (offset h A) *
      ∑' d : Segment A H, act (L.transition v d.child)
        (L.P v h d.active d.tail) (node D::S) := by
  have f (J : List (Index B)) :
      L.close h A H (node D::S) J = ENNReal.ofReal (offset h A) *
        ∑' d : Segment A H, if d.child = D then L.remnant h d.active d.tail S true J else 0 :=
    first_y (G := L.row S J) hh (L.stops_sub _ J) (stops_pop _ S J)
  rw [Y,funext f,total_scale]
  apply congrArg (ENNReal.ofReal (offset h A) * ·)
  unfold total
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro d
  rw [pop]
  by_cases e : d.child = D <;> simp [e,P,total]

theorem y_origin (hh : 0 < h) (A H : Forest) :
    L.Y v h A H [] = ∑' i : Index B, nn v i * L.Y v h A H (L.forest i.val) := by
  have e : L.close h A H [] [] = 0 := empty_y
  unfold Y total
  rw [list_sum,e,mul_zero,zero_add]
  simp only [L.close_start hh,pay_cons,mul_assoc,ENNReal.tsum_mul_left]

theorem y_segments (hh : 0 < h) (A H S : Forest) :
    L.Y v h A H S = ENNReal.ofReal (offset h A) *
      ∑' d : Segment A H, act (L.transition v d.child)
        (L.P v h d.active d.tail) S := by
  cases S with
  | cons a S =>
    rw [← node_children a]
    exact L.y_inside v hh A H _ _
  | nil =>
    rw [L.y_origin v hh]
    simp only [L.start]
    conv => rhs; rw [tsum_comm,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    have ne : L.forest i.val ≠ [] := by simpa [forest] using i.property.1
    obtain ⟨a,S,e⟩ := List.exists_cons_of_ne_nil ne
    rw [e,← node_children a,L.y_inside v hh]
    simp only [L.pop,consume,children_node,ENNReal.tsum_mul_left]
    exact mul_left_comm _ _ _

def term (h : ℝ) (A H : Forest) (i : ℕ) : Column :=
  let I := (A ++ H).take i
  act (L.matrixC v I (quota I A.length)) (L.P v h (A.drop i) (H.drop (i-A.length)))

/-- All cuts, including i=0. The active quota clamps to the actual
prefix length. A cut beyond the active forest retains the optional roots. -/
theorem y_matrix (hh : 0 < h) (A H S : Forest) :
    L.Y v h A H S = ENNReal.ofReal (offset h A) *
      ∑' i : Fin ((A ++ H).length+1), L.term v h A H i.val S := by
  rw [L.y_segments v hh,tsum_sigma']
  simp only [term,L.c_action]
  rfl

theorem c_empty (e : ℕ) : L.matrixC v [] e = L.transition v [] := by
  funext S T
  let d : MaskedJoins.Choices [] e := ⟨⟨[],rfl⟩,⟨[],rfl,rfl,by simp [Required],by
    rintro _ _ _ ⟨l,t,x,_,_⟩; simp at x⟩⟩
  unfold matrixC MaskedJoins.C
  rw [Finset.sum_eq_single d]
  · intro b _ ne
    have m := List.length_eq_zero_iff.mp b.1.property
    have u := b.2.property.2.1
    have z : size b.2.val = 0 := u.symm.trans (congrArg (List.count true) m)
    apply False.elim
    apply ne
    apply emit_injective
    exact Prod.ext (size_zero z) (congrArg spell m)
  · simp

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
