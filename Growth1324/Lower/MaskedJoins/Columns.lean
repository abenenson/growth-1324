module

public import Growth1324.Lower.MaskedJoins.Matrix

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.ReadingMap
open BlockRenewal TreeGaps
open scoped ENNReal Classical
noncomputable section
variable {B : Library} (L : ReadingMap B) (v : Values B) {h p : ℝ}

def V (h : ℝ) (H : Forest) := L.R v h [] H
def z (h : ℝ) (H : Forest) : Column := fun S =>
  total v (L.opening h [] H S false) + L.Y v h [] H S

def properCuts (h : ℝ) (A H : Forest) : Column := fun S =>
  ∑ i : Fin (A ++ H).length, L.term v h A H (i.val+1) S

theorem y_split (hh : 0 < h) (A H S : Forest) :
    L.Y v h A H S = ENNReal.ofReal (offset h A) *
      (act (L.transition v []) (L.P v h A H) S + L.properCuts v h A H S) := by
  rw [L.y_matrix v hh,tsum_fintype,Fin.sum_univ_succ]
  have e : L.term v h A H 0 = act (L.transition v []) (L.P v h A H) := by
    simp [term,L.c_empty]
  rw [Fin.val_zero,e]
  rfl

theorem r_active (a : Tree) (A H S : Forest) :
    L.R v h (a::A) H S = L.Y v h (a::A) H S := by
  rw [R,funext (L.unmasked (A := a::A) (Or.inl (by simp))),L.no_open]
  simp [Y]

theorem p_active (hh : 0 < h) (a : Tree) (A H : Forest) :
    L.P v h (a::A) H = L.R v h (a::A) H + L.R v h (promote (a::A)) H := by
  funext S
  rw [P,funext (L.unmasked (A := a::A) (Or.inl (by simp))),L.promote_entry hh,
    total_add,Pi.add_apply,L.r_active,add_comm]
  rfl

theorem p_ordinary (hh : 0 < h) (H : Forest) : L.P v h [] H = L.V v h H := by
  funext S
  have e : L.opening h [] H S true = L.opening h [] H S false := by
    cases H with
    | nil => rw [L.empty_open,L.empty_open]
    | cons a H => rw [L.enter hh,L.enter hh]
  unfold P V R
  rw [funext (L.resume (p := true) [] H S),funext (L.resume (p := false) [] H S)]
  simp only [base,e]

theorem v_origin (H : Forest) :
    L.V v h H [] = if H = [] then 1 else 0 := by
  unfold V R total
  by_cases e : H = [] <;> simp [L.terminal,e,mul_ite,pay]

theorem v_inside (H S : Forest) (ne : S ≠ []) :
    L.V v h H S = L.z v h H S := by
  unfold V R
  rw [funext (L.unmasked (S := S) (Or.inr ne)),total_add]
  rfl

theorem v_empty (hh : 0 < h) (S : Forest) (ne : S ≠ []) :
    L.V v h [] S = act (L.transition v []) (L.V v h []) S := by
  rw [L.v_inside v _ _ ne,z,L.empty_open,L.y_split v hh,L.p_ordinary v hh]
  simp [total,properCuts,offset]

theorem r_equation (hh : 0 < h) (a : Tree) (A H S : Forest) :
    L.R v h (a::A) H S = ENNReal.ofReal h *
      (act (L.transition v []) (L.R v h (a::A) H + L.R v h (promote (a::A)) H) S +
        L.properCuts v h (a::A) H S) := by
  rw [L.r_active,L.y_split v hh,L.p_active v hh]
  simp [offset]

theorem z_equation (hh : 0 < h) (A H S : Forest) :
    L.z v h (node A::H) S = ENNReal.ofReal h⁻¹ * L.R v h A H S +
      (act (L.transition v []) (L.V v h (node A::H)) S +
        L.properCuts v h [] (node A::H) S) := by
  rw [z,L.enter hh,children_node,total_scale,L.y_split v hh,L.p_ordinary v hh]
  simp [R,offset]

theorem record (hp : p < 1) (I : Index B) :
    BlockRenewal.C L.test p v I =
      ENNReal.ofReal ((1-p)^I.val.length) * L.z v (1-p) (L.forest I.val) [] := by
  have ne : [] ++ L.forest I.val ≠ [] := by simpa [forest] using I.property.1
  rw [L.primitive_sum hp]
  unfold initialSeries
  rw [total_scale]
  simp only [live_split (Or.inl ne),total_add]
  rfl

end
end Growth1324.Lower.MaskedJoins.ReadingMap
