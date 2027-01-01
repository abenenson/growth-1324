module

public import Growth1324.Forest.StationaryLower.Phase
public import Growth1324.Forest.ProjectedEntropy.Prefix

@[expose] public section

/-! # Entropy of aligned prefixes -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Growth1324.Forest.StationaryLower
open RowLaw ProjectedEntropy Entropy
open ReflectedEdge (avg info info_eq)

variable {k m n : ℕ} {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω}
  {b : Ω → Word k m} {P : Law k}

theorem event_push {α : Type} (P : Law k) (d : Word k n → α) (y : α)
    {A : Set (W k)} (ha : MeasurableSet A) (e : ∀ x, x ∈ A ↔ d (pref n x) = y) :
    mass P A = push d (table P n) y := by
  have he : mark A = fun x ↦ if d (pref n x) = y then (1 : ℝ) else 0 := by
    funext x
    simp only [mark, Set.indicator, e]
  have h := pref_mean P (fun z ↦ if d z = y then (1 : ℝ) else 0)
  rw [← he, mark, integral_indicator_const _ ha, smul_eq_mul, mul_one] at h
  simpa only [mass, push, table, mul_ite, mul_one, mul_zero] using h

theorem product_entropy {A B : Type} [Fintype A] [Fintype B] (a : A → ℝ) (c : B → ℝ)
    (ha : ∑ x, a x = 1) (hc : ∑ x, c x = 1) :
    H (fun z : A × B ↦ a z.1 * c z.2) = H a + H c := by
  rw [← joint_eq (fun x y ↦ a x * c y), chain_rule]
  simp only [Entropy.cond, row_scale, ← mul_sum, hc, mul_one, row_of_sum_one hc, ← sum_mul, ha,
    one_mul]

def parts (m n : ℕ) (z : Word k (m+n)) : Word k m × Word k n :=
  (fun j ↦ z (Fin.castAdd n j), fun j ↦ z (Fin.natAdd m j))

theorem parts_pref (m n : ℕ) (x : W k) :
    parts m n (pref (m+n) x) = (pref m x, pref n (shift m x)) := rfl

theorem aligned_step (h : P = step p b P) (n : ℕ) :
    H (table P (m+n)) = info p b + H (table P n) := by
  let f := parts (k := k) m n
  have back (z : Word k (m+n)) : Fin.append (f z).1 (f z).2 = z := by
    refine funext (Fin.addCases (fun j ↦ ?_) fun j ↦ ?_)
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  have law : push f (table P (m+n)) =
      fun z ↦ push b p.mass z.1 * table P n z.2 := by
    apply funext
    rintro ⟨u,v⟩
    let A := cyl u ∩ shift m ⁻¹' cyl v
    have ha : MeasurableSet A := (clopen_cyl u).2.measurableSet.inter
      ((continuous_shift m).measurable (clopen_cyl v).2.measurableSet)
    have eq (x : W k) : x ∈ A ↔ f (pref (m+n) x) = (u,v) := by
      rw [show f = parts m n from rfl, parts_pref, Prod.mk.injEq]
      rfl
    rw [← event_push P f (u,v) ha eq, fixed_mass h ha]
    simp only [avg, push, table, prob, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    have pre : prepend (b a) ⁻¹' A = if b a = u then cyl v else ∅ := by
      ext x
      change (pref m (prepend (b a) x) = u ∧ pref n (shift m (prepend (b a) x)) = v) ↔ _
      rw [pref_prepend, shift_prepend]
      by_cases hu : b a = u <;> simp [hu, cyl]
    rw [pre]
    by_cases hu : b a = u <;> simp [hu, mass]
  rw [← H_push_eq f (fun z ↦ Fin.append z.1 z.2) (nonneg P) (fun z _ ↦ back z), law,
    product_entropy _ _ ((mass_push _ _).trans p.total) (total P n), info_eq]

theorem aligned (h : P = step p b P) (j : ℕ) : H (table P (j*m)) = j * info p b := by
  induction j with
  | zero =>
    have e (z : Word k 0) : table P 0 z = 1 := by
      have hz : cyl z = Set.univ := Set.eq_univ_of_forall fun x ↦
        (show pref 0 x = z from Subsingleton.elim _ _)
      simp [table, prob, mass, hz]
    rw [Nat.zero_mul]
    simp [H, e]
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_comm, aligned_step h, ih, Nat.cast_succ]
    ring

end Growth1324.Forest.StationaryLower
