module

public import Growth1324.Forest.StationaryLower.Join

@[expose] public section

/-! # From the literal finite table to the stationary score -/

noncomputable section
namespace Growth1324.Forest.StationaryLower
open ReflectedEdge (avg info info_congr info_cond)
open RowLaw ProjectedEntropy
open scoped Classical

theorem positive_sum {A : Type} [Fintype A] (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (f : A → ℝ) :
    ∑ a : {a // 0 < q a}, q a.val * f a.val = ∑ a, q a * f a := by
  have zero (x : {a // ¬ 0 < q a}) : q x.val * f x.val = 0 :=
    mul_eq_zero_of_left (le_antisymm (not_lt.mp x.property) (hq _)) _
  simpa only [zero, Finset.sum_const_zero, add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun a ↦ 0 < q a) (fun a ↦ q a * f a)

/-- A probability table is realized on its positive cells, keeping both coordinates. -/
theorem on_support {A B : Type} [Fintype A] [Fintype B] (q : A → B → ℝ)
    (hn : ∀ a b, 0 ≤ q a b) (ht : ∑ a, ∑ b, q a b = 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : ReflectedEdge.Dist Ω) (f : Ω → A) (g : Ω → B),
      (∀ x, 0 < q (f x) (g x)) ∧ ReflectedEdge.table p f g = q := by
  let r : A × B → ℝ := fun w ↦ q w.1 w.2
  have hr (x) : 0 ≤ r x := hn _ _
  let Ω := {w // 0 < r w}
  have one : ∑ x : Ω, r x.val = 1 := by
    simpa only [mul_one, Fintype.sum_prod_type, r, ht] using positive_sum r hr (fun _ ↦ 1)
  let p : ReflectedEdge.Dist Ω := ⟨fun w ↦ r w.val, fun w ↦ w.property, one⟩
  refine ⟨Ω, inferInstance, p, fun w ↦ w.val.1, fun w ↦ w.val.2, fun w ↦ w.property, ?_⟩
  funext a b
  have e := positive_sum r hr (fun w ↦ if w = (a,b) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  refine Eq.trans ?_ e
  unfold ReflectedEdge.table Entropy.push
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.val = (a,b)
  · rw [ite_eq_left hx, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem info_triple {Ω : Type} [Fintype Ω] (p : ReflectedEdge.Dist Ω)
    {rows : Finset Trace.Bits} {outcomes : Finset (Trace.Bits × Trace.Bits)}
    (f : Ω → ↥rows) (g : Ω → ↥outcomes) :
    info p (fun x ↦ Bundle.Triple.mk (f x).val (g x).val.1 (g x).val.2) -
      info p (fun x ↦ (f x).val) = Entropy.cond (ReflectedEdge.table p f g) := by
  have joint : info p (fun x ↦ Bundle.Triple.mk (f x).val (g x).val.1 (g x).val.2) =
      info p (fun x ↦ (f x, g x)) := by
    apply info_congr
    intro x y
    rw [Bundle.Triple.mk.injEq, Prod.mk.injEq, Subtype.ext_iff, Subtype.ext_iff]
    exact and_congr_right fun _ ↦ Prod.ext_iff.symm
  have first : info p (fun x ↦ (f x).val) = info p f :=
    info_congr p fun _ _ ↦ Subtype.ext_iff.symm
  rw [joint, first, info_cond, add_sub_cancel_left]

/-- Each legal shuffle is retained, including when several have the same two row words. -/
theorem lift_law {t G : ℕ} {rows : Finset Trace.Bits}
    {outcomes : Finset (Trace.Bits × Trace.Bits)} {q : ↥rows → ↥outcomes → ℝ}
    (ht : 1 ≤ t) (h : ReflectedEdge.EdgeLaw t G rows outcomes q) :
    ∃ P ∈ matching, score P 0 = Entropy.cond q / t := by
  obtain ⟨Ω, inst, p, f, g, pos, eq⟩ := on_support q h.nonneg h.total
  let z := fun x ↦ Bundle.Triple.mk (f x).val (g x).val.1 (g x).val.2
  have ok (x) : ReflectedEdge.LegalPair t (z x) := h.support _ _ (pos x)
  have same (F : Trace.Bits → ℝ) :
      avg p (fun x ↦ F (z x).first) = avg p (fun x ↦ F (z x).second) := by
    have e := h.expectation F
    rw [← eq, ReflectedEdge.table_sum p f g (fun a _ ↦ F a.val),
      ReflectedEdge.table_sum p f g (fun _ b ↦ F b.val.1)] at e
    exact e
  obtain ⟨P,hP,e⟩ := join_pairs ht p z ok same
  refine ⟨P,hP,e.trans ?_⟩
  rw [← eq, ← info_triple p f g]

end Growth1324.Forest.StationaryLower
