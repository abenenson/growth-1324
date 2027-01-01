module

public import Growth1324.Forest.ReflectedEdge.Sampling

@[expose] public section

/-!
# Two rows with a common marginal law

`exists_law` gives a finite table for every nonempty profile class. Rows
are literal first words. Columns are distinct pairs of second word and
shuffle, so `Entropy.cond` conditions on exactly the first word.
-/

noncomputable section
namespace Growth1324.Forest.ReflectedEdge
open Trace Bundle Cuts Real Finset
open scoped Classical

variable {D t G : Nat} {s : Profile D} {Ω A B : Type} [Fintype Ω]
  {p : Dist Ω} {z : Ω → Triple}

/-- A supported triple has a legal expansion in the bundle alphabet. -/
theorem LegalPair.expansion {a : Triple} (h : LegalPair t a) :
    LegalExpansion (expand a h.1) := legal_expand h.1 h.2.1

structure EdgeLaw (t G : Nat) (rows : Finset Bits) (outcomes : Finset (Bits × Bits))
    (mass : ↥rows → ↥outcomes → ℝ) : Prop where
  nonneg : ∀ r o, 0 ≤ mass r o
  total : ∑ r, ∑ o, mass r o = 1
  support : ∀ r o, 0 < mass r o → LegalPair t ⟨r.val, o.val.1, o.val.2⟩
  expectation : ∀ F : Bits → ℝ,
    ∑ r, ∑ o, mass r o * F r.val = ∑ r, ∑ o, mass r o * F o.val.1
  entropy : 2 * log (G : ℝ) ≤ Entropy.cond mass

theorem EdgeLaw.marginal {rows : Finset Bits} {outcomes : Finset (Bits × Bits)}
    {mass : ↥rows → ↥outcomes → ℝ} (h : EdgeLaw t G rows outcomes mass) (w : Bits) :
    ∑ r : ↥rows, ∑ o, (if r.val = w then mass r o else 0) =
    ∑ r, ∑ o : ↥outcomes, (if o.val.1 = w then mass r o else 0) := by
  simpa only [mul_ite, mul_one, mul_zero] using h.expectation (fun x => if x = w then 1 else 0)

def reflected (z : Ω → Triple) (w : Ω × Ω) := glue (z w.1) (z w.2)

theorem HalfLaw.same_rows (h : HalfLaw t G p z) (F : Bits → ℝ) :
    avg (p.prod p) (fun w => F (reflected z w).first) =
      avg (p.prod p) (fun w => F (reflected z w).second) := by
  rw [avg_prod, avg_prod]
  refine (h.same (fun u => avg p (fun y => F (u ++ mirror (z y).second)))).trans ?_
  apply congrArg (avg p)
  funext x
  exact (h.same (fun v => F ((z x).second ++ mirror v))).symm

theorem HalfLaw.twice (h : HalfLaw t G p z) :
    2 * log (G : ℝ) + info (p.prod p) (fun w => (reflected z w).first) ≤
      info (p.prod p) (reflected z) := by
  obtain ⟨n, shape⟩ := h.shape
  have joint : info (p.prod p) (reflected z) = info p z + info p z := by
    rw [← info_prod]
    apply info_congr
    intro x y
    rw [Prod.mk.injEq]
    exact glue_eq (shape x.1) (shape y.1)
  have first : info (p.prod p) (fun w => (reflected z w).first) =
      info p (fun x => (z x).first) + info p (fun x => (z x).second) := by
    rw [← info_prod]
    apply info_congr
    intro x y
    have inj : Function.Injective mirror :=
      Function.LeftInverse.injective (show Function.LeftInverse mirror mirror from mirror_mirror)
    simp only [reflected, glue, appendTriple, flip, Prod.mk.injEq,
      split_words ((shape x.1).leftLen.trans (shape y.1).leftLen.symm), inj.eq_iff]
  rw [joint, first, info_same p _ _ h.same]
  linarith only [h.bound]

theorem table_sum [Fintype A] [Fintype B] (p : Dist Ω)
    (f : Ω → A) (g : Ω → B) (F : A → B → ℝ) :
    ∑ a, ∑ b, table p f g a b * F a b = avg p (fun w => F (f w) (g w)) := by
  simpa only [Fintype.sum_prod_type, table, avg] using
    Entropy.sum_push (fun w => (f w, g w)) p.mass (fun x => F x.1 x.2)

theorem table_support (p : Dist Ω) (f : Ω → A) (g : Ω → B)
    (a : A) (b : B) (h : 0 < table p f g a b) : ∃ w, f w = a ∧ g w = b := by
  by_contra e
  have nz (w : Ω) : ¬ (f w = a ∧ g w = b) := fun eq => e ⟨w, eq⟩
  simp [table, Entropy.push, nz] at h

theorem make_law (p : Dist Ω) (z : Ω → Triple) (ok : ∀ w, LegalPair t (z w))
    (same : ∀ F : Bits → ℝ, avg p (fun w => F (z w).first) = avg p (fun w => F (z w).second))
    (bound : 2 * log (G : ℝ) + info p (fun w => (z w).first) ≤ info p z) :
    ∃ (rows : Finset Bits) (outcomes : Finset (Bits × Bits))
      (mass : ↥rows → ↥outcomes → ℝ), EdgeLaw t G rows outcomes mass := by
  let rows := univ.image (fun w => (z w).first)
  let outcomes := univ.image (fun w => ((z w).second, (z w).shuffle))
  let f : Ω → ↥rows := fun w => ⟨(z w).first, mem_image_of_mem _ (mem_univ w)⟩
  let g : Ω → ↥outcomes := fun w =>
    ⟨((z w).second, (z w).shuffle), mem_image_of_mem _ (mem_univ w)⟩
  refine ⟨rows, outcomes, table p f g, fun _ _ =>
    Entropy.push_nonneg _ (fun w => (p.pos w).le) _, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_one, avg_const] using table_sum p f g (fun _ _ => 1)
  · intro r o ho
    obtain ⟨w, rfl, rfl⟩ := table_support p f g r o ho
    exact ok w
  · intro F
    rw [table_sum p f g (fun r _ => F r.val), table_sum p f g (fun _ o => F o.val.1)]
    exact same F
  · have first : info p f = info p (fun w => (z w).first) :=
      info_congr p (fun _ _ => Subtype.ext_iff)
    have joint : info p (fun w => (f w, g w)) = info p z := by
      apply info_congr
      intro x y
      rw [Prod.mk.injEq, Subtype.ext_iff, Subtype.ext_iff]
      change ((z x).first = (z y).first ∧ ((z x).second, (z x).shuffle) =
        ((z y).second, (z y).shuffle)) ↔ z x = z y
      cases z x
      cases z y
      simp only [Prod.mk.injEq, Triple.mk.injEq]
    rw [← first, ← joint, info_cond, add_comm (info p f)] at bound
    exact le_of_add_le_add_right bound

/-- For every nonempty class, with no restriction on either end of the shuffle. -/
theorem exists_law (ne : (fiber t s).Nonempty) :
    ∃ (rows : Finset Bits) (outcomes : Finset (Bits × Bits))
      (mass : ↥rows → ↥outcomes → ℝ), EdgeLaw t (fiber t s).card rows outcomes mass := by
  obtain ⟨Λ, inst, q, u, h⟩ := half_exists ne
  obtain ⟨n, shape⟩ := h.shape
  exact make_law (q.prod q) (reflected u)
    (fun w => legal_glue (shape w.1) (shape w.2)) h.same_rows h.twice

end Growth1324.Forest.ReflectedEdge
