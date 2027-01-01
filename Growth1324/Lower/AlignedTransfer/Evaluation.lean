module

public import Growth1324.Lower.AlignedTransfer.Cut

@[expose] public section

/-! Finite recursion on raw suffixes, with the support check at the outer boundary. -/
namespace Growth1324.Lower.AlignedTransfer
open BlockRenewal
noncomputable section
variable {S : Type} {D : Library}

abbrev Word (s : Finset S) (n : ℕ) :=
  {I : List S // I.length = n ∧ ∀ a ∈ I, a ∈ s}

instance wordFinite (s : Finset S) (n : ℕ) : Finite (Word s n) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (finite_words s.finite_toSet n)
  exact fun x _ => ⟨x.property.1.le,x.property.2⟩

def splitWord (s : Finset S) (n : ℕ) : (↥s × Word s n) ≃ Word s (n+1) := by
  let f : (↥s × Word s n) → Word s (n+1) := fun z =>
    ⟨z.1.val :: z.2.val, by rw [List.length_cons, z.2.property.1], by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact z.1.property
      · exact z.2.property.2 a h⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    obtain ⟨e,g⟩ := List.cons.inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext e) (Subtype.ext g)
  · rintro ⟨_ | ⟨a,I⟩,e,h⟩
    · simp at e
    exact ⟨⟨⟨a,h _ (by simp)⟩,⟨I,by simpa using e,fun b hb => h b (List.mem_cons_of_mem _ hb)⟩⟩,rfl⟩

/-- Shrinking or equal heads act on the input before suffix evaluation.
Growing heads act on the result. Both branches spend the larger order. -/
def evaluate (s : Finset S) (w : S → ℕ) (K : S → S → ℝ) :
    List S → ℕ → (List S → ℝ) → ℝ
  | [], _, f => f []
  | d :: J, m, f =>
    ∑' a : s, if max (w d) (w a.val) ≤ m then
      if w d ≤ w a.val then
        evaluate s w K J (m - w a.val) (fun I => K d a.val * f (a.val :: I))
      else K d a.val * evaluate s w K J (m - w d) (fun I => f (a.val :: I))
    else 0

theorem evaluate_sum (s : Finset S) (w : S → ℕ) (K : S → S → ℝ)
    (J : List S) (m : ℕ) (f : List S → ℝ) :
    evaluate s w K J m f =
      ∑' I : Word s J.length, restricted w K m J I.val * f I.val := by
  induction J generalizing m f with
  | nil =>
    let z : Word s 0 := ⟨[],rfl,by simp⟩
    rw [List.length_nil, tsum_eq_single z (fun i h =>
      (h (Subtype.ext (List.length_eq_zero_iff.mp i.property.1))).elim)]
    simp [evaluate, z, restricted, cost, tensor]
  | cons d J ih =>
    rw [evaluate, List.length_cons, ← (splitWord s J.length).tsum_eq,
      Summable.tsum_prod Summable.of_finite]
    apply tsum_congr
    intro a
    change _ = ∑' I : Word s J.length,
      restricted w K m (d :: J) (a.val :: I.val) * f (a.val :: I.val)
    simp only [restricted_cons]
    by_cases h : max (w d) (w a.val) ≤ m
    · simp only [ite_eq_left h]
      by_cases e : w d ≤ w a.val
      · rw [ite_eq_left e, ih, max_eq_right e]
        exact tsum_congr fun _ => by ring
      · rw [ite_eq_right e, ih, ← tsum_mul_left, max_eq_left (le_of_not_ge e)]
        exact tsum_congr fun _ => by ring
    · simp [h]

/-- Zero off the actual support, including at the empty list. -/
def extend (α : Index D → ℝ) (I : List D.shape) : ℝ := by
  classical
  exact if h : I ≠ [] ∧ vertices D I ≤ D.m ∧ D.support I then α ⟨I,h⟩ else 0

theorem evaluate_index (s : Finset D.shape) (K : D.shape → D.shape → ℝ)
    (cover : ∀ J I, restricted D.order K D.m J I ≠ 0 →
      J.length = I.length ∧ ∀ a ∈ I, a ∈ s)
    (α : Index D → ℝ) (J : Index D) :
    evaluate s D.order K J.val D.m (extend α) =
      applyKernel (restricted D.order K D.m) α J := by
  classical
  let g := fun I => restricted D.order K D.m J.val I * extend α I
  rw [evaluate_sum]
  calc
    _ = ∑' I, g I := by
      apply Function.Injective.tsum_eq (f := g) (g := @Subtype.val _ (fun I : List D.shape =>
        I.length = J.val.length ∧ ∀ a ∈ I, a ∈ s)) Subtype.val_injective
      intro I hi
      have h := cover J.val I (left_ne_zero_of_mul (show g I ≠ 0 from hi))
      exact ⟨⟨I,h.1.symm,h.2⟩,rfl⟩
    _ = ∑' I : Index D, g I.val := by
      symm
      apply Function.Injective.tsum_eq Subtype.val_injective
      intro I hi
      have h := right_ne_zero_of_mul (show g I ≠ 0 from hi)
      unfold extend at h
      split at h
      · exact ⟨⟨I,by assumption⟩,rfl⟩
      · contradiction
    _ = _ := by
      apply tsum_congr
      intro I
      simp only [g, extend, dite_eq_left I.property]

/-- Actual input letters suffice, regardless of how many other shapes exist. -/
def letters (D : Library) := ((finite_marks D).image (D.stat true)).toFinset

theorem evaluate_lower {r : ℝ} {K : D.shape → D.shape → ℝ} (h : Lowering K (T D r))
    (α : Index D → ℝ) (J : Index D) :
    evaluate (letters D) D.order K J.val D.m (extend α) =
      applyKernel (restricted D.order K D.m) α J := by
  apply evaluate_index
  intro Y X hn
  obtain ⟨lo,hi⟩ := h.cut D.order D.m Y X
  have ht := (lt_of_le_of_ne lo (Ne.symm hn)).trans_le hi
  rw [← joint_sum] at ht
  have : Nonempty (Joint D Y X) := by
    by_contra! e
    rw [tsum_empty] at ht
    exact lt_irrefl _ ht
  obtain ⟨z⟩ := this
  refine ⟨z.lengths,?_⟩
  intro a ha
  rw [← z.input] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [letters, Set.Finite.mem_toFinset]
  exact ⟨b,z.mem _ (List.mem_map_of_mem hb),rfl⟩

end
end Growth1324.Lower.AlignedTransfer
