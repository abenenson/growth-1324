module

public import Growth1324.Lower.BlockRenewal

@[expose] public section

/-! Joint readings on one forest. Internal suffixes need no support condition.
Only the outer two lists will be required to be actual library indices. -/
namespace Growth1324.Lower.AlignedTransfer
open BlockRenewal TreeGaps DecoratedStacks
noncomputable section

variable {D : Library}

/-- All rank choices on a given tree with the indicated statistic. -/
abbrev Pick (D : Library) (b : Bool) (t : D.alphabet) (a : D.shape) :=
  {s : Selection // s.tree = t.val ∧ D.stat b s = a}

instance pickFinite (b : Bool) (t : D.alphabet) (a : D.shape) :
    Finite (Pick D b t a) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn (finite_marks D)
  intro s _
  change s.val.tree ∈ D.alphabet
  rw [s.property.1]
  exact t.property

/-- One-tree coefficient, output first. Both counts are inside the tree sum. -/
def T (D : Library) (r : ℝ) (d a : D.shape) : ℝ :=
  ∑' t : D.alphabet, B r [t.val] * (Nat.card (Pick D true t a) : ℝ) *
    (Nat.card (Pick D false t d) : ℝ)

/-- Aligned product, with zero for unequal lengths. -/
def tensor {S : Type} (K : S → S → ℝ) : List S → List S → ℝ
  | [], [] => 1
  | d :: J, a :: I => K d a * tensor K J I
  | [], _ :: _ => 0
  | _ :: _, [] => 0

abbrev Letter (D : Library) (d a : D.shape) :=
  Σ t : D.alphabet, Pick D true t a × Pick D false t d

theorem letter_sum (r : ℝ) (d a : D.shape) :
    (∑' z : Letter D d a, B r [z.1.val]) = T D r d a := by
  rw [Summable.tsum_sigma Summable.of_finite, T]
  apply tsum_congr
  intro t
  change (∑' _ : Pick D true t a × Pick D false t d, B r [t.val]) = _
  rw [tsum_const, nsmul_eq_mul, Nat.card_prod, Nat.cast_mul]
  ring

structure Joint (D : Library) (J I : List D.shape) where
  x : List Selection
  y : List Selection
  same : x.map Selection.tree = y.map Selection.tree
  mem : ∀ t ∈ x.map Selection.tree, t ∈ D.alphabet
  input : x.map (D.stat true) = I
  output : y.map (D.stat false) = J

variable {J I : List D.shape} {d a : D.shape}

theorem Joint.ext {z w : Joint D J I} (x : z.x = w.x) (y : z.y = w.y) : z = w := by
  cases z
  cases w
  congr

def prepend (z : Letter D d a × Joint D J I) : Joint D (d :: J) (a :: I) where
  x := z.1.2.1.val :: z.2.x
  y := z.1.2.2.val :: z.2.y
  same := by simp only [List.map_cons, z.1.2.1.property.1, z.1.2.2.property.1, z.2.same]
  mem := by
    intro t h
    rcases List.mem_cons.mp h with e | h
    · rw [e, z.1.2.1.property.1]
      exact z.1.1.property
    · exact z.2.mem t h
  input := by simp only [List.map_cons, z.1.2.1.property.2, z.2.input]
  output := by simp only [List.map_cons, z.1.2.2.property.2, z.2.output]

theorem prepend_bijective :
    Function.Bijective (prepend (D := D) (d := d) (a := a) (J := J) (I := I)) := by
  constructor
  · rintro ⟨⟨⟨t,ht⟩,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,z⟩ ⟨⟨⟨u,hu⟩,⟨v,hv,ev⟩,⟨w,hw,ew⟩⟩,k⟩ h
    obtain ⟨rfl,h₁⟩ := List.cons.inj (congrArg Joint.x h)
    obtain ⟨rfl,h₂⟩ := List.cons.inj (congrArg Joint.y h)
    change x.tree = t at hx
    change x.tree = u at hv
    subst t u
    exact Prod.ext rfl (Joint.ext h₁ h₂)
  · rintro ⟨_ | ⟨x,xs⟩,ys,e,m,i,o⟩
    · simp at i
    cases ys with
    | nil => simp at o
    | cons y ys =>
      obtain ⟨et,es⟩ := List.cons.inj e
      obtain ⟨ex,ei⟩ := List.cons.inj i
      obtain ⟨ey,eo⟩ := List.cons.inj o
      exact ⟨⟨⟨⟨x.tree,m _ (by simp)⟩,⟨x,rfl,ex⟩,⟨y,et.symm,ey⟩⟩,
        ⟨xs,ys,es,fun t h => m t (List.mem_cons_of_mem _ h),ei,eo⟩⟩,rfl⟩

theorem Joint.lengths (z : Joint D J I) : J.length = I.length := by
  have h := congrArg List.length z.same
  simp only [List.length_map] at h
  have e := congrArg List.length z.input
  have f := congrArg List.length z.output
  simp only [List.length_map] at e f
  exact f.symm.trans (h.symm.trans e)

def blank (D : Library) : Joint D [] [] :=
  ⟨[],[],rfl,by simp,rfl,rfl⟩

theorem blank_unique (z : Joint D [] []) : z = blank D :=
  Joint.ext (List.map_eq_nil_iff.mp z.input) (List.map_eq_nil_iff.mp z.output)

instance jointFinite (D : Library) (J I : List D.shape) : Finite (Joint D J I) := by
  induction J generalizing I with
  | nil =>
    cases I with
    | nil =>
      let : Subsingleton (Joint D [] []) := ⟨fun x y => (blank_unique x).trans (blank_unique y).symm⟩
      infer_instance
    | cons a I =>
      let : IsEmpty (Joint D [] (a :: I)) := ⟨fun z => by have := z.lengths; simp at this⟩
      infer_instance
  | cons d J ih =>
    cases I with
    | nil =>
      let : IsEmpty (Joint D (d :: J) []) := ⟨fun z => by have := z.lengths; simp at this⟩
      infer_instance
    | cons a I =>
      let := ih I
      exact Finite.of_surjective prepend prepend_bijective.2

theorem base_cons (r : ℝ) (t : Tree) (F : Forest) :
    B r (t :: F) = B r [t] * B r F := by
  simp only [B, size_cons, show size [] = 0 from rfl, add_zero, List.length_cons,
    List.length_nil, Nat.mul_add, pow_add, mul_div_mul_comm]
  ring

/-- The unrestricted suffix identity includes the empty product. -/
theorem joint_sum (r : ℝ) (J I : List D.shape) :
    (∑' z : Joint D J I, B r (z.x.map Selection.tree)) = tensor (T D r) J I := by
  induction J generalizing I with
  | nil =>
    cases I with
    | nil =>
      rw [tsum_eq_single (blank D) (fun z h => (h (blank_unique z)).elim)]
      simp [blank, B, size, tensor]
    | cons a I =>
      let : IsEmpty (Joint D [] (a :: I)) := ⟨fun z => by have := z.lengths; simp at this⟩
      rw [tsum_empty, tensor]
  | cons d J ih =>
    cases I with
    | nil =>
      let : IsEmpty (Joint D (d :: J) []) := ⟨fun z => by have := z.lengths; simp at this⟩
      rw [tsum_empty, tensor]
    | cons a I =>
      let e : Letter D d a × Joint D J I ≃ Joint D (d :: J) (a :: I) :=
        Equiv.ofBijective prepend prepend_bijective
      rw [← e.tsum_eq, Summable.tsum_prod Summable.of_finite, tensor, ← letter_sum, ← ih,
        ← tsum_mul_right]
      apply tsum_congr
      intro l
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      change B r (l.2.1.val.tree :: z.x.map Selection.tree) = _
      rw [l.2.1.property.1, base_cons]

end
end Growth1324.Lower.AlignedTransfer
