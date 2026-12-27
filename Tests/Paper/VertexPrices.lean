import Tests.Paper.Definitions

/-! # Section 3.3, Lemma 8, the price of a tree -/
namespace PaperUpper
open RootCut
noncomputable section

/-- The tree •C with child forest C, as a forest with one root. -/
def tree (C : StanleyWilf.Forest) : StanleyWilf.Forest := .node C .nil

/-- H(C), the number H(w) for the code w of C. -/
def HF (C : StanleyWilf.Forest) : ℝ := RootBinding.height H (key C)

/-- There is only one way to write a forest as p •c d such that •c contains the k-th vertex. -/
theorem cut_unique {p p' c c' d d' : StanleyWilf.Forest} {k : ℕ}
    (e : p.join (.node c d) = p'.join (.node c' d'))
    (a : vertices p < k) (b : k ≤ vertices p + 1 + vertices c)
    (a' : vertices p' < k) (b' : k ≤ vertices p' + 1 + vertices c') :
    p = p' ∧ c = c' ∧ d = d' := by
  have zero : vertices .nil = 0 := rfl
  induction p generalizing p' k with
  | nil =>
    cases p' with
    | nil =>
      have h : StanleyWilf.Forest.node c d = .node c' d' := e
      injection h with h₁ h₂
      exact ⟨rfl,h₁,h₂⟩
    | node x y =>
      have h : StanleyWilf.Forest.node c d = .node x (y.join (.node c' d')) := e
      injection h with h₁ h₂
      subst h₁
      rw [countNode] at a'
      omega
  | node x y _ ih =>
    cases p' with
    | nil =>
      have h : StanleyWilf.Forest.node x (y.join (.node c d)) = .node c' d' := e
      injection h with h₁ h₂
      subst h₁
      rw [countNode] at a
      omega
    | node x' y' =>
      have h : StanleyWilf.Forest.node x (y.join (.node c d)) =
        .node x' (y'.join (.node c' d')) := e
      injection h with h₁ h₂
      subst h₁
      rw [countNode] at a b a' b'
      obtain ⟨h,s⟩ := ih (k := k - (vertices x + 1)) h₂ (by omega) (by omega) (by omega) (by omega)
      exact ⟨congrArg _ h,s⟩

/-- Lemma 8. The numbers H(w) are positive, as the data require.
(a) If |C| ≤ 9, then V(•C) = H(C). (b) Let |C| ≥ 10, and write C = p •c d, where •c contains
the tenth vertex. Then V(•C) = H(C) V(d) V(•c).
The two inequalities in (b) say that the tenth vertex in preorder lies in •c. -/
theorem lemma8 (pos : ∀ w ∈ Graph.codes, 0 < H w) :
    (∀ C : StanleyWilf.Forest, vertices C ≤ 9 → V H (tree C) = HF C) ∧
    (∀ p c d : StanleyWilf.Forest,
      vertices p ≤ 9 → 10 ≤ vertices p + 1 + vertices c →
      V H (tree (p.join (.node c d))) =
        HF (p.join (.node c d)) * V H d * V H (tree c)) := by
  have hp : Charge.Prices (RootBinding.height H) :=
    fun _ hw => Rat.cast_pos.mpr (pos _ hw)
  have good := Charge.goodKey hp
  have short := RootBinding.priceShort _ good
  have lone (C : StanleyWilf.Forest) :
      V H (tree C) = RootStep.cost (RootBinding.rate (RootBinding.height H)) C := by
    simp only [V, tree, RootStep.price, RootStep.cost, mul_one]
  constructor
  · intro C h
    rw [lone, RootStep.cost, RootStep.telescope _ _ short C (by omega)]
    exact short C (by omega)
  intro p c d low high
  have big : 10 ≤ vertices (p.join (.node c d)) := by
    rw [countJoin, countNode]
    omega
  obtain ⟨p',c',d',u,e,w,pre,en,sz⟩ := RootCut.long _ big
  have len : Contour.size (key (p.join (.node c d))) = 10 :=
    (Ledger.sizeCode _).trans (min_eq_right big)
  rw [w] at len
  have first : vertices p' + (Contour.size u + 1) = 10 := by
    simpa only [vertices, Contour.size, List.count_append, List.count_cons_self] using len
  have inner : Contour.size u ≤ vertices c' :=
    (pre.trans (RootCut.initial c'.path)).count_le true
  obtain ⟨h₁,h₂,h₃⟩ := cut_unique e (k := 10) (by omega) high (by omega) (by omega)
  rw [← h₁] at w
  rw [← h₂] at pre
  have q := RootStep.longFactor _ _ short (RootBinding.priceLong _ good) good
    p c d u big w ⟨pre,en,sz⟩
  rw [div_eq_iff (good _).ne'] at q
  rw [lone, lone, q]
  unfold HF V
  ring

/-- info: 'PaperUpper.lemma8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma8

end
end PaperUpper
