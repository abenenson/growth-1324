module

public import Growth1324.Lower.TreeGaps

@[expose] public section

/-! # The lower bound, the lemma on free cuts and gaps

A forest is a list of trees, `size F` is its number of vertices and `F.length` its number of trees. An interleaving
of F and G is a word s with `Join F G s`: the letter `true` stands for the next vertex of F in preorder and the letter
`false` for the next vertex of G in postorder. It is allowed if `Legal F G s` holds. `k F G s` is the number of free
cuts after at least one letter and `gaps F G s` is the number of gaps. -/

open Growth1324.Forest.Trace Growth1324.Lower.TreeGaps

/-- The lemma on free cuts and gaps.
(i) For every interleaving s of F and G, allowed or not, k(s) + g(s) = t(F) + t(G).
(ii) Let s₁ be an interleaving of F₁ and G₁ and s₂ one of F₂ and G₂. Then s₁s₂ is an interleaving of F₁F₂ and G₁G₂.
It is allowed if and only if s₁ and s₂ are, and k and g are additive. -/
theorem PaperLower.lemma_cuts :
    (∀ (F G : Forest) (s : Bits), Join F G s → k F G s + gaps F G s = F.length + G.length) ∧
    ∀ (F₁ F₂ G₁ G₂ : Forest) (s₁ s₂ : Bits), Join F₁ G₁ s₁ → Join F₂ G₂ s₂ →
      Join (F₁ ++ F₂) (G₁ ++ G₂) (s₁ ++ s₂) ∧
      (Legal (F₁ ++ F₂) (G₁ ++ G₂) (s₁ ++ s₂) ↔ Legal F₁ G₁ s₁ ∧ Legal F₂ G₂ s₂) ∧
      k (F₁ ++ F₂) (G₁ ++ G₂) (s₁ ++ s₂) = k F₁ G₁ s₁ + k F₂ G₂ s₂ ∧
      gaps (F₁ ++ F₂) (G₁ ++ G₂) (s₁ ++ s₂) = gaps F₁ G₁ s₁ + gaps F₂ G₂ s₂ :=
  ⟨fun _ _ _ h ↦ k_add_gaps h, fun _ _ _ _ _ _ h g ↦
    ⟨h.append g,legal_append_iff h g,k_append h _ _ _,gaps_append h g⟩⟩

/-- info: 'PaperLower.lemma_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_cuts
