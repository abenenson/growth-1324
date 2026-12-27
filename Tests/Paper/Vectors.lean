import Tests.Paper.KernelDefinitions
import Tests.Paper.CurveConvergence

/-! # Appendix D.1, the vectors A_𝐗 and W_𝐗

A vector has one coordinate for each of the functions 𝟏_{U=∅}, 𝟏_{U=•}, m_s, S₁, S₂, S₃. The last
theorems identify these vectors on the curve with those of the library. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Domino.Motif.Eight (Six Regular LinearWeight unitSix pureSix oneSix leafSix twigSix twoSix)
open Set
noncomputable section

/-! ### Interleavings that end in T -/

/-- The number of allowed interleavings of T and U that are empty or have a vertex of T at the end,
Section 5.2. The library describes an interleaving by the gaps of T in which the vertices of U
stand, and here none of them is the gap after the last vertex of T. -/
def Bₜ (T U : Forest) : ℝ := Eight.blueCount T U

/-- B(T,U) counts all these sequences of gaps. -/
theorem B₂_eq (T U : Forest) : B₂ T U = Eight.allCount T U := (Eight.allCount_eq T U).symm

theorem Bₜ_le (T U : Forest) : Bₜ T U ≤ B₂ T U := by
  rw [B₂_eq]
  exact Nat.cast_le.mpr (Eight.blue_sub T U)

/-- The term of the sum W_𝐗(M), Section 5.2. -/
def lastTerm (t : ℝ) (X M : Forest → ℝ) (p : Forest × Forest) : ℝ :=
  t^(nodes p.1 + nodes p.2) * (Bₜ p.1 p.2 * σ p.1.mirror * σ p.2) * X p.1 * M p.2

/-- W_𝐗(M), Section 5.2. -/
def W (t : ℝ) (X M : Forest → ℝ) : ℝ := ∑' p, lastTerm t X M p

/-! ### The six functions of U -/

/-- 𝟏_{U=F}. -/
def one (F U : Forest) : ℝ := if U = F then 1 else 0

open Classical in
/-- S_i(U) for the special list L with the number i. It is m_s(U') if U is the forest U' followed
by L, and 0 otherwise, Appendix D.1. -/
def S (s : ℝ) (L U : Forest) : ℝ := if h : ∃ U', U = U'.join L then mₛ s h.choose else 0

/-- The six functions M. -/
def observables (s : ℝ) : List (Forest → ℝ) :=
  [one .nil,one Eight.leaf,mₛ s,S s Eight.leaf,S s Eight.twig,S s Eight.two]

/-- The vector with the coordinates F(M). -/
def vector (s : ℝ) (F : (Forest → ℝ) → ℝ) : Six :=
  ⟨F (one .nil),F (one Eight.leaf),F (mₛ s),F (S s Eight.leaf),F (S s Eight.twig),F (S s Eight.two)⟩

/-- The vector A_𝐗. -/
def vecA (s t : ℝ) (X : Forest → ℝ) : Six := vector s (A t X)
/-- The vector W_𝐗. -/
def vecW (s t : ℝ) (X : Forest → ℝ) : Six := vector s (W t X)

theorem one_self (F : Forest) : one F F = 1 := ite_eq_left rfl

theorem one_ne {F U : Forest} (h : U ≠ F) : one F U = 0 := ite_eq_right h

private theorem strip_self {s : ℝ} {L : Forest}
    (h : L = Eight.leaf ∨ L = Eight.twig ∨ L = Eight.two) : Eight.chosen.strip s L L = 1 := by
  rcases h with rfl|rfl|rfl
  · change one Eight.leaf Eight.leaf + Eight.chosen.factor s .nil * 0 = 1
    rw [one_self,mul_zero,add_zero]
  · change one Eight.twig Eight.twig + Eight.chosen.factor s Eight.leaf * 0 = 1
    rw [one_self,mul_zero,add_zero]
  · change one Eight.two Eight.two + Eight.chosen.factor s .nil *
      (one Eight.two Eight.leaf + Eight.chosen.factor s .nil * 0) = 1
    rw [one_self,one_ne (by decide),mul_zero,add_zero,mul_zero,add_zero]

private theorem strip_join {s : ℝ} {L : Forest}
    (h : L = Eight.leaf ∨ L = Eight.twig ∨ L = Eight.two) (U : Forest) :
    Eight.chosen.strip s L (U.join L) = Eight.chosen.marker s U := by
  have e := strip_self (s := s) h
  have b := Eight.chosen.basis_join s U L
  rcases h with rfl|rfl|rfl
  · have q := congrArg Six.l b
    change _ = Eight.chosen.strip s Eight.leaf U * one .nil Eight.leaf +
      Eight.chosen.marker s U * Eight.chosen.strip s Eight.leaf Eight.leaf at q
    rw [one_ne (by decide),e,mul_zero,mul_one,zero_add] at q
    exact q
  · have q := congrArg Six.tree b
    change _ = Eight.chosen.strip s Eight.twig U * one .nil Eight.twig +
      Eight.chosen.marker s U * Eight.chosen.strip s Eight.twig Eight.twig at q
    rw [one_ne (by decide),e,mul_zero,mul_one,zero_add] at q
    exact q
  · have q := congrArg Six.ll b
    change _ = Eight.chosen.strip s Eight.two U * one .nil Eight.two +
      Eight.chosen.strip s Eight.leaf U * one Eight.leaf Eight.two +
      Eight.chosen.marker s U * Eight.chosen.strip s Eight.two Eight.two at q
    rw [one_ne (F := .nil) (by decide),one_ne (F := Eight.leaf) (by decide),e,mul_zero,mul_zero,
      mul_one,add_zero,zero_add] at q
    exact q

private theorem strip_none {s : ℝ} {L U : Forest} (h : ∀ U' : Forest, U ≠ U'.join L) :
    Eight.chosen.strip s L U = 0 := by
  induction U with
  | nil => rfl
  | node H G _ ih =>
    have a : Forest.node H G ≠ L := h .nil
    have b := ih fun U' e ↦ h (.node H U') (congrArg (Forest.node H) e)
    change one L (.node H G) + Eight.chosen.factor s H * Eight.chosen.strip s L G = 0
    rw [one_ne a,b,mul_zero,add_zero]

theorem S_eq {s : ℝ} {L : Forest} (h : L = Eight.leaf ∨ L = Eight.twig ∨ L = Eight.two)
    (U : Forest) : S s L U = Eight.chosen.strip s L U := by
  unfold S
  split_ifs with e
  · exact (mₛ_eq s _).trans ((strip_join h _).symm.trans
      (congrArg (Eight.chosen.strip s L) e.choose_spec.symm))
  · exact (strip_none fun U' q ↦ e ⟨U',q⟩).symm

theorem vector_eq (s : ℝ) (F : (Forest → ℝ) → ℝ) : vector s F = Eight.chosen.initial s F := by
  have m : mₛ s = Eight.chosen.marker s := funext (mₛ_eq s)
  have a : S s Eight.leaf = Eight.chosen.strip s Eight.leaf := funext (S_eq (.inl rfl))
  have b : S s Eight.twig = Eight.chosen.strip s Eight.twig := funext (S_eq (.inr (.inl rfl)))
  have c : S s Eight.two = Eight.chosen.strip s Eight.two := funext (S_eq (.inr (.inr rfl)))
  rw [vector,m,a,b,c]
  rfl

/-- The six functions are at most m_y in absolute value for 0 ≤ s ≤ y. -/
theorem observable_le {s y : ℝ} (hs : 0 ≤ s) (le : s ≤ y) {M : Forest → ℝ}
    (hM : M ∈ observables s) (U : Forest) : |M U| ≤ Eight.chosen.marker y U := by
  simp only [observables,List.mem_cons,List.not_mem_nil,or_false] at hM
  rcases hM with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Eight.small_iso (hs.trans le) _ U
  · exact Eight.small_iso (hs.trans le) _ U
  · rw [mₛ_eq]
    exact Eight.small_marker hs le U
  · rw [S_eq (.inl rfl)]
    exact Eight.small_strip hs le _ U
  · rw [S_eq (.inr (.inl rfl))]
    exact Eight.small_strip hs le _ U
  · rw [S_eq (.inr (.inr rfl))]
    exact Eight.small_strip hs le _ U

/-! ### The vectors on the curve -/

section
variable {s y : ℝ} {X M : Forest → ℝ}

theorem curve_one (hy : y ∈ Ioo 0 y₀) : y ≤ 1 := hy.2.le.trans turn.small

theorem curve_fifth (hy : y ∈ Ioo 0 y₀) : θ y < 1/5 :=
  (turn.regular.upper turn.flat.continuousWithinAt hy).trans_le turn.upper

/-- The sum A_𝐗(M) converges on the curve. -/
theorem sum_A (hy : y ∈ Ioo 0 y₀) (hX : LinearWeight X)
    (hM : ∀ U, |M U| ≤ Eight.chosen.marker y U) :
    HasSum (pairTerm (θ y) X M) (Eight.total Eight.allCount X (θ y) M) := by
  have e : pairTerm (θ y) X M = Eight.weighed Eight.allCount X M (θ y) := by
    funext p
    simp only [pairTerm,Eight.weighed,Eight.raw,ω,B₂_eq,σ_eq,Motif.size]
    ring
  rw [e]
  exact turn.regular.raw_sum hy le_rfl hX hM

/-- The sum W_𝐗(M) converges on the curve. -/
theorem sum_W (hy : y ∈ Ioo 0 y₀) (hX : LinearWeight X)
    (hM : ∀ U, |M U| ≤ Eight.chosen.marker y U) :
    HasSum (lastTerm (θ y) X M) (Eight.total Eight.blueCount X (θ y) M) := by
  have e : lastTerm (θ y) X M = Eight.weighed Eight.blueCount X M (θ y) := by
    funext p
    simp only [lastTerm,Eight.weighed,Eight.raw,Bₜ,σ_eq,Motif.size]
    ring
  rw [e]
  exact turn.regular.raw_sum hy Eight.blue_sub hX hM

private theorem initial_congr {F G : (Forest → ℝ) → ℝ} (hs : 0 ≤ s) (le : s ≤ y)
    (h : ∀ M, (∀ U, |M U| ≤ Eight.chosen.marker y U) → F M = G M) :
    Eight.chosen.initial s F = Eight.chosen.initial s G := by
  have o (L : Forest) := h _ (Eight.small_iso (hs.trans le) L)
  have m := h _ (Eight.small_marker hs le)
  have r (L : Forest) := h _ (Eight.small_strip hs le L)
  simp only [Eight.Weights.initial,Six.mk.injEq]
  exact ⟨o _,o _,m,r _,r _,r _⟩

/-- The vector A_𝐗 is the one of the library. -/
theorem vecA_eq (hy : y ∈ Ioo 0 y₀) (hs : 0 ≤ s) (le : s ≤ y) (hX : LinearWeight X) :
    vecA s (θ y) X = Eight.six Eight.allCount X s (θ y) :=
  (vector_eq s _).trans (initial_congr hs le fun _ hM ↦ (sum_A hy hX hM).tsum_eq)

/-- The vector W_𝐗 is the one of the library. -/
theorem vecW_eq (hy : y ∈ Ioo 0 y₀) (hs : 0 ≤ s) (le : s ≤ y) (hX : LinearWeight X) :
    vecW s (θ y) X = Eight.six Eight.blueCount X s (θ y) :=
  (vector_eq s _).trans (initial_congr hs le fun _ hM ↦ (sum_W hy hX hM).tsum_eq)

/-- The explicit vectors in `KernelDefinitions` are A_∅, W_•, A_•, W_{•(•)} and W_{••}. -/
theorem small_vectors (hy : y ∈ Ioo 0 y₀) (hs : 0 < s) (le : s ≤ y) :
    vecA s (θ y) (one .nil) = pureSix s (θ y) ∧
    vecW s (θ y) (one Eight.leaf) = leafSix s (θ y) ∧
    vecA s (θ y) (one Eight.leaf) = oneSix s (θ y) ∧
    vecW s (θ y) (one Eight.twig) = twigSix s (θ y) ∧
    vecW s (θ y) (one Eight.two) = twoSix s (θ y) := by
  obtain ⟨a,b,c,d,e⟩ :=
    turn.regular.small_shapes hy hs le (le.trans (curve_one hy)) (curve_fifth hy)
  have w (F : Forest) : LinearWeight (one F) := Eight.weight_iso F
  exact ⟨(vecA_eq hy hs.le le (w _)).trans a,(vecW_eq hy hs.le le (w _)).trans b,
    (vecA_eq hy hs.le le (w _)).trans c,(vecW_eq hy hs.le le (w _)).trans d,
    (vecW_eq hy hs.le le (w _)).trans e⟩

end

/-- info: 'PaperLower.S_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S_eq
/-- info: 'PaperLower.vecA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vecA_eq
/-- info: 'PaperLower.vecW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vecW_eq
/-- info: 'PaperLower.small_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small_vectors

end
end PaperLower
