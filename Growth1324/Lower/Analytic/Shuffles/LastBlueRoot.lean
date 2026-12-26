module

public import Growth1324.Lower.Analytic.Shuffles.LastRedVertex

/-! # Splitting a blue-ending shuffle at the last blue root

The red cut is between whole trees because an open blue root prevents
a red inversion from straddling it. `blueEquiv` recovers both layouts
and the cut. `blue_count` sums over the distinct cuts.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Context Finset
noncomputable section

variable {a b c d R : Forest}

/-- A downward-closed initial segment closed under red ancestry
ends between trees. -/
theorem forest_cut (R : Forest) (P : ℕ → Prop)
    (down : ∀ i j, i ≤ j → j < nodes R → P j → P i)
    (up : ∀ i j, i < j → j < nodes R → rank R j < rank R i → P i → P j) :
    ∃ c d, c.join d = R ∧ ∀ i < nodes R, P i ↔ i < nodes c := by
  induction R generalizing P with
  | nil => exact ⟨nil, nil, rfl, by simp [nodes]⟩
  | node u f _ ih =>
    have h : nodes u < nodes (node u f) := by rw [nodes]; omega
    by_cases hr : P (nodes u)
    · let n := nodes u + 1
      have hn : nodes (node u f) = n + nodes f := by unfold n; rw [nodes]; omega
      obtain ⟨c,d,e,k⟩ := ih (fun i ↦ P (nodes u + 1 + i))
        (fun i j ij hj ↦ down _ _ (Nat.add_le_add_left ij _) (by rw [nodes]; omega))
        (fun i j ij hj inv ↦ up _ _ (Nat.add_lt_add_left ij _) (by rw [nodes]; omega)
          (by rw [next_rank, next_rank]; omega))
      refine ⟨node u c, d, by rw [join, e], fun i hi ↦ ?_⟩
      rw [nodes]
      by_cases l : i ≤ nodes u
      · exact iff_of_true (down i _ l h hr) (by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show nodes u + 1 ≤ i by omega)
      rw [k j (by unfold n at hn; omega)]
      omega
    refine ⟨nil, node u f, rfl, fun i hi ↦ iff_of_false (fun hp ↦ hr ?_) (by simp [nodes])⟩
    rcases lt_or_ge i (nodes u) with l | l
    · exact up i _ l h (by rw [first_rank, child_rank l]; omega) hp
    exact down _ i l hi hp

theorem early_eq (a b : Forest) {i : ℕ} (hi : i ≤ nodes a) :
    barrier (a.join b) i = barrier a i := by
  refine le_antisymm (early a b _ hi) (barrier_le.mpr ?_)
  intro x y xy hy lo high
  have h := active (f := a.join b) (x := x) (y := y) (j := i) xy
    (by rw [nodes_join]; omega) (by rwa [rank_join_left hy])
    (by rwa [rank_join_left (xy.trans hy)])
  rwa [rank_join_left hy] at h

theorem cut_exists (x : Blue (grow a b) R) :
    ∃ c d, c.join d = R ∧ ∀ i < nodes R, gap x.val i ≤ nodes a ↔ i < nodes c := by
  refine forest_cut R (fun i ↦ gap x.val i ≤ nodes a)
    (fun i j ij hj h ↦ (gap_mono _ ij hj).trans h) ?_
  intro i j ij hj inv hi
  by_contra! h
  have v := gap_valid x.val ij hj inv
  have l := (x.property j hj).trans_eq (nodes_grow a b)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show nodes a + 1 ≤ gap x.val j by omega)
  have w : nodes a + 1 ≤ barrier (grow a b) (gap x.val j) := by
    rw [e]
    exact root_open a nil (by omega : k < nodes b)
  omega

def atRoot (x : Layout a c) (y : Blue b d) (i : ℕ) :=
  if i < nodes c then gap x i else nodes a + 1 + gap y.val (i - nodes c)

theorem root_lt (e : c.join d = R) (x : Layout a c) (y : Blue b d) (i : ℕ)
    (hi : i < nodes R) : atRoot x y i < nodes (grow a b) := by
  subst R
  rw [nodes_join] at hi
  rw [nodes_grow, atRoot]
  split
  · rename_i h
    have := gap_le x h
    omega
  exact Nat.add_lt_add_left (y.property _ (by omega)) _

theorem root_legal (e : c.join d = R) (x : Layout a c) (y : Blue b d) :
    Legal (grow a b) R (atRoot x y) := by
  refine ⟨fun i hi ↦ (root_lt e x y i hi).le, ?_, ?_⟩
  · subst R
    intro i j ij hj
    rw [nodes_join] at hj
    unfold atRoot
    split <;> split
    · exact gap_mono _ ij ‹_›
    · have := gap_le x (show i < nodes c by assumption)
      omega
    · omega
    exact Nat.add_le_add_left (gap_mono _ (Nat.sub_le_sub_right ij _) (by omega)) _
  subst R
  intro i j ij hj inv
  rw [inversion_join ij hj] at inv
  rw [nodes_join] at hj
  rcases inv with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [atRoot, atRoot, ite_eq_left h, ite_eq_left (ij.trans h),
      grow, early_eq a _ (gap_le x h)]
    exact gap_valid x ij h h'
  have k : j - nodes c < nodes d := by omega
  rw [atRoot, atRoot, ite_eq_right (by omega), ite_eq_right (by omega),
    grow, inside a nil (y.property _ k)]
  exact Nat.add_le_add_left (gap_valid y.val (by omega) k h') _

theorem root_unique {c' d' : Forest} (e : c.join d = R) (e' : c'.join d' = R)
    (x : Layout a c) (y : Blue b d) (x' : Layout a c') (y' : Blue b d')
    (eq : ∀ i < nodes R, atRoot x y i = atRoot x' y' i) : c = c' ∧ d = d' := by
  have h := congrArg nodes e
  have k := congrArg nodes e'
  rw [nodes_join] at h k
  apply join_recover _ (e.trans e'.symm)
  rcases lt_trichotomy (nodes c) (nodes c') with l | l | l
  · have v := eq (nodes c) (by omega)
    rw [atRoot, atRoot, ite_eq_right (lt_irrefl _), ite_eq_left l] at v
    have := gap_le x' l
    omega
  · exact l
  have v := eq (nodes c') (by omega)
  rw [atRoot, atRoot, ite_eq_left l, ite_eq_right (lt_irrefl _)] at v
  have := gap_le x l
  omega

/-- The finite set of cuts contains each possible red prefix exactly once. -/
abbrev Cut (R : Forest) := ↥(splits R).toFinset

abbrev Pieces (a b R : Forest) :=
  Σ u : Cut R, Layout a u.val.1 × Blue b u.val.2

theorem cut_eq (u : Cut R) : u.val.1.join u.val.2 = R := by
  exact (split_iff _ _ _).mp (List.mem_toFinset.mp u.property)

def combine (z : Pieces a b R) : Blue (grow a b) R := by
  refine ⟨layout _ (root_legal (cut_eq z.1) z.2.1 z.2.2), fun i hi ↦ ?_⟩
  rw [gap_layout _ hi]
  exact root_lt (cut_eq z.1) _ _ i hi

theorem combine_gap (z : Pieces a b R) (i : ℕ) (hi : i < nodes R) :
    gap (combine z).val i = atRoot z.2.1 z.2.2 i := by
  exact gap_layout (root_legal (cut_eq z.1) z.2.1 z.2.2) hi

theorem combine_inj : Function.Injective (combine (a := a) (b := b) (R := R)) := by
  rintro ⟨u,x,y⟩ ⟨v,p,q⟩ eq
  have h (i : ℕ) (hi : i < nodes R) : atRoot x y i = atRoot p q i := by
    have e := congrArg (fun z ↦ gap z.val i) eq
    rwa [combine_gap _ _ hi, combine_gap _ _ hi] at e
  obtain ⟨l,r⟩ := root_unique (cut_eq u) (cut_eq v) x y p q h
  have uv : u = v := Subtype.ext (Prod.ext l r)
  subst v
  have n := congrArg nodes (cut_eq u)
  rw [nodes_join] at n
  have ex : x = p := by
    apply layout_ext
    intro i hi
    have k := h i (by omega)
    rwa [atRoot, atRoot, ite_eq_left hi, ite_eq_left hi] at k
  have ey : y = q := by
    refine Subtype.ext (layout_ext ?_)
    intro i hi
    have k := h (nodes u.val.1 + i) (by omega)
    simp [atRoot] at k
    exact k
  rw [ex, ey]

theorem separate (z : Blue (grow a b) (c.join d))
    (cut : ∀ i < nodes (c.join d), gap z.val i ≤ nodes a ↔ i < nodes c) :
    ∃ x : Layout a c, ∃ y : Blue b d,
      ∀ i < nodes (c.join d), gap z.val i = atRoot x y i := by
  have pre {i : ℕ} (hi : i < nodes c) : i < nodes (c.join d) := by rw [nodes_join]; omega
  have h₁ : Legal a c (gap z.val) := by
    constructor
    · exact fun i hi ↦ (cut i (pre hi)).mpr hi
    · exact fun i j ij hj ↦ gap_mono _ ij (pre hj)
    intro i j ij hj inv
    have h := gap_valid z.val ij (pre hj) ((inversion_join ij (pre hj)).mpr (.inl ⟨hj,inv⟩))
    exact (early_eq a (node b nil) ((cut j (pre hj)).mpr hj)).symm.le.trans h
  let g (i : ℕ) := gap z.val (nodes c + i) - (nodes a + 1)
  have post {i : ℕ} (hi : i < nodes d) : nodes c + i < nodes (c.join d) := by
    rw [nodes_join]
    omega
  have shift {i : ℕ} (hi : i < nodes d) :
      gap z.val (nodes c + i) = nodes a + 1 + g i := by
    have := cut _ (post hi)
    unfold g
    omega
  have bound {i : ℕ} (hi : i < nodes d) : g i < nodes b := by
    have h := (z.property _ (post hi)).trans_eq (nodes_grow a b)
    rw [shift hi] at h
    omega
  have h₂ : Legal b d g := by
    constructor
    · exact fun i hi ↦ (bound hi).le
    · intro i j ij hj
      exact Nat.sub_le_sub_right (gap_mono z.val (Nat.add_le_add_left ij _) (post hj)) _
    intro i j ij hj inv
    have v := gap_valid z.val (Nat.add_lt_add_left ij _) (post hj)
      (by rw [rank_join_right, rank_join_right]; omega)
    rw [shift hj, shift (ij.trans hj)] at v
    have k : barrier (grow a b) (nodes a + 1 + g j) =
        nodes a + 1 + barrier b (g j) := inside a nil (bound hj)
    rw [k] at v
    omega
  refine ⟨layout _ h₁, ⟨layout _ h₂, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [gap_layout _ hi]
    exact bound hi
  rw [nodes_join] at hi
  rw [atRoot]
  split
  · rename_i h
    exact (gap_layout h₁ h).symm
  have k : i - nodes c < nodes d := by omega
  rw [gap_layout h₂ k, ← shift k, Nat.add_sub_of_le (by omega : nodes c ≤ i)]

/-- A last blue root gives a unique cut into a general left shuffle
and a blue-ending shuffle on its children. -/
def blueEquiv (a b R : Forest) : Pieces a b R ≃ Blue (grow a b) R := by
  refine Equiv.ofBijective combine ⟨combine_inj, fun z ↦ ?_⟩
  obtain ⟨c, d, e, cut⟩ := cut_exists z
  subst R
  obtain ⟨x, y, h⟩ := separate z cut
  let u : Cut (c.join d) := ⟨(c,d), List.mem_toFinset.mpr ((split_iff _ _ _).mpr rfl)⟩
  refine ⟨⟨u,x,y⟩, Subtype.ext (layout_ext fun i hi ↦ ?_)⟩
  rw [combine_gap _ _ hi]
  exact (h i hi).symm

/-- The coefficient identity counts actual layouts, with both extreme cuts. -/
theorem blue_count (a b R : Forest) :
    blueCount (grow a b) R =
      ∑ u ∈ (splits R).toFinset, allCount a u.1 * blueCount b u.2 := by
  rw [blueCount, ← Nat.card_congr (blueEquiv a b R), Pieces, Nat.card_sigma]
  conv_rhs => rw [← sum_coe_sort]
  simp only [Nat.card_prod, allCount, blueCount]

/-- A red two-vertex tree cannot straddle the root of a blue two-vertex tree
when the last vertex is blue. -/
theorem no_crossing (x : Blue twig twig) (h : gap x.val 0 = 0) :
    gap x.val 1 ≠ 1 := by
  intro h₁
  have v := gap_valid x.val (show 0 < 1 by decide)
    (by simp [twig, leaf, nodes]) (by simp [twig, leaf, rank, nodes])
  have u : 1 ≤ barrier twig 1 := root_open nil nil (c := leaf) (j := 0)
    (by simp [leaf, nodes])
  rw [h, h₁] at v
  omega

end
end Domino.Motif.Eight
