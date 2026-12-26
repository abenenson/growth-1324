module

public import Growth1324.Lower.Law.Context.Concatenation
public import Growth1324.Lower.Analytic.Reference.RedForests

/-! # Terminal red vertices in actual shuffle layouts

`redEquiv` takes a blue-ending layout unchanged or appends the final red root to an old layout.
Its inverse removes that root precisely when the shuffle ends in red.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Context
noncomputable section

variable {a b c B R : Forest}

theorem nodes_grow (a b : Forest) : nodes (grow a b) = nodes a + 1 + nodes b := by
  rw [grow_nodes, nodes_join]
  omega

/-- Natural gap coordinates. Values outside the red word are irrelevant. -/
def gap (x : Layout B R) (i : ℕ) :=
  if h : i < nodes R then (x.val.val ⟨i,h⟩).val else 0

theorem gap_le (x : Layout B R) {i : ℕ} (hi : i < nodes R) :
    gap x i ≤ nodes B := by
  rw [gap, dite_eq_left hi]
  exact Nat.le_of_lt_succ (x.val.val ⟨i,hi⟩).isLt

theorem gap_mono (x : Layout B R) {i j : ℕ} (ij : i ≤ j) (hj : j < nodes R) :
    gap x i ≤ gap x j := by
  rw [gap, dite_eq_left (ij.trans_lt hj), gap, dite_eq_left hj]
  exact x.val.property (Fin.mk_le_mk.mpr ij)

theorem gap_valid (x : Layout B R) {i j : ℕ} (ij : i < j) (hj : j < nodes R)
    (inv : rank R j < rank R i) : barrier B (gap x j) ≤ gap x i := by
  rw [gap, dite_eq_left hj, gap, dite_eq_left (ij.trans hj)]
  exact x.property ⟨j,hj⟩ ⟨i,ij.trans hj⟩ ij inv

theorem layout_ext {x y : Layout B R} (e : ∀ i < nodes R, gap x i = gap y i) :
    x = y := by
  refine Subtype.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_))
  simpa only [gap, dite_eq_left i.isLt] using e i i.isLt

/-- The three constraints on the finite part of a gap sequence. -/
structure Legal (B R : Forest) (g : ℕ → ℕ) : Prop where
  bound : ∀ i < nodes R, g i ≤ nodes B
  mono : ∀ i j, i ≤ j → j < nodes R → g i ≤ g j
  valid : ∀ i j, i < j → j < nodes R → rank R j < rank R i → barrier B (g j) ≤ g i

def layout (g : ℕ → ℕ) (h : Legal B R g) : Layout B R :=
  ⟨⟨fun i ↦ ⟨g i, Nat.lt_succ_of_le (h.bound _ i.isLt)⟩,
    fun _ j ij ↦ h.mono _ _ ij j.isLt⟩, fun j _ ij inv ↦ h.valid _ _ ij j.isLt inv⟩

theorem gap_layout {g : ℕ → ℕ} (h : Legal B R g) {i : ℕ} (hi : i < nodes R) :
    gap (layout g h) i = g i := by
  rw [gap, dite_eq_left hi]
  rfl

/-- A shuffle ending in blue, with the empty shuffle included. -/
abbrev Blue (B R : Forest) :=
  {x : Layout B R // ∀ i < nodes R, gap x i < nodes B}

theorem inversion_join {i j : ℕ} (ij : i < j) (_hj : j < nodes (a.join b)) :
    rank (a.join b) j < rank (a.join b) i ↔
      (j < nodes a ∧ rank a j < rank a i) ∨
      (nodes a ≤ i ∧ rank b (j - nodes a) < rank b (i - nodes a)) := by
  by_cases l : j < nodes a
  · rw [rank_join_left l, rank_join_left (ij.trans l)]
    omega
  have r : rank (a.join b) j = nodes a + rank b (j - nodes a) := by
    simpa only [Nat.add_sub_of_le (le_of_not_gt l)] using rank_join_right a b (j - nodes a)
  rw [r]
  by_cases h : i < nodes a
  · rw [rank_join_left h]
    have := rank_lt h
    omega
  have u : rank (a.join b) i = nodes a + rank b (i - nodes a) := by
    simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using rank_join_right a b (i - nodes a)
  rw [u]
  omega

theorem inversion_grow {i j : ℕ} (ij : i < j) (hj : j < nodes (a.join b)) :
    rank (grow a b) j < rank (grow a b) i ↔ rank (a.join b) j < rank (a.join b) i := by
  have h : j < nodes (grow a b) := by rw [grow_nodes]; omega
  rw [inversion_join ij hj, grow, inversion_join ij h]
  rw [nodes_join] at hj
  by_cases hi : nodes a ≤ i
  · rw [child_rank (show j - nodes a < nodes b by omega),
      child_rank (show i - nodes a < nodes b by omega)]
    omega
  simp [hi]

theorem closed (B : Forest) : barrier B (nodes B) = 0 := by
  simpa using boundary B nil

def appendGap (x : Layout B (a.join b)) (i : ℕ) :=
  if i < nodes (a.join b) then gap x i else nodes B

theorem append_legal (x : Layout B (a.join b)) : Legal B (grow a b) (appendGap x) := by
  constructor
  · intro i _
    unfold appendGap
    split
    · exact gap_le _ ‹_›
    · exact le_rfl
  · intro i j ij _
    unfold appendGap
    by_cases h : j < nodes (a.join b)
    · rw [ite_eq_left h, ite_eq_left (ij.trans_lt h)]
      exact gap_mono x ij h
    rw [ite_eq_right h]
    split
    · exact gap_le _ ‹_›
    · exact le_rfl
  · intro i j ij _ inv
    unfold appendGap
    by_cases h : j < nodes (a.join b)
    · rw [ite_eq_left h, ite_eq_left (ij.trans h)]
      exact gap_valid x ij h ((inversion_grow ij h).mp inv)
    rw [ite_eq_right h, closed]
    exact Nat.zero_le _

/-- Append at the terminal gap with an arbitrary suffix of the old roots as children. -/
def appendRed (x : Layout B (a.join b)) := layout _ (append_legal x)

theorem red_gap (x : Layout B (a.join b)) {i : ℕ} (hi : i < nodes (a.join b)) :
    gap (appendRed x) i = gap x i := by
  rw [appendRed, gap_layout _ (by rw [grow_nodes]; omega), appendGap, ite_eq_left hi]

theorem red_last (x : Layout B (a.join b)) :
    gap (appendRed x) (nodes (a.join b)) = nodes B := by
  rw [appendRed, gap_layout _ (by rw [grow_nodes]; omega), appendGap, ite_eq_right (lt_irrefl _)]

theorem red_injective : Function.Injective (appendRed (B := B) (a := a) (b := b)) := by
  intro x y h
  apply layout_ext
  intro i hi
  rw [← red_gap x hi, ← red_gap y hi, h]

theorem remove_legal (x : Layout B (grow a b)) : Legal B (a.join b) (gap x) := by
  constructor
  · intro i hi
    exact gap_le x (by rw [grow_nodes]; omega)
  · intro i j ij hj
    exact gap_mono x ij (by rw [grow_nodes]; omega)
  · intro i j ij hj inv
    exact gap_valid x ij (by rw [grow_nodes]; omega) ((inversion_grow ij hj).mpr inv)

theorem red_ne_blue (x : Layout B (a.join b)) (y : Blue B (grow a b)) :
    appendRed x ≠ y.val := by
  intro h
  have hl := y.property (nodes (a.join b)) (by rw [grow_nodes]; omega)
  rw [← h, red_last] at hl
  exact lt_irrefl _ hl

/-- Partition by the final color. In the red case the suffix becomes roots again. -/
def redEquiv (B a b : Forest) :
    Blue B (grow a b) ⊕ Layout B (a.join b) ≃ Layout B (grow a b) := by
  refine Equiv.ofBijective (Sum.elim Subtype.val appendRed) ⟨?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (red_ne_blue y x h.symm)
    · exact False.elim (red_ne_blue x y h)
    · exact congrArg Sum.inr (red_injective h)
  intro x
  have hn : nodes (a.join b) < nodes (grow a b) := by rw [grow_nodes]; omega
  rcases (gap_le x hn).eq_or_lt with h | h
  · refine ⟨.inr (layout _ (remove_legal x)), ?_⟩
    change appendRed _ = _
    apply layout_ext
    intro i hi
    rw [grow_nodes] at hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e | e
    · rw [e, red_last, h]
    rw [red_gap _ e, gap_layout _ e]
  refine ⟨.inl ⟨x, ?_⟩, rfl⟩
  intro i hi
  rw [grow_nodes] at hi
  exact (gap_mono x (Nat.le_of_lt_succ hi) hn).trans_lt h

/-- All legal shuffles in ordinary red order. -/
def allCount (B R : Forest) := Nat.card (Layout B R)

/-- The empty shuffle and all blue-ending shuffles. -/
def blueCount (B R : Forest) := Nat.card (Blue B R)

theorem red_count (B a b : Forest) :
    allCount B (grow a b) = blueCount B (grow a b) + allCount B (a.join b) := by
  rw [allCount, ← Nat.card_congr (redEquiv B a b), Nat.card_sum]
  rfl

theorem allCount_eq (B R : Forest) : (allCount B R : ℝ) = shuffles (B, R.mirror) := by
  simp only [Context.ways, mirror_mirror, allCount]

theorem blue_empty (B : Forest) : blueCount B nil = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  have h : Legal B nil (fun _ ↦ 0) := by
    constructor <;> simp [nodes]
  refine ⟨⟨layout _ h, by simp [nodes]⟩, fun y ↦ Subtype.ext (layout_ext ?_)⟩
  simp [nodes]

theorem no_blue (c f : Forest) : blueCount nil (node c f) = 0 := by
  have : IsEmpty (Blue nil (node c f)) :=
    ⟨fun x ↦ Nat.not_lt_zero _ (x.property 0 (by simp [nodes]))⟩
  simp [blueCount]

theorem all_empty (B : Forest) : allCount B nil = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  have h : Legal B nil (fun _ ↦ 0) := by
    constructor <;> simp [nodes]
  refine ⟨layout _ h, fun y ↦ layout_ext ?_⟩
  simp [nodes]

end
end Domino.Motif.Eight
