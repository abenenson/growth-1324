module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.PromotedBlock
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.OnePrefix

/-! # Promoted labels along the line, in the order of the evaluator

The frozen source and the frozen known vector are sums over the cuts of a label. Here they are
written over a list of roots, with the helper sums of `Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.SourceSums`. `promL`
uses `nodes u` recursion levels. `promoted_fuel` shows that every sufficient number gives the same vector. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual axisLine rowModel rowSix)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The number of levels does not matter -/

theorem source_get {z : Point} {k : Option ℕ} {a c : Forest} {g h : Forest → Six}
    (e : ∀ p ∈ otherCuts k (.node c a), g p.1 = h p.1) : frozenSource z k a c g = frozenSource z k a c h := by
  have s : sumSix (otherCuts k (.node c a)) (fun q ↦ (exactModel z k q.2).A.cat (g q.1)) =
      sumSix (otherCuts k (.node c a)) fun q ↦ (exactModel z k q.2).A.cat (h q.1) := by
    unfold sumSix
    exact congrArg unpack (Finset.sum_congr rfl fun p hp ↦ by
      dsimp only
      rw [e p hp])
  unfold frozenSource
  dsimp only
  rw [s]

theorem promoted_nil (z : Point) (n : ℕ) : promotedU z n .nil = zeroSix := by cases n <;> rfl

theorem promoted_fuel (z : Point) : ∀ (n m : ℕ) (u : Forest), nodes u ≤ n → nodes u ≤ m →
    promotedU z n u = promotedU z m u := by
  intro n
  induction n with
  | zero =>
    intro m u hn _
    cases u with
    | nil => rw [promoted_nil,promoted_nil]
    | node c a => simp [nodes] at hn
  | succ n ih =>
    intro m u hn hm
    cases u with
    | nil => rw [promoted_nil,promoted_nil]
    | node c a =>
      have hu : nodes (.node c a) = nodes c+nodes a+1 := rfl
      cases m with
      | zero => omega
      | succ m =>
        simp only [promotedU,promoteModel]
        rw [source_get (h := promotedU z m) fun p hp ↦ ih m p.1 (by have := other_smaller hp; omega)
          (by have := other_smaller hp; omega)]

/-- The undepthed promoted parent along the axis line. -/
def promL (u : Forest) (y : ℝ) : Six := promotedU (axisLine y) (nodes u) u

theorem promL_nil (y : ℝ) : promL .nil y = zeroSix := rfl

/-- One undepthed promoted parent from the smaller ones. -/
theorem promL_node (c a : Forest) (y : ℝ) : promL (.node c a) y =
    tailL none (anchored none true (.node c a) τ) (frozenSource (axisLine y) none a c fun p ↦ promL p y)
      (frozenVector (axisLine y) none a c) y := by
  have e : frozenSource (axisLine y) none a c (promotedU (axisLine y) (nodes c+nodes a)) =
      frozenSource (axisLine y) none a c fun p ↦ promL p y := by
    refine source_get fun p hp ↦ promoted_fuel _ _ _ _ ?_ le_rfl
    have h := other_smaller hp
    have hu : nodes (.node c a) = nodes c+nodes a+1 := rfl
    omega
  rw [← e]
  rfl

/-- One row at outer anchor `v` from the undepthed parents. -/
theorem row_node (v : ℝ) (d : ℕ) (c a : Forest) (y : ℝ) : rowSix v (axisLine y) d (.node c a) =
    tailL (some d) v (frozenSource (axisLine y) (some d) a c fun p ↦ promL p y)
      (frozenVector (axisLine y) (some d) a c) y := by
  have e : frozenSource (axisLine y) (some d) a c (promotedU (axisLine y) (nodes (.node c a))) =
      frozenSource (axisLine y) (some d) a c fun p ↦ promL p y := by
    refine source_get fun p hp ↦ promoted_fuel _ _ _ _ ?_ le_rfl
    have s := (split_iff (.node c a) p.1 p.2).mp (List.mem_toFinset.mp hp)
    have l := congrArg nodes s
    rw [nodes_join] at l
    omega
  rw [← e]
  rfl

/-! ## 2. The known vector and the source over a list of roots -/

/-- `t * known` in the order of the evaluator. -/
def knownL (k : Option ℕ) (a : Root1) (l : List Root1) (y : ℝ) : Six :=
  (((rowL k (forestOf l) y).A.scale τ).cat (lastLocal (lastPrices (uEvent false a.c)) y τ)).plus
    (outerSum l (fun p q ↦ ((rowL k q y).A.scale τ).cat
      (lastLocal (lastPrices (uEvent true (.node a.c p))) y τ))
        ((wholeLocal (wholePrices (labelObs k true (forestOf (a :: l)))) y τ).scale τ))

theorem known_line_sum (k : Option ℕ) (a : Root1) (l : List Root1) (y : ℝ) :
    (frozenVector (axisLine y) k (forestOf l) a.c).scale τ = knownL k a l y := by
  have s : sumSix (splits (.node a.c (forestOf l))).toFinset (fun q ↦ (rowL k q.2 y).A.cat
      (lastLocal (lastPrices (uEvent true q.1)) y τ)) =
      sumS (splits (forestOf l)) fun p q ↦ (rowL k q y).A.cat
        (lastLocal (lastPrices (uEvent true (.node a.c p))) y τ) := by
    refine (sum_list (split_nodup _) fun p q ↦ (rowL k q y).A.cat
      (lastLocal (lastPrices (uEvent true p)) y τ)).trans ?_
    rw [sumS_node,nil_last,cat_none,none_plus]
  have v : frozenVector (axisLine y) k (forestOf l) a.c =
      (((rowL k (forestOf l) y).A.cat (lastLocal (lastPrices (uEvent false a.c)) y τ)).plus
        (sumSix (splits (.node a.c (forestOf l))).toFinset fun q ↦ (rowL k q.2 y).A.cat
          (lastLocal (lastPrices (uEvent true q.1)) y τ))).plus
            (wholeLocal (wholePrices (labelObs k true (.node a.c (forestOf l)))) y τ) := rfl
  unfold knownL
  rw [v,s,outer_eq,sumS_scale _ (fun q ↦ (rowL k q y).A)
    (fun p ↦ lastLocal (lastPrices (uEvent true (.node a.c p))) y τ),cat_out]
  apply six_ext <;> simp only [Six.plus,Six.scale,forestOf] <;> ring

/-- The source of an undepthed promoted label. -/
theorem source_none (a : Root1) (l : List Root1) (y : ℝ) :
    frozenSource (axisLine y) none (forestOf l) a.c (fun p ↦ promL p y) =
      ((rowL none (forestOf (a :: l)) y).W.plus
        (inner l fun p q ↦ ((rowL none q y).A.scale τ).cat (promL (.node a.c p) y))).plus
          (((pureSix y τ).scale τ).cat (knownL none a l y)) := by
  have i : sumSix (otherCuts none (.node a.c (forestOf l))) (fun q ↦ (rowL none q.2 y).A.cat (promL q.1 y)) =
      inner l fun p q ↦ (rowL none q y).A.cat (promL (.node a.c p) y) := by
    refine (other_inner (a :: l) fun p q ↦ (rowL none q y).A.cat (promL p y)).trans ?_
    change ((rowL none (forestOf (a :: l)) y).A.cat (promL .nil y)).plus _ = _
    rw [promL_nil,cat_none,none_plus]
  have j := inner_scale l (fun q ↦ (rowL none q y).A) (fun p ↦ promL (.node a.c p) y) τ
  have v : frozenSource (axisLine y) none (forestOf l) a.c (fun p ↦ promL p y) =
      ((rowL none (.node a.c (forestOf l)) y).W.plus ((sumSix (otherCuts none (.node a.c (forestOf l)))
        fun q ↦ (rowL none q.2 y).A.cat (promL q.1 y)).scale τ)).plus
          (((pureSix y τ).scale τ).cat ((frozenVector (axisLine y) none (forestOf l) a.c).scale τ)) := rfl
  rw [v,i,← j,known_line_sum]
  rfl

theorem none_cat (A : Six) : zeroSix.cat A = zeroSix := by
  apply six_ext <;> simp [Six.cat,zeroSix]

/-- The source of a promoted label at a depth. The label itself occurs in it, with the empty label at that depth. -/
theorem source_deep (d : ℕ) (a : Root1) (l : List Root1) (y : ℝ) :
    frozenSource (axisLine y) (some d) (forestOf l) a.c (fun p ↦ promL p y) =
      (rowL (some d) (forestOf (a :: l)) y).W.plus (outerSum l (fun p q ↦
        ((rowL (some d) q y).A.scale τ).cat (promL (.node a.c p) y)) zeroSix) := by
  have i : sumSix (otherCuts (some d) (.node a.c (forestOf l))) (fun q ↦ (rowL (some d) q.2 y).A.cat (promL q.1 y)) =
      sumS (splits (forestOf l)) fun p q ↦ (rowL (some d) q y).A.cat (promL (.node a.c p) y) := by
    refine (sum_list (split_nodup _) fun p q ↦ (rowL (some d) q y).A.cat (promL p y)).trans ?_
    rw [sumS_node,promL_nil,cat_none,none_plus]
  have v : frozenSource (axisLine y) (some d) (forestOf l) a.c (fun p ↦ promL p y) =
      ((rowL (some d) (.node a.c (forestOf l)) y).W.plus ((sumSix (otherCuts (some d) (.node a.c (forestOf l)))
        fun q ↦ (rowL (some d) q.2 y).A.cat (promL q.1 y)).scale τ)).plus
          (zeroSix.cat ((frozenVector (axisLine y) (some d) (forestOf l) a.c).scale τ)) := rfl
  rw [v,i,none_cat,plus_none,outer_eq,plus_none,
    sumS_scale _ (fun q ↦ (rowL (some d) q y).A) (fun p ↦ promL (.node a.c p) y)]
  rfl

end
end Domino.Motif.Eight.Arith.Pack
