module

public import Growth1324.Upper.Equations.FiniteSums
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.LinearCombination

/-! # First descents: finite equations

The masses of the first descents are nonnegative and add up to at most one. Every descent with more than seven
second-row vertices ends in the mask zero. So the infinite sums split into finitely many terms and one column, and the
column solves a finite linear equation. This proves the statements `Masses`, `DropSplit`,
`RestEquation` and `RestStep` of `FiniteSums`. -/

@[expose] public section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

/-! ## The masks after a descent -/

/-- One more opening that is closed again. -/
def double (i : Mask) : Mask := ⟨2 * i.val % 512, Nat.mod_lt _ (by decide)⟩

theorem down_up (i : Mask) : down (up i) = double i := by
  revert i
  decide +kernel

theorem down_double (i : Mask) : down (double i) = double (down i) := by
  revert i
  decide +kernel

theorem down_even (i : Mask) : (down i).val % 2 = 0 := by
  revert i
  decide +kernel

theorem fall_zero (i : Mask) : fall 0 i = down i :=
  Fin.ext (by simp only [fall, pow_zero, Nat.one_mul]; exact Nat.mod_eq_of_lt (down i).isLt)

theorem fall_succ (g : ℕ) (i : Mask) : fall (g + 1) i = double (fall g i) := by
  apply Fin.ext
  simp only [fall, double, pow_succ, Nat.mul_mod_mod]
  congr 1
  ring

theorem fall_up (a : ℕ) (i : Mask) : fall a (up i) = double^[a + 1] i := by
  induction a with
  | zero => rw [fall_zero, down_up]; rfl
  | succ a ih => rw [fall_succ, ih, Function.iterate_succ_apply' double (a + 1)]

theorem down_iterate (a : ℕ) (i : Mask) : down (double^[a] i) = double^[a] (down i) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', down_double, ih, Function.iterate_succ_apply']

theorem fall_eq (g : ℕ) (i : Mask) : fall g i = double^[g] (down i) := by
  induction g with
  | zero => exact fall_zero i
  | succ g ih => rw [fall_succ, ih, Function.iterate_succ_apply']

theorem fall_fall (a b : ℕ) (i : Mask) : fall b (fall a (up i)) = fall (a + b + 1) i := by
  rw [fall_eq b, fall_up, down_iterate, fall_eq, ← Function.iterate_add_apply]
  congr 1
  omega

/-- A descent with eight or more second-row vertices forgets every older opening. -/
theorem fall_far {g : ℕ} (h : 8 ≤ g) (i : Mask) : fall g i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  apply Fin.ext
  have even := Nat.mod_add_div (down i).val 2
  rw [down_even, Nat.zero_add] at even
  change 2 ^ (8 + k) * (down i).val % 512 = 0
  rw [← even, pow_add, show 2 ^ 8 * 2 ^ k * (2 * ((down i).val / 2)) = 512 * (2 ^ k * ((down i).val / 2)) by ring]
  exact Nat.mul_mod_right _ _

/-! ## Sums over cuts -/

/-- Induction along the removal of the first root. -/
theorem join_induction {P : Domino.Forest → Prop} (nil : P .nil) (node : ∀ c f, P (c.join f) → P (.node c f)) :
    ∀ F, P F
  | .nil => nil
  | .node c f => node c f (join_induction nil node (c.join f))
termination_by F => sizeOf F
decreasing_by
  have := sizeOf_join c f
  simp only [Domino.Forest.node.sizeOf_spec]
  omega

theorem sum_cuts_nil (φ : Domino.Forest × Domino.Forest → ℝ) : ((cuts .nil).map φ).sum = φ (.nil, .nil) := by
  simp [cuts]

theorem sum_cuts_node (φ : Domino.Forest × Domino.Forest → ℝ) (c f : Domino.Forest) :
    ((cuts (.node c f)).map φ).sum =
      φ (.nil, .node c f) + ((cuts f).map fun p => φ (.node c p.1, p.2)).sum := by
  simp [cuts, Function.comp_def]

/-- Cutting the first part again, or cutting the second part again, gives the same triples. -/
theorem sum_cuts_cuts (φ : Domino.Forest → Domino.Forest → ℝ) (F : Domino.Forest) :
    ((cuts F).map fun p => ((cuts p.1).map fun r => φ r.1 r.2).sum).sum =
      ((cuts F).map fun p => ((cuts p.2).map fun r => φ p.1 r.1).sum).sum := by
  induction F generalizing φ with
  | nil => simp only [sum_cuts_nil]
  | node c f _ ih =>
    simp only [sum_cuts_node, sum_cuts_nil, List.sum_map_add, ih fun I J => φ (.node c I) J, add_assoc]

theorem prefix_join (c f : Domino.Forest) {φ : Domino.Forest → ℝ} (h : ∀ F, 0 ≤ φ F) :
    ((cuts f).map fun p => φ (c.join p.1)).sum ≤ ((cuts (c.join f)).map fun p => φ p.1).sum := by
  induction c generalizing φ with
  | nil => exact le_rfl
  | node d c _ ih =>
    simp only [Domino.Forest.join, sum_cuts_node]
    exact (ih fun F => h (.node d F)).trans (le_add_of_nonneg_left (h _))

theorem self_mem_cuts (F : Domino.Forest) : (F, .nil) ∈ cuts F := by
  induction F with
  | nil => simp [cuts]
  | node c f _ ih => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, ih, rfl⟩)

theorem list_sum_comm {ι : Type*} (l : List ι) (S : Finset ℕ) (φ : ι → ℕ → ℝ) :
    (l.map fun x => ∑ a ∈ S, φ x a).sum = ∑ a ∈ S, (l.map fun x => φ x a).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, sum_add_distrib]

theorem list_sum_mono {ι : Type*} (l : List ι) {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum :=
  List.sum_le_sum fun x _ => h x

theorem triangle_le (n : ℕ) {u : ℕ → ℕ → ℝ} (h : ∀ a b, 0 ≤ u a b) :
    ∑ g ∈ range n, ∑ a ∈ range (g + 1), u a (g - a) ≤ ∑ a ∈ range n, ∑ b ∈ range n, u a b := by
  rw [sum_range_diag_flip]
  exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n a)) fun b _ _ => h a b

/-! ## The masses -/

variable (R : Reader)

theorem Reader.α_pos : 0 < R.α := sub_pos.2 R.s_lt
theorem Reader.close_pos (i : Mask) : 0 < 1 - R.q i := sub_pos.2 (R.q_lt i)

theorem masses_nonneg (g : ℕ) : (∀ F i, 0 ≤ D R g F i) ∧ ∀ F i, 0 ≤ H R g F i := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have first : ∀ F i, 0 ≤ D R g F i := by
      intro F i
      cases g with
      | zero =>
        cases F with
        | nil => rw [D_zero_nil]; exact (mul_pos R.s_pos (R.close_pos i)).le
        | node c f => rw [D_zero_node]
      | succ g =>
        rw [D_succ]
        refine mul_nonneg (R.q_pos i).le (List.sum_nonneg fun x hx => ?_)
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
        refine sum_nonneg fun a ha => ?_
        have := mem_range.1 ha
        exact mul_nonneg ((ih a this).1 _ _) ((ih (g - a) (by omega)).2 _ _)
    refine ⟨first, fun F => ?_⟩
    induction F using join_induction with
    | nil => intro i; rw [H_nil]; exact first _ i
    | node c f hF => intro i; rw [H_node]; exact add_nonneg (mul_nonneg R.α_pos.le (hF i)) (first _ i)

theorem D_nonneg (g : ℕ) (F : Domino.Forest) (i : Mask) : 0 ≤ D R g F i := (masses_nonneg R g).1 F i
theorem H_nonneg (g : ℕ) (F : Domino.Forest) (i : Mask) : 0 ≤ H R g F i := (masses_nonneg R g).2 F i

theorem D_le_H (g : ℕ) (F : Domino.Forest) (i : Mask) : D R g F i ≤ H R g F i := by
  cases F with
  | nil => rw [H_nil]
  | node c f => rw [H_node]; exact le_add_of_nonneg_left (mul_nonneg R.α_pos.le (H_nonneg R g _ i))

/-- Two bounds together, for the first `n` sizes. The first row runs through F, and I runs through the forests that are
read before the descent. The descents that start with a second-row vertex have total mass at most s, and all descents
have total mass at most one. -/
theorem prefix_masses (n : ℕ) : (∀ F i, ((cuts F).map fun p => ∑ g ∈ range n, D R g p.1 i).sum ≤ R.s) ∧
    ∀ F i, ((cuts F).map fun p => ∑ g ∈ range n, H R g p.1 i).sum ≤ 1 := by
  have step : ∀ m, (∀ F i, ((cuts F).map fun p => ∑ g ∈ range m, D R g p.1 i).sum ≤ R.s) →
      ∀ F i, ((cuts F).map fun p => ∑ g ∈ range m, H R g p.1 i).sum ≤ 1 := by
    intro m hD F i
    induction F using join_induction with
    | nil =>
      have := hD .nil i
      simp only [sum_cuts_nil, H_nil] at this ⊢
      exact this.trans R.s_lt.le
    | node c f ih =>
      have first := hD (.node c f) i
      have rest := (prefix_join c f (φ := fun K => ∑ g ∈ range m, H R g K i)
        fun K => sum_nonneg fun g _ => H_nonneg R g K i).trans ih
      have := mul_le_mul_of_nonneg_left rest R.α_pos.le
      simp only [sum_cuts_node, H_nil, H_node, sum_add_distrib, ← mul_sum, List.sum_map_add, List.sum_map_mul_left]
        at first ⊢
      have total : R.s + R.α = 1 := by unfold Reader.α; ring
      linarith
  induction n with
  | zero =>
    refine ⟨fun F i => ?_, fun F i => ?_⟩
    · simpa using R.s_pos.le
    · simp
  | succ n ih =>
    have hD : ∀ F i, ((cuts F).map fun p => ∑ g ∈ range (n + 1), D R g p.1 i).sum ≤ R.s := by
      intro F i
      have start : ((cuts F).map fun p => D R 0 p.1 i).sum = R.s * (1 - R.q i) := by
        cases F with
        | nil => rw [sum_cuts_nil, D_zero_nil]
        | node c f => simp [sum_cuts_node, D_zero_nil, D_zero_node]
      let φ : Domino.Forest → Domino.Forest → ℝ := fun I J =>
        ∑ a ∈ range n, D R a I (up i) * ∑ b ∈ range n, H R b J (fall a (up i))
      have one : ∀ K, ∑ g ∈ range n, D R (g + 1) K i ≤ R.q i * ((cuts K).map fun r => φ r.1 r.2).sum := by
        intro K
        simp only [D_succ, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (R.q_pos i).le
        rw [← list_sum_comm]
        refine list_sum_mono _ fun r => ?_
        simp only [φ, mul_sum]
        exact triangle_le n (u := fun a b => D R a r.1 (up i) * H R b r.2 (fall a (up i)))
          fun a b => mul_nonneg (D_nonneg R _ _ _) (H_nonneg R _ _ _)
      have two : ((cuts F).map fun p => ((cuts p.1).map fun r => φ r.1 r.2).sum).sum ≤ R.s := by
        rw [sum_cuts_cuts]
        refine (list_sum_mono _ fun p => ?_).trans (ih.1 F (up i))
        simp only [φ]
        rw [list_sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [List.sum_map_mul_left]
        exact mul_le_of_le_one_right (D_nonneg R _ _ _) (ih.2 p.2 _)
      have three : ((cuts F).map fun p => ∑ g ∈ range n, D R (g + 1) p.1 i).sum ≤ R.q i * R.s := by
        refine (list_sum_mono (cuts F) (g := fun p => R.q i * ((cuts p.1).map fun r => φ r.1 r.2).sum)
          fun p => one p.1).trans ?_
        rw [List.sum_map_mul_left]
        exact mul_le_mul_of_nonneg_left two (R.q_pos i).le
      simp only [sum_range_succ', List.sum_map_add, start]
      linarith
    exact ⟨hD, step _ hD⟩

theorem partial_mass (n : ℕ) (F : Domino.Forest) (i : Mask) : ∑ g ∈ range n, H R g F i ≤ 1 := by
  refine le_trans ?_ ((prefix_masses R n).2 F i)
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨_, self_mem_cuts F, rfl⟩)
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact sum_nonneg fun g _ => H_nonneg R g _ i

theorem summable_H (F : Domino.Forest) (i : Mask) : Summable fun g => H R g F i :=
  summable_of_sum_range_le (fun g => H_nonneg R g F i) fun n => partial_mass R n F i

theorem summable_D (F : Domino.Forest) (i : Mask) : Summable fun g => D R g F i :=
  Summable.of_nonneg_of_le (fun g => D_nonneg R g F i) (fun g => D_le_H R g F i) (summable_H R F i)

theorem mass_le_one (F : Domino.Forest) (i : Mask) : ∑' g, H R g F i ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun g => H_nonneg R g F i) fun n => partial_mass R n F i

theorem masses : Masses := fun R =>
  ⟨fun g F i => ⟨D_nonneg R g F i, D_le_H R g F i⟩, summable_H R, mass_le_one R⟩

/-! ## Finitely many terms and one column -/

theorem summable_column {X : ℕ → ℝ} (hX : Summable X) (i : Mask) :
    Summable fun g => if fall g i = 0 then X g else 0 := by
  refine (hX.indicator {g | fall g i = 0}).congr fun g => ?_
  simp [Set.indicator_apply]

theorem hasSum_split {X : ℕ → ℝ} (hX : Summable X) (f : Mask → ℝ) (i : Mask) :
    HasSum (fun g => X g * f (fall g i))
      ((∑ g ∈ range 8, if fall g i = 0 then 0 else X g * f (fall g i)) +
        (∑' g, if fall g i = 0 then X g else 0) * f 0) := by
  have finite : HasSum (fun g => if fall g i = 0 then 0 else X g * f (fall g i))
      (∑ g ∈ range 8, if fall g i = 0 then 0 else X g * f (fall g i)) :=
    hasSum_sum_of_ne_finset_zero fun g hg => by
      rw [ite_eq_left (fall_far (by simpa using hg) i)]
  refine (finite.add ((summable_column hX i).hasSum.mul_right (f 0))).congr_fun fun g => ?_
  by_cases h : fall g i = 0 <;> simp [h]

theorem drop_split : DropSplit := fun R F f i => (hasSum_split (summable_H R F i) f i).tsum_eq

theorem summable_drop (F : Domino.Forest) (f : Mask → ℝ) (i : Mask) :
    Summable fun g => H R g F i * f (fall g i) := (hasSum_split (summable_H R F i) f i).summable

/-! ## The column zero -/

theorem rest_nonneg (F : Domino.Forest) (i : Mask) : 0 ≤ rest R F i :=
  tsum_nonneg fun g => by split; exacts [H_nonneg R g F i, le_rfl]

theorem rest_le_one (F : Domino.Forest) (i : Mask) : rest R F i ≤ 1 := by
  refine ((summable_column (summable_H R F i) i).tsum_le_tsum (fun g => ?_) (summable_H R F i)).trans
    (mass_le_one R F i)
  split
  exacts [le_rfl, H_nonneg R g F i]

theorem hasSum_list {ι : Type*} (l : List ι) {v : ι → ℕ → ℝ} {V : ι → ℝ} (h : ∀ x, HasSum (v x) (V x)) :
    HasSum (fun g => (l.map fun x => v x g).sum) (l.map V).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simpa using (h x).add ih

theorem hasSum_antidiagonal {Φ : ℕ × ℕ → ℝ} {T : ℝ} (h : HasSum Φ T) :
    HasSum (fun g => ∑ a ∈ range (g + 1), Φ (a, g - a)) T := by
  have := (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma fun g => hasSum_fintype _
  refine this.congr_fun fun g => ?_
  rw [← Nat.succ_eq_add_one, ← Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (sum_coe_sort (antidiagonal g) Φ).symm

/-- The descents over F after a first opening, cut at I. -/
theorem hasSum_pair (I J : Domino.Forest) (i : Mask) :
    HasSum (fun g => ∑ a ∈ range (g + 1),
        D R a I (up i) * if fall (g + 1) i = 0 then H R (g - a) J (fall a (up i)) else 0)
      (near (D R) I (rest R J) (up i) + restD R I (up i) * rest R J 0) := by
  let Φ : ℕ × ℕ → ℝ := fun x =>
    D R x.1 I (up i) * if fall x.2 (fall x.1 (up i)) = 0 then H R x.2 J (fall x.1 (up i)) else 0
  have inner : ∀ a, HasSum (fun b => Φ (a, b)) (D R a I (up i) * rest R J (fall a (up i))) := fun a =>
    (summable_column (summable_H R J _) _).hasSum.mul_left _
  have outer := hasSum_split (summable_D R I (up i)) (rest R J) (up i)
  have nonneg : 0 ≤ Φ := fun x => mul_nonneg (D_nonneg R _ _ _) (by split; exacts [H_nonneg R _ _ _, le_rfl])
  have summable : Summable Φ := (summable_prod_of_nonneg nonneg).2
    ⟨fun a => (inner a).summable, outer.summable.congr fun a => (inner a).tsum_eq.symm⟩
  have total : HasSum Φ (near (D R) I (rest R J) (up i) + restD R I (up i) * rest R J 0) := by
    have := summable.hasSum
    rwa [(this.prod_fiberwise inner).unique outer] at this
  refine (hasSum_antidiagonal total).congr_fun fun g => sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  simp only [Φ]
  rw [fall_fall, show a + (g - a) + 1 = g + 1 by omega]

theorem rest_equation : RestEquation := by
  intro R F i
  have tail : HasSum (fun g => if fall (g + 1) i = 0 then D R (g + 1) F i else 0) (R.q i *
      ((cuts F).map fun p => near (D R) p.1 (rest R p.2) (up i) + restD R p.1 (up i) * rest R p.2 0).sum) := by
    refine ((hasSum_list (cuts F) fun p => hasSum_pair R p.1 p.2 i).mul_left (R.q i)).congr_fun fun g => ?_
    by_cases h : fall (g + 1) i = 0
    · simp only [h, ite_true, D_succ]
    · simp [h]
  have head : (if fall 0 i = 0 then D R 0 F i else 0) =
      if F = .nil ∧ down i = 0 then R.s * (1 - R.q i) else 0 := by
    rw [fall_zero]
    by_cases hF : F = .nil <;> by_cases hi : down i = 0 <;> simp [hF, hi, D_zero_nil, D_zero_of_ne]
  rw [restD, (summable_column (summable_D R F i) i).tsum_eq_zero_add, head, tail.tsum_eq]

theorem rest_step : RestStep := by
  intro R
  refine ⟨fun i => tsum_congr fun g => by rw [H_nil], fun A B i => ?_⟩
  have first := (summable_column (summable_H R (A.join B) i) i).hasSum.mul_left R.α
  have second := (summable_column (summable_D R (.node A B) i) i).hasSum
  refine ((first.add second).congr_fun fun g => ?_).tsum_eq
  split
  · rw [H_node]
  · simp

end Growth1324.Upper
