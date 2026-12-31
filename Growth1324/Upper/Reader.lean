module

public import Growth1324.Shared.Forest
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-! # A reader of two rows, its first descents, and the backward test

A reader writes a second row of brackets into the gaps of a first row. This file has the definitions that all parts of
the bound share, and for each recursive definition the equations that it satisfies: `D_zero_nil`, `D_zero_node`, `D_succ`,
`H_nil`, `H_node`, `token_eq`, `eq_token`, `free_nil`, `free_node` and `child_eq`. -/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

/-! ## Masks. Bit k says whether the k-th last opening, counted from zero, is still pending. Nine openings are kept. -/

abbrev Mask := Fin 512

def up (i : Mask) : Mask := ⟨(2 * i.val + 1) % 512, Nat.mod_lt _ (by decide)⟩
/-- Clears the lowest set bit. Zero stays zero. -/
def down (i : Mask) : Mask := ⟨i.val &&& (i.val - 1), Nat.lt_of_le_of_lt Nat.and_le_left i.isLt⟩
/-- The mask after a complete forest with g vertices and one more closing sign. -/
def fall (g : ℕ) (i : Mask) : Mask := ⟨2 ^ g * (down i).val % 512, Nat.mod_lt _ (by decide)⟩
/-- A mask just after a closing sign, or the start. -/
def Site (i : Mask) : Prop := i.val % 2 = 0

/-! ## The reader and the prices -/

structure Reader where
  s : ℝ
  q : Mask → ℝ
  r : Mask → ℝ
  s_pos : 0 < s
  s_lt : s < 1
  q_pos : ∀ i, 0 < q i
  q_lt : ∀ i, q i < 1
  r_pos : ∀ i, 0 < r i
  r_le : ∀ i, r i ≤ 1
  r_zero : r 0 = 1

variable (R : Reader)
def Reader.α : ℝ := 1 - R.s

/-! ## Words. Letters 0,1,2,3 are a,b,c,d. In a row 0 opens and 1 closes, as `RowLaw.sign` has it. -/

/-- Product of the prices of the openings, each read at the mask before it. -/
def price : Mask → List (Fin 2) → ℝ
  | _, [] => 1
  | i, e :: w => if e = 0 then R.r i * price (up i) w else price (down i) w

/-- a costs α, b nothing, c and d the reader's choice in the second row, d also a factor s. -/
def weight : Mask → List (Fin 4) → ℝ
  | _, [] => 1
  | i, e :: z =>
    if e = 0 then R.α * weight i z else if e = 1 then weight i z
    else if e = 2 then R.q i * weight (up i) z else R.s * (1 - R.q i) * weight (down i) z

def rowOne (z : List (Fin 4)) : List (Fin 2) :=
  z.filterMap fun e => if e = 0 then some 0 else if e = 1 then some 1 else none

/-- A factor excluded by the legal stationary law: b not after a or b, c not before c or d, or a start a that is
still pending while the second row has descended below its height at that start. The same words as `RowLaw.badPair`
and `RowLaw.witness`. -/
def Forbidden (w : List (Fin 4)) : Prop :=
  w = [2, 1] ∨ w = [3, 1] ∨ w = [2, 0] ∨
    (w.head? = some 0 ∧ (∀ v, v <+: w → v ≠ [] → v.count 1 < v.count 0) ∧ w.count 2 < w.count 3)

def Legal (z : List (Fin 4)) : Prop := ∀ w, w <:+: z → ¬ Forbidden w

/-- For every length `T` and every first row `x`, including rows with unmatched signs, the legal words of length `T`
with first row `x` have total weight at most `C` times the price of `x`. -/
def SurvivalBound (C : ℝ) : Prop :=
  ∀ (T : ℕ) (x : List (Fin 2)),
    ∑ z : Fin T → Fin 4, (if Legal (List.ofFn z) ∧ rowOne (List.ofFn z) = x then weight R 0 (List.ofFn z) else 0)
      ≤ C * price R 0 x

/-! ## Forests of the first row -/

/-- All (I, J) with I.join J = F, cut between trees. -/
def cuts : Domino.Forest → List (Domino.Forest × Domino.Forest)
  | .nil => [(.nil, .nil)]
  | .node c f => (.nil, .node c f) :: (cuts f).map fun p => (.node c p.1, p.2)

/-- Remove the last vertex in preorder. -/
def trim : Domino.Forest → Domino.Forest
  | .nil => .nil
  | .node .nil .nil => .nil
  | .node (.node c f) .nil => .node (trim (.node c f)) .nil
  | .node c (.node d f) => .node c (trim (.node d f))

/-- The mask after reading a forest. -/
def pass : Mask → Domino.Forest → Mask
  | i, .nil => i
  | i, .node c f => pass (down (pass (up i) c)) f

/-- The mask just before the last opening. -/
def before : Mask → Domino.Forest → Mask
  | i, .nil => i
  | i, .node .nil .nil => i
  | i, .node (.node c f) .nil => before (up i) (.node c f)
  | i, .node c (.node d f) => before (down (pass (up i) c)) (.node d f)

/-! ## First descents. g counts the second-row vertices, F is the first-row forest read before the descent. -/

theorem sizeOf_join (A B : Domino.Forest) : sizeOf (A.join B) + 1 = sizeOf A + sizeOf B := by
  induction A with
  | nil => simp [Domino.Forest.join]; omega
  | node c f _ ih => simp only [Domino.Forest.join, Domino.Forest.node.sizeOf_spec]; omega

theorem sizeOf_right {F : Domino.Forest} {p : Domino.Forest × Domino.Forest} (h : p ∈ cuts F) :
    sizeOf p.2 ≤ sizeOf F := by
  induction F generalizing p with
  | nil => simp only [cuts, List.mem_singleton] at h; simp [h]
  | node c f _ ih =>
    simp only [cuts, List.mem_cons, List.mem_map] at h
    obtain rfl | ⟨r, hr, rfl⟩ := h
    · exact le_rfl
    · have := ih hr
      simp only [Domino.Forest.node.sizeOf_spec]
      omega

mutual
/-- The weights of the first descents. Their equations, with ∑ over (I,J) ∈ cuts F and a = 0,…,g :
      D 0 nil i = s (1 - q i),        D 0 F i = 0 for F ≠ nil,
      D (g+1) F i = q i * ∑ D a I (up i) * H (g-a) J (fall a (up i)),
      H g nil i = D g nil i,          H g (node c f) i = α * H g (c.join f) i + D g (node c f) i. -/
def D (R : Reader) (g : ℕ) (F : Domino.Forest) (i : Mask) : ℝ :=
  match g with
  | 0 => if F = .nil then R.s * (1 - R.q i) else 0
  | g + 1 => R.q i * ((cuts F).map fun p =>
      ∑ a : Fin (g + 1), D R a p.1 (up i) * H R (g - a) p.2 (fall a (up i))).sum
termination_by (g, 2 * sizeOf F)
decreasing_by all_goals (apply Prod.Lex.left; omega)
def H (R : Reader) (g : ℕ) (F : Domino.Forest) (i : Mask) : ℝ :=
  match F with
  | .nil => D R g .nil i
  | .node c f => R.α * H R g (c.join f) i + D R g (.node c f) i
termination_by (g, 2 * sizeOf F + 1)
decreasing_by
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.right
    have := sizeOf_join c f
    simp only [Domino.Forest.node.sizeOf_spec]
    omega
  · apply Prod.Lex.right; omega
end

theorem D_zero_nil (i : Mask) : D R 0 .nil i = R.s * (1 - R.q i) := by
  rw [D, ite_eq_left rfl]

theorem D_zero_of_ne {F : Domino.Forest} (h : F ≠ .nil) (i : Mask) : D R 0 F i = 0 := by
  rw [D, ite_eq_right h]

theorem D_zero_node (c f : Domino.Forest) (i : Mask) : D R 0 (.node c f) i = 0 :=
  D_zero_of_ne R (by simp) i

theorem D_succ (g : ℕ) (F : Domino.Forest) (i : Mask) :
    D R (g + 1) F i = R.q i * ((cuts F).map fun p =>
      ∑ a ∈ range (g + 1), D R a p.1 (up i) * H R (g - a) p.2 (fall a (up i))).sum := by
  rw [D]
  simp only [Finset.sum_range]

theorem H_nil (g : ℕ) (i : Mask) : H R g .nil i = D R g .nil i := by rw [H]

theorem H_node (g : ℕ) (c f : Domino.Forest) (i : Mask) :
    H R g (.node c f) i = R.α * H R g (c.join f) i + D R g (.node c f) i := by rw [H]

/-- The operator of the first descent: the weight H g F i goes to the mask fall g i. -/
def drop (F : Domino.Forest) (f : Mask → ℝ) (i : Mask) : ℝ := ∑' g, H R g F i * f (fall g i)

/-! ## A gap without restriction -/

theorem token_zero {T : Mask → ℝ}
    (h : ∀ i, T i = R.q i * T (up i) + (1 - R.q i) * (R.s * T (down i))) : T = 0 := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => |T i|
  have q0 := R.q_pos m
  have q1 := sub_pos.2 (R.q_lt m)
  have s0 := R.s_pos
  have s1 := sub_pos.2 (R.s_lt)
  have bound : |T m| ≤ R.q m * |T m| + (1 - R.q m) * (R.s * |T m|) := by
    calc |T m| = |R.q m * T (up m) + (1 - R.q m) * (R.s * T (down m))| := congrArg _ (h m)
      _ ≤ |R.q m * T (up m)| + |(1 - R.q m) * (R.s * T (down m))| := abs_add_le _ _
      _ = R.q m * |T (up m)| + (1 - R.q m) * (R.s * |T (down m)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos q0, abs_of_pos q1, abs_of_pos s0]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hm _) q0.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm _) s0.le) q1.le)
  have small : |T m| ≤ 0 := by
    by_contra pos
    have := mul_pos (mul_pos q1 s1) (not_le.1 pos)
    nlinarith
  ext i
  exact abs_nonpos_iff.1 ((hm i).trans small)

theorem exists_token (Y : Mask → ℝ) : ∃ T : Mask → ℝ,
    ∀ i, T i = R.q i * T (up i) + (1 - R.q i) * (R.α * Y (down i) + R.s * T (down i)) := by
  let A : (Mask → ℝ) →ₗ[ℝ] (Mask → ℝ) :=
    { toFun := fun T i => T i - (R.q i * T (up i) + (1 - R.q i) * (R.s * T (down i)))
      map_add' := fun T U => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c T => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro T h
    exact token_zero R fun i => sub_eq_zero.1 (congrFun h i)
  obtain ⟨T, hT⟩ := (LinearMap.injective_iff_surjective.1 inj) fun i => (1 - R.q i) * (R.α * Y (down i))
  refine ⟨T, fun i => ?_⟩
  have := congrFun hT i
  change T i - (R.q i * T (up i) + (1 - R.q i) * (R.s * T (down i))) = _ at this
  linear_combination this

/-- `token R Y` is the only function with
      token Y i = q i * token Y (up i) + (1 - q i) * (α * Y (down i) + s * token Y (down i)). -/
def token (R : Reader) (Y : Mask → ℝ) : Mask → ℝ := (exists_token R Y).choose

theorem token_eq (Y : Mask → ℝ) (i : Mask) : token R Y i =
    R.q i * token R Y (up i) + (1 - R.q i) * (R.α * Y (down i) + R.s * token R Y (down i)) :=
  (exists_token R Y).choose_spec i

theorem eq_token {Y T : Mask → ℝ}
    (h : ∀ i, T i = R.q i * T (up i) + (1 - R.q i) * (R.α * Y (down i) + R.s * T (down i))) :
    T = token R Y := by
  refine sub_eq_zero.1 (token_zero R fun i => ?_)
  simp only [Pi.sub_apply]
  linear_combination h i - token_eq R Y i

def gap (Y : Mask → ℝ) (i : Mask) : ℝ := R.α * Y i + R.s * token R Y i

/-! ## Survival -/

theorem sum_filter_map {ι M : Type*} [AddCommMonoid M] (P : ι → Prop) [DecidablePred P] (f : ι → M) (l : List ι) :
    ((l.filter P).map f).sum = (l.map fun x => if P x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : P x <;> simp [h, ih]

/-- The survival values `free`, and below a new opening `child`. Their equations, with sums over cuts with J ≠ nil:
      free nil = 1,
      free (node A B) = gap (free (A.join B) - ∑_{(I,J) ∈ cuts A} drop I (free (J.join B))),
      child F = free F - ∑_{(I,J) ∈ cuts F} drop I (free J). -/
def free (R : Reader) : Domino.Forest → Mask → ℝ
  | .nil => 1
  | .node A B => gap R (free R (A.join B) - ((cuts A).attach.map fun p =>
      if p.1.2 ≠ .nil then drop R p.1.1 (free R (p.1.2.join B)) else 0).sum)
termination_by F => sizeOf F
decreasing_by
  · have := sizeOf_join A B
    simp only [Domino.Forest.node.sizeOf_spec]
    omega
  · have := sizeOf_join p.1.2 B
    have := sizeOf_right p.2
    simp only [Domino.Forest.node.sizeOf_spec]
    omega
def child (R : Reader) (F : Domino.Forest) : Mask → ℝ :=
  free R F - (((cuts F).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R p.2)).sum

theorem free_nil : free R .nil = 1 := by rw [free]

theorem free_node (A B : Domino.Forest) : free R (.node A B) = gap R (free R (A.join B) -
    (((cuts A).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R (p.2.join B))).sum) := by
  rw [free, sum_filter_map,
    List.attach_map_val (l := cuts A) (f := fun p => if p.2 ≠ .nil then drop R p.1 (free R (p.2.join B)) else 0)]

theorem child_eq (F : Domino.Forest) : child R F = free R F -
    (((cuts F).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R p.2)).sum := rfl

/-! ## The backward test -/

/-- The backward step: the larger of the free gap and the nine gaps that may descend at most j - 1. -/
def back (g : Mask → ℝ) (i : Mask) : ℝ :=
  (range 10).sup' (by simp) fun j => if j = 0 then gap R g i else gap R g i - ((drop R .nil)^[j] (gap R g)) i

def size : Domino.Forest → ℕ
  | .nil => 0
  | .node c f => size c + size f + 1

/-- The backward test with k gaps. -/
def Passes (k : ℕ) : Prop :=
  ∀ B : Domino.Forest, B ≠ .nil → size B ≤ 9 → ∀ i, Site i →
    ((back R)^[k] fun j => child R B j - R.r (before 1 B) * child R (trim B) j) i ≤ 0

/-! ## From the test to survival -/

/-- If the backward test passes, then the survival bound holds with some constant. -/
def SurvivalStep : Prop := ∀ (R : Reader) (k : ℕ), Passes R k → ∃ C, 0 < C ∧ SurvivalBound R C

end Growth1324.Upper
