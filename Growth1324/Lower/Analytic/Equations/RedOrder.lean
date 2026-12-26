module

public import Growth1324.Lower.Analytic.Equations.FiniteSums

/-! # Summation in ordinary red order

`Regular.raw_sum` identifies the generating function in each bounded
red coordinate with the sum over pairs in ordinary red order. Both
all shuffles and last-blue shuffles are covered.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Finset
noncomputable section

variable {N : Forest → Forest → ℕ} {G M : Obs} {t x w : ℝ} {T Y : ℝ → ℝ}

def raw (N : Forest → Forest → ℕ) (t : ℝ) (p : Pair) :=
  t ^ size p * mass p.1.mirror * mass p.2 * N p.1 p.2

def weighed (N : Forest → Forest → ℕ) (G M : Obs) (t : ℝ) (p : Pair) :=
  raw N t p * G p.1 * M p.2

theorem raw_slice (n : ℕ) :
    slice N G t n M = ∑ p ∈ pairs n, weighed N G M t p := by
  rw [slice_apply, pairs_product]
  simp only [table, row_apply, mul_sum]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [mem_range] at hi
  rw [degree_iff] at ha hb
  simp only [weighed, raw, size, show nodes a + nodes b = n by omega]
  ring

theorem raw_reflect (p : Pair) :
    raw allCount t p = t ^ size p * reference (p.1,p.2.mirror) := by
  unfold raw reference
  rw [allCount_eq, mirror_mirror]
  ring

theorem blue_sub : blueCount ≤ allCount := by
  intro a b
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem total_of_raw {A : ℝ} (h : HasSum (weighed N G M t) A) :
    total N G t M = A := by
  unfold total
  suffices HasSum (fun n ↦ slice N G t n M) A from this.tsum_eq
  apply (h.tsum_fiberwise size).congr_fun
  intro n
  have e : size ⁻¹' {n} = (pairs n : Set Pair) := by
    ext p
    exact (mem_pairs n p).symm
  rw [e, raw_slice]
  exact (Finset.tsum_subtype (pairs n) _).symm

theorem Regular.raw_sum (h : Regular T Y w) (hx : x ∈ Set.Ioo 0 w)
    (hn : N ≤ allCount) (hg : LinearWeight G)
    (hm : ∀ p, |M p| ≤ chosen.marker x p) :
    HasSum (weighed N G M (T x)) (total N G (T x) M) := by
  have e := (h.dominated hg hx hm).comp_injective
    (show Function.Injective (fun p : Pair ↦ (p.1,p.2.mirror)) from by
      intro p q he
      exact Prod.ext (Prod.mk.inj he).1 (by
        simpa using congrArg Forest.mirror (Prod.mk.inj he).2))
  have b : Summable (weighed N G M (T x)) := by
    refine e.norm.of_norm_bounded fun p ↦ ?_
    have a := mul_nonneg (mul_nonneg (pow_nonneg (h.interior x hx).2.2.1.le (size p))
      (mass_pos p.1.mirror).le) (mass_pos p.2).le
    have m : raw N (T x) p ≤ raw allCount (T x) p :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn p.1 p.2)) a
    have l : 0 ≤ raw N (T x) p := mul_nonneg a (Nat.cast_nonneg _)
    rw [raw_reflect] at m
    simp only [weighed, Function.comp_apply, size, nodes_mirror, mirror_mirror,
      Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg l]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      (abs_nonneg _)
    exact m.trans (by rw [← abs_mul]; exact le_abs_self _)
  rw [total_of_raw b.hasSum]
  exact b.hasSum

def assemble (z : Pair × Pair) : Pair := (grow z.1.1 z.2.1, z.1.2.join z.2.2)

def cutFiber (a b R : Forest) :
    Cut R ≃ ↥(assemble ⁻¹' {(grow a b,R)}) where
  toFun u := ⟨((a,u.val.1),(b,u.val.2)), Prod.ext rfl (cut_eq u)⟩
  invFun z := ⟨(z.val.1.2,z.val.2.2), List.mem_toFinset.mpr
    ((split_iff _ _ _).mpr (Prod.mk.inj (show assemble z.val = (grow a b,R)
      from z.property)).2)⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨⟨⟨c,r⟩,d,s⟩,e⟩ := z
    change (grow c d, join r s) = (grow a b,R) at e
    obtain ⟨rfl,rfl⟩ := grow_inj (Prod.mk.inj e).1
    rfl

def joined (t : ℝ) (P L : Forest → Forest → ℝ) (z : Pair × Pair) :=
  raw allCount t z.1 * raw blueCount t z.2 *
    P z.1.1 z.2.1 * L z.1.2 z.2.2

def fromList (G : Obs) (a b : Forest) := chosen.blue b * G (grow a b)

def onJoin (M : Obs) (c d : Forest) := M (c.join d)

theorem fiber_weight (t : ℝ) (G M : Obs) (a b R : Forest) :
    (∑' z : ↥(assemble ⁻¹' {(grow a b,R)}),
      t * joined t (fromList G) (onJoin M) z.val) =
      weighed blueCount G M t (grow a b,R) := by
  rw [← (cutFiber a b R).tsum_eq, tsum_fintype]
  simp only [weighed, raw, blue_count, Nat.cast_sum, Nat.cast_mul]
  conv_rhs => rw [← sum_coe_sort, mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  change t * joined t (fromList G) (onJoin M) ((a,u.val.1),(b,u.val.2)) = _
  simp only [joined, fromList, onJoin, raw, cut_eq, grow_mirror, mass, Weights.blue]
  have e : size (grow a b,R) = size (a,u.val.1) + size (b,u.val.2) + 1 := by
    have k := congrArg nodes (cut_eq u)
    rw [nodes_join] at k
    simp only [size, nodes_grow]
    omega
  have k : mass R = mass u.val.1 * mass u.val.2 :=
    (congrArg mass (cut_eq u)).symm.trans (mass_join _ _)
  rw [e, pow_succ, pow_add, k]
  ring

theorem grow_ne (a b : Forest) : grow a b ≠ nil := by
  intro e
  have u := congrArg nodes e
  rw [grow_nodes, nodes] at u
  omega

theorem as_grow (B : Forest) (h : B ≠ nil) : ∃ a b, B = grow a b := by
  cases e : B.mirror with
  | nil => exact (h (by simpa [Forest.mirror] using congrArg Forest.mirror e)).elim
  | node b a =>
    refine ⟨a.mirror,b.mirror,?_⟩
    simpa [grow, Forest.mirror] using congrArg Forest.mirror e

theorem joined_sum {A : ℝ} (h : HasSum (joined t (fromList G) (onJoin M)) A) :
    HasSum (weighed blueCount G M t) (G nil * M nil + t * A) := by
  have v := (h.mul_left t).tsum_fiberwise assemble
  apply ((hasSum_ite_eq (nil,nil) (G nil * M nil) _).add v).congr_fun
  rintro ⟨B,R⟩
  by_cases hb : B = nil
  · subst B
    have : IsEmpty ↥(assemble ⁻¹' {(nil,R)}) := by
      refine ⟨fun z ↦ ?_⟩
      exact grow_ne z.val.1.1 z.val.2.1
        (congrArg Prod.fst (show assemble z.val = (nil,R) from z.property))
    cases R with
    | nil => simp [weighed, raw, size, nodes, Forest.mirror, mass, blue_empty]
    | node c f => simp [weighed, raw, no_blue]
  obtain ⟨a,b,rfl⟩ := as_grow B hb
  simp only [Prod.mk.injEq, hb, false_and, ite_false, zero_add]
  exact (fiber_weight t G M a b R).symm

def outer (G L : Obs) (a b : Forest) := G a * L b

theorem joined_product {L K : Obs} {A B : ℝ}
    (a : HasSum (weighed allCount G M t) A)
    (b : HasSum (weighed blueCount L K t) B) :
    HasSum (joined t (outer G L) (outer M K)) (A * B) := by
  apply (a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)).congr_fun
  intro z
  simp only [weighed, joined, outer]
  ring

theorem joined_left {P Q R : Forest → Forest → ℝ} {A B : ℝ}
    (a : HasSum (joined t P R) A) (b : HasSum (joined t Q R) B) :
    HasSum (joined t (P+Q) R) (A+B) := by
  apply (a.add b).congr_fun
  intro z
  simp only [joined, Pi.add_apply, mul_add, add_mul]

theorem joined_right {P Q R : Forest → Forest → ℝ} {A B : ℝ}
    (a : HasSum (joined t P Q) A) (b : HasSum (joined t P R) B) :
    HasSum (joined t P (Q+R)) (A+B) := by
  apply (a.add b).congr_fun
  intro z
  simp only [joined, Pi.add_apply, mul_add]

end
end Domino.Motif.Eight
