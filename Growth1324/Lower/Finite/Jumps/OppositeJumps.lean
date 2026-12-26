module

public import Growth1324.Lower.Finite.Jumps.RootJumps
public import Growth1324.Lower.JoiningCell.EndpointScores
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Summing a pair of opposite root increments

The same child forest supplies both increments. The remaining roots
read a suffix of the first profile and a prefix of the second.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Forest Finset
noncomputable section

def reflect : Forest ≃ Forest := ⟨Forest.mirror,Forest.mirror,mirror_mirror,mirror_mirror⟩

def roots : Unit ⊕ (Forest × Forest) ≃ Forest where
  toFun
    | .inl _ => .nil
    | .inr (c,f) => .node c f
  invFun
    | .nil => .inl ()
    | .node c f => .inr (c,f)
  left_inv := by rintro (_|⟨_,_⟩) <;> rfl
  right_inv := by intro f; cases f <;> rfl

def entry (z : ℝ) (p q : Code) (f : Forest) :=
  z^nodes f * (allAt p f : ℝ) * allAt q f.mirror

def piece (z : ℝ) (p q : Code) (c : Forest) :=
  z^nodes c * (hit p c : ℝ) * hit q c.mirror

variable {p q : Code} {g : ℕ} {r : ℝ}

theorem joint_flip (z : ℝ) (p q : Code) : joint z p q = joint z q p := by
  unfold joint
  rw [← reflect.tsum_eq]
  refine tsum_congr fun f ↦ ?_
  simp only [reflect,Equiv.coe_fn_mk,mirror_mirror,nodes_mirror]
  ring

theorem retained_flip (z : ℝ) (p q : Code) : retained z p q = retained z q p := by
  unfold retained
  rw [← reflect.tsum_eq]
  refine tsum_congr fun f ↦ ?_
  simp only [reflect,Equiv.coe_fn_mk,mirror_mirror,nodes_mirror]
  ring

theorem all_sum (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    HasSum (entry (rate g) p q) (joint (rate g) p q) := by
  rw [joint_flip]
  apply (joint_sum hr hq hp).summable.hasSum.congr_fun
  intro f
  unfold entry
  ring

theorem piece_sum (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    HasSum (piece (rate g) p q) (retained (rate g) p q) := by
  rw [retained_flip]
  apply (retained_sum hr hq hp).summable.hasSum.congr_fun
  intro f
  unfold piece
  ring

def factor (z : ℝ) (p q : Code) (x y : Option Index) (a : Forest × Forest) :=
  piece z (head p x) (head q y) a.1 * entry z (next rest p x) (next before q y) a.2

def amount (z : ℝ) (p q : Code) (x y : Option Index) :=
  retained z (head p x) (head q y) * joint z (next rest p x) (next before q y)

theorem factor_sum (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q)
    {x y : Option Index} (hx : x ∈ casesAt p) (hy : y ∈ casesAt q) :
    HasSum (factor (rate g) p q x y) (amount (rate g) p q x y) := by
  obtain ⟨a,b,_⟩ := valid hx
  obtain ⟨c,_,d⟩ := valid hy
  have f := piece_sum hr a c
  have k := all_sum hr (b hp) (d hq)
  exact f.mul k (f.summable.mul_of_nonneg k.summable (fun _ ↦ by unfold piece rate; positivity)
    (fun _ ↦ by unfold entry rate; positivity))

theorem unroll (z : ℝ) (hp : Normal p) (hq : Normal q) (c f : Forest) :
    entry z p q (.node c f) =
      z * ∑ x ∈ casesAt p, ∑ y ∈ casesAt q, factor z p q x y (c,f) := by
  rw [entry,front hp,back hq,nodes,pow_succ,pow_add]
  simp only [Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold factor piece entry
  ring

theorem coupled (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    joint (rate g) p q = 1 +
      rate g * ∑ x ∈ casesAt p, ∑ y ∈ casesAt q, amount (rate g) p q x y := by
  apply (all_sum hr hp hq).unique
  apply roots.hasSum_iff.mp
  apply HasSum.sum
  · have e : (entry (rate g) p q ∘ roots) ∘ Sum.inl = (fun _ : Unit ↦ (1:ℝ)) := by
      funext u
      change entry (rate g) p q .nil = 1
      simp [entry,nodes,allAt,place,Forest.mirror]
    rw [e]
    simp
  · have h : HasSum
        (fun a ↦ ∑ x ∈ casesAt p, ∑ y ∈ casesAt q, factor (rate g) p q x y a)
        (∑ x ∈ casesAt p, ∑ y ∈ casesAt q, amount (rate g) p q x y) :=
      hasSum_sum fun _ hx ↦ hasSum_sum fun _ hy ↦ factor_sum hr hp hq hx hy
    apply (h.mul_left (rate g)).congr_fun
    rintro ⟨c,f⟩
    exact unroll (rate g) hp.1 hq c f

theorem empty_retained (z : ℝ) : retained z [] [] = joint z [] [] := by
  simp [retained,joint,hit,omitted]

def strict (z : ℝ) (p q : Code) :=
  (∑ t ∈ jumps p, retained z (label p t) [] * joint z (rest p t) q) +
  (∑ u ∈ jumps q, retained z (label q u) [] * joint z p (before q u)) +
  ∑ t ∈ jumps p, ∑ u ∈ jumps q,
    retained z (label p t) (label q u) * joint z (rest p t) (before q u)

theorem separate (z : ℝ) (p q : Code) :
    (∑ x ∈ casesAt p, ∑ y ∈ casesAt q, amount z p q x y) =
      joint z [] [] * joint z p q + strict z p q := by
  rw [cases_sum]
  simp_rw [cases_sum q]
  simp only [amount,head,next,empty_retained,sum_add_distrib,strict]
  have e (u : Index) : retained z [] (label q u) = retained z (label q u) [] :=
    retained_flip ..
  simp_rw [e]
  ring

theorem untie (hr : SmallRoot g r) (hp : Whole p) (hq : Normal q) :
    den g r * joint (rate g) p q = (rate g)⁻¹ + strict (rate g) p q := by
  have hz : 0 < rate g := div_pos unit_pos (by linarith [hr.pos,hr.small])
  have e := coupled hr hp hq
  rw [separate] at e
  rw [den_eq hr]
  field_simp
  linarith only [e]

end
end Domino.Checker.Direct.Cuts.Jump
