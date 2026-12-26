module

public import Growth1324.Lower.MarkedPairs.ForestTrial

/-! # Sibling labels and the logarithmic rate correction

A suffix is obtained by promoting the first vertex repeatedly. Each
listed nonempty suffix contributes a ratio of successive ceilings.
An exact rate replaces the ceiling only at a listed stop.
-/
@[expose] public section
namespace Domino.Motif
open Checker.Direct.Cuts Forest Finset
noncomputable section

def promote : Forest → Forest
  | .nil => .nil
  | .node c f => c.join f

theorem promote_lt {f : Forest} (h : f ≠ .nil) : nodes (promote f) < nodes f := by
  cases f with
  | nil => contradiction
  | node c f => simp [nodes,promote,nodes_join]

structure Rates where
  labels : Finset Forest
  empty : .nil ∈ labels
  closed : ∀ f ∈ labels, promote f ∈ labels
  T : Forest → ℝ
  r : Forest → ℝ
  pos : ∀ f, 0 < T f
  rp : ∀ f, 0 < r f

namespace Rates
variable (a : Rates)

def ceiling (f : Forest) : ℝ :=
  if _e : f ∈ a.labels then a.T f else
    ceiling (promote f)
termination_by nodes f
decreasing_by
  apply promote_lt
  intro h
  subst f
  exact absurd a.empty (by assumption)

def rate (f : Forest) := if f ∈ a.labels then a.r f else a.ceiling f

theorem ceiling_eq (f : Forest) (hf : f ∈ a.labels) : a.ceiling f = a.T f := by
  rw [ceiling,dite_eq_left hf]

theorem ceiling_pos (f : Forest) : 0 < a.ceiling f := by
  rw [ceiling]
  split
  · exact a.pos _
  · rename_i e
    exact ceiling_pos (promote f)
termination_by nodes f
decreasing_by
  apply promote_lt
  intro h
  subst f
  exact absurd a.empty (by assumption)

theorem rate_pos (f : Forest) : 0 < a.rate f := by
  unfold rate
  split
  · exact a.rp _
  exact a.ceiling_pos _

/-- Count the nonempty occurrences in the promotion chain. -/
def censored (u : Forest) (f : Forest) : ℝ :=
  if e : f = .nil then 0 else
    (if u = f then 1 else 0) + censored u (promote f)
termination_by nodes f
decreasing_by exact promote_lt e

def exactMark (u f : Forest) : ℝ := if u = f then 1 else 0

def toll (u : Forest) := Real.log (a.T u / a.T (promote u))
def adjust (u : Forest) := Real.log (a.r u / a.T u)

theorem event (F : Forest → ℝ) (f : Forest) :
    (∑ u : ↥a.labels, F u * exactMark u f) = if f ∈ a.labels then F f else 0 := by
  simp only [exactMark,mul_ite,mul_one,mul_zero]
  by_cases h : f ∈ a.labels
  · rw [ite_eq_left h,sum_eq_single (⟨f,h⟩ : ↥a.labels)]
    · simp
    · exact fun u _ ne ↦ ite_eq_right (fun e ↦ ne (Subtype.ext e))
    · simp
  rw [ite_eq_right h]
  exact sum_eq_zero fun u _ ↦ ite_eq_right (fun e : (u : Forest) = f ↦ h (e ▸ u.property))

theorem telescope (f : Forest) :
    Real.log (a.T .nil) + (∑ u : ↥a.labels, a.toll u * censored u f) =
      Real.log (a.ceiling f) := by
  by_cases h : f = .nil
  · subst f
    simp [censored,a.ceiling_eq _ a.empty]
  have recStep (u : Forest) :
      censored u f = exactMark u f + censored u (promote f) := by
    rw [censored,dite_eq_right h,exactMark]
  simp only [recStep,mul_add,sum_add_distrib,a.event]
  rw [add_comm _ (∑ u : ↥a.labels, a.toll u * censored u (promote f)),← add_assoc,telescope (promote f)]
  by_cases e : f ∈ a.labels
  · rw [ite_eq_left e,a.ceiling_eq f e,a.ceiling_eq _ (a.closed _ e),toll,
      Real.log_div (a.pos _).ne' (a.pos _).ne']
    ring
  have he : a.ceiling f = a.ceiling (promote f) := by rw [ceiling,dite_eq_right e]
  rw [ite_eq_right e,he,add_zero]
termination_by nodes f
decreasing_by exact promote_lt h

theorem total (f : Forest) :
    Real.log (a.T .nil) + (∑ u : ↥a.labels, a.toll u * censored u f) +
      (∑ u : ↥a.labels, a.adjust u * exactMark u f) = Real.log (a.rate f) := by
  rw [a.telescope,a.event,rate]
  split
  · rename_i h
    rw [a.ceiling_eq _ h,adjust,Real.log_div (a.rp _).ne' (a.pos _).ne']
    ring
  rw [add_zero]

end Rates
end
end Domino.Motif
namespace Domino.Motif
open Checker.Direct.Cuts Forest Finset Real
noncomputable section

def bits : Forest → List Bool
  | .nil => []
  | .node c f => (c == .nil) :: bits f

def price (v : Tilt) (c : Forest) := v.weight (bits c.mirror)

/-- Log costs for a sole leaf, a last leaf after other children, and
a last nonleaf. Leaves themselves have no cost. -/
def childCost (v : Tilt) : Fin 3 → ℝ := ![log (1/(v.x+v.j+v.a)),log (1/(v.x+v.j)),log (1/v.x)]

def childMark : List Bool → Fin 3 → ℝ
  | [] => ![0,0,0]
  | [true] => ![1,0,0]
  | true :: _ :: _ => ![0,1,0]
  | false :: _ => ![0,0,1]

theorem child_total (v : Tilt) (l : List Bool) :
    (∑ i, childCost v i * childMark l i) = -log (v.weight l) := by
  match l with
  | [] | [true] | true :: _ :: _ | false :: _ =>
    simp [Fin.sum_univ_succ,childCost,childMark,Tilt.weight,Tilt.basic]

namespace Rates
variable (a : Rates) (v : Tilt)

abbrev Index := Fin 3 ⊕ (↥a.labels ⊕ ↥a.labels)

def cost : a.Index → ℝ :=
  Sum.elim (childCost v) (Sum.elim (fun u ↦ a.toll u) (fun u ↦ a.adjust u))

def localMark (c f : Forest) : a.Index → ℝ :=
  Sum.elim (childMark (bits c.mirror)) (Sum.elim
    (fun u ↦ censored u f.mirror) (fun u ↦ exactMark u f.mirror))

theorem local_cost (c f : Forest) :
    log (a.T .nil) + (∑ i, a.cost v i * a.localMark c f i) =
      log (a.rate f.mirror) - log (price v c) := by
  simp only [Fintype.sum_sum_type,cost,localMark,Sum.elim_inl,Sum.elim_inr,child_total,price]
  rw [← a.total]
  ring

def mark : Forest → a.Index → ℝ
  | .nil, _ => 0
  | .node c f, i => a.localMark c f i + mark c i + mark f i

def trial : Forest → ℝ
  | .nil => 1
  | .node c f => a.rate f.mirror * trial c * trial f

end Rates

def weight (v : Tilt) : Forest → ℝ
  | .nil => 1
  | .node c f => price v c * weight v c * weight v f

theorem weight_pos (v : Tilt) (f : Forest) : 0 < weight v f := by
  induction f with
  | nil => exact zero_lt_one
  | node c f h k => exact mul_pos (mul_pos (v.weight_pos _) h) k

namespace Rates
variable (a : Rates) (v : Tilt)

def change (f : Forest) :=
  log (a.T .nil) * nodes f + ∑ i, a.cost v i * a.mark f i

theorem step_change (c f : Forest) :
    a.change v (.node c f) = log (a.rate f.mirror) - log (price v c)
      + a.change v c + a.change v f := by
  simp only [change,nodes,Nat.cast_add,Nat.cast_one,mark,mul_add,sum_add_distrib]
  rw [← a.local_cost]
  ring

theorem exp_change (f : Forest) :
    weight v f * exp (a.change v f) = a.trial f := by
  induction f with
  | nil => simp [change,nodes,mark,weight,trial]
  | node c f hc hf =>
    rw [weight,a.step_change,exp_add,exp_add,exp_sub,exp_log (a.rate_pos _),
      exp_log (show 0 < price v c from v.weight_pos _),trial,← hc,← hf]
    have hp : 0 < price v c := v.weight_pos _
    field_simp

end Rates
end
end Domino.Motif
namespace Domino.Motif
open Checker.Direct.Cuts Forest Finset Real
noncomputable section

abbrev Pair := Forest × Forest

def size (p : Pair) := nodes p.1 + nodes p.2

def shuffles (p : Pair) : ℝ :=
  multiplicity (cell p.1 rfl) (Domino.mirror (cell p.2 rfl))

def coeff (v : Tilt) (p : Pair) := shuffles p * weight v p.1 * weight v p.2

theorem coeff_nn (v : Tilt) (p : Pair) : 0 ≤ coeff v p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos _ _).le) (weight_pos _ _).le

theorem size_swap (p : Pair) : size p.swap = size p := Nat.add_comm _ _

theorem coeff_swap (v : Tilt) (p : Pair) : coeff v p.swap = coeff v p := by
  simp only [coeff,shuffles,Prod.fst_swap,Prod.snd_swap]
  rw [Domino.mirror_count (cell p.2 rfl),Domino.mirror_twice,mul_right_comm]

variable {v : Tilt} {c : Curve} {n : ℝ} {m : Forest → ℝ}

/-- Pass from the single marked source to both sides. -/
def reflect (s : Series c size (coeff v) (fun p ↦ m p.1) n) :
    Series c size (coeff v) (fun p ↦ m p.1 + m p.2) (n+n) := by
  have h (x : ℝ) (hs : HasSum (fun p ↦ c.T x ^ size p * coeff v p * m p.1) (s.f x)) :
      HasSum (fun p ↦ c.T x ^ size p * coeff v p * (m p.1+m p.2)) (s.f x + s.f x) := by
    have he : HasSum (fun p ↦ c.T x ^ size p * coeff v p * m p.2) (s.f x) := by
      apply (Equiv.prodComm Forest Forest).hasSum_iff.mpr hs |>.congr_fun
      intro p
      change _ = c.T x ^ size p.swap * coeff v p.swap * m p.2
      rw [size_swap,coeff_swap]
    simpa only [mul_add] using hs.add he
  exact ⟨fun x ↦ s.f x+s.f x,h _ s.endpoint,fun i ↦ h _ (s.interior i),s.deriv.add s.deriv⟩

def totalSeries (s : Series c size (coeff v) (fun p ↦ (nodes p.1:ℝ)) n) :
    Series c size (coeff v) (fun p ↦ (size p:ℝ)) (n+n) := by
  simpa only [size,Nat.cast_add] using reflect (m := fun f ↦ (nodes f:ℝ)) s

namespace Rates
variable (a : Rates) (v : Tilt)

def marks (i : a.Index) (p : Pair) := a.mark p.1 i + a.mark p.2 i

def mass (z : ℝ) (p : Pair) :=
  z ^ size p * shuffles p * a.trial p.1 * a.trial p.2

def base (z t : ℝ) := log (z * a.T .nil / t)

theorem cost_eq (p : Pair) {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    a.base z t * size p + (∑ i, a.cost v i * a.marks i p) =
      log (z/t) * size p + a.change v p.1 + a.change v p.2 := by
  unfold base size change marks
  rw [Real.log_div (mul_pos hz (a.pos _)).ne' ht.ne',Real.log_mul hz.ne' (a.pos _).ne',
    Real.log_div hz.ne' ht.ne']
  simp only [mul_add,sum_add_distrib,Nat.cast_add]
  ring

theorem reweight (p : Pair) {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    t ^ size p * coeff v p * exp (a.base z t * size p + ∑ i, a.cost v i * a.marks i p) =
      a.mass z p := by
  rw [a.cost_eq v p hz ht,exp_add,exp_add,mul_comm (log _),exp_nat_mul,
    exp_log (div_pos hz ht),div_pow,mass,← a.exp_change v,← a.exp_change v,coeff]
  field_simp

/-- Data supplied by the marked branch and the path decomposition. -/
structure Evidence (a : Rates) (v : Tilt) (g : ℕ) where
  hg : 4*Checker.Direct.unit < g
  curve : Curve
  N : ℝ
  pos : 0 < N
  density : a.Index → ℝ
  total : Series curve size (coeff v) (fun p ↦ (nodes p.1:ℝ)) N
  laws : ∀ i, Series curve size (coeff v) (fun p ↦ a.mark p.1 i) (density i * N)
  test : 0 < a.base (Checker.Direct.Cuts.rate g) (curve.T curve.w) + ∑ i, a.cost v i * density i
  trial : ForestTrial g size (a.mass (Checker.Direct.Cuts.rate g))

namespace Evidence
variable {a : Rates} {v : Tilt} {g : ℕ}

abbrev target (g : ℕ) : ℝ := (g:ℝ) / Checker.Direct.unit

def certificate (e : Evidence a v g) : C17Certificate (target g) := by
  let idx := (Fintype.equivFin a.Index).symm
  let z := Checker.Direct.Cuts.rate g
  have hu := Checker.Direct.unit_pos
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) e.hg
  have hz : 0 < z := by unfold z Checker.Direct.Cuts.rate; positivity
  have he : (target g)⁻¹ = z := by rw [target,inv_div]; rfl
  refine {
    positive := by unfold target; positivity
    curve := e.curve
    Object := Pair
    size := size
    coeff := coeff v
    nn := coeff_nn v
    slope := e.N+e.N
    pos := add_pos e.pos e.pos
    total := totalSeries e.total
    l := Fintype.card a.Index
    base := a.base z (e.curve.T e.curve.w)
    cost := fun i ↦ a.cost v (idx i)
    density := fun i ↦ e.density (idx i)
    mark := fun i ↦ a.marks (idx i)
    laws := ?_
    test := ?_
    trial := ?_ }
  · intro i
    rw [mul_add]
    exact reflect (m := fun f ↦ a.mark f (idx i)) (e.laws (idx i))
  · rw [Equiv.sum_comp idx (fun i ↦ a.cost v i * e.density i)]
    exact e.test
  · have eq : trialWeight size (e.curve.reference size (coeff v))
        (a.base z (e.curve.T e.curve.w)) (fun i ↦ a.cost v (idx i))
        (fun i ↦ a.marks (idx i)) = a.mass z := by
      funext p
      rw [trialWeight,Equiv.sum_comp idx (fun i ↦ a.cost v i * a.marks i p)]
      exact a.reweight v p hz e.curve.pos
    rw [eq]
    exact e.trial.toTrial e.hg he

theorem soundness (e : Evidence a v g) : target g ≤ stanleyWilf1324 :=
  e.certificate.soundness

end Evidence
end Rates
end
end Domino.Motif
