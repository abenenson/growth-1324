module

public import Growth1324.Lower.JoiningCell.PromotionDifferences

/-! # Endpoint scores as unscaled ordered forest sums

The three real quantities below are the ordinary kernel H, its mixed
promotion difference and the normalized interaction J. The row action
sums over complete root boundaries with paths of single steps between
them. All normalization factors are canceled explicitly.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts
open Values Forest Finset
noncomputable section

def joint (z : ℝ) (p q : Code) :=
  ∑' f : Forest, z^nodes f * (allAt p f.mirror:ℝ) * allAt q f

def retained (z : ℝ) (p q : Code) :=
  ∑' f : Forest, z^nodes f * (hit p f.mirror:ℝ) * hit q f

def interaction (z d : ℝ) (p q : Code) :=
  retained z p q / d + retained z p [] / d * (retained z q [] / d)

def paths (z d : ℝ) : ℕ → Code → ℝ
  | 0, _ => 1
  | k+1, p => 1 + ((List.range p.length).map fun i ↦
      joint z (part p (i+1-width p (i+1)) (i+1)) [] / d *
        paths z d k (part p (i+1) p.length)).sum

def act (z d : ℝ) (p : Code) (F : Code → ℝ) :=
  (((List.range (p.length+1)).filter (fun j ↦ width p j == j)).map fun j ↦
    paths z d p.length (part p (max 1 j) p.length) * F (p.take j)).sum

def paired (z d : ℝ) (p q : Code) :=
  act z d q (fun b ↦ act z d p (fun a ↦ interaction z d a b))

def rate (g : ℕ) := (unit:ℝ) / g
def den (g : ℕ) (r : ℝ) := divisor g r false / unit

variable {g : ℕ} {r : ℝ} {p q : Code}

private theorem cancel (x : ℝ) {X Y : Forest → ℕ}
    (hs : HasSum (fun f ↦ term g f (X f) (Y f)) x) :
    HasSum (fun f ↦ rate g ^ nodes f * (X f:ℝ) * Y f) (x / unit) := by
  have hu := unit_pos
  convert hs.div_const (unit:ℝ) using 1
  funext f
  unfold term rate
  field_simp

theorem joint_sum (hr : SmallRoot g r) (hp : Normal p) (hq : Whole q) :
    HasSum (fun f : Forest ↦ rate g ^ nodes f * (allAt p f.mirror:ℝ) * allAt q f)
      ((solution g r).total p q / unit) :=
  cancel _ (X := fun f ↦ allAt p f.mirror) (Y := allAt q) (series hr hp hq)

theorem retained_sum (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    HasSum (fun f : Forest ↦ rate g ^ nodes f * (hit p f.mirror:ℝ) * hit q f)
      ((solution g r).cross p q / unit) :=
  cancel _ (X := fun f ↦ hit p f.mirror) (Y := hit q) (promoted hr hp hq)

theorem den_pos (hr : SmallRoot g r) : 0 < divisor g r false := by
  change 0 < (g:ℝ)-r
  linarith [hr.pos,hr.small]

theorem den_eq (hr : SmallRoot g r) :
    den g r = (rate g)⁻¹ - joint (rate g) [] [] := by
  rw [joint,(joint_sum hr whole_nil.1 whole_nil).tsum_eq,(solves g r).init,rate,inv_div,← sub_div]
  rfl

theorem mixed (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    (solution g r).mixed g r p q = unit * interaction (rate g) (den g r) p q := by
  have hu := unit_pos
  have hd := den_pos hr
  rw [eq_comm,mul_comm,← eq_div_iff hu.ne',mixed_eq hr hp hq,interaction,retained,retained,
    retained,(retained_sum hr hp hq).tsum_eq,(retained_sum hr hp whole_nil).tsum_eq,
    (retained_sum hr hq whole_nil).tsum_eq,den]
  field_simp

private theorem scale_sum {ι : Type} (l : List ι) (f h : ι → ℝ) (c : ℝ)
    (e : ∀ i ∈ l, f i = c*h i) : (l.map f).sum = c*(l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,e i (by simp)]
    exact congrArg (_ + ·) (ih (fun j hj ↦ e j (by simp [hj])))

theorem ways (hr : SmallRoot g r) (k : ℕ) (p : Code) :
    (solution g r).ways g r k p = unit * paths (rate g) (den g r) k p := by
  induction k generalizing p with
  | zero => simp [Values.ways,paths]
  | succ k ih =>
    rw [Values.ways,paths,mul_add,mul_one]
    have hu := unit_pos
    have hd := den_pos hr
    have h (A B : ℝ) : A / unit = unit * B ↔ A = (unit:ℝ)^2 * B := by
      rw [div_eq_iff hu.ne',sq,mul_right_comm]
    congr 1
    apply (h _ _).mpr
    apply scale_sum
    intro i _
    rw [Values.alpha,joint,(joint_sum hr (normal_part _ _ _) whole_nil).tsum_eq,ih,den]
    field_simp

theorem prefix_whole (hp : Whole p) (i : ℕ) (hi : i < p.length+1)
    (e : width p i = i) : Whole (p.take i) := by
  refine ⟨hp.1.take i,?_⟩
  rw [List.length_take,min_eq_left (by omega)]
  cases i with
  | zero => rfl
  | succ i =>
    simpa [width,List.getElem?_take_of_lt] using e

theorem action (hr : SmallRoot g r) (hp : Whole p) (F H : Code → ℝ)
    (e : ∀ a, Whole a → F a = unit * H a) :
    (solution g r).action g r p F = unit * act (rate g) (den g r) p H := by
  have hu := unit_pos
  rw [Values.action,act,div_eq_iff hu.ne']
  rw [mul_right_comm (unit:ℝ)]
  apply scale_sum
  intro i hi
  obtain ⟨h,t⟩ := List.mem_filter.mp hi
  rw [ways hr,e _ (prefix_whole hp i (List.mem_range.mp h) (eq_of_beq t))]
  ring

theorem pairing (hr : SmallRoot g r) (hp : Whole p) (hq : Whole q) :
    (solution g r).pairing g r p q = paired (rate g) (den g r) p q := by
  rw [Values.pairing,paired,div_eq_iff unit_pos.ne',mul_comm]
  apply action hr hq
  intro b hb
  exact action hr hp _ _ (fun _ ha ↦ mixed hr ha hb)

end
end Domino.Checker.Direct.Cuts
