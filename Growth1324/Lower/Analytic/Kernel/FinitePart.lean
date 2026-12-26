module

public import Growth1324.Lower.Analytic.Kernel.BranchResponse

/-! # Finite part of the signed direct source -/
@[expose] public section
namespace Domino.Motif.Eight
open Checker.Direct.Cuts Forest Weights Filter Topology Set
noncomputable section


variable {m : Menu} (f : Frozen m) (b : ℝ)

/-- Only the top-level roots of the child list carry sibling charges. -/
def siblingCost (a : Forest) := chosen.blue a * roots f a

theorem sibling_bound : LinearWeight (siblingCost f) := by
  obtain ⟨C,hC,u⟩ := charge_bound f
  have k (a : Forest) : roots f a ≤ C * nodes a := by
    induction a with
    | nil => simp [roots,nodes]
    | node c a _ ih =>
      rw [roots,nodes,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      linarith [u a.mirror (lastDepth c),mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (nodes c))]
  refine ⟨C,hC,fun p ↦ ?_⟩
  rw [siblingCost,blue,abs_of_nonneg (mul_nonneg (positive _).le (roots_nn _ _))]
  refine (mul_le_of_le_one_left (roots_nn f _) (price_range _).2).trans ((k _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  unfold size
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (nodes p.2)]

def localCost (x : ℝ) := x * (b - Real.log x)

def supplements : Weights :=
  let g := localCost b
  let a := g chosen.x
  let l := g (chosen.x+chosen.j)
  let u := g (chosen.x+chosen.e)
  let m := 2*b - Real.log chosen.y
  ⟨a,l-a + chosen.j*b,g chosen.y-l + chosen.a*b,
   u-a + chosen.e*m,
   g (chosen.x+chosen.h)-a + chosen.h*(3*b - Real.log chosen.y - Real.log chosen.c),
   g (chosen.x+chosen.b)-a + chosen.b*(3*b - Real.log chosen.d + f.bonus leaf 0),
   g chosen.c-u + chosen.i*m,g chosen.d-l + chosen.o*(2*b)⟩

def localExtra (a : Forest) :=
  directObs f b a - siblingCost f a - (supplements f b).x

def lastCost (w : Weights) (c : Forest) :=
  w.j * iso nil c + w.e * iso leaf c + w.h * iso twig c + w.b * iso two c

def wholeCost (w : Weights) (a c : Forest) :=
  iso nil a * (w.a * iso nil c + w.i * iso leaf c) + iso leaf a * (w.o * iso nil c)

theorem cost_extra (a c : Forest) :
    localExtra f b (grow a c) =
      lastCost (supplements f b) c + wholeCost (supplements f b) a c := by
  rw [localExtra,direct_grow,siblingCost,toll,price_parts]
  by_cases h : c = nil
  · subst c
    rw [show node nil nil = leaf from rfl,mark_leaf]
    by_cases k : a = nil
    · subst a
      simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,
        show mark f b nil = 0 from rfl,leaf,twig,two,y]
      ring
    by_cases l : a = leaf
    · subst a
      rw [mark_leaf]
      simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,
        leaf,twig,two,d]
      ring
    simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,k,l,
      show nil ≠ leaf by decide,show nil ≠ twig by decide,show nil ≠ two by decide]
    ring
  by_cases k : c = leaf
  · subst c
    rw [show node leaf nil = twig from rfl,mark_twig]
    by_cases l : a = nil
    · subst a
      simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,
        show mark f b nil = 0 from rfl,leaf,twig,two,Weights.c]
      ring
    simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,l,h,
      show leaf ≠ twig by decide,show leaf ≠ two by decide]
    ring
  by_cases l : c = twig
  · subst c
    rw [mark_path]
    simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,h,k,
      show twig ≠ two by decide]
    ring
  by_cases u : c = two
  · subst c
    rw [mark_cherry]
    simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,h,k,l]
    ring
  simp [lastCost,wholeCost,iso,extraPrice,wholePrice,supplements,localCost,h,k,l,u]
  ring

def lastObs (w : Weights) :=
  w.j • iso nil + (w.e*chosen.y) • iso leaf + (w.h*chosen.c) • iso twig +
    (w.b*chosen.d) • iso two

def wholeObs (w : Weights) :=
  outer (iso nil) (w.a • iso nil + (w.i*chosen.y) • iso leaf) +
    outer (iso leaf) (w.o • iso nil)

theorem cost_join :
    fromList (localExtra f b) =
      outer (fun _ ↦ 1) (lastObs (supplements f b)) + wholeObs (supplements f b) := by
  funext a c
  have j (r : Forest) (z : ℝ) :
      chosen.blue c * (z * iso r c) = z * chosen.blue r * iso r c := by
    by_cases h : c = r <;> simp [iso,h,mul_comm]
  have h (p q : ℝ) : chosen.blue c * (p*q) = p * (chosen.blue c*q) := by ring
  simp only [fromList,cost_extra,lastCost,wholeCost,mul_add]
  rw [h (iso nil a),h (iso nil a),h (iso leaf a)]
  simp only [j,lastObs,wholeObs,outer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,price_leaf,
    price_twig,price_two,show chosen.blue nil = 1 from rfl,mul_one,one_mul,mul_add]

def lastLocal (w : Weights) (s t : ℝ) :=
  (((unitSix.scale w.j).plus ((leafSix s t).scale (w.e*chosen.y))).plus
    ((twigSix s t).scale (w.h*chosen.c))).plus ((twoSix s t).scale (w.b*chosen.d))

def wholeLocal (w : Weights) (s t : ℝ) :=
  ((pureSix s t).cat ((unitSix.scale w.a).plus ((leafSix s t).scale (w.i*chosen.y)))).plus
    ((oneSix s t).cat (unitSix.scale w.o))

variable {x w : ℝ} {T Y : ℝ → ℝ}

theorem Regular.local_join (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (sm : x ≤ 1) (hi : T x < 1/5) :
    JoinedSix x (T x) (fromList (localExtra f b))
      (((six allCount (fun _ ↦ 1) x (T x)).cat (lastLocal (supplements f b) x (T x))).plus
        (wholeLocal (supplements f b) x (T x))) := by
  let p := supplements f b
  obtain ⟨a,l,c,d,e⟩ := h.small_shapes hx hx.1 le_rfl sm hi
  have r (G : Obs) (hg : LinearWeight G) (u : Forest) :=
    h.product hx hx.1.le le_rfl hg (weight_iso u)
  have j := r _ weight_one nil
  have m := r _ weight_one leaf
  have n := r _ weight_one twig
  have o := r _ weight_one two
  rw [blank_six] at j
  rw [l] at m
  rw [d] at n
  rw [e] at o
  have z := (((j.right_scale p.j).right_add
    (m.right_scale (p.e*chosen.y))).right_add
    (n.right_scale (p.h*chosen.c))).right_add (o.right_scale (p.b*chosen.d))
  have u := r _ (weight_iso nil) nil
  have g := r _ (weight_iso nil) leaf
  have i := r _ (weight_iso leaf) nil
  rw [a,blank_six] at u
  rw [a,l] at g
  rw [c,blank_six] at i
  rw [cost_join]
  exact z.add (((u.right_scale p.a).right_add (g.right_scale (p.i*chosen.y))).add
    (i.right_scale p.o))

theorem Regular.local_sum (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    {M : Obs} (hm : ∀ r, |M r| ≤ chosen.marker x r) {a : ℝ}
    (j : HasSum (joined (T x) (fromList (localExtra f b)) (onJoin M)) a) :
    total blueCount (directObs f b) (T x) M =
      total blueCount (siblingCost f) (T x) M +
      ((supplements f b).x * total blueCount (fun _ ↦ 1) (T x) M +
        ((b-(supplements f b).x) * M nil + T x * a)) := by
  have g := h.raw_sum hx blue_sub (sibling_bound f) hm
  have l := h.raw_sum hx blue_sub weight_one hm
  have e := joined_sum j
  have n : localExtra f b nil = b - (supplements f b).x := by
    simp [localExtra,direct_nil,siblingCost,roots]
  rw [n] at e
  apply total_of_raw
  apply (g.add ((l.mul_left (supplements f b).x).add e)).congr_fun
  intro z
  simp only [weighed,localExtra]
  ring

def finitePart (p : Weights) (s t : ℝ) (A W : Six) :=
  (W.scale p.x).plus (Six.withStart (b-p.x) t
    ((A.cat (lastLocal p s t)).plus (wholeLocal p s t)))
/-- At an interior point of a regular branch with `x ≤ 1` and `T x < 1/5`, the direct source splits into sibling costs and a finite correction. -/
theorem Regular.local_split (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (sm : x ≤ 1) (hi : T x < 1/5) :
    directSix f b x (T x) = (six blueCount (siblingCost f) x (T x)).plus
      (finitePart b (supplements f b) x (T x) (six allCount (fun _ ↦ 1) x (T x))
        (six blueCount (fun _ ↦ 1) x (T x))) := by
  have j := h.local_join f b hx sm hi
  simp only [directSix,finitePart,Six.plus,Six.scale,Six.withStart,six,initial,Six.mk.injEq]
  have l := h.local_sum f b hx (small_iso hx.1.le leaf) j.single
  have a := h.local_sum f b hx (small_iso hx.1.le nil) j.empty
  have v := h.local_sum f b hx (small_marker hx.1.le le_rfl) j.val
  have u := h.local_sum f b hx (small_strip hx.1.le le_rfl leaf) j.l
  have r := h.local_sum f b hx (small_strip hx.1.le le_rfl twig) j.tree
  have d := h.local_sum f b hx (small_strip hx.1.le le_rfl two) j.ll
  simp only [iso,leaf,marker,strip,ite_true,reduceCtorEq,ite_false,mul_one,mul_zero,
    zero_add] at l a v u r d
  exact ⟨a,l,v,u,r,d⟩

end
end Domino.Motif.Eight
