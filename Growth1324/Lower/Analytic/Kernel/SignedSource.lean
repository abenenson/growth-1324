module

public import Growth1324.Lower.Analytic.Kernel.InteriorSites

/-! # Exact signed source before propagation through the child equation -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {m : Menu} (f : Frozen m) (b : ℝ) {x s w : ℝ} {T Y : ℝ → ℝ}

def extraPrice (c : Forest) := chosen.j * iso nil c + chosen.e * iso leaf c +
  chosen.h * iso twig c + chosen.b * iso two c

def wholePrice (a c : Forest) := iso nil a * (chosen.a * iso nil c +
  chosen.i * iso leaf c) + iso leaf a * (chosen.o * iso nil c)

theorem price_parts (a c : Forest) :
    chosen.blue (grow a c) = chosen.x + extraPrice c + wholePrice a c := by
  rw [price_split, wholePrice, mul_add]
  simp only [extraPrice, iso, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    one_mul, ite_and]
  ring

/-- Marks in the arbitrary prefix, multiplied by the last-tree supplement. -/
def feedback (a : Forest) :=
  match a.mirror with
  | nil => 0
  | node c r => mark f b r.mirror * extraPrice c.mirror

theorem feedback_grow (a c : Forest) :
    feedback f b (grow a c) = mark f b a * extraPrice c := by
  simp [feedback,grow_mirror]

theorem feedback_join :
    fromList (feedback f b) = outer (mark f b) lastExtra := by
  funext a c
  have e : chosen.blue c * extraPrice c = lastExtra c := by
    have j (r : Forest) (z : ℝ) :
        chosen.blue c * (z * iso r c) = z * chosen.blue r * iso r c := by
      by_cases h : c = r <;> simp [iso,h,mul_comm]
    simp only [extraPrice,mul_add,j,lastExtra,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      price_leaf,price_twig,price_two,show chosen.blue nil = 1 from rfl,mul_one]
  rw [fromList,feedback_grow,outer,← e]
  ring

def directObs (c : Forest) :=
  inserted f b c - chosen.x * mark f b c - feedback f b c

/-- The mark of the inserted last tree and the prefix of an exact list
are retained. The only remaining full-list statistic is the toll. -/
theorem direct_grow (a c : Forest) :
    directObs f b (grow a c) = chosen.blue (grow a c) * toll f b (grow a c) +
      (extraPrice c + wholePrice a c) * mark f b (node c nil) +
      wholePrice a c * mark f b a := by
  have e (r : Forest) : mark f b (node r nil) = toll f b r + mark f b r + 0 := rfl
  rw [directObs,inserted,e (grow a c),mark_append,price_parts,feedback_grow]
  ring

theorem direct_nil : directObs f b nil = b := by
  simp [directObs,inserted,feedback,mark,events,blue,Weights.price,Forest.mirror,roots]

def directSix (s t : ℝ) := six blueCount (directObs f b) s t

theorem Regular.feedback_six (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5) :
    JoinedSix s (T x) (fromList (feedback f b))
      ((six allCount (mark f b) s (T x)).cat (lastSix s (T x))) := by
  obtain ⟨_,l,_,d,e⟩ := h.small_shapes hx hs le sm hu
  have r (u : Forest) := h.product hx hs.le le (weight_mark f b) (weight_iso u)
  have a := r nil
  have c := r leaf
  have g := r twig
  have i := r two
  rw [blank_six] at a
  rw [l] at c
  rw [d] at g
  rw [e] at i
  rw [feedback_join]
  exact (((a.right_scale chosen.j).right_add (c.right_scale (chosen.e*chosen.y))).right_add
    (g.right_scale (chosen.h*chosen.c))).right_add (i.right_scale (chosen.b*chosen.d))

/-- In each coordinate subtract both feedback terms as convergent sums. -/
theorem Regular.direct_sum (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    {M : Obs} (hm : ∀ r, |M r| ≤ chosen.marker x r) {a : ℝ}
    (j : HasSum (joined (T x) (fromList (feedback f b)) (onJoin M)) a) :
    total blueCount (inserted f b) (T x) M =
      chosen.x * total blueCount (mark f b) (T x) M + T x * a +
      total blueCount (directObs f b) (T x) M := by
  have g := h.raw_sum hx blue_sub (inserted_weight f b) hm
  have k := h.raw_sum hx blue_sub (weight_mark f b) hm
  have e : HasSum (weighed blueCount (directObs f b) M (T x))
      (total blueCount (inserted f b) (T x) M - chosen.x * total blueCount (mark f b) (T x) M -
        (feedback f b nil * M nil + T x * a)) := by
    apply ((g.sub (k.mul_left chosen.x)).sub (joined_sum j)).congr_fun
    intro z
    simp only [weighed, directObs]
    ring
  rw [total_of_raw e,show feedback f b nil = 0 from rfl]
  ring

def deltaQ (t : ℝ) (A W Z P : Six) :=
  ((W.scale chosen.x).plus (Six.withStart 0 t (A.cat Z))).plus P

theorem Regular.direct_eq (h : Regular T Y w) (hx : x ∈ Ioo 0 w)
    (hs : 0 < s) (le : s ≤ x) (sm : s ≤ 1) (hu : T x < 1/5) :
    six blueCount (inserted f b) s (T x) = deltaQ (T x) (six allCount (mark f b) s (T x))
      (six blueCount (mark f b) s (T x)) (lastSix s (T x)) (directSix f b s (T x)) := by
  have a := h.feedback_six f b hx hs le sm hu
  simp only [deltaQ, Six.withStart, zero_add, Six.plus, Six.scale, directSix,
    six, initial, Six.mk.injEq]
  exact ⟨h.direct_sum f b hx (small_iso hx.1.le _) a.empty,
    h.direct_sum f b hx (small_iso hx.1.le _) a.single,
    h.direct_sum f b hx (small_marker hs.le le) a.val,
    h.direct_sum f b hx (small_strip hs.le le _) a.l,
    h.direct_sum f b hx (small_strip hs.le le _) a.tree,
    h.direct_sum f b hx (small_strip hs.le le _) a.ll⟩

end
end Domino.Motif.Eight
