module

public import Growth1324.Lower.TreeCoefficients.Series
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents
open scoped Classical
noncomputable section

/-- Labels of one split, before applying the attachment operations. -/
structure Rule where
  x : Bool
  y : Bool
  A : Forest
  D : Forest
  P : Parts
  R : Forest

namespace Rule

def out (r : Rule) := nextX r.x r.A r.P
def dest (r : Rule) := nextY r.y r.D r.R
def value (p : ℝ) (r : Rule) := p^2 * (Z p r.A r.D * E p r.P r.R)
def tag (d : Draw) : Option Rule :=
  (Draw.decomp.symm d).map (fun s => ⟨s.1,s.2.1,s.2.2.1.X,s.2.2.1.Y,s.2.2.2.parts,s.2.2.2.Y⟩)

theorem tag_empty : tag Draw.empty = none := by
  have e : Draw.decomp.symm Draw.empty = none := Draw.decomp.symm_apply_apply none
  simp [tag, e]

theorem tag_cons (x y : Bool) (J H : Draw) :
    tag (Draw.cons x y J H) = some ⟨x,y,J.X,J.Y,H.parts,H.Y⟩ := by
  have e : Draw.decomp.symm (Draw.cons x y J H) = some (x,y,J,H) :=
    Draw.decomp.symm_apply_apply (some (x,y,J,H))
  simp [tag, e]

def pair (r : Rule) (s : Draw × Draw) := Draw.cons r.x r.y s.1 s.2
def piece (p : ℝ) (r : Rule) := term p (fun d => tag d = some r)

theorem inj (r : Rule) : Function.Injective r.pair := by
  intro a b h
  have e : (r.x,r.y,a) = (r.x,r.y,b) := Draw.join_inj h
  exact congrArg (fun s : Draw.Split => s.2.2) e

theorem support (r : Rule) (d : Draw) (h : tag d = some r) : d ∈ Set.range r.pair := by
  rcases d.cases_draw with rfl | ⟨⟨x,y,J,H⟩,rfl⟩
  · rw [tag_empty] at h; contradiction
  · change tag (Draw.cons x y J H) = some r at h
    rw [tag_cons] at h
    obtain rfl := Option.some.inj h
    exact ⟨(J,H),rfl⟩

theorem piece_pair (p : ℝ) (r : Rule) (J H : Draw) :
    piece p r (r.pair (J,H)) = p^2 * (z p r.A r.D J * aug p r.P r.R H) := by
  obtain ⟨x,y,A,D,P,R⟩ := r
  simp only [piece, pair, z, aug, term, tag_cons, Option.some.injEq, Rule.mk.injEq,
    true_and]
  simp only [wt, Draw.cons, size_node, pow_add, pow_one]
  split_ifs <;> first | ring1 | tauto

theorem sum_piece {p : ℝ} (hp : 0 < p) (hq : p < 1/2) (r : Rule) :
    HasSum (piece p r) (value p r) := by
  have hs : ∀ d, d ∉ Set.range r.pair → piece p r d = 0 :=
    fun d hd => ite_eq_right (mt (support r d) hd)
  apply (r.inj.hasSum_iff hs).mp
  have a := sum_Z hp hq r.A r.D
  have b := sum_E hp hq r.P r.R
  have normed (P : Draw → Prop) (h : Summable (term p P)) :
      Summable fun d => ‖term p P d‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (term_nn p P _)] using h
  have c := a.mul b (summable_mul_of_summable_norm
    (normed _ a.summable) (normed _ b.summable))
  exact (c.mul_left (p^2)).congr_fun fun d => piece_pair p r d.1 d.2

end Rule
end
end Growth1324.Lower.TreeCoefficients
