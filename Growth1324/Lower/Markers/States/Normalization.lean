module

public import Growth1324.Lower.Markers.States.ShapeSum

@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

variable {s t r : ℝ}

theorem site_unit_split (i : Option ℕ) (t s : ℝ) :
    siteDiv i t s = redDiv t s - chosen.J s t ((siteBlock i t s).solve zeroSix 1) := rfl

theorem rho_none (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ≤ 1) :
    (t*pureValue s t)/(1-(t*pureValue s t)*chosen.x) =
      t*v t/(1-k t*(1+p t)*s) := by
  have hv := (v_bounds ht.le hu).1
  have hp := (p_bounds ht hu).1
  have hk := k_pos_small ht hu
  have hks := k_bound ht.le hu hs
  have hd : 0 < 1-k t*(1+p t)*s := by
    linarith only [k_two_p ht hu,mul_pos hk hp,
      mul_le_of_le_one_right (show 0 ≤ k t*(1+p t) by positivity) hs]
  have hx : 0 < 1-t*pureValue s t*chosen.x := (frozen_forms ht hu hs 0 none).2.2.1
  apply (div_eq_div_iff hx.ne' hd.ne').2
  rw [pureValue,u]
  field_simp
  unfold p
  ring

theorem priced_empty (s b : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    t*(chosen.x*(fullQ (s,t,b)).empty + (lastSix s t).empty) =
      chosen.x*k t*(1+p t)/v t := by
  have hv := (v_bounds ht.le hu).1
  have e := (eq_div_iff hv.ne').mp (one_sub_tE s b ht hu)
  have j : (chosen.x+t*lastEmpty t)*v t = chosen.x*(1+k t)*(1+p t) := by
    apply mul_left_cancel₀ (mul_pos ht hv).ne'
    have a := last_scaled ht hu
    rw [p] at a ⊢
    linear_combination a
  rw [last_empty,eq_div_iff hv.ne']
  linear_combination j - chosen.x * e

def blend (Q Z : Six) (r : ℝ) :=
  Q.plus ((pricedSix Q Z).scale (r/(1-r*chosen.x)))

def normalizedLast (t : ℝ) (A : Six) :=
  (t*A.empty+A.l)*(1/(1-A.empty))

def normalizedVec (t : ℝ) (A : Six) : Six :=
  let l := normalizedLast t A
  let g := 1/(1-A.empty)
  ⟨0,0,A.val,l,(t*chosen.y*(l+t)*A.empty+A.tree)*g,
    (t*(l+t)*A.empty+(l+t)*A.single+A.ll)*g⟩

theorem blend_coord (hd : 0 < 1-r*chosen.x) (a b : ℝ) :
    a+r*b = (1-r*chosen.x)*(a+r/(1-r*chosen.x)*(chosen.x*a+b)) := by
  field_simp
  ring

theorem blend_den (Q Z : Six) (hd : 0 < 1-r*chosen.x) :
    responseDen Q Z r = (1-r*chosen.x)*(1-(blend Q Z r).empty) := by
  simp only [responseDen,blend,pricedSix,Six.plus,Six.scale]
  linear_combination -(blend_coord hd Q.empty Z.empty)

theorem normalized_response (t : ℝ) (Q Z : Six) (hd : 0 < 1-r*chosen.x) :
    responseVec t Q Z r = normalizedVec t (blend Q Z r) := by
  let A := blend Q Z r
  let δ := 1-r*chosen.x
  have e : Q.empty+r*Z.empty = δ*A.empty := blend_coord hd _ _
  have v : Q.val+r*Z.val = δ*A.val := blend_coord hd _ _
  have j : Q.single+r*Z.single = δ*A.single := blend_coord hd _ _
  have l : Q.l+r*Z.l = δ*A.l := blend_coord hd _ _
  have tr : Q.tree+r*Z.tree = δ*A.tree := blend_coord hd _ _
  have ll : Q.ll+r*Z.ll = δ*A.ll := blend_coord hd _ _
  have d : responseDen Q Z r = δ*(1-A.empty) := blend_den Q Z hd
  have cut (a b : ℝ) : δ*a/(δ*b) = a*(1/b) := by
    rw [mul_div_mul_left _ _ (show δ ≠ 0 from hd.ne'),← mul_div_assoc,mul_one]
  have first : responseLast t Q Z r = normalizedLast t A := by
    rw [responseLast,d,e,l,mul_left_comm t δ,← mul_add,cut]
    rfl
  have value : (Q.val+r*Z.val)/(1-r*chosen.x) = A.val := by
    rw [v,mul_div_cancel_left₀ _ (show δ ≠ 0 from hd.ne')]
  change responseVec t Q Z r = normalizedVec t A
  simp only [responseVec,normalizedVec,first,value,d,e,j,tr,ll,Six.mk.injEq,true_and]
  constructor
  · rw [mul_left_comm _ δ,← mul_add,cut]
  rw [mul_left_comm _ δ,mul_left_comm (normalizedLast t A + t) δ,← mul_add,← mul_add,cut]

end
end Domino.Motif.Eight
