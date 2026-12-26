module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.StagedComparison

/-! # The marker value from written cells, one order at a time

`jet` builds the whole site again at each order. The red functional and the two plain
tests do not contain the value. Here they are written series of full length. At the order `j+1` their first coefficients
and the next one are read from the list, so only the residual itself is computed. `order_sound` is the argument of
`next_sound` with these inputs, and `orders_sound` puts the orders together. The site is any marker below the turn. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

section Orders
variable {n : ℕ}

/-- A written series at the order `j+1`. Its coefficient of that order does not contain the unknown. -/
def topOf (j : ℕ) (a : Ser n Num) : Top j Num := ⟨⟨a.list⟩,a.co (j+1),0⟩
def topV (j : ℕ) (V : Vec (Ser n Num)) : Vec (Top j Num) :=
  ⟨topOf j V.empty,topOf j V.single,topOf j V.val,topOf j V.l,topOf j V.tree,topOf j V.ll⟩
def topR (j : ℕ) (R : Red (Ser n Num)) : Red (Top j Num) :=
  ⟨topOf j R.dl,topOf j R.dt,topOf j R.dll,topOf j R.cs,topOf j R.div⟩

theorem topOf_rel {j : ℕ} {u s : ℝ} {a : Ser n Num} {f : ℝ → ℝ} (h : Taylor n s a f) (lt : j+1 < n) :
    TopRel j u s (topOf j a) f :=
  ⟨⟨h.1,fun i hi ↦ h.2 i (hi.trans lt)⟩,tay f s (j+1),0,h.2 (j+1) lt,(cellSound 31).zero,
    by rw [zero_mul,add_zero]⟩

theorem topV_rel {j : ℕ} {u s : ℝ} {V : Vec (Ser n Num)} {A : Vec (ℝ → ℝ)} (h : VecRel (Taylor n s) V A)
    (lt : j+1 < n) : VecRel (TopRel j u s) (topV j V) A :=
  ⟨topOf_rel h.empty lt,topOf_rel h.single lt,topOf_rel h.val lt,topOf_rel h.l lt,topOf_rel h.tree lt,
    topOf_rel h.ll lt⟩

theorem topR_rel {j : ℕ} {u s : ℝ} {R : Red (Ser n Num)} {A : Red (ℝ → ℝ)}
    (h : RedRel (rel := Taylor (n := n) n s) R A) (lt : j+1 < n) : RedRel (rel := TopRel j u s) (topR j R) A :=
  ⟨topOf_rel h.dl lt,topOf_rel h.dt lt,topOf_rel h.dll lt,topOf_rel h.cs lt,topOf_rel h.div lt⟩

/-- The known coefficients of the value, with the next one as the unknown. -/
def topOpen (j : ℕ) (V : Ser n Num) : Top j Num := ⟨⟨V.list⟩,0,1⟩

/-- The residual at the order `j+1`. -/
def topRes (j : ℕ) (R : Red (Ser n Num)) (Z C : Vec (Ser n Num)) (V : Ser n Num) : Top j Num :=
  residualOf (coefK topCon) (topR j R) (topCon timeC) (topCon redsC.u) (topOpen j V) (topV j Z) (topV j C)
    (topCon baseCell)

/-- The four pivots at the order `j+1`. Only leading coefficients are read. -/
def topSafe (j : ℕ) (Z C : Vec (Ser n Num)) (V : Ser n Num) : Bool :=
  topTest (simpleDenOf (coefK (topCon (j := j))) (topCon timeC) (topCon redsC.u)) &&
    (topTest (simpleDenOf (coefK topCon) (topCon timeC) (topOpen j V)) &&
      (topTest (coupledOf (coefK topCon) (topCon timeC) (topCon redsC.u)
          (simpleOf (coefK topCon) (topCon timeC) (topCon redsC.u) (topV j Z).empty (topV j C).empty)
            (topV j Z).empty) &&
        topTest (coupledOf (coefK topCon) (topCon timeC) (topOpen j V)
          (simpleOf (coefK topCon) (topCon timeC) (topCon redsC.u) (topV j Z).empty (topV j C).empty)
            (topV j Z).empty)))

/-- The written coefficient of order `j+1` EQUALS `-p/q` of the residual. -/
def orderLit (j : ℕ) (R : Red (Ser n Num)) (Z C : Vec (Ser n Num)) (V : Ser n Num) : Bool :=
  topSafe j Z C V && (safeB (topRes j R Z C V).q &&
    sameN ((0-(topRes j R Z C V).p)/(topRes j R Z C V).q) (V.co (j+1)))

variable {a : Num} {s : ℝ} (ha : Holds a s) (hs : s ∈ Ioo 0 actual.marker)
  {R : Red (Ser n Num)} {Z C : Vec (Ser n Num)} (hR : RedRel (rel := Taylor (n := n) n s) R redF)
  (hZ : VecRel (Taylor n s) Z (lift fun y ↦ lastLocal chosen y τ))
  (hC : VecRel (Taylor n s) C (lift fun y ↦ wholeLocal chosen y τ)) {V : Ser n Num}
include ha hs hR hZ hC

theorem order_sound {j : ℕ} (lt : j+1 < n) (hV : Taylor (j+1) s V (markerValue τ))
    (ok : orderLit j R Z C V = true) : Holds (V.co (j+1)) (tay (markerValue τ) s (j+1)) := by
  simp only [orderLit,topSafe,Bool.and_eq_true] at ok
  obtain ⟨⟨s₁,s₂,s₃,s₄⟩,gq,e⟩ := ok
  have G := topGerm j (tay (markerValue τ) s (j+1)) ha
  have c := coef_sound
  have K : CoefRel (rel := TopRel j (tay (markerValue τ) s (j+1)) s) (coefK topCon) coefF :=
    ⟨G.con c.x,G.con c.y,G.con c.c,G.con c.d,G.con c.a,G.con c.i,G.con c.o,G.con c.h,G.con c.b,
      G.con c.ell,G.con c.m⟩
  have t : TopRel j (tay (markerValue τ) s (j+1)) s (topCon timeC) (fun _ ↦ τ) := G.con time_sound
  have u : TopRel j (tay (markerValue τ) s (j+1)) s (topCon redsC.u) (fun _ ↦ Eight.u τ) := G.con reds_sound.u
  have b : TopRel j (tay (markerValue τ) s (j+1)) s (topCon baseCell) (fun _ ↦ baseValue τ) :=
    G.con base_value.1
  have v : TopRel j (tay (markerValue τ) s (j+1)) s (topOpen j V) (markerValue τ) :=
    ⟨⟨hV.1,hV.2⟩,0,1,(cellSound 31).zero,(cellSound 31).one,by ring⟩
  have r := residualRel G.sound K t u v (topV_rel hZ lt) (topV_rel hC lt)
    ⟨G.test s₁,G.test s₂,G.test s₃,G.test s₄⟩ (topR_rel hR lt) b
  rw [lift_res] at r
  have z : TopRel j (tay (markerValue τ) s (j+1)) s (topRes j R Z C V) (fun _ ↦ 0) := by
    refine G.congr r ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    have half : y ≤ 1/2 := (hy.2.trans marker_half).le
    have w := actual.cert.turn.value_strip (Ioo_subset_Icc_self hy)
    have hx : ((y,τ,markerValue τ y) : Point) ∈ Station.rect :=
      ⟨⟨hy.1.le,time_domain.1,base_value.2.trans w.1⟩,⟨half,time_domain.2,w.2.trans value_top⟩⟩
    exact actual.cert.turn.vertical_zero hy (Station.safe_rect.safe hx)
  obtain ⟨p,q,hp,hq,e'⟩ := z.top
  have nz : q ≠ 0 := Promoted.guard_ne (safeB_iff.mp gq) hq
  rw [tay_const] at e'
  have x : tay (markerValue τ) s (j+1) = (0-p)/q := by
    rw [eq_div_iff nz]
    linear_combination -e'
  rw [← sameN_eq e,x]
  exact (cellSound 31).div (safeB_iff.mp gq) ((cellSound 31).sub (cellSound 31).zero hp) hq

/-- Given the red and test series at `0 < s < actual.marker`, use the value at `s` and one check per positive order below `n`. -/
theorem orders_sound (h₀ : Holds (V.co 0) (markerValue τ s)) (ok : ∀ j, j+1 < n → orderLit j R Z C V = true) :
    Taylor n s V (markerValue τ) := by
  have an := actual.cert.turn.marker_analytic hs
  have t : ∀ m, m < n → Taylor (m+1) s V (markerValue τ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨an,fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := by omega
      rw [tay_zero]
      exact h₀
    | succ m ih =>
      intro lt
      have T := ih (by omega)
      refine ⟨an,fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|e
      · exact T.2 i l
      rw [e]
      exact order_sound ha hs hR hZ hC lt T (ok m lt)
  exact ⟨an,fun i hi ↦ (t i hi).2 i (Nat.lt_succ_self i)⟩
end Orders

end
end Domino.Motif.Eight.Arith.Pack.Stage
