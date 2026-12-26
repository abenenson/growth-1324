module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.PromotedBlock
public import Growth1324.Lower.Analytic.Slope.Packed.Line.AllRows
public import Growth1324.Lower.Markers.Cells.FixedLineCells

/-! # The promoted block at the line

A promoted row along the axis line is defined by one division by the divisor of the
frozen block. No divisor vanishes at the marker, so every step is an equation near the marker and no limit is taken.
`LineBlk` lists what the constants of one promoted block must enclose there, value and slope. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual axisLine lineCenter)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The exact forms -/

/-- The frozen block along the axis line. Its size is `τ`. -/
def lineBlock (k : Option ℕ) (y : ℝ) : Eight.Block := frozenBlock k (axisLine y)

/-- The parent without its known vector, from a source `B` and a value `x`. -/
def upL (k : Option ℕ) (B : Six) (x y : ℝ) : Six := upB (lineBlock k y) τ (lastSix y τ) B x

/-- `J` of the solution with value zero. -/
def topL (k : Option ℕ) (B : Six) (y : ℝ) : ℝ := chosen.J y τ ((lineBlock k y).solve B 0)

/-- The coupled divisor along the axis line. -/
def divL (k : Option ℕ) (y : ℝ) : ℝ := (lineBlock k y).divisor y

/-- The value coordinate of a promoted label with source `B` and outer anchor `v`. -/
def valL (k : Option ℕ) (B : Six) (v y : ℝ) : ℝ := (topL k B y-chosen.cs y τ*v)/divL k y

/-- The common tail of `rowModel` and of `promoteModel` along the axis line. -/
def tailL (k : Option ℕ) (v : ℝ) (B V : Six) (y : ℝ) : Six :=
  let W := Eight.away (lineBlock k y) y v B
  (W.scale chosen.x).plus ((((Eight.reroot y τ v W).cat (lastSix y τ)).plus V).scale τ)

theorem marker_pos : 0 < actual.marker := redAt_mem.1.trans redAt_mem.2

theorem block_red : redDiv τ actual.marker ≠ 0 :=
  redDiv_ne actual.cert.turn.size_pos actual.cert.turn.upper actual.cert.off.small actual.cert.turn.small

theorem line_divisor (k : Option ℕ) : divL k actual.marker ≠ 0 := by
  unfold divL lineBlock
  rw [lineCenter]
  exact actual.cert.off.divisor k

/-- Away from the two divisors the tail is linear in the source and in the value. -/
theorem tail_split (k : Option ℕ) (v : ℝ) (B V : Six) {y : ℝ} (r : redDiv τ y ≠ 0) (d : divL k y ≠ 0) :
    tailL k v B V y = (upL k B (valL k B v y) y).plus (V.scale τ) := by
  have e : (chosen.J y τ ((lineBlock k y).solve B (valL k B v y))-chosen.cs y τ*v)/redDiv τ y = valL k B v y := by
    rw [div_eq_iff r]
    have o := congrArg (chosen.J y τ) ((lineBlock k y).solve_offset B (valL k B v y))
    have s : chosen.J y τ (((lineBlock k y).solve B 0).plus (((lineBlock k y).solve zeroSix 1).scale (valL k B v y))) =
        topL k B y+valL k B v y*chosen.J y τ ((lineBlock k y).solve zeroSix 1) := by
      simp only [topL,Weights.J,Six.plus,Six.scale]
      ring
    have q : divL k y = redDiv τ y-chosen.J y τ ((lineBlock k y).solve zeroSix 1) := rfl
    have x : valL k B v y*divL k y = topL k B y-chosen.cs y τ*v := div_mul_cancel₀ _ d
    rw [o,s]
    rw [q] at x
    linear_combination -x
  have a : Eight.away (lineBlock k y) y v B = (lineBlock k y).solve B (valL k B v y) := rfl
  have b : Eight.reroot y τ v ((lineBlock k y).solve B (valL k B v y)) =
      Eight.restore τ (valL k B v y) ((lineBlock k y).solve B (valL k B v y)) := by
    unfold Eight.reroot
    rw [e]
  unfold tailL upL upB
  dsimp only
  rw [a,b]
  apply six_ext <;> simp only [Six.plus,Six.scale] <;> ring

/-! ## 2. The constants of one block -/

/-- What the 24 cells of a block, including the inverse of its divisor, enclose at the marker, value and slope. -/
structure LineBlk (k : Option ℕ) (b : Blk) : Prop where
  top : VecRel (Rel 2 2 actual.marker) b.top ⟨topL k (unitS 0),topL k (unitS 1),topL k (unitS 2),
    topL k (unitS 3),topL k (unitS 4),topL k (unitS 5)⟩
  a00 : Rel 2 2 actual.marker b.a00 fun y ↦ (upL k (unitS 0) 0 y).empty
  a10 : Rel 2 2 actual.marker b.a10 fun y ↦ (upL k (unitS 0) 0 y).single
  a11 : Rel 2 2 actual.marker b.a11 fun y ↦ (upL k (unitS 1) 0 y).single
  a22 : Rel 2 2 actual.marker b.a22 fun y ↦ (upL k (unitS 2) 0 y).val
  a30 : Rel 2 2 actual.marker b.a30 fun y ↦ (upL k (unitS 0) 0 y).l
  a33 : Rel 2 2 actual.marker b.a33 fun y ↦ (upL k (unitS 3) 0 y).l
  a40 : Rel 2 2 actual.marker b.a40 fun y ↦ (upL k (unitS 0) 0 y).tree
  a43 : Rel 2 2 actual.marker b.a43 fun y ↦ (upL k (unitS 3) 0 y).tree
  a44 : Rel 2 2 actual.marker b.a44 fun y ↦ (upL k (unitS 4) 0 y).tree
  a50 : Rel 2 2 actual.marker b.a50 fun y ↦ (upL k (unitS 0) 0 y).ll
  a51 : Rel 2 2 actual.marker b.a51 fun y ↦ (upL k (unitS 1) 0 y).ll
  a53 : Rel 2 2 actual.marker b.a53 fun y ↦ (upL k (unitS 3) 0 y).ll
  a55 : Rel 2 2 actual.marker b.a55 fun y ↦ (upL k (unitS 5) 0 y).ll
  v2 : Rel 2 2 actual.marker b.v2 fun y ↦ (upL k zeroSix 1 y).val
  v3 : Rel 2 2 actual.marker b.v3 fun y ↦ (upL k zeroSix 1 y).l
  v4 : Rel 2 2 actual.marker b.v4 fun y ↦ (upL k zeroSix 1 y).tree
  v5 : Rel 2 2 actual.marker b.v5 fun y ↦ (upL k zeroSix 1 y).ll
  inv : Rel 2 2 actual.marker b.inv fun y ↦ (divL k y)⁻¹

section Block
variable (P : PackLaws) {z : Kit} {k : Option ℕ} {b : Blk} (Z : KitRel 2 actual.marker z) (B : LineBlk k b)
include P Z B

theorem dot_line {V : V6} {A : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (lift A)) :
    Rel 2 2 actual.marker (z.dot b.top V) fun y ↦ topL k (A y) y := by
  have T := B.top
  have s : 2 ≤ 1000 := by norm_num
  have r := P.add le_rfl (P.add le_rfl (P.add le_rfl (P.add le_rfl (P.mul s le_rfl T.empty h.empty)
    (P.mul s le_rfl T.single h.single)) (P.mul s le_rfl T.val h.val))
      (P.add le_rfl (P.mul s le_rfl T.l h.l) (P.mul s le_rfl T.tree h.tree))) (P.mul s le_rfl T.ll h.ll)
  unfold Kit.dot
  rw [Z.p]
  exact P.congr r (.of_eq (funext fun y ↦ (top_eq (lineBlock k y) y τ (A y)).symm))

theorem up_line {V : V6} {A : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (lift A)) {x : Pk} {X : ℝ → ℝ}
    (hx : Rel 2 2 actual.marker x X) :
    VecRel (Rel 2 2 actual.marker) (z.parent b V x) (lift fun y ↦ upL k (A y) (X y) y) := by
  have M {c d : Pk} {f g : ℝ → ℝ} (hc : Rel 2 2 actual.marker c f) (hd : Rel 2 2 actual.marker d g) :
      Rel 2 2 actual.marker (c.mul (par 2) d) (f*g) := P.mul (by norm_num) le_rfl hc hd
  have S {c d : Pk} {f g : ℝ → ℝ} (hc : Rel 2 2 actual.marker c f) (hd : Rel 2 2 actual.marker d g) :
      Rel 2 2 actual.marker (c.add (par 2) d) (f+g) := P.add le_rfl hc hd
  have r : VecRel (Rel 2 2 actual.marker) (z.parent b V x) (lift fun y ↦
      (⟨(upL k (unitS 0) 0 y).empty*(A y).empty,
        (upL k (unitS 0) 0 y).single*(A y).empty+(upL k (unitS 1) 0 y).single*(A y).single,
        (upL k (unitS 2) 0 y).val*(A y).val+(upL k zeroSix 1 y).val*X y,
        ((upL k (unitS 0) 0 y).l*(A y).empty+(upL k (unitS 3) 0 y).l*(A y).l)+(upL k zeroSix 1 y).l*X y,
        (((upL k (unitS 0) 0 y).tree*(A y).empty+(upL k (unitS 3) 0 y).tree*(A y).l)+
          (upL k (unitS 4) 0 y).tree*(A y).tree)+(upL k zeroSix 1 y).tree*X y,
        ((((upL k (unitS 0) 0 y).ll*(A y).empty+(upL k (unitS 1) 0 y).ll*(A y).single)+
          (upL k (unitS 3) 0 y).ll*(A y).l)+(upL k (unitS 5) 0 y).ll*(A y).ll)+(upL k zeroSix 1 y).ll*X y⟩ :
            Six)) := by
    unfold Kit.parent
    rw [Z.p]
    exact ⟨M B.a00 h.empty,S (M B.a10 h.empty) (M B.a11 h.single),S (M B.a22 h.val) (M B.v2 hx),
      S (S (M B.a30 h.empty) (M B.a33 h.l)) (M B.v3 hx),
      S (S (S (M B.a40 h.empty) (M B.a43 h.l)) (M B.a44 h.tree)) (M B.v4 hx),
      S (S (S (S (M B.a50 h.empty) (M B.a51 h.single)) (M B.a53 h.l)) (M B.a55 h.ll)) (M B.v5 hx)⟩
  exact vec_near P r (.of_eq (funext fun y ↦ (upB_eq (lineBlock k y) τ (lastSix y τ) (A y) (X y)).symm))

/-- The value coordinate, by one multiplication with the inverse of the divisor. -/
theorem val_line {V : V6} {A : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (lift A)) {c : Pk} {v r : ℝ}
    (hc : Rel 1 1 r c fun _ ↦ v) :
    Rel 2 2 actual.marker (valueAt z b.inv (z.dot b.top V) c) fun y ↦ valL k (A y) v y := by
  have e := rest_rel P Z le_rfl (dot_line P Z B h) hc
  have w := P.tight (P.mul Z.small le_rfl (P.tight e) B.inv)
  unfold valueAt
  rw [Pk.strict_eq,Z.p]
  exact P.congr w (.of_eq (funext fun y ↦ (div_eq_mul_inv _ _).symm))

omit P Z in
/-- Both divisors stay nonzero near the marker. -/
theorem near_line : ∀ᶠ y in 𝓝 actual.marker, redDiv τ y ≠ 0 ∧ divL k y ≠ 0 := by
  have i := B.inv.1.continuousAt.eventually_ne (inv_ne_zero (line_divisor k))
  filter_upwards [(redDiv_analytic τ marker_pos).continuousAt.eventually_ne block_red,i] with y a c
  exact ⟨a,fun z ↦ c (by rw [z,inv_zero])⟩

/-- THE PARENT OF A PROMOTED LABEL at the line, from its source, its outer anchor and `t * known`. -/
theorem tail_line {V : V6} {A K : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (lift A)) {c : Pk} {v r : ℝ}
    (hc : Rel 1 1 r c fun _ ↦ v) {o : Option V6} (hk : May 2 2 actual.marker o fun y ↦ (K y).scale τ) :
    VecRel (Rel 2 2 actual.marker) (also z (z.parent b V (valueAt z b.inv (z.dot b.top V) c)) o)
      (lift fun y ↦ tailL k v (A y) (K y) y) := by
  have u := up_line P Z B h (val_line P Z B h hc)
  have q : VecRel (Rel 2 2 actual.marker) (also z (z.parent b V (valueAt z b.inv (z.dot b.top V) c)) o)
      (lift fun y ↦ (upL k (A y) (valL k (A y) v y) y).plus ((K y).scale τ)) := by
    cases o with
    | none => exact vec_near P u (.of_eq (funext fun y ↦ by rw [show (K y).scale τ = zeroSix from hk y,plus_none]))
    | some w =>
      have j := vec_plus P le_rfl u hk
      rw [← Z.p] at j
      exact j
  refine vec_near P q ?_
  filter_upwards [near_line B] with y hy
  exact (tail_split k v (A y) (K y) hy.1 hy.2).symm
end Block

end
end Domino.Motif.Eight.Arith.Pack
