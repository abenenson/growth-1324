module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.PromotedBlock
public import Growth1324.Lower.Analytic.Slope.Packed.Cells.LiteralConstants

/-! # Comparison of the literal promoted block with its interval cells

The block stores parent coordinates for unit inputs, top coefficients and an inverse cofactor. The
interval arithmetic of the same site encloses these parents, and a Boolean compares the literals with the cells. No
label occurs. `blk_rel` turns the seven Booleans into `BlkRel`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The linear forms in the interval arithmetic -/

def unitN {α : Type} [Ops α] : ℕ → Vec α
  | 0 => ⟨1,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩
  | _ => ⟨0,0,0,0,0,1⟩

/-- The parent without its known vector. -/
def upN {α : Type} [Ops α] (z : Site α) (S : Vec α) (x : α) : Vec α :=
  upOf z.K z.t ((blockOf z none).solve z.K S x)
    ((((blockOf z none).solve z.K S x).restore z.K.y z.t x).cat (lastOf z.K z.plain z.shapes))

section Forms
variable {β : Type} [Ops β] {con : Num → β} {var : β} {test : β → Bool} {rel : β → (ℝ → ℝ) → Prop} {safe : β → Prop}
  {s : ℝ} (G : Germ s con var test rel safe)
include G

theorem unit_vec (i : ℕ) : VecRel rel (unitN i : Vec β) (lift fun _ ↦ unitS i) := by
  have o := G.sound.one
  have z := G.sound.zero
  match i with
  | 0 => exact ⟨o,z,z,z,z,z⟩
  | 1 => exact ⟨z,o,z,z,z,z⟩
  | 2 => exact ⟨z,z,o,z,z,z⟩
  | 3 => exact ⟨z,z,z,o,z,z⟩
  | 4 => exact ⟨z,z,z,z,o,z⟩
  | _+5 => exact ⟨z,z,z,z,z,o⟩

theorem upN_rel {N : Finset Forest} {z : Site β} {B : Anchors ℝ} (h : SiteRel (rel := rel) N z (siteF B))
    (g : pivotTest test z none = true) {V : Vec β} {R : ℝ → Six} (hV : VecRel rel V (lift R)) {x : β} {X : ℝ → ℝ}
    (hx : rel x X) : VecRel rel (upN z V x) (lift fun y ↦ upAt (R y) (X y) y) := by
  have W := solve_rel G h g hV hx
  have H := G.sound
  have e := H.upRel h.K h.t W (H.vcat (H.vrestore h.K.y h.t hx W) (H.lastRel h.K h.plain h.shapes))
  exact G.move e (.of_forall fun y ↦ rfl)
end Forms

/-! ## 2. The Booleans -/

section Checks
variable (n : ℕ) (z : Site (Ser n Num)) (k : Blk)

/-- The column of the first coordinate of the source. Each of the seven columns needs one solution of the interval system. -/
def col0 : Bool :=
  covers n n (topOf z none (unitN 0)).co k.top.empty && (covers n n (upN z (unitN 0) 0).empty.co k.a00 &&
    (covers n n (upN z (unitN 0) 0).single.co k.a10 && (covers n n (upN z (unitN 0) 0).l.co k.a30 &&
      (covers n n (upN z (unitN 0) 0).tree.co k.a40 && covers n n (upN z (unitN 0) 0).ll.co k.a50))))

def col1 : Bool :=
  covers n n (topOf z none (unitN 1)).co k.top.single && (covers n n (upN z (unitN 1) 0).single.co k.a11 &&
    covers n n (upN z (unitN 1) 0).ll.co k.a51)

def col2 : Bool :=
  covers n n (topOf z none (unitN 2)).co k.top.val && covers n n (upN z (unitN 2) 0).val.co k.a22

def col3 : Bool :=
  covers n n (topOf z none (unitN 3)).co k.top.l && (covers n n (upN z (unitN 3) 0).l.co k.a33 &&
    (covers n n (upN z (unitN 3) 0).tree.co k.a43 && covers n n (upN z (unitN 3) 0).ll.co k.a53))

def col4 : Bool :=
  covers n n (topOf z none (unitN 4)).co k.top.tree && covers n n (upN z (unitN 4) 0).tree.co k.a44

def col5 : Bool :=
  covers n n (topOf z none (unitN 5)).co k.top.ll && covers n n (upN z (unitN 5) 0).ll.co k.a55

/-- The column of the value, and the inverse of the divisor without its simple zero. Both use the same solution. -/
def valueOk : Bool :=
  (covers n n (upN z Vec.zero 1).val.co k.v2 && (covers n n (upN z Vec.zero 1).l.co k.v3 &&
    (covers n n (upN z Vec.zero 1).tree.co k.v4 && covers n n (upN z Vec.zero 1).ll.co k.v5))) &&
      (safeB (((blockOf z none).divisor z.K z.red).co 1) &&
        covers n (n-1) (zeroDiv (⟨[0,1]⟩ : Ser n Num) ((blockOf z none).divisor z.K z.red)).co k.inv)
end Checks

/-! ## 3. Soundness -/

/-- An analytic function with a simple zero, and the inverse of its cofactor. -/
theorem simple_factor (P : PackLaws) {n : ℕ} {D : Ser n Num} (pos : 1 < n) {s : ℝ} {f : ℝ → ℝ} (zero : f s = 0)
    (hD : Taylor n s D f) (sd : (D.co 1).Safe) {p : Pk}
    (g : covers n (n-1) (zeroDiv (⟨[0,1]⟩ : Ser n Num) D).co p = true) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q s ∧ q s ≠ 0 ∧ (∀ᶠ y in 𝓝 s, f y = (y-s)*q y) ∧ Rel n (n-1) s p fun y ↦ (q y)⁻¹ := by
  have an : AnalyticAt ℝ (dslope f s) s := by
    obtain ⟨p,hp⟩ := hD.1
    exact ⟨_,hp.dslope_fslope⟩
  have e (y : ℝ) : f y = (y-s)*dslope f s y := by
    have := sub_smul_dslope f s y
    rw [zero,sub_zero,smul_eq_mul] at this
    exact this.symm
  have first : tay f s 1 = dslope f s s :=
    (congrArg (fun g ↦ tay g s 1) (funext e)).trans ((tay_factor an 0).trans (tay_zero _ _))
  have nz : dslope f s s ≠ 0 := by
    rw [← first]
    exact Promoted.guard_ne sd (hD.2 1 pos)
  have top : Taylor (n := n) n s (⟨[0,1]⟩ : Ser n Num) (fun y ↦ y-s) := by
    refine ⟨analyticAt_id.sub analyticAt_const,fun i _ ↦ ?_⟩
    rw [tay_line]
    match i with
    | 0 =>
      rw [ite_eq_right (by decide)]
      exact (cellSound 31).zero
    | 1 =>
      rw [ite_eq_left rfl]
      exact (cellSound 31).one
    | i+2 =>
      rw [ite_eq_right (by omega)]
      exact (cellSound 31).zero
  refine ⟨_,an,nz,.of_forall e,P.covers_sound (Nat.sub_le _ _) ?_ g⟩
  refine zeroDiv_sound (Nat.sub_le _ _) (top.weaken (by omega)) (hD.weaken (by omega)) zero (an.inv nz) ?_ sd
  filter_upwards [an.continuousAt.eventually_ne nz] with y hy
  rw [Pi.mul_apply,e y]
  exact (mul_inv_cancel_right₀ hy _).symm

/-- Given `PackLaws` and a certified site with `1 < n`, a passing pivot test and a divisor zero, the seven column checks give `BlkRel`. -/
theorem blk_rel (P : PackLaws) {n : ℕ} (pos : 1 < n) {s : ℝ} {a : Num} (ha : Holds a s) {N : Finset Forest}
    {z : Site (Ser n Num)} {B : Anchors ℝ} (h : SiteRel (rel := Taylor (n := n) n s) N z (siteF B))
    (g : pivotTest serTest z none = true) (zero : siteDiv none τ s = 0) {k : Blk} (g₀ : col0 n z k = true)
    (g₁ : col1 n z k = true) (g₂ : col2 n z k = true) (g₃ : col3 n z k = true) (g₄ : col4 n z k = true)
    (g₅ : col5 n z k = true) (gv : valueOk n z k = true) :
    BlkRel n s k := by
  have G := serGerm (n := n) le_rfl (Nat.lt_trans Nat.zero_lt_one pos) ha
  have U (i : ℕ) := upN_rel G h g (unit_vec G i) (x := 0) (X := fun _ ↦ 0) G.sound.zero
  have V := upN_rel G h g (V := Vec.zero) (R := fun _ ↦ zeroSix) G.sound.vzero (x := 1) (X := fun _ ↦ 1) G.sound.one
  have T (i : ℕ) := top_rel G h g (unit_vec G i)
  have c {b : Ser n Num} {p : Pk} {f : ℝ → ℝ} (r : Taylor n s b f) (e : covers n n b.co p = true) : Rel n n s p f :=
    P.covers_sound le_rfl r e
  simp only [col0,Bool.and_eq_true] at g₀
  simp only [col1,Bool.and_eq_true] at g₁
  simp only [col2,Bool.and_eq_true] at g₂
  simp only [col3,Bool.and_eq_true] at g₃
  simp only [col4,Bool.and_eq_true] at g₄
  simp only [col5,Bool.and_eq_true] at g₅
  simp only [valueOk,Bool.and_eq_true] at gv
  obtain ⟨t₀,a₀,a₁,a₃,a₄,a₅⟩ := g₀
  obtain ⟨t₁,b₁,b₅⟩ := g₁
  obtain ⟨t₂,c₂⟩ := g₂
  obtain ⟨t₃,d₃,d₄,d₅⟩ := g₃
  obtain ⟨t₄,e₄⟩ := g₄
  obtain ⟨t₅,f₅⟩ := g₅
  obtain ⟨⟨v₀,v₁,v₂,v₃⟩,z₀,z₁⟩ := gv
  exact {
    top := ⟨c (T 0) t₀,c (T 1) t₁,c (T 2) t₂,c (T 3) t₃,c (T 4) t₄,c (T 5) t₅⟩
    a00 := c (U 0).empty a₀
    a10 := c (U 0).single a₁
    a11 := c (U 1).single b₁
    a22 := c (U 2).val c₂
    a30 := c (U 0).l a₃
    a33 := c (U 3).l d₃
    a40 := c (U 0).tree a₄
    a43 := c (U 3).tree d₄
    a44 := c (U 4).tree e₄
    a50 := c (U 0).ll a₅
    a51 := c (U 1).ll b₅
    a53 := c (U 3).ll d₅
    a55 := c (U 5).ll f₅
    v2 := c V.val v₀
    v3 := c V.l v₁
    v4 := c V.tree v₂
    v5 := c V.ll v₃
    inv := simple_factor P pos zero (div_rel G h g) (safeB_iff.mp z₀) z₁ }

/-! ## 4. The interval site at the zero of the undepthed divisor -/

def flatZ : Site (Ser 19 Num) := flatZero 18 scaleData

/-- The marker value at every zero in the stored cell. -/
theorem flat_value (ok : scaleData.check 18 = true) {s : ℝ} (hs : s ∈ Ioo 0 actual.marker)
    (ha : Holds scaleData.flat.cell s) : Holds (hull scaleData.flat.mid) (markerValue τ s) := by
  simp only [Data.check,Crossing.check,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,⟨_,_,_,_,_,vc⟩,_⟩ := ok
  exact value_at ha hs (known_low hs) vc

/-- The site of `Growth1324.Lower.Analytic.Labels.Values.ValuesAtZero`, as in the proof of `cell_sound`. -/
theorem flat_site (ok : scaleData.check 18 = true) {s : ℝ} (hs : s ∈ Ioo 0 actual.marker)
    (ha : Holds scaleData.flat.cell s) :
    SiteRel (rel := Taylor (n := 19) 19 s) (level 18) flatZ (siteF exactReal) := by
  have hw := flat_value ok hs ha
  simp only [Data.check,Bool.and_eq_true] at ok
  obtain ⟨vr,jr,rt,_,jf,ff,_⟩ := ok
  have V : Taylor 19 redAt (rootJet 18 scaleData) (markerValue τ) :=
    jet_sound rootC_sound redAt_mem (value_at rootC_sound redAt_mem (known_low redAt_mem) vr) 18 jr
  have J : Taylor 19 s (flatJet 18 scaleData) (markerValue τ) := jet_sound ha hs hw 18 jf
  simp only [frameOk,Bool.and_eq_true] at ff
  have G := serGerm (n := 19) le_rfl (by norm_num) ha
  refine site_rel G (frame_rel G hs ff.1) J ff.2 hs (level_needs 18) ?_
  intro k _ c u hu
  cases c with
  | false => exact root_sound V rt k u (Nat.lt_succ_of_le (mem_level.mp hu))
  | true => exact (cellSound 31).zero

theorem flat_pivot (ok : scaleData.check 18 = true) : pivotTest serTest flatZ none = true := by
  simp only [Data.check,zeroTest,Bool.and_eq_true] at ok
  exact ok.2.2.2.2.2.2.1.1

end
end Domino.Motif.Eight.Arith.Pack
