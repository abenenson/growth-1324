module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.SiteFrame
public import Growth1324.Lower.Analytic.Slope.Packed.Cells.LiteralLists

/-! # The columns of the promoted block in strict arithmetic

`colS0` to `colS5` and `valueS` are `col0` to `col5` and `valueOk` of
`Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.BlockCells`, with the same formulas over the strict series. Each one is
sufficient when true for the corresponding interval test under the hypotheses of `columns`. `flatS` is the strict site at the zero of the
undepthed divisor, from a list of strict cells for the value series, and `flat_hom` compares it with the interval site. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest
open Trajectory (actual)
open Checker.Direct.Cuts
open Pack (Pk Blk covers unitN upN col0 col1 col2 col3 col4 col5 valueOk flatZ)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Comparison with a packed literal -/

theorem covers_congr {n m : ℕ} {a b : ℕ → Num} {P : Pk} (h : ∀ k < m, a k = b k) : covers n m a P = covers n m b P := by
  unfold covers
  congr 2
  funext k
  by_cases le : m ≤ k
  · simp only [decide_eq_true le,Bool.true_or]
  rw [h k (Nat.lt_of_not_le le)]

/-- The strict series is evaluated once. -/
def coversS {n : ℕ} (m : ℕ) (x : SSer n) (P : Pk) : Bool :=
  SSer.rec (motive := fun _ ↦ Bool) (fun l ↦ covers n m (fun k ↦ (at' l k).num) P) x

theorem coversS_eq {n m : ℕ} (le : m ≤ n) {a : SSer n} {b : Ser n Num} (r : RS a b) (P : Pk) :
    coversS m a P = covers n m b.co P :=
  covers_congr fun k hk ↦ (r.co k (hk.trans_le le)).symm

/-! ## 2. The inverse of a function with a simple zero -/

theorem at_tail (l : List Cl) (i : ℕ) : at' l.tail i = at' l (i+1) := by cases l <;> rfl
theorem good_drop {l : List Cl} (g : Good l) : Good l.tail := fun c h ↦ g c (List.mem_of_mem_tail h)

/-- The guard of `D` at the order one, and the inverse of `D/(y-s)` against the literal. -/
def invS {n : ℕ} (D : SSer n) (P : Pk) : Bool :=
  SSer.rec (motive := fun _ ↦ Bool) (fun l ↦ serTestS (⟨l.tail⟩ : SSer n) &&
    divL (n-1) [.pos unit unit] l.tail fun q ↦ covers n (n-1) (fun k ↦ (at' q k).num) P) D

theorem invS_true {n : ℕ} (pos : 1 < n) {D : SSer n} {E : Ser n Num} (r : RS D E) {P : Pk} (h : invS D P = true) :
    (safeB (E.co 1) && covers n (n-1) (zeroDiv (⟨[0,1]⟩ : Ser n Num) E).co P) = true := by
  obtain ⟨l⟩ := D
  obtain ⟨g,c⟩ := (Bool.and_eq_true _ _).mp h
  have s : (at' l.tail 0).Safe := (serTestS_iff _).mp g
  have e (i : ℕ) (hi : i+1 < n) : E.co (i+1) = (at' l.tail i).num := by
    rw [at_tail]
    exact r.co (i+1) hi
  have o (i : ℕ) : (⟨[0,1]⟩ : Ser n Num).co (i+1) = (at' [.pos unit unit] i).num := ser_one n i
  obtain ⟨q,e',_,m⟩ := divL_makes (n-1) (as := [.pos unit unit]) (ys := l.tail) (good_cons (le_refl unit) good_nil)
    (good_drop r.good) s (Q := (zeroDiv (⟨[0,1]⟩ : Ser n Num) E).co) fun k hk ↦ by
      refine (quo_rec _ _ n k (by omega)).trans ?_
      rw [o k,e 0 (by omega)]
      congr 2
      refine upTo_congr fun i hi ↦ ?_
      rw [e (k-i) (by omega)]
      rfl
  refine (Bool.and_eq_true _ _).mpr ⟨safeB_iff.mpr ?_,?_⟩
  · rw [e 0 (by omega)]
    exact Cl.safe_num s
  have c : covers n (n-1) (fun k ↦ (at' q k).num) P = true := (e' Bool _).symm.trans c
  rw [← c]
  exact covers_congr m

/-! ## 3. The seven Booleans -/

section Booleans
variable {n : ℕ} (z : Site (SSer n)) (k : Blk)

def colS0 : Bool :=
  coversS n (topOf z none (unitN 0)) k.top.empty && (coversS n (upN z (unitN 0) 0).empty k.a00 &&
    (coversS n (upN z (unitN 0) 0).single k.a10 && (coversS n (upN z (unitN 0) 0).l k.a30 &&
      (coversS n (upN z (unitN 0) 0).tree k.a40 && coversS n (upN z (unitN 0) 0).ll k.a50))))
def colS1 : Bool :=
  coversS n (topOf z none (unitN 1)) k.top.single && (coversS n (upN z (unitN 1) 0).single k.a11 &&
    coversS n (upN z (unitN 1) 0).ll k.a51)
def colS2 : Bool :=
  coversS n (topOf z none (unitN 2)) k.top.val && coversS n (upN z (unitN 2) 0).val k.a22
def colS3 : Bool :=
  coversS n (topOf z none (unitN 3)) k.top.l && (coversS n (upN z (unitN 3) 0).l k.a33 &&
    (coversS n (upN z (unitN 3) 0).tree k.a43 && coversS n (upN z (unitN 3) 0).ll k.a53))
def colS4 : Bool :=
  coversS n (topOf z none (unitN 4)) k.top.tree && coversS n (upN z (unitN 4) 0).tree k.a44
def colS5 : Bool :=
  coversS n (topOf z none (unitN 5)) k.top.ll && coversS n (upN z (unitN 5) 0).ll k.a55
def valueS : Bool :=
  (coversS n (upN z Vec.zero 1).val k.v2 && (coversS n (upN z Vec.zero 1).l k.v3 &&
    (coversS n (upN z Vec.zero 1).tree k.v4 && coversS n (upN z Vec.zero 1).ll k.v5))) &&
      invS ((blockOf z none).divisor z.K z.red) k.inv
end Booleans

section Agree
variable {n : ℕ} {N : Finset Forest} {z : Site (SSer n)} {z' : Site (Ser n Num)}

theorem unit_hom (i : ℕ) : VecRel (RS (n := n)) (unitN i) (unitN i) := by
  have o := (serSound n).one
  have z := (serSound n).zero
  match i with
  | 0 => exact ⟨o,z,z,z,z,z⟩
  | 1 => exact ⟨z,o,z,z,z,z⟩
  | 2 => exact ⟨z,z,o,z,z,z⟩
  | 3 => exact ⟨z,z,z,o,z,z⟩
  | 4 => exact ⟨z,z,z,z,o,z⟩
  | _+5 => exact ⟨z,z,z,z,z,o⟩

variable (pos : 1 < n) (h : SiteRel (rel := RS) N z z') (g : pivotTest serTest z' none = true)
include pos h g

theorem solve_hom {S : Vec (SSer n)} {S' : Vec (Ser n Num)} (hS : VecRel RS S S') {x : SSer n} {x' : Ser n Num}
    (hx : RS x x') : VecRel RS ((blockOf z none).solve z.K S x) ((blockOf z' none).solve z'.K S' x') := by
  have H := serSound n
  have b := H.blockRel h none
  have safe {a : SSer n} {b : Ser n Num} (r : RS a b) (t : serTest b = true) : (at' a.l 0).Safe := by
    refine Cl.num_safe (good_at r.good 0) ?_
    rw [← r.co 0 (by omega)]
    exact safeB_iff.mp t
  simp only [pivotTest,Bool.and_eq_true] at g
  exact Promoted.solveRel H h.K b (safe (Promoted.denRel H h.K b b.R.empty) g.1) (safe (Promoted.valRel H h.K b) g.2.1)
    (safe (Promoted.denRel H h.K b b.R.val) g.2.2) hS hx

theorem top_hom (i : ℕ) : RS (topOf z none (unitN i)) (topOf z' none (unitN i)) :=
  (serSound n).jRel h.red (solve_hom pos h g (unit_hom i) (serSound n).zero)

theorem up_hom {S : Vec (SSer n)} {S' : Vec (Ser n Num)} (hS : VecRel RS S S') {x : SSer n} {x' : Ser n Num}
    (hx : RS x x') : VecRel RS (upN z S x) (upN z' S' x') := by
  have H := serSound n
  have W := solve_hom pos h g hS hx
  exact H.upRel h.K h.t W (H.vcat (H.vrestore h.K.y h.t hx W) (H.lastRel h.K h.plain h.shapes))

theorem div_hom : RS ((blockOf z none).divisor z.K z.red) ((blockOf z' none).divisor z'.K z'.red) :=
  (serSound n).sub h.red.div ((serSound n).jRel h.red (solve_hom pos h g (serSound n).vzero (serSound n).one))

/-- THE COLUMNS AGREE. Each strict Boolean gives the interval one. -/
structure Columns (z : Site (SSer n)) (z' : Site (Ser n Num)) (k : Blk) : Prop where
  c0 : colS0 z k = true → col0 n z' k = true
  c1 : colS1 z k = true → col1 n z' k = true
  c2 : colS2 z k = true → col2 n z' k = true
  c3 : colS3 z k = true → col3 n z' k = true
  c4 : colS4 z k = true → col4 n z' k = true
  c5 : colS5 z k = true → col5 n z' k = true
  v : valueS z k = true → valueOk n z' k = true

theorem columns (k : Blk) : Columns z z' k := by
  have T := top_hom pos h g
  have U (i : ℕ) := up_hom pos h g (unit_hom i) (serSound n).zero
  have V := up_hom pos h g (serSound n).vzero (serSound n).one
  have c {a : SSer n} {b : Ser n Num} (r : RS a b) (P : Pk) : coversS n a P = covers n n b.co P :=
    coversS_eq le_rfl r P
  constructor
  · intro e
    rwa [colS0,c (T 0),c (U 0).empty,c (U 0).single,c (U 0).l,c (U 0).tree,c (U 0).ll] at e
  · intro e
    rwa [colS1,c (T 1),c (U 1).single,c (U 1).ll] at e
  · intro e
    rwa [colS2,c (T 2),c (U 2).val] at e
  · intro e
    rwa [colS3,c (T 3),c (U 3).l,c (U 3).tree,c (U 3).ll] at e
  · intro e
    rwa [colS4,c (T 4),c (U 4).tree] at e
  · intro e
    rwa [colS5,c (T 5),c (U 5).ll] at e
  intro e
  rw [valueS,c V.val,c V.l,c V.tree,c V.ll] at e
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
  exact (Bool.and_eq_true _ _).mpr ⟨a,invS_true pos (div_hom pos h g) b⟩
end Agree

/-! ## 4. The site at the zero of the undepthed divisor -/

/-- The strict site from a list for the value series. The anchors are the interval ones. No column reads them. -/
def flatS (l : List Cl) : Site (SSer 19) :=
  (frameOf conS (varS scaleData.flat.cell)).site conS ⟨l⟩ (exactRows 18 scaleData)

theorem flat_good : GoodNum scaleData.flat.cell := ⟨rfl,by decide⟩

theorem flat_hom (ok : scaleData.check 18 = true) {l : List Cl} (e : RS (⟨l⟩ : SSer 19) (flatJet 18 scaleData)) :
    SiteRel (rel := RS) (level 18) (flatS l) flatZ := by
  simp only [Data.check,Bool.and_eq_true] at ok
  obtain ⟨vr,jr,rt,_,_,ff,_⟩ := ok
  have V : Taylor 19 redAt (rootJet 18 scaleData) (markerValue τ) :=
    jet_sound rootC_sound redAt_mem (value_at rootC_sound redAt_mem (known_low redAt_mem) vr) 18 jr
  simp only [frameOk,Bool.and_eq_true] at ff
  have H := serHom (n := 19) (by norm_num) flat_good
  refine site_hom H (frame_hom H ff.1) e ff.2 (level_needs 18) ?_
  intro k _ c u hu
  cases c with
  | false => exact holds_good (root_sound V rt k u (Nat.lt_succ_of_le (mem_level.mp hu)))
  | true => exact ⟨rfl,le_refl (0 : ℤ)⟩

/-- A strict Boolean at the literal list `L`, evaluated once. -/
def atL (L : List (ℤ × ℤ)) (f : Site (SSer 19) → Blk → Bool) (k : Blk) : Bool := lits L fun l ↦ f (flatS l) k

/-- From the strict Booleans to the interval ones, for the literal value series `L`. -/
theorem flat_columns (ok : scaleData.check 18 = true) {L : List (ℤ × ℤ)} (o : Ord L)
    (e : flatJet 18 scaleData = ⟨litN L⟩) (k : Blk) :
    ∃ z, (∀ f, atL L f k = f z k) ∧ Columns z flatZ k := by
  obtain ⟨l,e',r⟩ := lits_rel 19 o
  rw [← e] at r
  exact ⟨flatS l,fun f ↦ e' Bool _,columns (by norm_num) (flat_hom ok r) (Pack.flat_pivot ok) k⟩

end
end Domino.Motif.Eight.Arith.Strict
