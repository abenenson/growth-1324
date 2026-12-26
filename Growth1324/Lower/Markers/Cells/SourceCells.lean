module

public import Growth1324.Lower.Markers.States.RationalGains
public import Growth1324.Lower.Analytic.Slope.Test.IntegerTest
public import Growth1324.Lower.Analytic.Slope.Test.RateBinding
public import Growth1324.Lower.Analytic.Turn.Divisors.LocalTurnBox
public import Growth1324.Lower.Analytic.Endpoint.SiteDerivatives

/-! # Four visible source cells at three slices, and one tightened cell

To place the upper slices, the fact `487/1000 < actual.marker`
about the exact station marker is
needed. -/
@[expose] public section

/-! ## 1. Cells -/

namespace Domino.Motif.Eight.Spatial
open Set
noncomputable section

variable {q : ℕ} {a b c L R : Compact.Cell q} {r x y z : ℝ}

/-- Rational ends of a cell. -/
theorem Bound.interval (h : Bound c r) :
    r ∈ Icc ((c.lo:ℝ)/((Compact.scale q : ℤ):ℝ)) ((c.hi:ℝ)/((Compact.scale q : ℤ):ℝ)) :=
  ⟨(div_le_iff₀ (Compact.Cell.pos q)).mpr h.mem.1,
    (le_div_iff₀ (Compact.Cell.pos q)).mpr h.mem.2⟩

def spanCell (a b : Compact.Cell q) : Compact.Cell q := ⟨a.lo,b.hi,a.ok && b.ok⟩

/-- Lower end from one cell, upper end from another. The order of the arguments matters. -/
theorem Bound.span (h : Bound a x) (k : Bound b y) (m : r ∈ Icc x y) :
    Bound (spanCell a b) r := by
  have s := (Compact.Cell.pos q).le
  refine ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,?_⟩
  exact ⟨h.mem.1.trans (mul_le_mul_of_nonneg_right m.1 s),
    (mul_le_mul_of_nonneg_right m.2 s).trans k.mem.2⟩

def floorCell (c : Compact.Cell q) : Compact.Cell q := ⟨c.lo,c.lo,c.ok⟩
def ceilCell (c : Compact.Cell q) : Compact.Cell q := ⟨c.hi,c.hi,c.ok⟩

theorem Bound.atFloor (h : Bound c r) :
    Bound (floorCell c) ((c.lo:ℝ)/((Compact.scale q : ℤ):ℝ)) := by
  have e : (c.lo:ℝ)/((Compact.scale q : ℤ):ℝ)*((Compact.scale q : ℤ):ℝ) = c.lo :=
    div_mul_cancel₀ _ (Compact.Cell.pos q).ne'
  exact ⟨h.ok,⟨e.ge,e.le⟩⟩

theorem Bound.atCeil (h : Bound c r) :
    Bound (ceilCell c) ((c.hi:ℝ)/((Compact.scale q : ℤ):ℝ)) := by
  have e : (c.hi:ℝ)/((Compact.scale q : ℤ):ℝ)*((Compact.scale q : ℤ):ℝ) = c.hi :=
    div_mul_cancel₀ _ (Compact.Cell.pos q).ne'
  exact ⟨h.ok,⟨e.ge,e.le⟩⟩

/-- Restate a 12-digit cell at 12+q digits. The width does not improve. -/
def fineCell (q : ℕ) (c : Compact.Cell 12) : Compact.Cell (12+q) :=
  ⟨c.lo*Compact.scale q,c.hi*Compact.scale q,c.ok⟩

theorem Bound.toFine {c : Compact.Cell 12} (h : Bound c r) (q : ℕ) :
    Bound (fineCell q c) r := by
  refine ⟨h.ok,?_⟩
  have u := mul_le_mul_of_nonneg_right h.mem.1 (Compact.Cell.pos q).le
  have v := mul_le_mul_of_nonneg_right h.mem.2 (Compact.Cell.pos q).le
  simp only [Compact.Cell.Holds,fineCell,Compact.scale,pow_add,Int.cast_mul,← mul_assoc]
  exact ⟨u,v⟩

theorem fine_pos {c : Compact.Cell 12} (h : 0 < c.lo) (q : ℕ) : 0 < (fineCell q c).lo :=
  mul_pos h (by unfold Compact.scale; positivity)

/-! Integer division by a positive number, rounded outward. -/

def cellFloor (n e : ℤ) : ℤ := n/e
def cellCeil (n e : ℤ) : ℤ := -((-n)/e)

theorem cellFloor_spec {n e : ℤ} (he : 0 < e) : (e:ℝ)*((cellFloor n e : ℤ):ℝ) ≤ (n:ℝ) := by
  have h : n/e*e ≤ n := Int.ediv_mul_le n he.ne'
  have k : e*cellFloor n e ≤ n := by
    unfold cellFloor
    linarith only [h]
  exact_mod_cast k

theorem cellCeil_spec {n e : ℤ} (he : 0 < e) : (n:ℝ) ≤ (e:ℝ)*((cellCeil n e : ℤ):ℝ) := by
  have h : -n/e*e ≤ -n := Int.ediv_mul_le (-n) he.ne'
  have k : n ≤ e*cellCeil n e := by
    unfold cellCeil
    linarith only [h]
  exact_mod_cast k

/-- Lower the upper end of `a` by a linear bound `e*x ≤ c*y+d*z`. -/
def capCell (c d e : ℤ) (a L R : Compact.Cell q) : Compact.Cell q :=
  ⟨a.lo,min a.hi (cellCeil (c*L.hi+d*R.hi) e),a.ok && (L.ok && R.ok)⟩

/-- Raise the lower end of `a` by a linear bound `c*y ≤ e*x`. -/
def liftCell (c e : ℤ) (a L : Compact.Cell q) : Compact.Cell q :=
  ⟨max a.lo (cellFloor (c*L.lo) e),a.hi,a.ok && L.ok⟩

theorem Bound.cap {c d e : ℤ} (he : 0 < e) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Bound a x) (k : Bound L y) (j : Bound R z)
    (i : (e:ℝ)*x ≤ (c:ℝ)*y+(d:ℝ)*z) : Bound (capCell c d e a L R) x := by
  have s := (Compact.Cell.pos q).le
  have e' : (0:ℝ) < (e:ℝ) := by exact_mod_cast he
  have c' : (0:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
  have d' : (0:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,Bool.and_eq_true_iff.mpr ⟨k.ok,j.ok⟩⟩,?_⟩
  refine ⟨h.mem.1,?_⟩
  change x*((Compact.scale q : ℤ):ℝ) ≤
    ((min a.hi (cellCeil (c*L.hi+d*R.hi) e) : ℤ):ℝ)
  rw [Int.cast_min]
  refine le_min h.mem.2 (le_of_mul_le_mul_left ?_ e')
  have u := mul_le_mul_of_nonneg_right i s
  have v := mul_le_mul_of_nonneg_left k.mem.2 c'
  have w := mul_le_mul_of_nonneg_left j.mem.2 d'
  have g := cellCeil_spec (n := c*L.hi+d*R.hi) he
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul] at g
  linarith only [u,v,w,g]

theorem Bound.lift {c e : ℤ} (he : 0 < e) (hc : 0 ≤ c)
    (h : Bound a x) (k : Bound L y) (i : (c:ℝ)*y ≤ (e:ℝ)*x) :
    Bound (liftCell c e a L) x := by
  have s := (Compact.Cell.pos q).le
  have e' : (0:ℝ) < (e:ℝ) := by exact_mod_cast he
  have c' : (0:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
  refine ⟨Bool.and_eq_true_iff.mpr ⟨h.ok,k.ok⟩,?_⟩
  refine ⟨?_,h.mem.2⟩
  change ((max a.lo (cellFloor (c*L.lo) e) : ℤ):ℝ) ≤ x*((Compact.scale q : ℤ):ℝ)
  rw [Int.cast_max]
  refine max_le h.mem.1 (le_of_mul_le_mul_left ?_ e')
  have u := mul_le_mul_of_nonneg_right i s
  have v := mul_le_mul_of_nonneg_left k.mem.1 c'
  have g := cellFloor_spec (n := c*L.lo) he
  rw [Int.cast_mul] at g
  linarith only [u,v,g]

theorem cap_hi (c d e : ℤ) (a L R : Compact.Cell q) : (capCell c d e a L R).hi ≤ a.hi :=
  min_le_left _ _
theorem lift_lo (c e : ℤ) (a L : Compact.Cell q) : a.lo ≤ (liftCell c e a L).lo :=
  le_max_left _ _

end
end Domino.Motif.Eight.Spatial

/-! ## 2. Visible coordinates of the weighted source -/

namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

/-- `val`, `l`, `tree`, `ll`: exactly the slots in `visible`. -/
def seen (A : Six) : Fin 4 → ℝ := ![A.val,A.l,A.tree,A.ll]

def cornerSix (x : Fin 4 → ℝ) : Six := ⟨0,0,x 0,x 1,x 2,x 3⟩

theorem seen_corner (x : Fin 4 → ℝ) : seen (cornerSix x) = x := by
  funext i
  fin_cases i <;> rfl

theorem seenLE_of {A B : Six} (h : ∀ i, seen A i ≤ seen B i) : SeenLE A B :=
  ⟨h 0,h 1,h 2,h 3⟩

def seenMap : Packed →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun P := seen (unpack P)
  map_add' P Q := by
    funext i
    fin_cases i <;> rfl
  map_smul' r P := by
    funext i
    fin_cases i <;> rfl

def seenAt (i : Fin 4) : Packed →ₗ[ℝ] ℝ :=
  (LinearMap.proj i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp seenMap

/-- The `empty` and `single` slots of the left factor drop out. Those on the right do not. -/
theorem seen_cat (A B : Six) : seen (A.cat B) =
    ![A.val*B.val,A.l*B.empty+A.val*B.l,A.tree*B.empty+A.val*B.tree,
      A.ll*B.empty+A.l*B.single+A.val*B.ll] := rfl

theorem seen_combo (A B C : Six) (t : ℝ) (i : Fin 4) :
    seen ((A.plus (B.scale t)).plus (zeroSix.cat C)) i = seen A i + t*seen B i := by
  fin_cases i <;> simp [seen,Six.plus,Six.scale,Six.cat,zeroSix]

theorem seen_start (t : ℝ) (A : Six) (i : Fin 4) :
    seen (Six.withStart 0 t A) i = t*seen A i := by
  fin_cases i <;> simp [seen,Six.withStart]

/-- One listed row, reduced to exact states. The base case `nil` is not a listed row. -/
theorem seen_slice (s t : ℝ) (d : ℕ) {a : Forest} (ha : a ≠ nil) (i : Fin 4) :
    seen (sliceB s t d a) i = seen (stateW (some d) false a s t) i +
      t*∑ x ∈ (splits a).toFinset, seen (inside (some d) s t x) i := by
  cases a with
  | nil => exact (ha rfl).elim
  | node c a =>
    have e : ∑ x ∈ (splits (node c a)).toFinset, seen (inside (some d) s t x) i =
        seen (sumSix (splits (node c a)).toFinset (inside (some d) s t)) i :=
      (map_sum (seenAt i) (fun x ↦ pack (inside (some d) s t x))
        (splits (node c a)).toFinset).symm
    rw [e]
    exact seen_combo (stateW (some d) false (node c a) s t)
      (sumSix (splits (node c a)).toFinset (inside (some d) s t))
      ((knownVector (some d) a c s t).scale t) t i

section menu
variable {m : Menu} (f : Frozen m)

theorem seen_sum (s t : ℝ) (i : Fin 4) :
    seen (weightedB₁ f s t) i = tollSum f (fun d a ↦ seen (sliceB s t d a) i) :=
  toll_map f (seenAt i) (fun d a ↦ pack (sliceB s t d a))

/-- Pair each nonempty menu label with each depth from 0 through 4. -/
def seenRows (m : Menu) : Finset (ℕ × Forest) := Finset.range 5 ×ˢ m.labels.erase nil

theorem seen_rows (s t : ℝ) (i : Fin 4) :
    seen (weightedB₁ f s t) i =
      ∑ j ∈ seenRows m, (f.rates j.1).toll j.2 * seen (sliceB s t j.1 j.2) i := by
  rw [seen_sum,seenRows,Finset.sum_product]
  rfl

end menu

end
end Domino.Motif.Eight

/-! ## 3. Kernel cells at a free marker, on the 12-digit grid -/

namespace Domino.Motif.Eight.BlockDiv
open Station Spatial WideTime
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-! These repeat `dtCell`, `pairCell`, `lastCell`, `csCell` with the marker cell free. -/
def dtAt (c : Grid) : Grid :=
  tBox.v*(iW.v*(Compact.Cell.one+c)+c*hW.v*cB.v/xW.v)
def dllAt (c : Grid) : Grid :=
  tBox.v*(oW.v*(Compact.Cell.one+c)+c*bW.v*dB.v/xW.v)
def dlAt (c : Grid) : Grid :=
  tBox.v*(aW.v+c*mB.v)+tBox.v*(yB.v*dtAt c+dllAt c)
def csAt (c : Grid) : Grid := xW.v*tBox.v*(Compact.Cell.one+Compact.Cell.one/c)

/-- Marker-free kernel responses, both from the certified `Qrow`. -/
def seeE : Grid := tBox.v*Qrow.empty
def seeJ : Grid := tBox.v*Qrow.single
def seeDen : Grid := Compact.Cell.one-seeE

def seeTreeAt (c : Grid) : Grid := dtAt c/seeDen
def seeTwoAt (c : Grid) : Grid := dllAt c/seeDen
def seeLAt (c : Grid) : Grid :=
  (dlAt c+(tBox.v*seeE*(yB.v*dtAt c+dllAt c)+seeJ*dllAt c)/seeDen)/seeDen

theorem seeDen_pos : 0 < seeDen.lo := by
  decide +kernel

/-- Cells for the coefficients that the bridge calls `lastCoeff`, `treeCoeff`, `pairCoeff`. -/
structure SeenKernel (c : Grid) (s t : ℝ) : Prop where
  cs : Bound (csAt c) (chosen.cs s t)
  l : Bound (seeLAt c) (lastCoeff s t)
  tr : Bound (seeTreeAt c) (treeCoeff s t)
  ll : Bound (seeTwoAt c) (pairCoeff s t)

theorem seenKernel {x : Point} (h : x ∈ wide) {c : Grid} {s : ℝ} (hs : Bound c s)
    (pos : 0 < c.lo) (e : (siteQ x.2.1 s).empty = x.2.1*(fullQ x).empty)
    (j : (siteQ x.2.1 s).single = x.2.1*(fullQ x).single) : SeenKernel c s x.2.1 := by
  have t : Bound tBox.v x.2.1 := (coords h).2.1.val
  have X : Bound xW.v chosen.x := (xC (x := x)).val
  have y : Bound yB.v chosen.y := (yC (x := x)).val
  have Q := full h
  have qe : Bound seeE (siteQ x.2.1 s).empty := by
    rw [e]
    exact t.mul Q.empty
  have qj : Bound seeJ (siteQ x.2.1 s).single := by
    rw [j]
    exact t.mul Q.single
  have dt : Bound (dtAt c) (chosen.dt s x.2.1) :=
    t.mul (((iC (x := x)).val.mul (oneBound.add hs)).add
      (((hs.mul (hC (x := x)).val).mul (cC (x := x)).val).div X xPos))
  have dp : Bound (dllAt c) (chosen.dll s x.2.1) :=
    t.mul (((oC (x := x)).val.mul (oneBound.add hs)).add
      (((hs.mul (bC (x := x)).val).mul (dC (x := x)).val).div X xPos))
  have dl : Bound (dlAt c) (chosen.dl s x.2.1) :=
    (t.mul ((aC (x := x)).val.add (hs.mul (mC (x := x)).val))).add
      (t.mul ((y.mul dt).add dp))
  have cs : Bound (csAt c) (chosen.cs s x.2.1) :=
    (X.mul t).mul (oneBound.add (oneBound.div hs pos))
  have den : Bound seeDen (readDen s x.2.1) := oneBound.sub qe
  have n := (((t.mul qe).mul ((y.mul dt).add dp)).add (qj.mul dp)).div den seeDen_pos
  refine ⟨cs,?_,dt.div den seeDen_pos,dp.div den seeDen_pos⟩
  rw [lastCoeff_nested]
  exact (dl.add n).div den seeDen_pos

/-- Exact rational marker cells: `19/100`, `7/20`, `487/1000`. -/
def lowCell : Grid := ⟨190000000000,190000000000,true⟩
def nearCell : Grid := ⟨350000000000,350000000000,true⟩
def farCell : Grid := ⟨487000000000,487000000000,true⟩

theorem lowCell_pos : 0 < lowCell.lo := by
  decide +kernel
theorem nearCell_pos : 0 < nearCell.lo := by
  decide +kernel
theorem farCell_pos : 0 < farCell.lo := by
  decide +kernel

theorem lowCell_bound : Bound lowCell (19/100) := by
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,lowCell,Compact.scale]
theorem nearCell_bound : Bound nearCell (7/20) := by
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,nearCell,Compact.scale]
theorem farCell_bound : Bound farCell (487/1000) := by
  refine ⟨rfl,?_⟩
  norm_num [Compact.Cell.Holds,farCell,Compact.scale]

theorem csLow : 0 < (csAt lowCell).lo := by
  decide +kernel
theorem csNear : 0 < (csAt nearCell).lo := by
  decide +kernel
theorem csFar : 0 < (csAt farCell).lo := by
  decide +kernel

end Domino.Motif.Eight.BlockDiv

/-! ## 4. Finite and paged sums of cells -/

namespace Domino.Motif.Eight.Trajectory
open Spatial
noncomputable section

/-- A finite cover by disjoint pages. Both fields are needed for an exact sum. -/
structure Pages {α ι : Type} [DecidableEq α] (rows : Finset α) (I : Finset ι)
    (P : ι → Finset α) : Prop where
  cover : rows = I.biUnion P
  apart : (I : Set ι).PairwiseDisjoint P

/-- The unpaged finite menu is the case of one page. -/
theorem onePage {α : Type} [DecidableEq α] (rows : Finset α) :
    Pages rows ({()} : Finset Unit) (fun _ ↦ rows) := by
  refine ⟨?_,fun _ _ _ _ n ↦ (n rfl).elim⟩
  ext j
  simp

variable {q : ℕ} {α ι : Type}

def pageCell (I : Finset ι) (P : ι → Finset α) (v : α → Compact.Cell q) : Compact.Cell q :=
  collect I fun k ↦ collect (P k) v

theorem pageBound [DecidableEq α] {rows : Finset α} {I : Finset ι} {P : ι → Finset α}
    (c : Pages rows I P) {v : α → Compact.Cell q} {x : α → ℝ}
    (h : ∀ k ∈ I, ∀ j ∈ P k, Bound (v j) (x j)) :
    Bound (pageCell I P v) (∑ j ∈ rows, x j) := by
  rw [c.cover,Finset.sum_biUnion c.apart]
  exact collectBound fun k hk ↦ collectBound fun j hj ↦ h k hk j hj

/-- All six slots. Only the right factor of `inside` needs them. -/
structure SixCell (q : ℕ) where
  empty : Compact.Cell q
  single : Compact.Cell q
  val : Compact.Cell q
  l : Compact.Cell q
  tree : Compact.Cell q
  ll : Compact.Cell q

structure SixBound (a : SixCell q) (A : Six) : Prop where
  empty : Bound a.empty A.empty
  single : Bound a.single A.single
  val : Bound a.val A.val
  l : Bound a.l A.l
  tree : Bound a.tree A.tree
  ll : Bound a.ll A.ll

def seenCat (a : Fin 4 → Compact.Cell q) (b : SixCell q) : Fin 4 → Compact.Cell q :=
  ![a 0*b.val,a 1*b.empty+a 0*b.l,a 2*b.empty+a 0*b.tree,
    a 3*b.empty+a 1*b.single+a 0*b.ll]

theorem seenCatBound {a : Fin 4 → Compact.Cell q} {b : SixCell q} {A B : Six}
    (ha : ∀ i, Bound (a i) (seen A i)) (hb : SixBound b B) (i : Fin 4) :
    Bound (seenCat a b i) (seen (A.cat B) i) := by
  have v : Bound (a 0) A.val := ha 0
  have l : Bound (a 1) A.l := ha 1
  have r : Bound (a 2) A.tree := ha 2
  have z : Bound (a 3) A.ll := ha 3
  fin_cases i
  · exact v.mul hb.val
  · exact (l.mul hb.empty).add (v.mul hb.l)
  · exact (r.mul hb.empty).add (v.mul hb.tree)
  · exact ((z.mul hb.empty).add (l.mul hb.single)).add (v.mul hb.ll)

/-- Visible source cells of one row from cells of its exact states. -/
def sliceCell (τ : Compact.Cell q) (W : Fin 4 → Compact.Cell q)
    (A : Forest × Forest → Fin 4 → Compact.Cell q) (K : Forest × Forest → SixCell q)
    (a : Forest) (i : Fin 4) : Compact.Cell q :=
  W i + τ*collect (splits a).toFinset (fun x ↦ seenCat (A x) (K x) i)

theorem sliceBound {s t : ℝ} {d : ℕ} {a : Forest} (ha : a ≠ .nil) {τ : Compact.Cell q}
    (ht : Bound τ t) {W : Fin 4 → Compact.Cell q}
    (hW : ∀ i, Bound (W i) (seen (stateW (some d) false a s t) i))
    {A : Forest × Forest → Fin 4 → Compact.Cell q}
    (hA : ∀ x ∈ (splits a).toFinset, ∀ i,
      Bound (A x i) (seen (stateA (some d) false x.2 s t) i))
    {K : Forest × Forest → SixCell q}
    (hK : ∀ x ∈ (splits a).toFinset, SixBound (K x) (stateK none true x.1 s t)) (i : Fin 4) :
    Bound (sliceCell τ W A K a i) (seen (sliceB s t d a) i) := by
  rw [seen_slice s t d ha i]
  exact (hW i).add (ht.mul (collectBound fun x hx ↦ seenCatBound (hA x hx) (hK x hx) i))

/-! ## 5. Rows, tolls and the read of a visible vector -/

section rows
variable {m : Menu} (f : Frozen m)

theorem listed_of {j : ℕ × Forest} (h : j ∈ seenRows m) : Listed f j.1 j.2 :=
  ⟨(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2⟩

/-- The toll alone, from the same price record that the signed ledger uses. -/
theorem tollBound {Q : Prices8 q} {d : ℕ} {a : Forest} (l : Listed f d a)
    (h : PricesFit f Q d a) : Bound Q.toll ((f.rates d).toll a) := by
  have k : a ∈ m.labels := (Finset.mem_erase.mp l.2).2
  simp only [Rates.toll,Frozen.rates,m.exact_label k,m.exact_label (m.closed a k)]
  exact h.toll

theorem tickToll {t : Ticks} (hf : Binds f t) {j : ℕ × Forest} (h : j ∈ seenRows m)
    (g : rowGuard t j.1 j.2 = true) :
    Bound (fromTicks t j.1 j.2).toll ((f.rates j.1).toll j.2) :=
  tollBound f (listed_of f h) (priceFromTicks hf (listed_of f h) g)

def seenCell (I : Finset ι) (P : ι → Finset (ℕ × Forest))
    (toll : ℕ × Forest → Compact.Cell q) (src : ℕ × Forest → Fin 4 → Compact.Cell q)
    (i : Fin 4) : Compact.Cell q :=
  pageCell I P fun j ↦ toll j*src j i

/-- Finite or paged menu bounds give the four visible coordinates at one slice. -/
theorem seenBound {I : Finset ι} {P : ι → Finset (ℕ × Forest)}
    (c : Pages (seenRows m) I P) {toll : ℕ × Forest → Compact.Cell q}
    {src : ℕ × Forest → Fin 4 → Compact.Cell q} {s t : ℝ}
    (ht : ∀ k ∈ I, ∀ j ∈ P k, Bound (toll j) ((f.rates j.1).toll j.2))
    (hv : ∀ k ∈ I, ∀ j ∈ P k, ∀ i, Bound (src j i) (seen (sliceB s t j.1 j.2) i))
    (i : Fin 4) : Bound (seenCell I P toll src i) (seen (weightedB₁ f s t) i) := by
  rw [seen_rows f s t i]
  exact pageBound c fun k hk j hj ↦ (ht k hk j hj).mul (hv k hk j hj i)

end rows

def lowSix (v : Fin 4 → Compact.Cell q) : Six :=
  cornerSix fun i ↦ ((v i).lo:ℝ)/((Compact.scale q : ℤ):ℝ)
def highSix (v : Fin 4 → Compact.Cell q) : Six :=
  cornerSix fun i ↦ ((v i).hi:ℝ)/((Compact.scale q : ℤ):ℝ)

theorem seenLow {v : Fin 4 → Compact.Cell q} {B : Six} (h : ∀ i, Bound (v i) (seen B i)) :
    SeenLE (lowSix v) B :=
  seenLE_of fun i ↦ by
    rw [lowSix,seen_corner]
    exact (h i).interval.1

theorem seenHigh {v : Fin 4 → Compact.Cell q} {B : Six} (h : ∀ i, Bound (v i) (seen B i)) :
    SeenLE B (highSix v) :=
  seenLE_of fun i ↦ by
    rw [highSix,seen_corner]
    exact (h i).interval.2

theorem lowBound {v : Fin 4 → Compact.Cell q} {B : Six} (h : ∀ i, Bound (v i) (seen B i))
    (i : Fin 4) : Bound (floorCell (v i)) (seen (lowSix v) i) := by
  rw [lowSix,seen_corner]
  exact (h i).atFloor

theorem highBound {v : Fin 4 → Compact.Cell q} {B : Six} (h : ∀ i, Bound (v i) (seen B i))
    (i : Fin 4) : Bound (ceilCell (v i)) (seen (highSix v) i) := by
  rw [highSix,seen_corner]
  exact (h i).atCeil

/-- `readBeta` on cells, in the order of `visible` divided by `cs`. -/
def readCell (c : BlockDiv.Grid) (v : Fin 4 → Compact.Cell (12+q)) : Compact.Cell (12+q) :=
  (v 0+fineCell q (BlockDiv.seeLAt c)*v 1+fineCell q (BlockDiv.seeTreeAt c)*v 2+
    fineCell q (BlockDiv.seeTwoAt c)*v 3)/fineCell q (BlockDiv.csAt c)

theorem readBound {c : BlockDiv.Grid} {s t : ℝ} (k : BlockDiv.SeenKernel c s t)
    (cp : 0 < (BlockDiv.csAt c).lo) {v : Fin 4 → Compact.Cell (12+q)} {B : Six}
    (h : ∀ i, Bound (v i) (seen B i)) : Bound (readCell c v) (readBeta s t B) := by
  have h₀ : Bound (v 0) B.val := h 0
  have h₁ : Bound (v 1) B.l := h 1
  have h₂ : Bound (v 2) B.tree := h 2
  have h₃ : Bound (v 3) B.ll := h 3
  rw [readBeta_formula]
  unfold visible
  exact (((h₀.add ((k.l.toFine q).mul h₁)).add ((k.tr.toFine q).mul h₂)).add
    ((k.ll.toFine q).mul h₃)).div (k.cs.toFine q) (fine_pos cp q)

end
end Domino.Motif.Eight.Trajectory

/-! ## 6. The three slices at the actual turn -/

namespace Domino.Motif.Eight.Trajectory
open Station Spatial Set
noncomputable section

/-- A cell on the 42-digit grid enclosing the actual turn size. -/
def sizeCell : Compact.Cell 42 :=
  ⟨177079160328087554279719614276795907429311,
   177079160328087554279719614276795927429311,true⟩

theorem sizeBound : Bound sizeCell actual.point.2.1 := by
  have h := actual.cert.widePoint
  have a : tlo ≤ actual.point.2.1 := h.1.2.1
  have b : actual.point.2.1 ≤ thi := h.2.2.1
  have e : ((Compact.scale 42 : ℤ):ℝ) = 10^42 := by norm_num [Compact.scale]
  norm_num [tlo,Station.center] at a
  norm_num [thi,Station.center] at b
  refine ⟨rfl,?_⟩
  change ((177079160328087554279719614276795907429311:ℤ):ℝ) ≤
      actual.point.2.1*((Compact.scale 42 : ℤ):ℝ) ∧
    actual.point.2.1*((Compact.scale 42 : ℤ):ℝ) ≤
      ((177079160328087554279719614276795927429311:ℤ):ℝ)
  rw [e]
  push_cast
  constructor <;> linarith only [a,b]

/-- The exact blue state of a listed row at a slice, one step down in the forest. With
`sliceBound` this leaves only suffix states and the six slots of child factors. -/
theorem exactBound {q : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) {d : ℕ} {a c : Forest}
    {τ : Compact.Cell q} (ht : Bound τ actual.point.2.1) {A : Fin 4 → Compact.Cell q}
    (hA : ∀ i, Bound (A i) (seen (stateA (some d) false a s actual.point.2.1) i))
    {K : SixCell q} (hK : SixBound K (stateK none false c s actual.point.2.1)) (i : Fin 4) :
    Bound (τ*seenCat A K i)
      (seen (stateW (some d) false (.node c a) s actual.point.2.1) i) := by
  have e : stateW (some d) false (.node c a) s actual.point.2.1 =
      Six.withStart 0 actual.point.2.1 ((stateA (some d) false a s actual.point.2.1).cat
        (stateK none false c s actual.point.2.1)) :=
    actual.cert.turn.end_exact_state actual.cert.off hs (some d) a c
  rw [e,seen_start]
  exact ht.mul (seenCatBound hA hK i)

/-- A kernel certificate for any cell enclosing the marker with strictly positive lower endpoint. -/
theorem actualKernel {c : BlockDiv.Grid} {s : ℝ} (hs : Bound c s) (pos : 0 < c.lo) :
    BlockDiv.SeenKernel c s actual.point.2.1 :=
  BlockDiv.seenKernel (x := actual.point) actual.cert.widePoint hs pos
    (actual.cert.turn.blue_start actual.cert.off s)
    (actual.cert.turn.blue_single actual.cert.off s)

variable {m : Menu} (f : Frozen m) {q : ℕ}

/-- Four visible source cells at one slice. -/
def SourceCells (s : ℝ) (v : Fin 4 → Compact.Cell (12+q)) : Prop :=
  ∀ i, Bound (v i) (seen (weightedB₁ f s actual.point.2.1) i)

theorem actualRead {c : BlockDiv.Grid} {s : ℝ} (hs : Bound c s) (pos : 0 < c.lo)
    (cp : 0 < (BlockDiv.csAt c).lo) {v : Fin 4 → Compact.Cell (12+q)}
    (h : SourceCells f s v) : Bound (readCell c v) (exactRead f s actual.point.2.1) :=
  readBound (actualKernel hs pos) cp h

/-- The box client with one-sided corners: lower slice `19/100`, any upper
slice in `[7/20,w)`. The sign premises and the pin are not inputs. -/
theorem betaBound_at {r : ℝ} {c : BlockDiv.Grid} {lo hi : Fin 4 → Compact.Cell (12+q)}
    (hr : r ∈ Ico (7/20) actual.marker) (br : Bound c r) (pr : 0 < c.lo)
    (cp : 0 < (BlockDiv.csAt c).lo) (a : SourceCells f (19/100) lo)
    (b : SourceCells f r hi) :
    Bound (spanCell (readCell BlockDiv.lowCell fun i ↦ floorCell (lo i))
      (readCell c fun i ↦ ceilCell (hi i))) (betaV f actual.point.2.1) :=
  (readBound (actualKernel BlockDiv.lowCell_bound BlockDiv.lowCell_pos)
      BlockDiv.csLow (lowBound a)).span
    (readBound (actualKernel br pr) cp (highBound b))
    (actual.cert.beta_box f hr (seenLow a) (seenHigh b))

/-! ## 7. The tightened cell -/

/-- Start from the box. Then apply one lower bound and four upper bounds. `RL`, `RN`, `RF`
are the read cells at `19/100`, `7/20` and `487/1000`. -/
def tightCell (RL RN RF : Compact.Cell q) : Compact.Cell q :=
  capCell 2 3 5
    (capCell 1 18 19
      (capCell 0 25 31
        (capCell 0 50 51
          (liftCell 1000 781 (spanCell RL RF) RL)
          RL RN)
        RL RF)
      RL RN)
    RL RF

theorem tightBound_of {RL RN RF : Compact.Cell q}
    (l : Bound RL (exactRead f (19/100) actual.point.2.1))
    (n : Bound RN (exactRead f (7/20) actual.point.2.1))
    (r : Bound RF (exactRead f (487/1000) actual.point.2.1)) :
    Bound (tightCell RL RN RF) (betaV f actual.point.2.1) := by
  have h := actual.cert
  have low : 1000*exactRead f (19/100) actual.point.2.1 ≤ 781*betaV f actual.point.2.1 :=
    h.beta_low f
  have near : 51*betaV f actual.point.2.1 ≤ 50*exactRead f (7/20) actual.point.2.1 :=
    h.beta_near f
  have far : 31*betaV f actual.point.2.1 ≤ 25*exactRead f (487/1000) actual.point.2.1 :=
    h.beta_far f
  have sn : 19*betaV f actual.point.2.1 ≤
      exactRead f (19/100) actual.point.2.1+18*exactRead f (7/20) actual.point.2.1 :=
    h.beta_secant_near f
  have sf : 5*betaV f actual.point.2.1 ≤
      2*exactRead f (19/100) actual.point.2.1+3*exactRead f (487/1000) actual.point.2.1 :=
    h.beta_secant_far f
  have b₀ : Bound (spanCell RL RF) (betaV f actual.point.2.1) :=
    l.span r (h.exact_box f h.far_mem)
  have b₁ := b₀.lift (c := 1000) (e := 781) (by norm_num) (by norm_num) l
    (by push_cast; linarith only [low])
  have b₂ := b₁.cap (c := 0) (d := 50) (e := 51) (by norm_num) (by norm_num) (by norm_num) l n
    (by push_cast; linarith only [near])
  have b₃ := b₂.cap (c := 0) (d := 25) (e := 31) (by norm_num) (by norm_num) (by norm_num) l r
    (by push_cast; linarith only [far])
  have b₄ := b₃.cap (c := 1) (d := 18) (e := 19) (by norm_num) (by norm_num) (by norm_num) l n
    (by push_cast; linarith only [sn])
  exact b₄.cap (c := 2) (d := 3) (e := 5) (by norm_num) (by norm_num) (by norm_num) l r
    (by push_cast; linarith only [sf])

/-- Twelve visible source cells give the tightened total. No other input remains. -/
theorem tightBound {lo near far : Fin 4 → Compact.Cell (12+q)}
    (a : SourceCells f (19/100) lo) (b : SourceCells f (7/20) near)
    (c : SourceCells f (487/1000) far) :
    Bound (tightCell (readCell BlockDiv.lowCell lo) (readCell BlockDiv.nearCell near)
      (readCell BlockDiv.farCell far)) (betaV f actual.point.2.1) :=
  tightBound_of f
    (actualRead f BlockDiv.lowCell_bound BlockDiv.lowCell_pos BlockDiv.csLow a)
    (actualRead f BlockDiv.nearCell_bound BlockDiv.nearCell_pos BlockDiv.csNear b)
    (actualRead f BlockDiv.farCell_bound BlockDiv.farCell_pos BlockDiv.csFar c)

/-- The tightened cell is never wider than the box cell made from the same reads. -/
theorem tight_inside (RL RN RF : Compact.Cell q) :
    (spanCell RL RF).lo ≤ (tightCell RL RN RF).lo ∧
      (tightCell RL RN RF).hi ≤ (spanCell RL RF).hi := by
  refine ⟨lift_lo 1000 781 (spanCell RL RF) RL,?_⟩
  unfold tightCell
  exact (cap_hi _ _ _ _ _ _).trans ((cap_hi _ _ _ _ _ _).trans
    ((cap_hi _ _ _ _ _ _).trans (cap_hi _ _ _ _ _ _)))

/-- Source error and off-root excess in separate terms, for any candidate vector at any
slice inside the interval. This is the bridge's `two_errors` at the actual turn. -/
theorem read_split {s : ℝ} (hs : s ∈ Ioo 0 actual.marker) (B : Six) :
    readBeta s actual.point.2.1 B = betaV f actual.point.2.1 +
      sourceError f s actual.point.2.1 B +
        siteRatio s actual.point.2.1*stateSum f s actual.point.2.1 := by
  have e : readBeta s actual.point.2.1 B-betaV f actual.point.2.1 =
      sourceError f s actual.point.2.1 B+
        siteRatio s actual.point.2.1*stateSum f s actual.point.2.1 :=
    actual.cert.turn.two_errors f actual.cert.off hs B
  linear_combination e

end
end Domino.Motif.Eight.Trajectory
