module

public import Growth1324.Lower.Analytic.Slope.Packed.Line.AllRows
public import Growth1324.Lower.Analytic.Slope.Packed.Line.SiteConstants
public import Growth1324.Lower.Analytic.Slope.Rows.ChosenDataTests

/-! # The empty label at the depths along the line, from packed steps

The evaluator reads `t * A` of the empty label at a depth from the list `Env.nils`.
Those numbers were made by packed arithmetic. Their radii are smaller than the width of a 31-digit cell in some
coordinates. Here we avoid requiring the packed intervals to contain those cells.

Here the vectors at the line are made again with the evaluator's own `step` and `parentQ`, from three vectors at the red
root and at the line: the size times the full state, the first incoming vector, and the vector of the test at depth zero.
Only these are compared with interval cells. The lists must agree in length and in their line vectors. No number of `Env` changes.

The line reads the red root only through the anchor, which is a constant coefficient. So the vectors at the red root are
needed to order one, and no long series of cells is evaluated. The vectors of `Env.nils` at the red root and at the zero
of the depthed divisor are not covered here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.LineNil
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual axisLine)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The recursion -/

/-- The red root and the line. -/
def useNil : Use := ⟨true,false,false,true⟩

/-- The last-child test uses `first` at depth zero and looks up positive depths in `E`. -/
def nilLast (E : Env) (first : Quad) : ℕ → Option Quad
  | 0 => some first
  | d+1 => tests E Kit.last (gateFour (d+1))

/-- `t * A` of the empty label at the depths `d, d+1, …`, from the size times the full state `A` and the incoming
vector `Q` of depth `d`. -/
def nilGo (E : Env) (A first : Quad) : ℕ → ℕ → Quad → List Quad
  | 0, _, _ => []
  | n+1, d, Q =>
    match step E useNil .nil Q A with
    | ⟨_,W,T⟩ =>
      match parentQ E useNil W A (nilLast E first d) (tests E Kit.whole (labelFour (some d) false .nil)) with
      | ⟨r,f,e,l⟩ => T :: nilGo E A first n (d+1) ⟨r,f,e,l⟩

def samePk (a b : Pk) : Bool :=
  Nat.beq a.x b.x && (Nat.beq a.r b.r && (Nat.beq a.g b.g && Nat.beq a.b b.b))

theorem samePk_eq {a b : Pk} (h : samePk a b = true) : a = b := by
  simp only [samePk,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  cases a
  cases b
  rw [Pk.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h₀,Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,Nat.eq_of_beq_eq_true h₃⟩

def sameV (a b : V6) : Bool :=
  samePk a.empty b.empty && (samePk a.single b.single && (samePk a.val b.val && (samePk a.l b.l &&
    (samePk a.tree b.tree && samePk a.ll b.ll))))

theorem sameV_eq {a b : V6} (h : sameV a b = true) : a = b := by
  simp only [sameV,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact Vec.ext (samePk_eq h₀) (samePk_eq h₁) (samePk_eq h₂) (samePk_eq h₃) (samePk_eq h₄) (samePk_eq h₅)

/-- Equal vectors at the line. A list of another length is refused. -/
def sameNils : List Quad → List Quad → Bool
  | [], [] => true
  | q :: l, T :: k => sameV q.l T.l && sameNils l k
  | _, _ => false

theorem sameNils_get : ∀ {l k : List Quad}, sameNils l k = true → ∀ i, i < k.length →
    ∃ q T, l[i]? = some q ∧ k[i]? = some T ∧ q.l = T.l
  | [], [], _, i, h => absurd h (Nat.not_lt_zero i)
  | q :: l, T :: k, h, i, hi => by
    simp only [sameNils,Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨q,T,rfl,rfl,sameV_eq h.1⟩
    | succ i =>
      obtain ⟨q',T',a,b,c⟩ := sameNils_get h.2 i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨q',T',a,b,c⟩
  | [], _ :: _, h, _, _ => (Bool.false_ne_true h).elim
  | _ :: _, [], h, _, _ => (Bool.false_ne_true h).elim

/-! ## 2. The curves -/

/-- The incoming vector of depth `d` along the line. -/
def lineQ : ℕ → ℝ → Six
  | 0, y => fullQ (axisLine y)
  | d+1, y => (rowL (some d) .nil y).K

theorem rowN_W (d : ℕ) (y : ℝ) :
    (rowL (some d) .nil y).W = ((fullA (axisLine y)).cat (lineQ d y)).scale τ := by cases d <;> rfl

theorem rowN_A (d : ℕ) (y : ℝ) : (rowL (some d) .nil y).A =
    Eight.reroot y τ (anchored (some d) false .nil τ) (rowL (some d) .nil y).W := by cases d <;> rfl

theorem rowN_K (d : ℕ) (y : ℝ) : (rowL (some d) .nil y).K = ((rowL (some d) .nil y).W.scale chosen.x).plus
    ((((fullA (axisLine y)).cat (lastLocal (lastPrices (gate d)) y τ)).plus
      (wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ)).scale τ) := by cases d <;> rfl

/-- The incoming vector of depth `d` at the red root. -/
def blueQ (d : ℕ) (y : ℝ) : Six := six blueCount (priced (gate d)) y τ

theorem blueQ_succ (d : ℕ) : blueQ (d+1) = fun y ↦ stateK (some d) false .nil y τ := by
  funext y
  rw [blueQ,stateK,gate_step]

theorem blueQ_zero : blueQ 0 = blueAt := by
  funext y
  rw [blueQ,gate_zero,priced_one]

/-- One vector at the red root, to order `m`, and at the line. -/
structure NRel (S : Sites) (m : ℕ) (q : Quad) (A L : ℝ → Six) : Prop where
  r : VecRel (Rel S.n m redAt) q.r (lift A)
  l : VecRel (Rel 2 2 actual.marker) q.l (lift L)

/-- The tests read four values of an event, so events with the same four values have the same vector. -/
theorem last_same {f : Four} {a b : Forest → ℝ} (h : Reads f a) (k : Reads f b) (y : ℝ) :
    lastLocal (lastPrices a) y τ = lastLocal (lastPrices b) y τ := by
  have e₀ := h.none.trans k.none.symm
  have e₁ := h.one.trans k.one.symm
  have e₂ := h.path.trans k.path.symm
  have e₃ := h.pair.trans k.pair.symm
  simp only [lastLocal,lastPrices,e₀,e₁,e₂,e₃]

theorem gate_code (d : ℕ) : ∃ c u, uFour c u = gateFour (d+1) := by
  match d with
  | 0 => exact ⟨true,leaf,by decide⟩
  | 1 => exact ⟨true,twig,by decide⟩
  | d+2 => exact ⟨false,.node twig .nil,by simp [gateFour]; decide⟩

theorem last_may {n : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (d : ℕ) :
    May n n s (look (gateFour (d+1)) z.last) fun y ↦ lastLocal (lastPrices (gate (d+1))) y τ := by
  obtain ⟨c,u,e⟩ := gate_code d
  have h := Z.last c u
  have q : (fun y ↦ lastLocal (lastPrices (uEvent c u)) y τ) = fun y ↦ lastLocal (lastPrices (gate (d+1))) y τ :=
    funext fun y ↦ last_same (e ▸ u_reads c u) (gate_reads (d+1)) y
  rw [e,q] at h
  exact h

/-! ## 3. Parents of any curves -/

section Site
variable (P : PackLaws) {n m : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (hm : m ≤ n)
include P Z hm

theorem join_any {T C : V6} {a c : ℝ → Six} (hT : VecRel (Rel n m s) T (lift fun y ↦ (a y).scale τ))
    (hC : VecRel (Rel n m s) C (lift c)) :
    VecRel (Rel n m s) (catV z.p T C) (lift fun y ↦ ((a y).cat (c y)).scale τ) := by
  rw [Z.p]
  exact vec_near P (A := fun y ↦ ((a y).scale τ).cat (c y)) (vec_cat P Z.small hm hT hC)
    (.of_eq (funext fun y ↦ cat_out _ _ _))

theorem parent_any {W T : V6} {L H : Option V6} {w a l h : ℝ → Six} (hW : VecRel (Rel n m s) W (lift w))
    (hT : VecRel (Rel n m s) T (lift fun y ↦ (a y).scale τ)) (hL : May n m s L l)
    (hH : May n m s H fun y ↦ (h y).scale τ) :
    VecRel (Rel n m s) (tightV z.p (also z (more z (scaleV z.p z.x W) T L) H))
      (lift fun y ↦ ((w y).scale chosen.x).plus ((((a y).cat (l y)).plus (h y)).scale τ)) := by
  have x : VecRel (Rel n m s) (scaleV (par n) z.x W) (lift fun y ↦ (w y).scale chosen.x) :=
    vec_scale P Z.small hm (P.weaken Z.x hm) hW
  have q : VecRel (Rel n m s) (more z (scaleV z.p z.x W) T L)
      (lift fun y ↦ ((w y).scale chosen.x).plus (((a y).scale τ).cat (l y))) := by
    cases L with
    | none =>
      change VecRel (Rel n m s) (scaleV z.p z.x W) _
      rw [Z.p]
      refine vec_near P x (.of_eq (funext fun y ↦ ?_))
      have e : l y = zeroSix := hL y
      rw [e,cat_none,plus_none]
    | some V =>
      change VecRel (Rel n m s) (plusV z.p (scaleV z.p z.x W) (catV z.p T V)) _
      rw [Z.p]
      exact vec_plus P hm x (vec_cat P Z.small hm hT hL)
  have r : VecRel (Rel n m s) (also z (more z (scaleV z.p z.x W) T L) H)
      (lift fun y ↦ (((w y).scale chosen.x).plus (((a y).scale τ).cat (l y))).plus ((h y).scale τ)) := by
    cases H with
    | none =>
      refine vec_near P q (.of_eq (funext fun y ↦ ?_))
      have e : (h y).scale τ = zeroSix := hH y
      rw [e,plus_none]
    | some V =>
      have j := vec_plus P hm q hH
      rw [← Z.p] at j
      exact j
  have f := vec_tight P (vec_near P r (B := fun y ↦ ((w y).scale chosen.x).plus
    ((((a y).cat (l y)).plus (h y)).scale τ)) (.of_eq (funext fun y ↦ parent_out _ _ _ _ _ _)))
  rw [← Z.p] at f
  exact f
end Site

/-! ## 4. One depth, at the red root and at the line -/

/-- The size times the full state. -/
abbrev FullA (S : Sites) (m : ℕ) (A : Quad) : Prop :=
  NRel S m A (fun y ↦ (fullAt y).scale τ) fun y ↦ (fullA (axisLine y)).scale τ

/-- The vector of the test at depth zero. -/
abbrev FirstL (S : Sites) (m : ℕ) (q : Quad) : Prop :=
  NRel S m q (fun y ↦ lastLocal (lastPrices (gate 0)) y τ) fun y ↦ lastLocal (lastPrices (gate 0)) y τ

abbrev NilOut (d : ℕ) (T : Quad) : Prop :=
  VecRel (Rel 2 2 actual.marker) T.l (lift fun y ↦ (rowL (some d) .nil y).A.scale τ)

section Depth
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (L : LineEnv E) {m : ℕ} (pos : 0 < m) (le : m ≤ S.n)

include P H L pos le in
theorem nil_step {d : ℕ} {Q A : Quad} (hA : FullA S m A) (hQ : NRel S m Q (blueQ d) (lineQ d)) :
    NRel S m (step E useNil .nil Q A).W (fun y ↦ stateW (some d) false .nil y τ)
      (fun y ↦ (rowL (some d) .nil y).W) ∧ NilOut d (step E useNil .nil Q A).T := by
  have t := actual.cert.turn
  have o := actual.cert.off
  have near : (fun y ↦ ((fullAt y).cat (blueQ d y)).scale τ) =ᶠ[𝓝 redAt]
      fun y ↦ stateW (some d) false .nil y τ := by
    filter_upwards [Ioo_mem_nhds redAt_mem.1 redAt_mem.2] with y hy
    exact (t.end_initial_state o hy d).symm
  have w₁ : VecRel (Rel S.n m redAt) (catV E.r.p A.r Q.r) (lift fun y ↦ stateW (some d) false .nil y τ) :=
    vec_near P (join_any P H.r le hA.r hQ.r) near
  have w₃ : VecRel (Rel 2 2 actual.marker) (catV E.l.p A.l Q.l) (lift fun y ↦ (rowL (some d) .nil y).W) :=
    vec_near P (join_any P L.kit le_rfl hA.l hQ.l) (.of_eq (funext fun y ↦ (rowN_W d y).symm))
  have b : Rel 1 1 redAt (markOf E.one E.r (E.r.J (catV E.r.p A.r Q.r)))
      fun _ ↦ anchored (some d) false .nil τ := by
    rw [H.one]
    exact mark_rel P H.r pos le w₁
  rw [step_eq]
  exact ⟨⟨w₁,w₃⟩,vec_near P (state_line P L.kit le_rfl L.inv w₃ b) (.of_eq (funext fun y ↦ by rw [rowN_A]))⟩

include P H L le in
theorem nil_parent {d : ℕ} {W A first : Quad} (hA : FullA S m A) (hF : FirstL S m first)
    (hW : NRel S m W (fun y ↦ stateW (some d) false .nil y τ) fun y ↦ (rowL (some d) .nil y).W) :
    NRel S m (parentQ E useNil W A (nilLast E first d) (tests E Kit.whole (labelFour (some d) false .nil)))
      (blueQ (d+1)) (lineQ (d+1)) := by
  have t := actual.cert.turn
  have o := actual.cert.off
  have near : (fun y ↦ ((stateW (some d) false .nil y τ).scale chosen.x).plus
      ((((fullAt y).cat (lastLocal (lastPrices (gate d)) y τ)).plus
        (wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ)).scale τ)) =ᶠ[𝓝 redAt] blueQ (d+1) := by
    rw [blueQ_succ]
    filter_upwards [Ioo_mem_nhds redAt_mem.1 redAt_mem.2] with y hy
    exact (t.end_initial_parent o hy d).symm
  obtain ⟨a,_,_⟩ := part_tests H.whole (labelFour (some d) false .nil)
  have l := part_l H.whole (labelFour (some d) false .nil)
  have lasts : May S.n m redAt (part Quad.r (nilLast E first d)) (fun y ↦ lastLocal (lastPrices (gate d)) y τ) ∧
      May 2 2 actual.marker (part Quad.l (nilLast E first d)) (fun y ↦ lastLocal (lastPrices (gate d)) y τ) := by
    cases d with
    | zero => exact ⟨hF.r,hF.l⟩
    | succ d =>
      obtain ⟨a,_,_⟩ := part_tests H.last (gateFour (d+1))
      have l := part_l H.last (gateFour (d+1))
      change May S.n m redAt (part Quad.r (tests E Kit.last (gateFour (d+1)))) _ ∧
        May 2 2 actual.marker (part Quad.l (tests E Kit.last (gateFour (d+1)))) _
      rw [a,l]
      exact ⟨(last_may H.r d).weaken P le,last_may L.kit d⟩
  unfold parentQ
  rw [strictQ_eq]
  refine ⟨?_,?_⟩
  · change VecRel (Rel S.n m redAt) (tightV E.r.p (also E.r (more E.r (scaleV E.r.p E.r.x W.r) A.r _) _)) _
    rw [a]
    exact vec_near P (parent_any P H.r le hW.r hA.r lasts.1 ((H.r.whole _ _ _).weaken P le)) near
  change VecRel (Rel 2 2 actual.marker) (tightV E.l.p (also E.l (more E.l (scaleV E.l.p E.l.x W.l) A.l _) _)) _
  rw [l]
  exact vec_near P (parent_any P L.kit le_rfl hW.l hA.l lasts.2 (L.kit.whole _ _ _))
    (.of_eq (funext fun y ↦ (rowN_K d y).symm))

/-- One depth of `nilGo`, without its matches. -/
theorem nilGo_step (E : Env) (A first : Quad) (n d : ℕ) (Q : Quad) : nilGo E A first (n+1) d Q =
    (step E useNil .nil Q A).T :: nilGo E A first n (d+1) (parentQ E useNil (step E useNil .nil Q A).W A
      (nilLast E first d) (tests E Kit.whole (labelFour (some d) false .nil))) := by
  rw [nilGo]

include P H L pos le in
/-- EVERY DEPTH of the list that the recursion makes. -/
theorem nilGo_rel {A first : Quad} (hA : FullA S m A) (hF : FirstL S m first) : ∀ (n d : ℕ) (Q : Quad),
    NRel S m Q (blueQ d) (lineQ d) → (nilGo E A first n d Q).length = n ∧
      ∀ i T, (nilGo E A first n d Q)[i]? = some T → NilOut (d+i) T := by
  intro n
  induction n with
  | zero => exact fun _ _ _ ↦ ⟨rfl,fun i T h ↦ by simp [nilGo] at h⟩
  | succ n ih =>
    intro d Q hQ
    obtain ⟨w,s⟩ := nil_step P H L pos le hA hQ
    obtain ⟨len,r⟩ := ih (d+1) _ (nil_parent P H L le hA hF w)
    rw [nilGo_step]
    refine ⟨by rw [List.length_cons,len],fun i T h ↦ ?_⟩
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [← h]
      exact s
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [show d+(i+1) = d+1+i by omega]
      exact r i T h

/-- The list `nils` of an evaluator against the recursion. A missing record gives another length. -/
def nilsOk (E : Env) (A first Q : Quad) : Bool := sameNils E.nils (nilGo E A first 5 0 Q)

include P H L pos le in
/-- THE LIST OF THE EMPTY LABELS ENCLOSES WHAT IT STANDS FOR ALONG THE LINE. -/
theorem nils_sound {A first Q : Quad} (hA : FullA S m A) (hF : FirstL S m first)
    (hQ : NRel S m Q (blueQ 0) (lineQ 0)) (ok : nilsOk E A first Q = true) : LineNils E := by
  intro d hd q hq
  obtain ⟨len,r⟩ := nilGo_rel P H L pos le hA hF 5 0 Q hQ
  obtain ⟨q',T,a,b,e⟩ := sameNils_get ok d (by rw [len]; exact hd)
  rw [a,Option.some.injEq] at hq
  have h := r d T b
  rw [Nat.zero_add] at h
  rw [← hq,e]
  exact h
end Depth

/-! ## 5. The three inputs -/

/-- Horner's rule for limbs of 384 bits. -/
def limbs {α : Type} [Add α] [Mul α] [OfNat α 0] (w : α) (f : ℕ → α) (n : ℕ) : α :=
  (List.range n).foldr (fun k y ↦ f k+w*y) 0

/-- Centers and radii around the first `n` cells. `covers` decides whether it is right, so this needs no proof. -/
def packOf (n : ℕ) (a : ℕ → Num) : Pk :=
  let c (k : ℕ) : ℤ := ((a k).cell.lo+(a k).cell.hi)*((2^112 : ℕ) : ℤ)/((2*10^31 : ℕ) : ℤ)
  let r (k : ℕ) : ℕ := (-(-((a k).cell.hi-(a k).cell.lo)*((2^112 : ℕ) : ℤ)/((2*10^31 : ℕ) : ℤ))).toNat+1
  ⟨(limbs ((2^384 : ℕ) : ℤ) c n%((2^(384*n) : ℕ) : ℤ)).toNat,limbs (2^384) r n,limbs (2^384) (fun k ↦ (c k).natAbs) n,0⟩

def packV {k : ℕ} (n : ℕ) (V : Vec (Ser k Num)) : V6 :=
  strictV ⟨packOf n V.empty.co,packOf n V.single.co,packOf n V.val.co,packOf n V.l.co,packOf n V.tree.co,packOf n V.ll.co⟩

/-- `coversV` for a series of cells that is shorter than the packed one. -/
def coversW (n m : ℕ) {k : ℕ} (V : Vec (Ser k Num)) (p : V6) : Bool :=
  covers n m V.empty.co p.empty && (covers n m V.single.co p.single && (covers n m V.val.co p.val &&
    (covers n m V.l.co p.l && (covers n m V.tree.co p.tree && covers n m V.ll.co p.ll))))

/-- The same list of coefficients, with another length in the type. -/
def wide (n : ℕ) {k : ℕ} (a : Ser k Num) : Ser n Num := ⟨a.list⟩

theorem wide_taylor {n k m : ℕ} {s : ℝ} {a : Ser k Num} {f : ℝ → ℝ} (h : Taylor m s a f) :
    Taylor m s (wide n a) f := ⟨h.1,h.2⟩

theorem coversW_sound (P : PackLaws) {n m k : ℕ} (le : m ≤ n) {s : ℝ} {V : Vec (Ser k Num)} {p : V6}
    {F : Vec (ℝ → ℝ)} (h : VecRel (Taylor m s) V F) (g : coversW n m V p = true) : VecRel (Rel n m s) p F := by
  simp only [coversW,Bool.and_eq_true] at g
  obtain ⟨a,b,c,d,e,f⟩ := g
  exact ⟨P.covers_sound le (wide_taylor h.empty) a,P.covers_sound le (wide_taylor h.single) b,
    P.covers_sound le (wide_taylor h.val) c,P.covers_sound le (wide_taylor h.l) d,
    P.covers_sound le (wide_taylor h.tree) e,P.covers_sound le (wide_taylor h.ll) f⟩

/-- The value coordinate at the red root, to order one. -/
def redV : Ser 1 Num := ⟨[hull scaleData.root]⟩

def redA : Vec (Ser 1 Num) := ((rootFrame 1).fullA redV).scale (rootFrame 1).t
def redQ : Vec (Ser 1 Num) := (rootFrame 1).fullQ redV
def redL : Vec (Ser 1 Num) := (rootFrame 1).last (lastCells (gateFour 0))
def linA : Vec (Ser 2 Num) := (lineF.fullA lineV).scale lineF.t
def linQ : Vec (Ser 2 Num) := lineF.fullQ lineV
def linL : Vec (Ser 2 Num) := lineF.last (lastCells (gateFour 0))

def nilA : Quad := ⟨packV 19 redA,zeroV,zeroV,packV 2 linA⟩
def nilQ : Quad := ⟨packV 19 redQ,zeroV,zeroV,packV 2 linQ⟩
def nilF : Quad := ⟨packV 19 redL,zeroV,zeroV,packV 2 linL⟩

def redIn : Bool := frameOk rootC redV &&
  (coversW 19 1 redA nilA.r && (coversW 19 1 redQ nilQ.r && coversW 19 1 redL nilF.r))
def lineIn : Bool := coversW 2 2 linA nilA.l && (coversW 2 2 linQ nilQ.l && coversW 2 2 linL nilF.l)

theorem nil_inputs (P : PackLaws) {S : Sites} (hn : S.n = 19) (safe : lineSafe = true) (a : redIn = true)
    (b : lineIn = true) : FullA S 1 nilA ∧ FirstL S 1 nilF ∧ NRel S 1 nilQ (blueQ 0) (lineQ 0) := by
  simp only [redIn,lineIn,frameOk,lineSafe,Bool.and_eq_true] at a b safe
  obtain ⟨⟨ft,sv⟩,ra,rq,rl⟩ := a
  obtain ⟨la,lq,ll⟩ := b
  have V : Taylor 1 redAt redV (markerValue τ) :=
    jet_sound rootC_sound redAt_mem (value_at rootC_sound redAt_mem (known_low redAt_mem) ready_value) 0 rfl
  have G := serGerm (n := 1) le_rfl one_pos rootC_sound
  have f : FrameRel (Taylor (n := 1) 1 redAt) (rootFrame 1) := frame_rel G redAt_mem ft
  obtain ⟨hq,ha⟩ := full_rel G f V sv redAt_mem
  have ta := G.sound.vscale f.t ha
  rw [lift_scale] at ta
  have tl := last_rel G f (last_sound (gate_reads 0))
  have g := line_frame safe.1
  obtain ⟨kq,ka⟩ := line_full g safe.2.1
  have ua := lineGerm.sound.vscale g.t ka
  rw [lift_scale] at ua
  have ul := last_rel lineGerm g (last_sound (gate_reads 0))
  have one : 1 ≤ 19 := by norm_num
  refine ⟨⟨?_,coversW_sound P le_rfl ua la⟩,⟨?_,coversW_sound P le_rfl ul ll⟩,⟨?_,coversW_sound P le_rfl kq lq⟩⟩
  · rw [hn]
    exact coversW_sound P one ta ra
  · rw [hn]
    exact coversW_sound P one tl rl
  rw [hn,blueQ_zero]
  exact coversW_sound P one hq rq

/-- The empty label along the line, from three Booleans about interval cells and one equality of packed numbers. -/
theorem nils_ready (P : PackLaws) {S : Sites} {E : Env} (hn : S.n = 19) (H : EnvRel S E) (L : LineEnv E)
    (safe : lineSafe = true) (a : redIn = true) (b : lineIn = true) (ok : nilsOk E nilA nilF nilQ = true) :
    LineNils E := by
  obtain ⟨hA,hF,hQ⟩ := nil_inputs P hn safe a b
  exact nils_sound P H L one_pos (by omega) hA hF hQ ok

end
end Domino.Motif.Eight.Arith.Pack.LineNil
