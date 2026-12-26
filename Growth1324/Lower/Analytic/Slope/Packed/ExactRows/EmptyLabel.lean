module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.LiteralConstants
public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.AllSuffixes

/-! # The empty label at the depths 0 to 4

The evaluator reads `t * A` of the empty label at a depth from the list `env.nils`.
Its entries are not rounded cells. They come from packed arithmetic, which rounds more finely than the interval cells,
so the proof compares the outputs of repeated packed steps directly. Their three inputs, the full
vectors and the test of the gate 0, are compared with interval cells. The zero of the undepthed divisor never occurs at
a depth. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

def noQuad : Quad := ⟨zeroV,zeroV,zeroV,zeroV⟩

/-- Enclosures of the empty labels at depths `0` through `4` with the site `f` disabled. -/
def NilsRel (S : Sites) (E : Env) : Prop :=
  ∀ d < 5, ∀ m : Use, m.f = false →
    QRel S m 1 (E.nils.getD d noQuad) fun y ↦ (stateA (some d) false .nil y τ).scale τ

/-! ## 1. The evaluator over the depths -/

/-- The red root and the zero of the depthed divisor. -/
def nilUse : Use := ⟨true,false,true,false⟩

def samePk (a b : Pk) : Bool :=
  Nat.beq a.x b.x && (Nat.beq a.r b.r && (Nat.beq a.g b.g && Nat.beq a.b b.b))
def sameSix (a b : V6) : Bool :=
  samePk a.empty b.empty && (samePk a.single b.single && (samePk a.val b.val && (samePk a.l b.l &&
    (samePk a.tree b.tree && samePk a.ll b.ll))))

theorem samePk_eq {a b : Pk} (h : samePk a b = true) : a = b := by
  simp only [samePk,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  cases a
  cases b
  rw [Pk.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h₀,Nat.eq_of_beq_eq_true h₁,Nat.eq_of_beq_eq_true h₂,Nat.eq_of_beq_eq_true h₃⟩

theorem sameSix_eq {a b : V6} (h : sameSix a b = true) : a = b := by
  simp only [sameSix,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  cases a
  cases b
  rw [Vec.mk.injEq]
  exact ⟨samePk_eq h₀,samePk_eq h₁,samePk_eq h₂,samePk_eq h₃,samePk_eq h₄,samePk_eq h₅⟩

/-- The test of the gate. The gate 0 is not in the list of a kit. -/
def gateAt (E : Env) (L : Quad) : ℕ → Option Quad
  | 0 => some L
  | d+1 => tests E Kit.last (gateFour (d+1))

/-- Compare `r` and `d` for each listed entry from depth `d` onward. `A` is `t` times the full state
and `C` the parent vector of the gate `d`. -/
def nilRun (E : Env) (L A : Quad) : ℕ → Quad → List Quad → Bool
  | _, _, [] => true
  | d, C, T :: Ts =>
    match step E nilUse .nil C A with
    | ⟨_,W,V⟩ => (sameSix V.r T.r && sameSix V.d T.d) &&
        nilRun E L A (d+1) (parentQ E nilUse W A (gateAt E L d)
          (tests E Kit.whole (labelFour (some d) false .nil))) Ts

theorem nilRun_cons (E : Env) (L A : Quad) (d : ℕ) (C T : Quad) (Ts : List Quad) :
    nilRun E L A d C (T :: Ts) =
      ((sameSix (step E nilUse .nil C A).T.r T.r && sameSix (step E nilUse .nil C A).T.d T.d) &&
        nilRun E L A (d+1) (parentQ E nilUse (step E nilUse .nil C A).W A (gateAt E L d)
          (tests E Kit.whole (labelFour (some d) false .nil))) Ts) := by
  rw [nilRun]

section Depths
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) {A : Quad}
  (hA : QRel S nilUse 0 A fun y ↦ (fullAt y).scale τ)
include P H hA

theorem nil_step {d : ℕ} {C : Quad} (hC : QRel S nilUse 0 C fun y ↦ six blueCount (priced (gate d)) y τ) :
    StepRel S nilUse (some d) .nil (step E nilUse .nil C A) := by
  refine step_of P H nilUse (fun _ ↦ H.r.pos) (fun h ↦ (Bool.false_ne_true h.symm).elim)
    ⟨fun _ ↦ ?_,fun h ↦ (Bool.false_ne_true h).elim,fun _ ↦ ?_⟩
  · exact deep_join P H.r (Nat.sub_le _ _) redAt_mem (hA.r rfl) (hC.r rfl)
  exact deep_join P H.d le_rfl H.md (hA.d rfl) (hC.d rfl)

variable {L : Quad} (hL : QRel S nilUse 0 L fun y ↦ lastLocal (lastPrices (gate 0)) y τ)
  (gr : ∀ d, May S.n S.n redAt (look (gateFour (d+1)) E.r.last) fun y ↦ lastLocal (lastPrices (gate (d+1))) y τ)
  (gd : ∀ d, May S.nd S.nd S.d (look (gateFour (d+1)) E.d.last) fun y ↦
    lastLocal (lastPrices (gate (d+1))) y τ)
include hL gr gd

theorem nil_parent {d : ℕ} {C : Quad} (hC : QRel S nilUse 0 C fun y ↦ six blueCount (priced (gate d)) y τ) :
    QRel S nilUse 0 (parentQ E nilUse (step E nilUse .nil C A).W A (gateAt E L d)
      (tests E Kit.whole (labelFour (some d) false .nil))) fun y ↦ six blueCount (priced (gate (d+1))) y τ := by
  have R := nil_step P H hA hC
  obtain ⟨wr,_,wd⟩ := part_tests H.whole (labelFour (some d) false .nil)
  have hr : May S.n S.n redAt (part Quad.r (tests E Kit.whole (labelFour (some d) false .nil))) fun y ↦
      (wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ).scale τ := by
    rw [wr]
    exact H.r.whole _ _ _
  have hd : May S.nd S.nd S.d (part Quad.d (tests E Kit.whole (labelFour (some d) false .nil))) fun y ↦
      (wholeLocal (wholePrices (labelObs (some d) false .nil)) y τ).scale τ := by
    rw [wd]
    exact H.d.whole _ _ _
  have lr : May S.n S.n redAt (part Quad.r (gateAt E L d)) fun y ↦ lastLocal (lastPrices (gate d)) y τ := by
    cases d with
    | zero => exact hL.r rfl
    | succ d =>
      rw [gateAt,(part_tests H.last _).1]
      exact gr d
  have ld : May S.nd S.nd S.d (part Quad.d (gateAt E L d)) fun y ↦ lastLocal (lastPrices (gate d)) y τ := by
    cases d with
    | zero => exact hL.d rfl
    | succ d =>
      rw [gateAt,(part_tests H.last _).2.2]
      exact gd d
  have e : (fun y ↦ six blueCount (priced (gate (d+1))) y τ) = fun y ↦ stateK (some d) false .nil y τ := by
    funext y
    rw [stateK,gate_step]
  rw [e,parentQ,strictQ_eq]
  refine ⟨fun _ ↦ ?_,fun h ↦ (Bool.false_ne_true h).elim,fun _ ↦ ?_⟩
  · change VecRel (Rel S.n (S.n-0) redAt) (tightV E.r.p (also E.r (more E.r (scaleV E.r.p E.r.x
      (step E nilUse .nil C A).W.r) A.r (part Quad.r (gateAt E L d)))
        (part Quad.r (tests E Kit.whole (labelFour (some d) false .nil))))) _
    exact deep_parent P H.r (Nat.sub_le _ _) redAt_mem (R.W.r rfl) (hA.r rfl) lr hr
  change VecRel (Rel S.nd S.nd S.d) (tightV E.d.p (also E.d (more E.d (scaleV E.d.p E.d.x
    (step E nilUse .nil C A).W.d) A.d (part Quad.d (gateAt E L d)))
      (part Quad.d (tests E Kit.whole (labelFour (some d) false .nil))))) _
  exact deep_parent P H.d le_rfl H.md (R.W.d rfl) (hA.d rfl) ld hd

theorem nilRun_sound (Ts : List Quad) : ∀ (d : ℕ) (C : Quad),
    QRel S nilUse 0 C (fun y ↦ six blueCount (priced (gate d)) y τ) → nilRun E L A d C Ts = true →
      ∀ i < Ts.length, QRel S nilUse 1 (Ts.getD i noQuad) fun y ↦
        (stateA (some (d+i)) false .nil y τ).scale τ := by
  induction Ts with
  | nil => exact fun _ _ _ _ i hi ↦ (Nat.not_lt_zero i hi).elim
  | cons T Ts ih =>
    intro d C hC g i hi
    rw [nilRun_cons] at g
    simp only [Bool.and_eq_true] at g
    obtain ⟨⟨er,ed⟩,rest⟩ := g
    cases i with
    | zero =>
      have R := (nil_step P H hA hC).T
      rw [List.getD_cons_zero]
      refine ⟨fun _ ↦ ?_,fun h ↦ (Bool.false_ne_true h).elim,fun _ ↦ ?_⟩
      · rw [← sameSix_eq er]
        exact R.r rfl
      rw [← sameSix_eq ed]
      exact R.d rfl
    | succ i =>
      rw [List.getD_cons_succ,show d+(i+1) = d+1+i by omega]
      exact ih (d+1) _ (nil_parent P H hA hL gr gd hC) rest i (Nat.lt_of_succ_lt_succ hi)
end Depths

/-! ## 2. The three inputs of one site -/

/-- An interval cell in units of `2^-112`, rounded to the nearest center below, with one unit of room. -/
def roundC (a : Num) : ℤ := (a.cell.lo+a.cell.hi)*((2^112 : ℕ) : ℤ)/((2*10^31 : ℕ) : ℤ)
def roundR (a : Num) : ℕ :=
  (-(-(a.cell.hi-a.cell.lo)*((2^112 : ℕ) : ℤ)/((2*10^31 : ℕ) : ℤ))+1).toNat

def gatherZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => gatherZ f k+f k*((2^(384*k) : ℕ) : ℤ)
def gatherN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => gatherN f k+f k*2^(384*k)

/-- A series of cells as a packed series. Nothing is proved about it. Its result is always compared with the cells. -/
def roundS (n : ℕ) (a : Ser n Num) : Pk :=
  ⟨(gatherZ (fun k ↦ roundC (a.co k)) n%((2^(384*n) : ℕ) : ℤ)).toNat,gatherN (fun k ↦ roundR (a.co k)) n,
    gatherN (fun k ↦ (roundC (a.co k)).natAbs) n,0⟩
def roundV (n : ℕ) (V : Vec (Ser n Num)) : V6 :=
  ⟨roundS n V.empty,roundS n V.single,roundS n V.val,roundS n V.l,roundS n V.tree,roundS n V.ll⟩

/-- Evaluation of a vector before the rest. The value does not change. -/
def useV {β : Type} (v : V6) (k : V6 → β) : β :=
  match strictV v with
  | ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩ => k ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩

theorem useV_eq {β : Type} (v : V6) (k : V6 → β) : useV v k = k v := by
  unfold useV
  generalize h : strictV v = w
  rw [strictV_eq] at h
  subst h
  rfl

/-- The whole test: the inputs at both sites are covered, and the packed steps give the list. -/
def nilOk {n l : ℕ} (F : Frame (Ser n Num)) (v : Ser n Num) (G : Frame (Ser l Num)) (w : Ser l Num) (E : Env) :
    Bool :=
  useV (roundV n ((F.fullA v).scale F.t)) fun a ↦ useV (roundV n (F.fullQ v)) fun q ↦
    useV (roundV n (F.last (lastCells (gateFour 0)))) fun e ↦
      useV (roundV l ((G.fullA w).scale G.t)) fun a' ↦ useV (roundV l (G.fullQ w)) fun q' ↦
        useV (roundV l (G.last (lastCells (gateFour 0)))) fun e' ↦
          (coversV n n ((F.fullA v).scale F.t) a && (coversV n n (F.fullQ v) q &&
            coversV n n (F.last (lastCells (gateFour 0))) e)) &&
          ((coversV l l ((G.fullA w).scale G.t) a' && (coversV l l (G.fullQ w) q' &&
            coversV l l (G.last (lastCells (gateFour 0))) e')) &&
              nilRun E ⟨e,zeroV,e',zeroV⟩ ⟨a,zeroV,a',zeroV⟩ 0 ⟨q,zeroV,q',zeroV⟩ E.nils)

/-- What the three inputs of a site stand for. -/
structure NilIn (n : ℕ) (s : ℝ) (a q e : V6) : Prop where
  a : VecRel (Rel n n s) a (lift fun y ↦ (fullAt y).scale τ)
  q : VecRel (Rel n n s) q (lift fun y ↦ six blueCount (priced (gate 0)) y τ)
  e : VecRel (Rel n n s) e (lift fun y ↦ lastLocal (lastPrices (gate 0)) y τ)

theorem inputs_rel (P : PackLaws) {n : ℕ} (pos : 0 < n) {s : ℝ} {x : Num} (hx : Holds x s)
    (hs : s ∈ Ioo 0 actual.marker) {F : Frame (Ser n Num)} (f : FrameRel (Taylor (n := n) n s) F) {v : Ser n Num}
    (hv : Taylor n s v (markerValue τ)) (g : F.solves serTest v = true) {a q e : V6}
    (ca : coversV n n ((F.fullA v).scale F.t) a = true) (cq : coversV n n (F.fullQ v) q = true)
    (ce : coversV n n (F.last (lastCells (gateFour 0))) e = true) : NilIn n s a q e := by
  have G := serGerm (n := n) le_rfl pos hx
  obtain ⟨hq,ha⟩ := full_rel G f hv g hs
  have r := G.sound.vscale f.t ha
  rw [lift_scale] at r
  refine ⟨coversV_sound P le_rfl r ca,?_,coversV_sound P le_rfl (last_rel G f (last_sound (gate_reads 0))) ce⟩
  rw [gate_zero,priced_one]
  exact coversV_sound P le_rfl hq cq

/-- The two sites together. -/
theorem nils_rel (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (len : E.nils.length = 5)
    {a q e a' q' e' : V6} (r : NilIn S.n redAt a q e) (d : NilIn S.nd S.d a' q' e')
    (gr : ∀ d, May S.n S.n redAt (look (gateFour (d+1)) E.r.last) fun y ↦
      lastLocal (lastPrices (gate (d+1))) y τ)
    (gd : ∀ d, May S.nd S.nd S.d (look (gateFour (d+1)) E.d.last) fun y ↦
      lastLocal (lastPrices (gate (d+1))) y τ)
    (g : nilRun E ⟨e,zeroV,e',zeroV⟩ ⟨a,zeroV,a',zeroV⟩ 0 ⟨q,zeroV,q',zeroV⟩ E.nils = true) : NilsRel S E := by
  have quad {x x' : V6} {A : ℝ → Six} (h : VecRel (Rel S.n S.n redAt) x (lift A))
      (h' : VecRel (Rel S.nd S.nd S.d) x' (lift A)) : QRel S nilUse 0 ⟨x,zeroV,x',zeroV⟩ A :=
    ⟨fun _ ↦ h,fun z ↦ (Bool.false_ne_true z).elim,fun _ ↦ h'⟩
  intro i hi m hm
  have t := nilRun_sound P H (quad r.a d.a) (quad r.e d.e) gr gd E.nils 0 _ (quad r.q d.q) g i
    (by rw [len]; exact hi)
  rw [Nat.zero_add] at t
  exact ⟨fun _ ↦ t.r rfl,fun z ↦ (Bool.false_ne_true (hm.symm.trans z)).elim,fun _ ↦ t.d rfl⟩

end
end Domino.Motif.Eight.Arith.Pack
