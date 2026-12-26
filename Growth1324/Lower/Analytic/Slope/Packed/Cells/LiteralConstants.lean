module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.OneStep
public import Mathlib.Analysis.Calculus.DSlope

/-! # Comparison of the literal constants of a site with its interval cells

Booleans compare each literal with the interval cells of the same site. No label
occurs in them. `kit_rel` turns them into `KitRel`. It does not ask that the marker lies in the open interval. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Which tests occur -/

def keys : List Four := [⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,⟨0,1,1,1⟩]

theorem uFour_mem (c : Bool) (u : Forest) : uFour c u ∈ keys := by
  by_cases h₀ : u = .nil
  · subst h₀
    cases c <;> decide
  by_cases h₁ : u = leaf
  · subst h₁
    cases c <;> decide
  by_cases h₂ : u = twig
  · subst h₂
    cases c <;> decide
  by_cases h₃ : u = two
  · subst h₃
    cases c <;> decide
  have e : uFour c u = ⟨0,0,0,0⟩ := by cases c <;> simp [uFour,tally,h₀,h₁,h₂,h₃]
  rw [e]
  decide

theorem four_mem (k : Option ℕ) (c : Bool) (u : Forest) : labelFour k c u ∈ keys := by
  cases k with
  | none => exact uFour_mem c u
  | some d =>
    have h := uFour_mem c u
    change vFour c u d ∈ keys
    unfold vFour
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at h
    match d with
    | 0 => rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
    | 1 => rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
    | d+2 => rcases h with h|h|h|h|h|h <;> rw [h] <;> simp [keys]

/-! ## 2. Comparison of one vector and of one entry -/

/-- Check coverage of the first `min m n` coefficients in all six coordinates. -/
def coversV (n m : ℕ) (V : Vec (Ser n Num)) (p : V6) : Bool :=
  covers n m V.empty.co p.empty && (covers n m V.single.co p.single && (covers n m V.val.co p.val &&
    (covers n m V.l.co p.l && (covers n m V.tree.co p.tree && covers n m V.ll.co p.ll))))

theorem coversV_sound (P : PackLaws) {n m : ℕ} (le : m ≤ n) {s : ℝ} {V : Vec (Ser n Num)} {p : V6}
    {F : Vec (ℝ → ℝ)} (h : VecRel (Taylor m s) V F) (g : coversV n m V p = true) :
    VecRel (Rel n m s) p F := by
  simp only [coversV,Bool.and_eq_true] at g
  obtain ⟨a,b,c,d,e,f⟩ := g
  exact ⟨P.covers_sound le h.empty a,P.covers_sound le h.single b,P.covers_sound le h.val c,
    P.covers_sound le h.l d,P.covers_sound le h.tree e,P.covers_sound le h.ll f⟩

/-- An entry covers its vector, and a missing entry belongs to zero prices. -/
def entryOk (n : ℕ) (V : Vec (Ser n Num)) (dead : Bool) : Option V6 → Bool
  | none => dead
  | some p => coversV n n V p

def deadLast (f : Four) : Bool := decide (f.none = 0 ∧ f.one = 0 ∧ f.path = 0 ∧ f.pair = 0)
def deadWhole (f : Four) : Bool := decide (f.one = 0 ∧ f.path = 0 ∧ f.pair = 0)

theorem entry_sound (P : PackLaws) {n : ℕ} {s : ℝ} {V : Vec (Ser n Num)} {dead : Bool} {o : Option V6}
    {A : ℝ → Six} (h : VecRel (Taylor n s) V (lift A)) (z : dead = true → ∀ y, A y = zeroSix)
    (g : entryOk n V dead o = true) : May n n s o A := by
  cases o with
  | none => exact z g
  | some p => exact coversV_sound P le_rfl h g

theorem gate_mem (d : ℕ) : gateFour (d+1) ∈ keys := by
  match d with
  | 0 => decide
  | 1 => decide
  | d+2 =>
    have e : gateFour (d+2+1) = ⟨0,0,0,0⟩ := by
      unfold gateFour
      congr 1
    rw [e]
    decide

theorem last_dead {f : Four} {G : Obs} (r : Reads f G) (h : deadLast f = true) (y : ℝ) :
    lastLocal (lastPrices G) y τ = zeroSix := by
  obtain ⟨a,b,d,e⟩ := of_decide_eq_true h
  have r₀ := r.none
  have r₁ := r.one
  have r₂ := r.path
  have r₃ := r.pair
  rw [a,Nat.cast_zero] at r₀
  rw [b,Nat.cast_zero] at r₁
  rw [d,Nat.cast_zero] at r₂
  rw [e,Nat.cast_zero] at r₃
  apply six_ext <;> simp [lastLocal,lastPrices,r₀,r₁,r₂,r₃,Six.plus,Six.scale,zeroSix]

theorem whole_dead {k : Option ℕ} {c : Bool} {u : Forest} (h : deadWhole (labelFour k c u) = true) (y : ℝ) :
    (wholeLocal (wholePrices (labelObs k c u)) y τ).scale τ = zeroSix := by
  obtain ⟨b,d,e⟩ := of_decide_eq_true h
  have r := label_reads k c u
  have r₁ := r.one
  have r₂ := r.path
  have r₃ := r.pair
  rw [b,Nat.cast_zero] at r₁
  rw [d,Nat.cast_zero] at r₂
  rw [e,Nat.cast_zero] at r₃
  apply six_ext <;> simp [wholeLocal,wholePrices,r₁,r₂,r₃,Six.plus,Six.scale,Six.cat,zeroSix]

/-! ## 3. One site -/

def lastOk (n : ℕ) (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  keys.all fun f ↦ entryOk n (F.last (lastCells f)) (deadLast f) (look f z.last)
def wholeOk (n : ℕ) (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  keys.all fun f ↦ entryOk n ((F.whole (wholeCells f)).scale F.t) (deadWhole f) (look f z.whole)

/-- The scalars of a site. -/
def baseOk (n : ℕ) (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  covers n n F.K.x.co z.x && (covers n n F.t.co z.t && (covers n n (F.t*F.K.y).co z.ty &&
    (covers n n F.red.dl.co z.dl && (covers n n F.red.dt.co z.dt && (covers n n F.red.dll.co z.dll &&
      (covers n n F.red.cs.co z.cs && (safeB (F.red.cs.co 0) &&
        covers 1 1 (Det.con (n := 1) (1/F.red.cs.co 0)).co z.ics)))))))

/-- The empty label without a depth. -/
def unitOk (n : ℕ) (F : Frame (Ser n Num)) (z : Kit) : Bool :=
  coversV n n Vec.unit z.unit && coversV n n (F.shapes.pure.scale F.t) z.tpure

theorem kit_rel (P : PackLaws) {n : ℕ} (pos : 0 < n) (small : n ≤ 1000) {s : ℝ} {a : Num} (ha : Holds a s)
    {F : Frame (Ser n Num)} (f : FrameRel (Taylor (n := n) n s) F) {z : Kit} (hp : z.p = par n)
    (g : baseOk n F z = true) (gl : lastOk n F z = true) (gw : wholeOk n F z = true) : KitRel n s z := by
  have G := serGerm (n := n) le_rfl pos ha
  have H := G.sound
  simp only [baseOk,Bool.and_eq_true] at g
  obtain ⟨gx,gt,gy,g₁,g₂,g₃,g₄,gs,gi⟩ := g
  have y := H.mul f.t f.K.y
  have i : Holds (1/F.red.cs.co 0) (1/chosen.cs s τ) :=
    (cellSound 31).div (safeB_iff.mp gs) (cellSound 31).one (f.red.cs.head pos)
  exact {
    p := hp
    small := small
    pos := pos
    x := P.covers_sound le_rfl f.K.x gx
    t := P.covers_sound le_rfl f.t gt
    ty := P.covers_sound le_rfl (f := fun _ ↦ τ*chosen.y) y gy
    dl := P.covers_sound le_rfl f.red.dl g₁
    dt := P.covers_sound le_rfl f.red.dt g₂
    dll := P.covers_sound le_rfl f.red.dll g₃
    cs := P.covers_sound le_rfl f.red.cs g₄
    ics := P.covers_sound le_rfl (con_sound i) gi
    last := fun c u ↦ entry_sound P (last_rel G f (last_sound (u_reads c u)))
      (fun h ↦ last_dead (u_reads c u) h)
      (List.all_eq_true.mp gl _ (uFour_mem c u))
    whole := fun k c u ↦ by
      have r := H.vscale f.t (whole_rel G f (whole_sound (label_reads k c u)))
      rw [lift_scale] at r
      exact entry_sound P r (fun h ↦ whole_dead h) (List.all_eq_true.mp gw _ (four_mem k c u)) }

/-- The same list serves the gates from depth 1 on. The gate 0 has a test that no label has. -/
theorem gate_last (P : PackLaws) {n : ℕ} (pos : 0 < n) {s : ℝ} {a : Num} (ha : Holds a s)
    {F : Frame (Ser n Num)} (f : FrameRel (Taylor (n := n) n s) F) {z : Kit} (gl : lastOk n F z = true) (d : ℕ) :
    May n n s (look (gateFour (d+1)) z.last) fun y ↦ lastLocal (lastPrices (gate (d+1))) y τ :=
  entry_sound P (last_rel (serGerm (n := n) le_rfl pos ha) f (last_sound (gate_reads (d+1))))
    (fun h ↦ last_dead (gate_reads (d+1)) h) (List.all_eq_true.mp gl _ (gate_mem d))

theorem unit_rel (P : PackLaws) {n : ℕ} (pos : 0 < n) {s : ℝ} {a : Num} (ha : Holds a s)
    (hs : s ∈ Ioo 0 actual.marker) {F : Frame (Ser n Num)} (f : FrameRel (Taylor (n := n) n s) F) {z : Kit}
    (g : unitOk n F z = true) : NilRel n s z := by
  have H := (serGerm (n := n) le_rfl pos ha).sound
  simp only [unitOk,Bool.and_eq_true] at g
  have u : VecRel (Taylor n s) (Vec.unit : Vec (Ser n Num)) (lift fun _ ↦ unitSix) := H.vunit
  have p : VecRel (Taylor n s) F.shapes.pure (lift fun y ↦ stateA none false .nil y τ) := by
    refine VecRel.near (A := fun y ↦ pureSix y τ) f.shapes.pure ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact (actual.cert.turn.end_blank actual.cert.off hy).symm
  have r := H.vscale f.t p
  rw [lift_scale] at r
  exact ⟨coversV_sound P le_rfl
    (VecRel.near u (.of_eq (funext fun y ↦ (blank_parent y τ).symm))) g.1,coversV_sound P le_rfl r g.2⟩

/-! ## 4. The inverse divisors -/

/-- The red divisor without its zero at the red root. -/
theorem root_factor (P : PackLaws) {n : ℕ} {D : Ser n Num} (pos : 1 < n)
    (hD : Taylor n redAt D (redDiv τ)) (sd : (D.co 1).Safe) {p : Pk}
    (g : covers n (n-1) (zeroDiv (⟨[0,1]⟩ : Ser n Num) D).co p = true) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q redAt ∧ q redAt ≠ 0 ∧
      (∀ᶠ y in 𝓝 redAt, redDiv τ y = (y-redAt)*q y) ∧
      Rel n (n-1) redAt p fun y ↦ (q y)⁻¹ := by
  have z : redDiv τ redAt = 0 :=
    sub_eq_zero.mpr (small_zero actual.cert.turn.size_pos actual.cert.turn.upper)
  have an : AnalyticAt ℝ (dslope (redDiv τ) redAt) redAt := hD.1.dslope redAt
  have e (y : ℝ) : redDiv τ y = (y-redAt)*dslope (redDiv τ) redAt y := by
    have := sub_smul_dslope (redDiv τ) redAt y
    rw [z,sub_zero,smul_eq_mul] at this
    exact this.symm
  have first : tay (redDiv τ) redAt 1 = dslope (redDiv τ) redAt redAt :=
    (congrArg (fun g ↦ tay g redAt 1) (funext e)).trans ((tay_factor an 0).trans (tay_zero _ _))
  have nz : dslope (redDiv τ) redAt redAt ≠ 0 := by
    rw [← first]
    exact Promoted.guard_ne sd (hD.2 1 pos)
  have top : Taylor (n := n) n redAt (⟨[0,1]⟩ : Ser n Num) (fun y ↦ y-redAt) := by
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
  refine zeroDiv_sound (Nat.sub_le _ _) (top.weaken (by omega)) (hD.weaken (by omega)) z (an.inv nz) ?_ sd
  filter_upwards [an.continuousAt.eventually_ne nz] with y hy
  rw [Pi.mul_apply,e y]
  exact (mul_inv_cancel_right₀ hy _).symm

theorem inverse_rel (P : PackLaws) {n : ℕ} (pos : 0 < n) {s : ℝ} {D : Ser n Num}
    (hD : Taylor n s D (redDiv τ)) (sd : safeB (D.co 0) = true) {p : Pk}
    (g : covers n n ((1 : Ser n Num)/D).co p = true) :
    redDiv τ s ≠ 0 ∧ Rel n n s p fun y ↦ (redDiv τ y)⁻¹ := by
  have H := taylorSound (n := n) le_rfl pos s
  have q := (H.div (safeB_iff.mp sd) H.one hD).congr (g := fun y ↦ (redDiv τ y)⁻¹)
    (.of_eq (funext fun y ↦ one_div (redDiv τ y)))
  exact ⟨Promoted.guard_ne (safeB_iff.mp sd) (hD.head pos),P.covers_sound le_rfl q g⟩

theorem look_same (f : Four) : ∀ a b : List (Four × V6), a.map Prod.fst = b.map Prod.fst →
    (look f a).isSome = (look f b).isSome
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons,List.cons.injEq] at h
    have t := look_same f a b h.2
    unfold look
    rw [h.1]
    cases sameFour f y.1
    · exact t
    rfl

end
end Domino.Motif.Eight.Arith.Pack
