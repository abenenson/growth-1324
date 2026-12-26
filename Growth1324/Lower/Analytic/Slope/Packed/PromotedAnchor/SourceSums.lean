module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.PromotedBlock
public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.AllSuffixes

/-! # The source of a promoted label as sums over lists of roots

The exact source and the exact known vector are sums over the cuts of a label. For a
label given by its roots, a cut is a position. `inner` and `outerSum` below list the cut contributions in the order in which the
evaluator adds them. The lemmas of section 3 follow the evaluator at one site. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Sums over cuts -/

def sumS (L : List (Forest × Forest)) (F : Forest → Forest → Six) : Six :=
  L.foldr (fun p a ↦ (F p.1 p.2).plus a) zeroSix

theorem sum_list {L : List (Forest × Forest)} (n : L.Nodup) (F : Forest → Forest → Six) :
    sumSix L.toFinset (fun p ↦ F p.1 p.2) = sumS L F := by
  induction L with
  | nil =>
    unfold sumSix
    rw [List.toFinset_nil,Finset.sum_empty]
    rfl
  | cons p L ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp n
    have k : p ∉ L.toFinset := fun x ↦ no (List.mem_toFinset.mp x)
    have e : sumSix (p :: L).toFinset (fun p ↦ F p.1 p.2) =
        (F p.1 p.2).plus (sumSix L.toFinset fun p ↦ F p.1 p.2) := by
      unfold sumSix
      rw [List.toFinset_cons,Finset.sum_insert k]
      rfl
    rw [e,ih n]
    rfl

theorem sumS_map (L : List (Forest × Forest)) (c : Forest) (F : Forest → Forest → Six) :
    sumS (L.map fun a ↦ (.node c a.1,a.2)) F = sumS L fun p q ↦ F (.node c p) q := by
  unfold sumS
  rw [List.foldr_map]

theorem sumS_node (c f : Forest) (F : Forest → Forest → Six) : sumS (splits (.node c f)) F =
    (F .nil (.node c f)).plus (sumS (splits f) fun p q ↦ F (.node c p) q) := by
  rw [← sumS_map]
  rfl

/-- The cuts whose second part is not empty. -/
def inner : List Root1 → (Forest → Forest → Six) → Six
  | [], _ => zeroSix
  | b :: l, F => (F .nil (forestOf (b :: l))).plus (inner l fun p q ↦ F (.node b.c p) q)

/-- All cuts, with one more vector at the end. -/
def outerSum : List Root1 → (Forest → Forest → Six) → Six → Six
  | [], F, H => (F .nil .nil).plus H
  | b :: l, F, H => (F .nil (forestOf (b :: l))).plus (outerSum l (fun p q ↦ F (.node b.c p) q) H)

theorem plus_assoc (A B C : Six) : (A.plus B).plus C = A.plus (B.plus C) := by
  apply six_ext <;> simp only [Six.plus] <;> ring

theorem plus_comm (A B : Six) : A.plus B = B.plus A := by
  apply six_ext <;> simp only [Six.plus] <;> ring

theorem none_plus (A : Six) : zeroSix.plus A = A := by
  rw [plus_comm,plus_none]

theorem plus_cancel {A B C : Six} (h : A.plus B = A.plus C) : B = C := by
  have e (f : Six → ℝ) (s : ∀ X Y : Six, f (X.plus Y) = f X+f Y) : f B = f C := by
    have := congrArg f h
    rw [s,s] at this
    exact add_left_cancel this
  exact six_ext (e _ fun _ _ ↦ rfl) (e _ fun _ _ ↦ rfl) (e _ fun _ _ ↦ rfl) (e _ fun _ _ ↦ rfl)
    (e _ fun _ _ ↦ rfl) (e _ fun _ _ ↦ rfl)

theorem outer_eq (l : List Root1) : ∀ (F : Forest → Forest → Six) (H : Six),
    outerSum l F H = (sumS (splits (forestOf l)) F).plus H := by
  induction l with
  | nil =>
    intro F H
    change (F .nil .nil).plus H = ((F .nil .nil).plus zeroSix).plus H
    rw [plus_none]
  | cons b l ih =>
    intro F H
    have e : sumS (splits (forestOf (b :: l))) F =
        (F .nil (forestOf (b :: l))).plus (sumS (splits (forestOf l)) fun p q ↦ F (.node b.c p) q) :=
      sumS_node b.c (forestOf l) F
    rw [e,plus_assoc,← ih]
    rfl

theorem inner_eq (l : List Root1) : ∀ F : Forest → Forest → Six,
    outerSum l F zeroSix = (F (forestOf l) .nil).plus (inner l F) := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons b l ih =>
    intro F
    change (F .nil (forestOf (b :: l))).plus (outerSum l (fun p q ↦ F (.node b.c p) q) zeroSix) = _
    rw [ih,← plus_assoc,plus_comm (F .nil _),plus_assoc]
    rfl

/-- The smaller promoted labels in the source are the proper prefixes. -/
theorem other_inner (l : List Root1) (F : Forest → Forest → Six) :
    sumSix (otherCuts none (forestOf l)) (fun p ↦ F p.1 p.2) = inner l F := by
  have m : (forestOf l,.nil) ∈ (splits (forestOf l)).toFinset := by simp [split_iff]
  have a := sum_erase m fun p : Forest × Forest ↦ F p.1 p.2
  rw [sum_list (split_nodup _)] at a
  have b := outer_eq l F zeroSix
  rw [plus_none,inner_eq,a] at b
  exact (plus_cancel b).symm

/-! ## 2. The source of a label with first root `a` and the other roots `l` -/

/-- `t * known` in the order of the evaluator. -/
def knownSum (a : Root1) (l : List Root1) (y : ℝ) : Six :=
  (((stateA none false (forestOf l) y τ).scale τ).cat (lastLocal (lastPrices (uEvent false a.c)) y τ)).plus
    (outerSum l (fun p q ↦ ((stateA none false q y τ).scale τ).cat
      (lastLocal (lastPrices (uEvent true (.node a.c p))) y τ))
        ((wholeLocal (wholePrices (labelObs none true (forestOf (a :: l)))) y τ).scale τ))

/-- The sum over the proper prefixes in the order of the evaluator. -/
def innerSum (a : Root1) (l : List Root1) (y : ℝ) : Six :=
  inner l fun p q ↦ ((stateA none false q y τ).scale τ).cat (stateK none true (.node a.c p) y τ)

theorem inner_scale (l : List Root1) : ∀ (A K : Forest → Six) (t : ℝ),
    (inner l fun p q ↦ ((A q).scale t).cat (K p)) = (inner l fun p q ↦ (A q).cat (K p)).scale t := by
  induction l with
  | nil =>
    intro _ _ t
    apply six_ext <;> simp [inner,zeroSix,Six.scale]
  | cons b l ih =>
    intro A K t
    change (((A (forestOf (b :: l))).scale t).cat (K .nil)).plus
      (inner l fun p q ↦ ((A q).scale t).cat (K (.node b.c p))) = _
    rw [ih A fun p ↦ K (.node b.c p),cat_out]
    change _ = (((A (forestOf (b :: l))).cat (K .nil)).plus
      (inner l fun p q ↦ (A q).cat (K (.node b.c p)))).scale t
    apply six_ext <;> simp only [Six.plus,Six.scale] <;> ring

theorem sumS_scale (L : List (Forest × Forest)) (A K : Forest → Six) (t : ℝ) :
    (sumS L fun p q ↦ ((A q).scale t).cat (K p)) = (sumS L fun p q ↦ (A q).cat (K p)).scale t := by
  induction L with
  | nil => apply six_ext <;> simp [sumS,zeroSix,Six.scale]
  | cons p L ih =>
    change (((A p.2).scale t).cat (K p.1)).plus (sumS L fun p q ↦ ((A q).scale t).cat (K p)) =
      (((A p.2).cat (K p.1)).plus (sumS L fun p q ↦ (A q).cat (K p))).scale t
    rw [ih,cat_out]
    apply six_ext <;> simp only [Six.plus,Six.scale] <;> ring

theorem nil_last (y : ℝ) : lastLocal (lastPrices (uEvent true .nil)) y τ = zeroSix := by
  have r := u_reads true .nil
  rw [show uFour true .nil = ⟨0,0,0,0⟩ by decide] at r
  have z₀ : uEvent true .nil .nil = 0 := r.none.trans Nat.cast_zero
  have z₁ : uEvent true .nil leaf = 0 := r.one.trans Nat.cast_zero
  have z₂ : uEvent true .nil twig = 0 := r.path.trans Nat.cast_zero
  have z₃ : uEvent true .nil two = 0 := r.pair.trans Nat.cast_zero
  apply six_ext <;> simp [lastLocal,lastPrices,z₀,z₁,z₂,z₃,Six.plus,Six.scale,zeroSix]

theorem known_sum (a : Root1) (l : List Root1) (y : ℝ) :
    (knownVector none (forestOf l) a.c y τ).scale τ = knownSum a l y := by
  have s : sumSix (splits (.node a.c (forestOf l))).toFinset (cutVector none y τ) =
      sumS (splits (forestOf l)) fun p q ↦ (stateA none false q y τ).cat
        (lastLocal (lastPrices (uEvent true (.node a.c p))) y τ) := by
    refine (sum_list (split_nodup _) fun p q ↦ (stateA none false q y τ).cat
      (lastLocal (lastPrices (uEvent true p)) y τ)).trans ?_
    rw [sumS_node,nil_last,cat_none,none_plus]
  unfold knownVector knownSum
  rw [s,outer_eq,sumS_scale _ (fun q ↦ stateA none false q y τ)
    (fun p ↦ lastLocal (lastPrices (uEvent true (.node a.c p))) y τ),cat_out]
  unfold endVector
  apply six_ext <;> simp only [Six.plus,Six.scale,forestOf] <;> ring

/-- The exact source in the order of the evaluator. -/
theorem source_sum (a : Root1) (l : List Root1) (y : ℝ) : sourceVector none (forestOf l) a.c y τ =
    ((stateW none false (forestOf (a :: l)) y τ).plus (innerSum a l y)).plus
      (((pureSix y τ).scale τ).cat (knownSum a l y)) := by
  have i : sumSix (otherCuts none (.node a.c (forestOf l))) (inside none y τ) =
      inner l fun p q ↦ (stateA none false q y τ).cat (stateK none true (.node a.c p) y τ) := by
    refine (other_inner (a :: l) fun p q ↦ (stateA none false q y τ).cat (stateK none true p y τ)).trans ?_
    change ((stateA none false (forestOf (a :: l)) y τ).cat (stateK none true .nil y τ)).plus _ = _
    rw [empty_promoted,cat_none,none_plus]
  have j := inner_scale l (fun q ↦ stateA none false q y τ) (fun p ↦ stateK none true (.node a.c p) y τ) τ
  unfold sourceVector innerSum
  dsimp only
  rw [i,j,known_sum]
  rfl

/-! ## 3. The two loops of the evaluator at one site -/

/-- Match each suffix to a `Quad` by `R`, empty suffix last. `SufRel` specializes this to `τ * A` at `f`. -/
def Sufs (R : Quad → Forest → Prop) : List Root1 → List Quad → Prop
  | [], Ts => ∃ T, Ts = [T] ∧ R T .nil
  | b :: l, T :: Ts => R T (forestOf (b :: l)) ∧ Sufs R l Ts
  | _ :: _, [] => False

theorem sufs_of {S : Sites} {m : Use} {R : Quad → Forest → Prop}
    (r : ∀ {u e}, StepRel S m none u e → R e.T u) {nilT : Quad} (hN : R nilT .nil) :
    ∀ {l : List Root1} {s : List Step}, Tails S m none l s → Sufs R l (s.map Step.T ++ [nilT])
  | [], [], _ => ⟨nilT,rfl,hN⟩
  | _ :: _, _ :: _, h => ⟨r h.1,sufs_of r hN h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- One join of the loop over the tests. `none` stands for a test with zero prices. -/
def addQ (E : Env) (m : Use) (T : Quad) (C : Option Quad) : Option Quad → Option Quad
  | some q => some (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g q)) (part g C)))
  | none => C

section Loops
variable (P : PackLaws) {E : Env} {m : Use} (hf : m.f = true) {n o : ℕ} {s : ℝ} (Z : KitRel n s E.f) (ho : o ≤ n)
include P hf Z ho

/-- The suffixes at the site `f`. -/
def SufRel (n o : ℕ) (s : ℝ) (T : Quad) (u : Forest) : Prop :=
  VecRel (Rel n o s) T.f (lift fun y ↦ (stateA none false u y τ).scale τ)

theorem fold_rel (l : List Root1) : ∀ (pf : Forest → Forest) (V : Quad) (B : ℝ → Six) (Ts Ps : List Quad),
    VecRel (Rel n o s) V.f (lift B) → Sufs (SufRel n o s) l Ts → Ps.length = l.length →
    (∀ i (h : i < Ps.length), VecRel (Rel n o s) (Ps[i]).f
      (lift fun y ↦ stateK none true (pf (forestOf (l.take i))) y τ)) →
    VecRel (Rel n o s) (foldCat E m V Ts Ps).f (lift fun y ↦ (B y).plus
      (inner l fun p q ↦ ((stateA none false q y τ).scale τ).cat (stateK none true (pf p) y τ))) := by
  induction l with
  | nil =>
    intro pf V B Ts Ps hV hT len _
    obtain ⟨T,rfl,_⟩ := hT
    obtain rfl : Ps = [] := List.eq_nil_of_length_eq_zero len
    exact vec_near P hV (.of_eq (funext fun y ↦ (plus_none (B y)).symm))
  | cons b l ih =>
    intro pf V B Ts Ps hV hT len hP
    cases Ts with
    | nil => exact hT.elim
    | cons T Ts =>
      cases Ps with
      | nil => simp at len
      | cons K Ps =>
        have h₀ := hP 0 (by simp)
        have q : VecRel (Rel n o s) (strictQ (on m E fun z g ↦ plusV z.p (g V) (catV z.p (g T) (g K)))).f
            (lift fun y ↦ (B y).plus (((stateA none false (forestOf (b :: l)) y τ).scale τ).cat
              (stateK none true (pf .nil) y τ))) := by
          rw [strictQ_eq]
          simp only [on,hf,Bool.cond_true]
          rw [Z.p]
          exact vec_plus P ho hV (vec_cat P Z.small ho hT.1 h₀)
        have g := ih (fun p ↦ pf (.node b.c p)) _ _ Ts Ps q hT.2 (by simpa using len) fun i h ↦
          hP (i+1) (by simpa using h)
        refine vec_near P g (.of_eq (funext fun y ↦ ?_))
        exact plus_assoc _ _ _

theorem may_join {T : Quad} {L C : Option Quad} {A X H : ℝ → Six} (hT : VecRel (Rel n o s) T.f (lift A))
    (hL : May n o s (part Quad.f L) X) (hC : May n o s (part Quad.f C) H) :
    May n o s (part Quad.f (addQ E m T C L)) fun y ↦ ((A y).cat (X y)).plus (H y) := by
  cases L with
  | none =>
    have e : (fun y ↦ ((A y).cat (X y)).plus (H y)) = H := funext fun y ↦ by
      rw [show X y = zeroSix from hL y,cat_none,none_plus]
    rw [e]
    exact hC
  | some q =>
    change VecRel (Rel n o s) (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g q)) (part g C))).f _
    rw [strictQ_eq]
    simp only [on,hf,Bool.cond_true]
    have r : VecRel (Rel n o s) (catV E.f.p T.f q.f) (lift fun y ↦ (A y).cat (X y)) := by
      rw [Z.p]
      exact vec_cat P Z.small ho hT hL
    cases C with
    | none => exact vec_near P r (.of_eq (funext fun y ↦ by rw [show H y = zeroSix from hC y,plus_none]))
    | some c =>
      change VecRel (Rel n o s) (plusV E.f.p (catV E.f.p T.f q.f) c.f) _
      rw [Z.p] at r ⊢
      exact vec_plus P ho r hC

/-- The inner loop of `knownQ`, with the last vector `whole`. -/
def goQ (E : Env) (m : Use) (whole : Option Quad) : List Quad → List (Option Quad) → Option Quad
  | T :: Ts, some L :: ps =>
    some (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g L)) (part g (goQ E m whole Ts ps))))
  | _ :: Ts, none :: ps => goQ E m whole Ts ps
  | _, _ => whole

theorem go_rel (l : List Root1) : ∀ (pf : Forest → Forest) (Ts : List Quad) (pre : List (Option Quad))
    (whole : Option Quad) (H : ℝ → Six), Sufs (SufRel n o s) l Ts → l.length < pre.length →
    (∀ i (h : i < pre.length), i ≤ l.length → May n o s (part Quad.f (pre[i]))
      fun y ↦ lastLocal (lastPrices (uEvent true (pf (forestOf (l.take i))))) y τ) →
    May n o s (part Quad.f whole) H →
    May n o s (part Quad.f (goQ E m whole Ts pre)) fun y ↦
      outerSum l (fun p q ↦ ((stateA none false q y τ).scale τ).cat
        (lastLocal (lastPrices (uEvent true (pf p))) y τ)) (H y) := by
  induction l with
  | nil =>
    intro pf Ts pre whole H hT len hP hW
    obtain ⟨T,rfl,hT⟩ := hT
    cases pre with
    | nil => simp at len
    | cons L pre =>
      have j := may_join P hf Z ho hT (hP 0 (by simp) le_rfl) hW
      cases L with
      | none => exact j
      | some q =>
        have e : goQ E m whole [] pre = whole := by unfold goQ; rfl
        change May n o s (some (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g q))
          (part g (goQ E m whole [] pre)))).f) _
        rw [e]
        exact j
  | cons b l ih =>
    intro pf Ts pre whole H hT len hP hW
    cases Ts with
    | nil => exact hT.elim
    | cons T Ts =>
      cases pre with
      | nil => simp at len
      | cons L pre =>
        have g := ih (fun p ↦ pf (.node b.c p)) Ts pre whole H hT.2 (by simpa using len) (fun i h le ↦
          hP (i+1) (by simpa using h) (by simpa using le)) hW
        have j := may_join P hf Z ho hT.1 (hP 0 (by simp) (Nat.zero_le _)) g
        cases L with
        | none => exact j
        | some q => exact j
end Loops

end
end Domino.Motif.Eight.Arith.Pack
