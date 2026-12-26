module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.SourceSums

/-! # One promoted parent and one promoted row at the line

The lemmas follow the loops of the evaluator at the site `l`. `promote_line` is one
prefix, `row_line` is one row at outer anchor zero. The anchor of a prefix is a premise of `promote_line`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual axisLine rowModel rowSix)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The two loops at the line -/

/-- `t * A` of a suffix at the line. -/
def SufL (k : Option ℕ) (T : Quad) (u : Forest) : Prop :=
  VecRel (Rel 2 2 actual.marker) T.l (lift fun y ↦ (rowL k u y).A.scale τ)

theorem sufs_line {m : Use} {k : Option ℕ} (hl : m.l = true) {nilT : Quad} (hN : SufL k nilT .nil) :
    ∀ {l : List Root1} {s : List Step}, LTails m k l s → Sufs (SufL k) l (s.map Step.T ++ [nilT])
  | [], [], _ => ⟨nilT,rfl,hN⟩
  | _ :: _, _ :: _, h => ⟨h.1.T hl,sufs_line hl hN h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section Loops
variable (P : PackLaws) {E : Env} {m : Use} (hl : m.l = true) (Z : KitRel 2 actual.marker E.l) {k : Option ℕ}
include P hl Z

/-- One turn of `foldCat`. -/
theorem fold_one {V T K : Quad} {A S B : ℝ → Six} (hV : VecRel (Rel 2 2 actual.marker) V.l (lift A))
    (hT : VecRel (Rel 2 2 actual.marker) T.l (lift S)) (hK : VecRel (Rel 2 2 actual.marker) K.l (lift B)) :
    VecRel (Rel 2 2 actual.marker) (strictQ (on m E fun z g ↦ plusV z.p (g V) (catV z.p (g T) (g K)))).l
      (lift fun y ↦ (A y).plus ((S y).cat (B y))) := by
  rw [strictQ_eq]
  simp only [on,hl,Bool.cond_true]
  rw [Z.p]
  exact vec_plus P le_rfl hV (vec_cat P Z.small le_rfl hT hK)

/-- Over the proper prefixes. The empty suffix is not used. -/
theorem fold_inner (l : List Root1) : ∀ (K : Forest → ℝ → Six) (V : Quad) (B : ℝ → Six) (Ts Ps : List Quad),
    VecRel (Rel 2 2 actual.marker) V.l (lift B) → Sufs (SufL k) l Ts → Ps.length = l.length →
    (∀ i (h : i < Ps.length), VecRel (Rel 2 2 actual.marker) (Ps[i]).l (lift (K (forestOf (l.take i))))) →
    VecRel (Rel 2 2 actual.marker) (foldCat E m V Ts Ps).l (lift fun y ↦ (B y).plus
      (inner l fun p q ↦ ((rowL k q y).A.scale τ).cat (K p y))) := by
  induction l with
  | nil =>
    intro K V B Ts Ps hV hT len _
    obtain ⟨T,rfl,_⟩ := hT
    obtain rfl : Ps = [] := List.eq_nil_of_length_eq_zero len
    exact vec_near P hV (.of_eq (funext fun y ↦ (plus_none (B y)).symm))
  | cons b l ih =>
    intro K V B Ts Ps hV hT len hP
    cases Ts with
    | nil => exact hT.elim
    | cons T Ts =>
      cases Ps with
      | nil => simp at len
      | cons K₀ Ps =>
        have g := ih (fun p ↦ K (.node b.c p)) _ _ Ts Ps (fold_one P hl Z hV hT.1 (hP 0 (by simp))) hT.2
          (by simpa using len) fun i h ↦ hP (i+1) (by simpa using h)
        refine vec_near P g (.of_eq (funext fun y ↦ ?_))
        exact plus_assoc _ _ _

/-- Over all prefixes. The last one is paired with the empty suffix. -/
theorem fold_outer (l : List Root1) : ∀ (K : Forest → ℝ → Six) (V : Quad) (B : ℝ → Six) (Ts Ps : List Quad),
    VecRel (Rel 2 2 actual.marker) V.l (lift B) → Sufs (SufL k) l Ts → Ps.length = l.length+1 →
    (∀ i (h : i < Ps.length), VecRel (Rel 2 2 actual.marker) (Ps[i]).l (lift (K (forestOf (l.take i))))) →
    VecRel (Rel 2 2 actual.marker) (foldCat E m V Ts Ps).l (lift fun y ↦ (B y).plus
      (outerSum l (fun p q ↦ ((rowL k q y).A.scale τ).cat (K p y)) zeroSix)) := by
  induction l with
  | nil =>
    intro K V B Ts Ps hV hT len hP
    obtain ⟨T,rfl,hT⟩ := hT
    cases Ps with
    | nil => simp at len
    | cons K₀ Ps =>
      obtain rfl : Ps = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
      refine vec_near P (fold_one P hl Z hV hT (hP 0 (by simp))) (.of_eq (funext fun y ↦ ?_))
      exact congrArg (Six.plus (B y)) (plus_none _).symm
  | cons b l ih =>
    intro K V B Ts Ps hV hT len hP
    cases Ts with
    | nil => exact hT.elim
    | cons T Ts =>
      cases Ps with
      | nil => simp at len
      | cons K₀ Ps =>
        have g := ih (fun p ↦ K (.node b.c p)) _ _ Ts Ps (fold_one P hl Z hV hT.1 (hP 0 (by simp))) hT.2
          (by simpa using len) fun i h ↦ hP (i+1) (by simpa using h)
        refine vec_near P g (.of_eq (funext fun y ↦ ?_))
        exact plus_assoc _ _ _

/-- One join of the loop over the tests. -/
theorem may_line {T : Quad} {L C : Option Quad} {A X H : ℝ → Six}
    (hT : VecRel (Rel 2 2 actual.marker) T.l (lift A)) (hL : May 2 2 actual.marker (part Quad.l L) X)
    (hC : May 2 2 actual.marker (part Quad.l C) H) :
    May 2 2 actual.marker (part Quad.l (addQ E m T C L)) fun y ↦ ((A y).cat (X y)).plus (H y) := by
  cases L with
  | none =>
    have e : (fun y ↦ ((A y).cat (X y)).plus (H y)) = H := funext fun y ↦ by
      rw [show X y = zeroSix from hL y,cat_none,none_plus]
    rw [e]
    exact hC
  | some q =>
    change VecRel (Rel 2 2 actual.marker)
      (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g q)) (part g C))).l _
    rw [strictQ_eq]
    simp only [on,hl,Bool.cond_true]
    have r : VecRel (Rel 2 2 actual.marker) (catV E.l.p T.l q.l) (lift fun y ↦ (A y).cat (X y)) := by
      rw [Z.p]
      exact vec_cat P Z.small le_rfl hT hL
    exact also_rel P Z le_rfl r hC

theorem go_line (l : List Root1) : ∀ (pf : Forest → Forest) (Ts : List Quad) (pre : List (Option Quad))
    (whole : Option Quad) (H : ℝ → Six), Sufs (SufL k) l Ts → l.length < pre.length →
    (∀ i (h : i < pre.length), i ≤ l.length → May 2 2 actual.marker (part Quad.l (pre[i]))
      fun y ↦ lastLocal (lastPrices (uEvent true (pf (forestOf (l.take i))))) y τ) →
    May 2 2 actual.marker (part Quad.l whole) H →
    May 2 2 actual.marker (part Quad.l (goQ E m whole Ts pre)) fun y ↦
      outerSum l (fun p q ↦ ((rowL k q y).A.scale τ).cat
        (lastLocal (lastPrices (uEvent true (pf p))) y τ)) (H y) := by
  induction l with
  | nil =>
    intro pf Ts pre whole H hT len hP hW
    obtain ⟨T,rfl,hT⟩ := hT
    cases pre with
    | nil => simp at len
    | cons L pre =>
      have j := may_line P hl Z hT (hP 0 (by simp) le_rfl) hW
      cases L with
      | none => exact j
      | some q =>
        have e : goQ E m whole [] pre = whole := by unfold goQ; rfl
        change May 2 2 actual.marker (some (strictQ (on m E fun z g ↦ also z (catV z.p (g T) (g q))
          (part g (goQ E m whole [] pre)))).l) _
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
        have j := may_line P hl Z hT.1 (hP 0 (by simp) (Nat.zero_le _)) g
        cases L with
        | none => exact j
        | some q => exact j

variable (K₁ : Keys E Kit.last) (K₂ : Keys E Kit.whole)
include K₁ K₂

/-- `t * known` of the label with first root `a` and the other roots `l`. -/
theorem known_line {a : Root1} {l : List Root1} {Ts : List Quad} {pre : List (Option Quad)}
    (hT : Sufs (SufL k) l Ts) (len : l.length < pre.length)
    (hP : ∀ i (h : i < pre.length), i ≤ l.length →
      pre[i] = tests E Kit.last (uFour true (.node a.c (forestOf (l.take i))))) :
    May 2 2 actual.marker (part Quad.l (knownQ E m (tests E Kit.last (uFour false a.c)) Ts pre
      (tests E Kit.whole (labelFour k true (forestOf (a :: l)))))) (knownL k a l) := by
  have W : May 2 2 actual.marker (part Quad.l (tests E Kit.whole (labelFour k true (forestOf (a :: l)))))
      fun y ↦ (wholeLocal (wholePrices (labelObs k true (forestOf (a :: l)))) y τ).scale τ := by
    rw [part_l K₂]
    exact Z.whole k true (forestOf (a :: l))
  have F : May 2 2 actual.marker (part Quad.l (tests E Kit.last (uFour false a.c)))
      fun y ↦ lastLocal (lastPrices (uEvent false a.c)) y τ := by
    rw [part_l K₁]
    exact Z.last false a.c
  have g := go_line P hl Z l (.node a.c) Ts pre _ _ hT len (fun i h le ↦ by
    rw [hP i h le,part_l K₁]
    exact Z.last true _) W
  have ne : ∃ T Ts', Ts = T :: Ts' ∧ SufL k T (forestOf l) := by
    cases l with
    | nil =>
      obtain ⟨T,e,h⟩ := hT
      exact ⟨T,[],e,h⟩
    | cons b l =>
      cases Ts with
      | nil => exact hT.elim
      | cons T Ts => exact ⟨T,Ts,rfl,hT.1⟩
  obtain ⟨T,Ts',rfl,h⟩ := ne
  rw [knownQ_eq]
  exact may_line P hl Z h F g
end Loops

/-! ## 2. One undepthed promoted parent -/

/-- The site `l` of one promoted parent, with its own anchor. -/
theorem promote_l (E : Env) {m : Use} (hl : m.l = true) (anch : Pk) (nilT : Quad) (a : Root1) (l : List Root1)
    (pre : List (Option Quad)) (e : Step) (r : List Step) (Ps : List Quad) :
    let Ts := r.map Step.T ++ [nilT]
    let kn := knownQ E m (tests E Kit.last (uFour false a.c)) Ts pre (tests E Kit.whole (uFour true (forestOf (a :: l))))
    let V := (withKnown E m (foldCat E m e.W Ts Ps) kn).l
    (promote E m anch nilT (a :: l) pre (e :: r) Ps).P.l = tightV E.l.p (also E.l (E.l.parent E.l.none V
      (valueAt E.l E.l.none.inv (E.l.dot E.l.none.top V) (promote E m anch nilT (a :: l) pre (e :: r) Ps).b))
        (part Quad.l kn)) := by
  dsimp only
  unfold promote
  simp only [strictQ_eq,Pk.strict_eq,hl,Bool.cond_true]

section Rows
variable (P : PackLaws) {E : Env} (H : LineEnv E) (K₁ : Keys E Kit.last) (K₂ : Keys E Kit.whole) {mn m : Use}
  (hn : mn.l = true) (hl : m.l = true)
include P H K₁ K₂ hn hl

omit K₁ K₂ hn in
/-- `withKnown` adds the feedback times the known vector. -/
theorem feed_line {V : Quad} {kn : Option Quad} {B K : ℝ → Six} (hV : VecRel (Rel 2 2 actual.marker) V.l (lift B))
    (hK : May 2 2 actual.marker (part Quad.l kn) K) :
    VecRel (Rel 2 2 actual.marker) (withKnown E m V kn).l
      (lift fun y ↦ (B y).plus (((pureSix y τ).scale τ).cat (K y))) := by
  have hN : VecRel (Rel 2 2 actual.marker) E.l.tpure (lift fun y ↦ (pureSix y τ).scale τ) := H.tpure
  cases kn with
  | none =>
    change VecRel (Rel 2 2 actual.marker) (strictQ (on m E fun z g ↦ tightV z.p (g V))).l _
    rw [strictQ_eq]
    simp only [on,hl,Bool.cond_true]
    rw [H.kit.p]
    exact vec_tight P (vec_near P hV (.of_eq (funext fun y ↦ by
      rw [show K y = zeroSix from hK y,cat_none,plus_none])))
  | some q =>
    change VecRel (Rel 2 2 actual.marker) (strictQ (on m E fun z g ↦
      tightV z.p (plusV z.p (g V) (catV z.p z.tpure (g q))))).l _
    rw [strictQ_eq]
    simp only [on,hl,Bool.cond_true]
    rw [H.kit.p]
    exact vec_tight P (vec_plus P le_rfl hV (vec_cat P H.kit.small le_rfl hN hK))

/-- ONE PROMOTED PARENT at the line. `Ps` are the parents of the proper prefixes. The anchor of the label is given. -/
theorem promote_line (B : LineBlk none E.l.none) {a : Root1} {l : List Root1} {e : Step} {r : List Step}
    {nilT : Quad} {pre : List (Option Quad)} {Ps : List Quad} (anch : Pk) (hS : LTails mn none (a :: l) (e :: r))
    (hN : SufL none nilT .nil) (len : l.length < pre.length)
    (hP : ∀ i (h : i < pre.length), i ≤ l.length →
      pre[i] = tests E Kit.last (uFour true (.node a.c (forestOf (l.take i)))))
    (lp : Ps.length = l.length) (hK : ∀ i (h : i < Ps.length), VecRel (Rel 2 2 actual.marker) (Ps[i]).l
      (lift (promL (.node a.c (forestOf (l.take i)))))) {s : ℝ}
    (hb : Rel 1 1 s (promote E m anch nilT (a :: l) pre (e :: r) Ps).b
      fun _ ↦ anchored none true (forestOf (a :: l)) τ) :
    VecRel (Rel 2 2 actual.marker) (promote E m anch nilT (a :: l) pre (e :: r) Ps).P.l
      (lift (promL (forestOf (a :: l)))) := by
  have hT := sufs_line hn hN hS.2
  have F := fold_inner P hl H.kit l (fun p ↦ promL (.node a.c p)) e.W _ _ Ps (hS.1.W hn) hT lp hK
  have M := known_line P hl H.kit (k := none) K₁ K₂ (a := a) hT len hP
  rw [labelFour_none] at M
  have V := feed_line P H hl F M
  have V' : VecRel (Rel 2 2 actual.marker) _
      (lift fun y ↦ frozenSource (axisLine y) none (forestOf l) a.c fun p ↦ promL p y) :=
    vec_near P V (.of_eq (funext fun y ↦ (source_none a l y).symm))
  rw [← show (fun y ↦ (frozenVector (axisLine y) none (forestOf l) a.c).scale τ) = knownL none a l from
    funext (known_line_sum none a l)] at M
  have t := vec_tight P (tail_line P H.kit B V' hb M)
  rw [promote_l E hl anch nilT a l pre e r Ps,H.kit.p]
  exact vec_near P t (.of_eq (funext fun y ↦ (promL_node a.c (forestOf l) y).symm))
end Rows

/-! ## 3. One row at outer anchor zero -/

/-- The packed zero is the exact outer anchor zero. -/
theorem nil_mark (P : PackLaws) : Rel 1 1 actual.marker .nil fun _ ↦ 0 :=
  P.covers_sound (n := 1) (a := (0 : Ser 1 Num)) le_rfl (serGerm (n := 1) le_rfl one_pos marker_sound).sound.zero
    (by decide +kernel)

/-- The promoted row that `atDepth` returns with site `d` off and the line on. `s` is the first step and `r` are the others. -/
def promRow (E : Env) (m : Use) (a : Root1) (l : List Root1) (pre : List (Option Quad)) (Ps : List Quad) (d : ℕ)
    (nilT : Quad) (s : Step) (r : List Step) : V6 :=
  let Ts := r.map Step.T ++ [nilT]
  let kn := knownQ E m (tests E Kit.last (uFour false a.c)) Ts pre
    (tests E Kit.whole (labelFour (some d) true (forestOf (a :: l))))
  let V := tightV E.l.p (foldCat E m s.W Ts Ps).l
  strictV (also E.l (E.l.parent E.l.some V (valueAt E.l E.l.some.inv (E.l.dot E.l.some.top V) .nil))
    (part Quad.l kn))

section Row
variable (P : PackLaws) {E : Env} (H : LineEnv E) (K₁ : Keys E Kit.last) (K₂ : Keys E Kit.whole) {md m : Use}
  (hn : md.l = true) (hl : m.l = true)
include P H K₁ K₂ hn hl

/-- THE ROW AT OUTER ANCHOR ZERO, value and slope at the marker. `Ps` are the parents of all prefixes. -/
theorem row_line (B : LineBlk (some 0) E.l.some) {a : Root1} {l : List Root1} {e : Step} {r : List Step} {d : ℕ}
    {nilT : Quad} {pre : List (Option Quad)} {Ps : List Quad} (hS : LTails md (some d) (a :: l) (e :: r))
    (hN : SufL (some d) nilT .nil) (len : l.length < pre.length)
    (hP : ∀ i (h : i < pre.length), i ≤ l.length →
      pre[i] = tests E Kit.last (uFour true (.node a.c (forestOf (l.take i)))))
    (lp : Ps.length = l.length+1) (hK : ∀ i (h : i < Ps.length), VecRel (Rel 2 2 actual.marker) (Ps[i]).l
      (lift (promL (.node a.c (forestOf (l.take i)))))) :
    VecRel (Rel 2 2 actual.marker) (promRow E m a l pre Ps d nilT e r)
      (lift fun y ↦ rowSix 0 (axisLine y) d (forestOf (a :: l))) := by
  have hT := sufs_line hn hN hS.2
  have F := fold_outer P hl H.kit l (fun p ↦ promL (.node a.c p)) e.W _ _ Ps (hS.1.W hn) hT lp hK
  have M := known_line P hl H.kit (k := some d) K₁ K₂ (a := a) hT len hP
  have V : VecRel (Rel 2 2 actual.marker) (tightV E.l.p (foldCat E m e.W (r.map Step.T ++ [nilT]) Ps).l)
      (lift fun y ↦ frozenSource (axisLine y) (some d) (forestOf l) a.c fun p ↦ promL p y) := by
    rw [H.kit.p]
    exact vec_tight P (vec_near P F (.of_eq (funext fun y ↦ (source_deep d a l y).symm)))
  rw [← show (fun y ↦ (frozenVector (axisLine y) (some d) (forestOf l) a.c).scale τ) = knownL (some d) a l from
    funext (known_line_sum (some d) a l)] at M
  have t := tail_line P H.kit B V (nil_mark P) M
  unfold promRow
  rw [strictV_eq]
  exact vec_near P t (.of_eq (funext fun y ↦ (row_node 0 d a.c (forestOf l) y).symm))
end Row

end
end Domino.Motif.Eight.Arith.Pack
