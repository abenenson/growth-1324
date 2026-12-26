module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.SourceSums

/-! # One prefix of the packed evaluator encloses one promoted label

`source_sum` in `SourceSums` expands the source, `known_may` treats the known vector and `promote_rel` gives the step. Starting
from the parents of the shorter prefixes at order `o+1` it gives the anchor, and the parent at order `o`. Only the site
`f`, the zero of the undepthed divisor, is followed. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-- `join` of `knownQ`. -/
def joinQ (E : Env) (m : Use) (q L : Quad) (o : Option Quad) : Option Quad :=
  some (strictQ (on m E fun z g ↦ also z (catV z.p (g q) (g L)) (part g o)))

theorem go_eq (E : Env) (m : Use) (whole : Option Quad) : ∀ (Ts : List Quad) (pre : List (Option Quad)),
    knownQ.go whole (joinQ E m) Ts pre = goQ E m whole Ts pre
  | [], pre => by rw [knownQ.go,goQ] <;> simp
  | _ :: _, [] => by rw [knownQ.go,goQ] <;> simp
  | T :: Ts, some L :: ps => by
    rw [knownQ.go,goQ,go_eq E m whole Ts ps]
    rfl
  | _ :: Ts, none :: ps => by
    rw [knownQ.go,goQ,go_eq E m whole Ts ps]

theorem knownQ_eq (E : Env) (m : Use) (first : Option Quad) (T : Quad) (Ts : List Quad)
    (pre : List (Option Quad)) (whole : Option Quad) : knownQ E m first (T :: Ts) pre whole =
      addQ E m T (goQ E m whole (T :: Ts) pre) first := by
  rw [← go_eq]
  cases first <;> rfl

section Step
variable (P : PackLaws) {E : Env} {m : Use} (hf : m.f = true) {n o : ℕ} {s : ℝ} (Z : KitRel n s E.f) (ho : o ≤ n)
  (K₁ : Keys E Kit.last) (K₂ : Keys E Kit.whole)
include P hf Z ho K₁ K₂

/-- `t * known` of the label with first root `a` and the other roots `l`. -/
theorem known_may {a : Root1} {l : List Root1} {Ts : List Quad} {pre : List (Option Quad)}
    (hT : Sufs (SufRel n o s) l Ts) (len : l.length < pre.length)
    (hP : ∀ i (h : i < pre.length), i ≤ l.length →
      pre[i] = tests E Kit.last (uFour true (.node a.c (forestOf (l.take i))))) :
    May n o s (part Quad.f (knownQ E m (tests E Kit.last (uFour false a.c)) Ts pre
      (tests E Kit.whole (uFour true (forestOf (a :: l)))))) (knownSum a l) := by
  have W : May n o s (part Quad.f (tests E Kit.whole (uFour true (forestOf (a :: l)))))
      fun y ↦ (wholeLocal (wholePrices (labelObs none true (forestOf (a :: l)))) y τ).scale τ := by
    rw [(part_tests K₂ _).2.1]
    exact May.weaken P (Z.whole none true (forestOf (a :: l))) ho
  have F : May n o s (part Quad.f (tests E Kit.last (uFour false a.c)))
      fun y ↦ lastLocal (lastPrices (uEvent false a.c)) y τ := by
    rw [(part_tests K₁ _).2.1]
    exact May.weaken P (Z.last false a.c) ho
  have g := go_rel P hf Z ho l (.node a.c) Ts pre _ _ hT len (fun i h le ↦ by
    rw [hP i h le,(part_tests K₁ _).2.1]
    exact May.weaken P (Z.last true _) ho) W
  have ne : ∃ T Ts', Ts = T :: Ts' ∧ VecRel (Rel n o s) T.f
      (lift fun y ↦ (stateA none false (forestOf l) y τ).scale τ) := by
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
  exact may_join P hf Z ho h F g

omit K₁ K₂ in
/-- `withKnown` adds the feedback times the known vector. -/
theorem with_known {V : Quad} {kn : Option Quad} {B H : ℝ → Six} (hV : VecRel (Rel n o s) V.f (lift B))
    (hK : May n o s (part Quad.f kn) H) {N : ℝ → Six} (hN : VecRel (Rel n o s) E.f.tpure (lift N)) :
    VecRel (Rel n o s) (withKnown E m V kn).f (lift fun y ↦ (B y).plus ((N y).cat (H y))) := by
  cases kn with
  | none =>
    change VecRel (Rel n o s) (strictQ (on m E fun z g ↦ tightV z.p (g V))).f _
    rw [strictQ_eq]
    simp only [on,hf,Bool.cond_true]
    rw [Z.p]
    exact vec_tight P (vec_near P hV (.of_eq (funext fun y ↦ by
      rw [show H y = zeroSix from hK y,cat_none,plus_none])))
  | some q =>
    change VecRel (Rel n o s) (strictQ (on m E fun z g ↦
      tightV z.p (plusV z.p (g V) (catV z.p z.tpure (g q))))).f _
    rw [strictQ_eq]
    simp only [on,hf,Bool.cond_true]
    rw [Z.p]
    exact vec_tight P (vec_plus P ho hV (vec_cat P Z.small ho hN hK))
end Step

/-- An optional vector is added, or its value is zero. -/
theorem also_rel (P : PackLaws) {n o : ℕ} {s : ℝ} {z : Kit} (Z : KitRel n s z) (ho : o ≤ n) {W : V6}
    {c : Option V6} {A H : ℝ → Six} (hW : VecRel (Rel n o s) W (lift A)) (hC : May n o s c H) :
    VecRel (Rel n o s) (also z W c) (lift fun y ↦ (A y).plus (H y)) := by
  cases c with
  | none => exact vec_near P hW (.of_eq (funext fun y ↦ by rw [show H y = zeroSix from hC y,plus_none]))
  | some c =>
    change VecRel (Rel n o s) (plusV z.p W c) _
    rw [Z.p]
    exact vec_plus P ho hW hC

/-- The site `f` of one promoted row, and its anchor. -/
theorem promote_eq (E : Env) {m : Use} (hf : m.f = true) (anch : Pk) (nilT : Quad) (a : Root1) (l : List Root1)
    (pre : List (Option Quad)) (e : Step) (r : List Step) (Ps : List Quad) :
    let Ts := r.map Step.T ++ [nilT]
    let kn := knownQ E m (tests E Kit.last (uFour false a.c)) Ts pre (tests E Kit.whole (uFour true (forestOf (a :: l))))
    let V := (withKnown E m (foldCat E m e.W Ts Ps) kn).f
    let b := markOf E.one E.f (E.f.dot E.f.none.top V)
    (promote E m anch nilT (a :: l) pre (e :: r) Ps).b = b ∧
      (promote E m anch nilT (a :: l) pre (e :: r) Ps).P.f = tightV E.f.p (also E.f (E.f.parent E.f.none V
        (valueAtZero E.f E.f.none.inv (E.f.dot E.f.none.top V) b)) (part Quad.f kn)) := by
  dsimp only
  unfold promote
  simp only [strictQ_eq,Pk.strict_eq,hf,Bool.cond_true]
  exact ⟨trivial,trivial⟩

section Promote
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (zero : siteDiv none τ S.f = 0)
  (B : BlkRel S.nf S.f E.f.none) {mn m : Use} (hn : mn.f = true) (hf : m.f = true)
include P H zero B hn hf

/-- ONE PROMOTED ROW. `Ps` are the parents of the proper prefixes at order `o`. The anchor needs `0 < o`, and the parent
holds at order `o-1`. -/
theorem promote_rel {a : Root1} {l : List Root1} {e : Step} {r : List Step} {nilT : Quad} {pre : List (Option Quad)}
    {Ps : List Quad} {o : ℕ} (pos : 0 < o) (ho : o ≤ S.nf) (anch : Pk)
    (hS : Tails S mn none (a :: l) (e :: r))
    (hN : QRel S mn 1 nilT fun y ↦ (stateA none false .nil y τ).scale τ) (len : l.length < pre.length)
    (hP : ∀ i (h : i < pre.length), i ≤ l.length →
      pre[i] = tests E Kit.last (uFour true (.node a.c (forestOf (l.take i)))))
    (lp : Ps.length = l.length) (hK : ∀ i (h : i < Ps.length), VecRel (Rel S.nf o S.f) (Ps[i]).f
      (lift fun y ↦ stateK none true (.node a.c (forestOf (l.take i))) y τ)) :
    Rel 1 1 redAt (promote E m anch nilT (a :: l) pre (e :: r) Ps).b
        (fun _ ↦ anchored none true (forestOf (a :: l)) τ) ∧
      VecRel (Rel S.nf (o-1) S.f) (promote E m anch nilT (a :: l) pre (e :: r) Ps).P.f
        (lift fun y ↦ stateK none true (forestOf (a :: l)) y τ) := by
  have hT : Sufs (SufRel S.nf o S.f) l (r.map Step.T ++ [nilT]) :=
    sufs_of (fun h ↦ vec_weaken P (h.T.f hn) ho) (vec_weaken P (hN.f hn) ho) hS.2
  have W : VecRel (Rel S.nf o S.f) e.W.f (lift fun y ↦ stateW none false (forestOf (a :: l)) y τ) :=
    vec_weaken P (hS.1.W.f hn) ho
  have F := fold_rel P hf H.f ho l (.node a.c) e.W _ _ Ps W hT lp hK
  have M := known_may P hf H.f ho H.last H.whole (a := a) hT len hP
  have V := with_known P hf H.f ho F M (vec_weaken P H.nf.tpure ho)
  have V' : VecRel (Rel S.nf o S.f) _ (lift fun y ↦ sourceVector none (forestOf l) a.c y τ) :=
    vec_near P V (by
      filter_upwards [Ioo_mem_nhds H.mf.1 H.mf.2] with y hy
      have z : stateA none false .nil y τ = pureSix y τ := actual.cert.turn.end_blank actual.cert.off hy
      rw [source_sum,z]
      rfl)
  obtain ⟨e₁,e₂⟩ := promote_eq E hf anch nilT a l pre e r Ps
  have b := promoted_mark P H.f B H.mf zero (r := redAt) pos ho V'
  rw [← H.one] at b
  rw [← e₁] at b e₂
  refine ⟨b,?_⟩
  rw [e₂]
  have le : o-1+1 ≤ S.nf := by omega
  have hv : VecRel (Rel S.nf (o-1+1) S.f) _ (lift fun y ↦ sourceVector none (forestOf l) a.c y τ) :=
    vec_weaken P V' (by omega)
  have x := promoted_value P H.f B H.mf le hv b
  have u := up_rel P H.f B (Nat.le_of_succ_le le) (vec_weaken P hv (Nat.le_succ _)) x
  have q := also_rel P H.f (Nat.le_of_succ_le le) u (May.weaken P M (Nat.sub_le o 1))
  rw [H.f.p]
  refine vec_near P (vec_tight P q) ?_
  filter_upwards [Ioo_mem_nhds H.mf.1 H.mf.2] with y hy
  rw [← known_sum]
  exact (parent_split hy (forestOf l) a.c).symm
end Promote

end
end Domino.Motif.Eight.Arith.Pack
