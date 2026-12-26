module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.OnePrefix

/-! # Every prefix of a label, and the undepthed promoted anchors

`prefixes_rel` is the induction over the prefixes. After `j` steps the parents of the
first `j` prefixes hold at the orders `S.nf-1, …, S.nf-j`, one order for each root, and `marks` holds their anchors.
`marks_rel` is the form for the call that `label` makes. The constants stay arbitrary here. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

theorem length_nodes : ∀ l : List Root1, l.length ≤ nodes (forestOf l)
  | [] => Nat.zero_le _
  | a :: l => by
    have h := length_nodes l
    have e : nodes (forestOf (a :: l)) = nodes a.c+nodes (forestOf l)+1 := rfl
    rw [List.length_cons,e]
    omega

theorem take_nodes : ∀ (l : List Root1) (j : ℕ), nodes (forestOf (l.take j)) ≤ nodes (forestOf l)
  | [], j => by rw [List.take_nil]
  | _ :: _, 0 => Nat.zero_le _
  | a :: l, j+1 => by
    have h := take_nodes l j
    have e : nodes (forestOf (a :: l)) = nodes a.c+nodes (forestOf l)+1 := rfl
    have e' : nodes (forestOf ((a :: l).take (j+1))) = nodes a.c+nodes (forestOf (l.take j))+1 := rfl
    omega

/-- What is known after `j` prefixes of the list `L` of roots: `Ps` are their parents and `mk` their anchors. -/
structure PrefRel (S : Sites) (L : List Root1) (j : ℕ) (Ps : List Quad) (mk : List Pk) : Prop where
  lp : Ps.length = j
  lm : mk.length = j
  parent : ∀ i (h : i < Ps.length), VecRel (Rel S.nf (S.nf-(i+1)) S.f) (Ps[i]).f
    (lift fun y ↦ stateK none true (forestOf (L.take (i+1))) y τ)
  mark : ∀ i (h : i < mk.length), Rel 1 1 redAt (mk[i]) fun _ ↦ anchored none true (forestOf (L.take (i+1))) τ

/-- One turn of the loop `prefixes`, without its matches. -/
theorem prefixes_succ (E : Env) (m m' : Use) (nilT : Quad) (L : List Root1) (pre : List (Option Quad)) (k j : ℕ)
    (gs : List (List Pk)) (gm : List Pk) (Ps : List Quad) (sg : List (List Pk)) (mk : List Pk) (T : List Step)
    {s : Step} {r : List Step} (e : runs E m nilT (L.take j) (gs.headD []) = s :: r) :
    prefixes E m m' nilT L pre (k+1) j gs gm Ps sg mk T =
      prefixes E m m' nilT L pre k (j+1) gs.tail gm.tail
        (Ps ++ [(promote E m' (gm.headD .nil) nilT (L.take j) pre (s :: r) Ps).P]) (sg ++ [(s :: r).map Step.b])
        (mk ++ [(promote E m' (gm.headD .nil) nilT (L.take j) pre (s :: r) Ps).b]) (s :: r) := by
  rw [prefixes,e]

section Prefixes
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (zero : siteDiv none τ S.f = 0)
  (B : BlkRel S.nf S.f E.f.none) {mn m : Use} (hr : mn.r = true) (hn : mn.f = true) (hf : m.f = true)
  {nilT : Quad} (hN : QRel S mn 1 nilT fun y ↦ (stateA none false .nil y τ).scale τ) {L : List Root1}
  (hL : ∀ a ∈ L, QRel S mn (nodes a.c) a.C fun y ↦ stateK none false a.c y τ)
  (lt : nodes (forestOf L) < S.n) (le : L.length ≤ S.nf)
include P H zero B hr hn hf hN hL lt le

omit hr in
/-- THE STEP. The prefix of `j+1` roots, from the parents of the shorter ones. -/
theorem prefix_step {j : ℕ} (hj : j < L.length) {Ps : List Quad} {mk : List Pk} (h : PrefRel S L j Ps mk)
    {e : Step} {r : List Step} (hS : Tails S mn none (L.take (j+1)) (e :: r)) (anch : Pk) :
    PrefRel S L (j+1) (Ps ++ [(promote E m anch nilT (L.take (j+1)) (preTests E L) (e :: r) Ps).P])
      (mk ++ [(promote E m anch nilT (L.take (j+1)) (preTests E L) (e :: r) Ps).b]) := by
  cases L with
  | nil => simp at hj
  | cons a l =>
    have ht : (a :: l).take (j+1) = a :: l.take j := rfl
    have hl : j ≤ l.length := by simpa using Nat.lt_succ_iff.mp hj
    have lj : (l.take j).length = j := by rw [List.length_take,Nat.min_eq_left hl]
    have tk {i : ℕ} (hi : i ≤ j) : (l.take j).take i = l.take i := by rw [List.take_take,Nat.min_eq_left hi]
    have lq : (preTests E (a :: l)).length = l.length+1 := by simp [preTests]
    rw [ht] at hS ⊢
    have R := promote_rel P H zero B hn hf (o := S.nf-j) (by simp at le; omega) (Nat.sub_le _ _) anch hS hN
      (pre := preTests E (a :: l)) (Ps := Ps) (by omega) (fun i hi hle ↦ by
        rw [lj] at hle
        rw [tk hle]
        simp [preTests,forestOf]) (by rw [h.lp,lj]) (fun i hi ↦ by
        have q := h.parent i hi
        have hi' : i < j := h.lp ▸ hi
        rw [tk (by omega)]
        exact vec_weaken P q (by omega))
    refine ⟨by simp [h.lp],by simp [h.lm],fun i hi ↦ ?_,fun i hi ↦ ?_⟩
    · by_cases c : i < Ps.length
      · rw [List.getElem_append_left c]
        exact h.parent i c
      have ei : i = j := by
        have := h.lp
        simp at hi
        omega
      subst ei
      rw [List.getElem_append_right (by omega)]
      simp only [h.lp,Nat.sub_self,List.getElem_cons_zero]
      exact R.2
    by_cases c : i < mk.length
    · rw [List.getElem_append_left c]
      exact h.mark i c
    have ei : i = j := by
      have := h.lm
      simp at hi
      omega
    subst ei
    rw [List.getElem_append_right (by omega)]
    simp only [h.lm,Nat.sub_self,List.getElem_cons_zero]
    exact R.1

/-- Given the first `j` results, complete `PrefRel` for all nonempty prefixes when `nodes (forestOf L) < S.n` and `L.length ≤ S.nf`. -/
theorem prefixes_rel : ∀ (k j : ℕ) (gs : List (List Pk)) (gm : List Pk) (Ps : List Quad) (sg : List (List Pk))
    (mk : List Pk) (T : List Step), k+j = L.length → PrefRel S L j Ps mk →
    PrefRel S L L.length (prefixes E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T).2.1
      (prefixes E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T).2.2.2 := by
  intro k
  induction k with
  | zero =>
    intro j gs gm Ps sg mk T e h
    obtain rfl : j = L.length := by omega
    rw [prefixes]
    exact h
  | succ k ih =>
    intro j gs gm Ps sg mk T e h
    have hj : j < L.length := by omega
    have R := runs_rel P H mn hr hN (L.take (j+1)) (fun a ha ↦ hL a (List.mem_of_mem_take ha))
      (lt_of_le_of_lt (take_nodes L (j+1)) lt) (gs.headD [])
    cases c : runs E mn nilT (L.take (j+1)) (gs.headD []) with
    | nil =>
      rw [c] at R
      cases L with
      | nil => simp at hj
      | cons a l => exact False.elim R
    | cons s r =>
      rw [c] at R
      rw [prefixes_succ E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T c]
      exact ih (j+1) _ _ _ _ _ _ (by omega) (prefix_step P H zero B hn hf hN hL lt le hj h R _)
end Prefixes

/-! ## The form for a label -/

section Label
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (zero : siteDiv none τ S.f = 0)
  (B : BlkRel S.nf S.f E.f.none)
include P H zero B

/-- EVERY ENTRY OF `marks` AND EVERY PROMOTED PARENT, for the call of `prefixes` that `label` makes. The entry `i`
belongs to the first `i+1` roots of the label. -/
theorem marks_rel {mn mp : Use} (hr : mn.r = true) (hn : mn.f = true) (hf : mp.f = true) (gs : List (List Pk))
    (gm : List Pk) (u : Forest) (lt : nodes u < S.n) (le : nodes u ≤ S.nf) :
    let L := rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u
    let o := prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 gs gm [] [] [] []
    forestOf L = u ∧ PrefRel S L L.length o.2.1 o.2.2.2 := by
  obtain ⟨e,r⟩ := roots_rel P H ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  refine ⟨e,prefixes_rel P H zero B hr hn hf (nil_rel P H mn).T (fun a ha ↦ (r a ha).mono (fun _ ↦ rfl) id id)
    (by rw [e]; exact lt) ((length_nodes _).trans (by rw [e]; exact le)) _ 0 gs gm [] [] [] [] rfl ?_⟩
  exact ⟨rfl,rfl,fun i h ↦ (Nat.not_lt_zero i h).elim,fun i h ↦ (Nat.not_lt_zero i h).elim⟩

/-- THE LAST ENTRY OF `marks` belongs to the label itself. -/
theorem last_mark {mn mp : Use} (hr : mn.r = true) (hn : mn.f = true) (hf : mp.f = true) (gs : List (List Pk))
    (gm : List Pk) (u : Forest) (ne : u ≠ .nil) (lt : nodes u < S.n) (le : nodes u ≤ S.nf) :
    let L := rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u
    Rel 1 1 redAt ((prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 gs gm [] [] [] []).2.2.2.getLastD
      .nil) fun _ ↦ anchored none true u τ := by
  obtain ⟨e,R⟩ := marks_rel P H zero B hr hn hf gs gm u lt le
  revert e R
  dsimp only
  generalize rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u = L
  intro e R
  have pos : 0 < L.length := by
    rcases Nat.eq_zero_or_pos L.length with z|z
    · rw [List.eq_nil_of_length_eq_zero z] at e
      exact (ne e.symm).elim
    exact z
  revert R
  generalize (prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 gs gm [] [] [] []).2.2.2 = mk
  intro R
  have lm := R.lm
  have q := R.mark (L.length-1) (by omega)
  have t : L.take (L.length-1+1) = L := by rw [Nat.sub_add_cancel pos,List.take_length]
  rw [t,e] at q
  have g : mk.getLastD .nil = mk[L.length-1]'(by omega) := by
    have n : mk ≠ [] := fun z ↦ by simp [z] at lm; omega
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getLast_of_ne_nil n,Option.getD_some,List.getLast_eq_getElem]
    congr 1
    omega
  rw [g]
  exact q

/-- The same entry in the output of `label`, for every table and every choice of the other sites. -/
theorem label_mark {mn mp : Use} (md mq : Use) (hr : mn.r = true) (hn : mn.f = true) (hf : mp.f = true) (T : Table)
    (u : Forest) (ne : u ≠ .nil) (lt : nodes u < S.n) (le : nodes u ≤ S.nf) :
    Rel 1 1 redAt ((label E mn md mp mq T u).table.marks.getLastD .nil) fun _ ↦ anchored none true u τ :=
  last_mark P H zero B hr hn hf T.segs T.marks u ne lt le
end Label

end
end Domino.Motif.Eight.Arith.Pack
