module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.OneParent
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedAnchor.AllPrefixes
public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabel

/-! # Every promoted row that `label` returns

The evaluator is unchanged. `MarkLaw` is the premise about the prefixes: every
undepthed promoted anchor of a prefix. `prefixes_line` is the induction over the prefixes at the line, and `label_prom`
the statement about the output of `label`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual axisLine rowModel rowSix)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Premises -/

/-- The sites and the constants of the evaluator, without the promoted blocks. -/
def LineData (E : Env) : Prop := ∃ S : Sites, S.n = 19 ∧ EnvRel S E ∧ NilsRel S E ∧ LineEnv E ∧ LineNils E

/-- The entry `i` of `marks` belongs to the first `i+1` roots. A missing entry is refused, it is not a zero. -/
def MarkLaw (E : Env) (N : ℕ) : Prop :=
  ∀ (mn mp : Use) (gs : List (List Pk)) (gm : List Pk) (u : Forest), mn.r = true → mn.f = true → mp.f = true →
    nodes u ≤ N →
    let L := rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u
    ∀ i < L.length, ∃ b, (prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 gs gm [] [] [] []).2.2.2[i]? =
      some b ∧ Rel 1 1 redAt b fun _ ↦ anchored none true (forestOf (L.take (i+1))) τ

/-- The two promoted blocks at the line. -/
structure LineBlocks (E : Env) : Prop where
  none : LineBlk none E.l.none
  some : LineBlk (some 0) E.l.some

/-! ## 2. The prefixes -/

/-- The anchors that are already listed stay where they are. -/
theorem marks_keep (E : Env) (m m' : Use) (nilT : Quad) (L : List Root1) (pre : List (Option Quad)) :
    ∀ (k j : ℕ) (gs : List (List Pk)) (gm : List Pk) (Ps : List Quad) (sg : List (List Pk)) (mk : List Pk)
      (T : List Step), ∀ i < mk.length, (prefixes E m m' nilT L pre k j gs gm Ps sg mk T).2.2.2[i]? = mk[i]? := by
  intro k
  induction k with
  | zero =>
    intro j gs gm Ps sg mk T i _
    rw [prefixes]
  | succ k ih =>
    intro j gs gm Ps sg mk T i hi
    cases e : runs E m nilT (L.take j) (gs.headD []) with
    | nil => rw [prefixes,e]
    | cons s r =>
      rw [prefixes_succ E m m' nilT L pre k j gs gm Ps sg mk T e,ih _ _ _ _ _ _ _ i (by simp; omega),
        List.getElem?_append_left hi]

/-- `Ps` are the parents of the first `j` prefixes at the line. -/
structure LPref (L : List Root1) (j : ℕ) (Ps : List Quad) : Prop where
  lp : Ps.length = j
  parent : ∀ i (h : i < Ps.length), VecRel (Rel 2 2 actual.marker) (Ps[i]).l (lift (promL (forestOf (L.take (i+1)))))

section Prefixes
variable (P : PackLaws) {S : Sites} {E : Env} (R : EnvRel S E) (H : LineEnv E) (B : LineBlk none E.l.none)
  {mn m : Use} (hr : mn.r = true) (hn : mn.l = true) (hl : m.l = true) {nilT : Quad}
  (hN : QRel S mn 1 nilT fun y ↦ (stateA none false .nil y τ).scale τ) (hM : SufL none nilT .nil) {L : List Root1}
  (hL : ∀ a ∈ L, QRel S mn (nodes a.c) a.C fun y ↦ stateK none false a.c y τ)
  (hC : ∀ a ∈ L, LRel mn a.C fun y ↦ (rowL none a.c y).K) (lt : nodes (forestOf L) < S.n)
include P R H B hr hn hl hN hM hL hC lt

/-- Complete the nonempty prefix parents using the final anchor list once per remaining root, starting at index `j`. -/
theorem prefixes_line : ∀ (k j : ℕ) (gs : List (List Pk)) (gm : List Pk) (Ps : List Quad) (sg : List (List Pk))
    (mk : List Pk) (T : List Step), k+j = L.length → LPref L j Ps → mk.length = j →
    (∀ i < L.length, ∃ b, (prefixes E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T).2.2.2[i]? = some b ∧
      Rel 1 1 redAt b fun _ ↦ anchored none true (forestOf (L.take (i+1))) τ) →
    LPref L L.length (prefixes E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T).2.1 := by
  intro k
  induction k with
  | zero =>
    intro j gs gm Ps sg mk T e h _ _
    obtain rfl : j = L.length := by omega
    rw [prefixes]
    exact h
  | succ k ih =>
    intro j gs gm Ps sg mk T e h lm hb
    have hj : j < L.length := by omega
    have W := runs_line P R H mn hr hN (fun _ ↦ hM) (L.take (j+1)) (fun a ha ↦ hL a (List.mem_of_mem_take ha))
      (fun a ha ↦ hC a (List.mem_of_mem_take ha)) (lt_of_le_of_lt (take_nodes L (j+1)) lt) (gs.headD [])
    cases c : runs E mn nilT (L.take (j+1)) (gs.headD []) with
    | nil =>
      rw [c] at W
      cases L with
      | nil => simp at hj
      | cons a l => exact False.elim W
    | cons s r =>
      rw [c] at W
      rw [prefixes_succ E mn m nilT L (preTests E L) k (j+1) gs gm Ps sg mk T c] at hb ⊢
      refine ih (j+1) _ _ _ _ _ _ (by omega) ?_ (by simp [lm]) hb
      obtain ⟨b,eb,rb⟩ := hb j hj
      rw [marks_keep E mn m nilT L (preTests E L) k (j+1+1) _ _ _ _ _ _ j (by simp [lm]),
        List.getElem?_append_right (by omega)] at eb
      simp only [lm,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at eb
      cases L with
      | nil => simp at hj
      | cons a l =>
        have ht : (a :: l).take (j+1) = a :: l.take j := rfl
        have hle : j ≤ l.length := by simpa using Nat.lt_succ_iff.mp hj
        have lj : (l.take j).length = j := by rw [List.length_take,Nat.min_eq_left hle]
        have tk {i : ℕ} (hi : i ≤ j) : (l.take j).take i = l.take i := by rw [List.take_take,Nat.min_eq_left hi]
        have lq : (preTests E (a :: l)).length = l.length+1 := by simp [preTests]
        rw [← eb] at rb
        rw [ht] at W rb ⊢
        have q := promote_line P H R.last R.whole hn hl B (pre := preTests E (a :: l)) (Ps := Ps) (gm.headD .nil) W hM
          (by omega) (fun i hi hle ↦ by
            rw [lj] at hle
            rw [tk hle]
            simp [preTests,forestOf]) (by rw [h.lp,lj]) (fun i hi ↦ by
            have hi' : i < j := h.lp ▸ hi
            rw [tk (by omega)]
            exact h.parent i hi) rb
        refine ⟨by simp [h.lp],fun i hi ↦ ?_⟩
        by_cases c : i < Ps.length
        · rw [List.getElem_append_left c]
          exact h.parent i c
        have ei : i = j := by
          have := h.lp
          simp at hi
          omega
        subst ei
        rw [List.getElem_append_right (by omega)]
        simp only [h.lp,Nat.sub_self,List.getElem_cons_zero]
        exact q
end Prefixes

/-! ## 3. The output of `label` -/

/-- One depth of `label`: the row at the line when the site `d` of the promoted rows is off. -/
theorem depth_prom (E : Env) (m : Use) {m' : Use} (hd : m'.d = false) (hl : m'.l = true) (a : Root1) (l : List Root1)
    (pre : List (Option Quad)) (Ps : List Quad) (d : ℕ) (nilT : Quad) (anch : List Pk) {s : Step} {r : List Step}
    (e : runs E m nilT (a :: l) anch = s :: r) :
    (atDepth E m m' (a :: l) pre Ps d nilT anch).2.2.2 = promRow E m' a l pre Ps d nilT s r := by
  unfold atDepth promRow
  simp only [e,strictQ_eq,on,hd,hl,Bool.cond_true,Bool.cond_false]
  rfl

theorem zip_get (E : Env) (m m' : Use) (L : List Root1) (pre : List (Option Quad)) (Ps : List Quad) :
    ∀ (qs : List Quad) (j d : ℕ) (gs : List (List Pk)), (zipDepth E m m' L pre Ps j qs gs)[d]? =
      qs[d]?.map fun q ↦ atDepth E m m' L pre Ps (j+d) q ((gs.drop d).headD []) := by
  intro qs
  induction qs with
  | nil =>
    intro j d gs
    simp [zipDepth]
  | cons q qs ih =>
    intro j d gs
    rw [zipDepth]
    cases d with
    | zero => simp
    | succ d =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih,show j+1+d = j+(d+1) by omega,← List.drop_one,
        List.drop_drop,Nat.add_comm 1 d]

section Label
variable (P : PackLaws) {S : Sites} {E : Env} (R : EnvRel S E) (N : NilsRel S E) (H : LineEnv E) (M : LineNils E)
  (B : LineBlocks E)
include P R N H M B

/-- THE ROW AT ONE DEPTH from any list of parents that is right at the line. -/
theorem depth_line {md mq : Use} (dr : md.r = true) (df : md.f = false) (dl : md.l = true) (ql : mq.l = true)
    {a : Root1} {l : List Root1} (hL : ∀ x ∈ a :: l, QRel S md (nodes x.c) x.C fun y ↦ stateK none false x.c y τ)
    (hC : ∀ x ∈ a :: l, LRel md x.C fun y ↦ (rowL none x.c y).K) (lt : nodes (forestOf (a :: l)) < S.n)
    {Ps : List Quad} (hP : LPref (a :: l) (a :: l).length Ps) {d : ℕ} (hd : d < 5) {q : Quad}
    (hq : E.nils[d]? = some q) (bs : List Pk) : ∃ s r, runs E md q (a :: l) bs = s :: r ∧
      VecRel (Rel 2 2 actual.marker) (promRow E mq a l (preTests E (a :: l)) Ps d q s r)
        (lift fun y ↦ rowSix 0 (axisLine y) d (forestOf (a :: l))) := by
  have n := N d hd md df
  rw [List.getD_eq_getElem?_getD,hq,Option.getD_some] at n
  have w := M d hd q hq
  have t := runs_line P R H md dr n (fun _ ↦ w) (a :: l) hL hC lt bs
  cases e : runs E md q (a :: l) bs with
  | nil =>
    rw [e] at t
    exact t.elim
  | cons s r =>
    rw [e] at t
    refine ⟨s,r,rfl,row_line P H R.last R.whole dl ql B.some t w (by simp [preTests]) (fun i hi hle ↦ ?_)
      (by rw [hP.lp]; rfl) fun i hi ↦ hP.parent i hi⟩
    simp [preTests,forestOf]
end Label

/-- What `label` computes before the depths: the roots and the parents of all prefixes, at the line. -/
theorem ready_line (P : PackLaws) {S : Sites} {E : Env} (R : EnvRel S E) (H : LineEnv E) (B : LineBlocks E) {N : ℕ}
    (M : MarkLaw E N) {mn mp : Use} (nr : mn.r = true) (nf : mn.f = true) (nl : mn.l = true) (pf : mp.f = true)
    (pl : mp.l = true) (gs : List (List Pk)) (gm : List Pk) (u : Forest) (lt : nodes u < S.n) (le : nodes u ≤ N) :
    let L := rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u
    LPref L L.length (prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 gs gm [] [] [] []).2.1 := by
  obtain ⟨e,r⟩ := roots_rel P R ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  have w := roots_line P R H ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  refine prefixes_line P R H B.none nr nl pl (nil_rel P R mn).T H.tpure
    (fun a ha ↦ (r a ha).mono (fun _ ↦ rfl) id id) (fun a ha ↦ (w a ha).mono id) (by rw [e]; exact lt) _ 0 gs gm
      [] [] [] [] rfl ⟨rfl,fun i h ↦ (Nat.not_lt_zero i h).elim⟩ rfl (M mn mp gs gm u nr nf pf le)

/-- For nonempty labels with at most 18 nodes, the five promoted rows under the stated site settings. `mq.d = false` selects zero for the outer anchor. "No flag" is inside
`Rel`: it says something about the numbers only when the flag of the entry is 0. -/
theorem label_prom (P : PackLaws) {E : Env} (D : LineData E) (B : LineBlocks E) (M : MarkLaw E 18) (mn md mp mq : Use)
    (T : Table) {u : Forest} (ne : u ≠ .nil) (le : nodes u ≤ 18) (nr : mn.r = true) (nf : mn.f = true)
    (nl : mn.l = true) (dr : md.r = true) (df : md.f = false) (dn : md.d = true → mn.d = true) (dl : md.l = true)
    (pf : mp.f = true) (pl : mp.l = true) (ql : mq.l = true) (qd : mq.d = false) (five : E.nils.length = 5) :
    ∀ d < 5, ∃ V, (label E mn md mp mq T u).prom[d]? = some V ∧
      VecRel (Rel 2 2 actual.marker) V (lift fun y ↦ rowSix 0 (axisLine y) d u) := by
  obtain ⟨S,hn,R,N,H,Q⟩ := D
  have lt : nodes u < S.n := by omega
  obtain ⟨name,r⟩ := roots_rel P R ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  have w := roots_line P R H ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  have hP := ready_line P R H B M nr nf nl pf pl T.segs T.marks u lt le
  intro d hd
  have out : (label E mn md mp mq T u).prom = (zipDepth E md mq (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u)
      (preTests E (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u)) (prefixes E mn mp (kid E mn .nil).T
        (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u) (preTests E (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u))
          (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u).length 1 T.segs T.marks [] [] [] []).2.1 0 E.nils T.tails).map
            (·.2.2.2) := rfl
  dsimp only at hP
  rw [out,List.getElem?_map,zip_get]
  generalize rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u = L at name r w hP ⊢
  generalize (prefixes E mn mp (kid E mn .nil).T L (preTests E L) L.length 1 T.segs T.marks [] [] [] []).2.1 = Ps
    at hP ⊢
  cases L with
  | nil => exact (ne name.symm).elim
  | cons a l =>
    obtain ⟨q,hq⟩ : ∃ q, E.nils[d]? = some q := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s,t,e,v⟩ := depth_line P R N H Q B dr df dl ql
      (fun x hx ↦ (r x hx).mono (fun _ ↦ rfl) (fun h ↦ by rw [df] at h; cases h) dn)
      (fun x hx ↦ (w x hx).mono fun _ ↦ nl) (by rw [name]; exact lt) hP hd hq ((T.tails.drop d).headD [])
    rw [name] at v
    refine ⟨_,?_,v⟩
    rw [hq,Option.map_some,Option.map_some,Nat.zero_add,depth_prom E md qd ql a l _ Ps d q _ e]

/-! ## 4. The premise `MarkLaw` -/

/-- `marks_rel` gives every entry that is used here, from the same premises. -/
theorem mark_law (P : PackLaws) {S : Sites} {E : Env} (R : EnvRel S E) (zero : siteDiv none τ S.f = 0)
    (B : BlkRel S.nf S.f E.f.none) {N : ℕ} (hn : N < S.n) (hf : N ≤ S.nf) : MarkLaw E N := by
  intro mn mp gs gm u r f f' le
  obtain ⟨_,q⟩ := marks_rel P R zero B r f f' gs gm u (by omega) (by omega)
  dsimp only at q ⊢
  intro i hi
  have h : i < _ := lt_of_lt_of_eq hi q.lm.symm
  exact ⟨_,List.getElem?_eq_getElem h,q.mark i h⟩

end
end Domino.Motif.Eight.Arith.Pack
