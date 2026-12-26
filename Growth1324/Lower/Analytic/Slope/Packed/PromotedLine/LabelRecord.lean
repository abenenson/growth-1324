module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.AllRows
public import Growth1324.Lower.Analytic.Slope.Packed.Cells.DecimalCells
public import Growth1324.Lower.Markers.Cells.FixedLineCells

/-! # Everything that is stored for one label, from one run

A record holds seven anchor cells, five stopped rows and five promoted rows at outer
anchor zero, at 20 digits. `recOk` compares the two undepthed anchors and the entries for depths 0 to 4. The exact states at a depth
serve the anchor, the stopped row and the promoted row together. A stored cell passes when it contains the packed cell
rounded outward by `cellAt`.

A missing required list entry or a flagged packed cell in a comparison gives `false`. The record itself is an input.

`rec_sound` assumes `PackLaws`, `LineData`, `LineBlocks`, `MarkLaw E 18`, `nodes u ≤ 18` and `recOk E u r = true`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (SJet actual axisLine eventSource Terms TermFacts termsOf slopeCell rescaleSpeed scaledSpeed feed coord6
  rowSix)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Records -/

abbrev C20 := Compact.Cell (12+8)

/-- A stored row: value and slope along the axis line in the six coordinates. -/
structure Row where
  v : Vec C20
  s : Vec C20

structure Rec where
  bare : C20
  deep : List C20
  sixth : C20
  stop : List Row
  prom : List Row

/-- A cell from its lower end and its width. -/
def cl (lo : ℤ) (w : ℕ) : C20 := ⟨lo,lo+w,true⟩

/-- A cell that proves nothing. -/
def darkC : C20 := ⟨0,0,false⟩

/-- A stored row as a vector of jets. To encode the line slope directly, the vertical slot is set to
zero. The second derivatives are not known, and their flags are not set to `true`. -/
def Row.jets (r : Row) : Vec (SJet (12+8)) :=
  let j (v s : C20) : SJet (12+8) := ⟨⟨v,s,.zero,darkC,darkC,darkC⟩⟩
  ⟨j r.v.empty r.s.empty,j r.v.single r.s.single,j r.v.val r.s.val,j r.v.l r.s.l,j r.v.tree r.s.tree,j r.v.ll r.s.ll⟩

/-! ## 2. The Boolean -/

/-- The sites of the undepthed states, of the prefixes, of the states at a depth and of the promoted rows. The deep site
is off for the promoted rows, so their outer anchor is the exact zero. -/
def useN : Use := ⟨true,true,false,true⟩
def useP : Use := ⟨false,true,false,true⟩
def useD : Use := ⟨true,false,false,true⟩
def useQ : Use := ⟨false,false,false,true⟩

/-- Coefficient `k` of all six coordinates lies in the stored cells. -/
def fitsV (k : ℕ) (V : V6) (c : Vec C20) : Bool :=
  fits (cellAt 2 V.empty k) c.empty && (fits (cellAt 2 V.single k) c.single && (fits (cellAt 2 V.val k) c.val &&
    (fits (cellAt 2 V.l k) c.l && (fits (cellAt 2 V.tree k) c.tree && fits (cellAt 2 V.ll k) c.ll))))

def rowOk (V : V6) (r : Row) : Bool :=
  match strictV V with
  | ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩ => fitsV 0 ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩ r.v && fitsV 1 ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩ r.s

/-- One depth: the anchor, the stopped row and the promoted row, all from the same steps. -/
def depthOk (E : Env) (a : Root1) (l : List Root1) (pre : List (Option Quad)) (Ps : List Quad) (d : ℕ) :
    Option Quad → Option C20 → Option Row → Option Row → Bool
  | some q₀, some c₀, some x₀, some y₀ =>
    match runs E useD q₀ (a :: l) [] with
    | [] => false
    | s₀ :: t₀ => fits (cellAt 1 s₀.b 0) c₀ &&
        (rowOk (stopRow E a l q₀ s₀ t₀ d) x₀ && rowOk (promRow E useQ a l pre Ps d q₀ s₀ t₀) y₀)
  | _, _, _, _ => false

/-- What follows the prefixes: the anchors `(none, false)` and `(none, true)`, then the five depths. -/
def restOf (E : Env) (a : Root1) (l : List Root1) (r : Rec) : List Step × List Quad × List (List Pk) × List Pk → Bool
  | (s₀ :: _,P₀,_,m₀) =>
    match m₀[l.length]? with
    | some b₀ => (fits (cellAt 1 s₀.b 0) r.bare && fits (cellAt 1 b₀ 0) r.sixth) &&
        (List.range 5).all fun d ↦ depthOk E a l (preTests E (a :: l)) P₀ d E.nils[d]? r.deep[d]? r.stop[d]? r.prom[d]?
    | none => false
  | ([],_,_,_) => false

/-- THE BOOLEAN OF ONE LABEL. The empty label is refused. -/
def recOk (E : Env) (u : Forest) (r : Rec) : Bool :=
  match rootsOf E useN u with
  | [] => false
  | a :: l => restOf E a l r
      (prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1 [] [] [] [] [] [])

/-! ## 3. Cells -/

theorem const_fits {n : ℕ} {s v : ℝ} {a : Pk} (pos : 0 < n) (h : Rel n 1 s a fun _ ↦ v) {c : C20}
    (g : fits (cellAt n a 0) c = true) : Bound c v := by
  have b := cell_fits h pos one_pos g
  rw [tay_zero] at b
  exact b

/-- One coordinate of a stored row. -/
theorem slot_fits {a : Pk} {f : ℝ → ℝ} (h : Rel 2 2 actual.marker a f) {v s : C20}
    (g : fits (cellAt 2 a 0) v = true) (k : fits (cellAt 2 a 1) s = true) :
    Bound v (f actual.marker) ∧
      Bound (slopeCell (q := 8) ⟨v,s,.zero,darkC,darkC,darkC⟩) (deriv f actual.marker) := by
  have b := cell_fits h le_rfl two_pos g
  have d := cell_fits h le_rfl one_lt_two k
  rw [tay_zero] at b
  have e : tay f actual.marker 1 = deriv f actual.marker := by simp [tay,iteratedDeriv_one]
  rw [e] at d
  refine ⟨b,?_⟩
  have r := d.add ((scaledSpeed 8).mul zeroBound)
  rw [mul_zero,add_zero] at r
  exact r

theorem row_facts {V : V6} {r : Row} {A : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (lift A))
    (g : rowOk V r = true) : TermFacts (termsOf r.jets) fun y ↦ Eight.pack (A y) := by
  unfold rowOk at g
  rw [strictV_eq] at g
  simp only [fitsV,Bool.and_eq_true] at g
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,b₁,b₂,b₃,b₄,b₅,b₆⟩ := g
  have e₁ := slot_fits h.empty a₁ b₁
  have e₂ := slot_fits h.single a₂ b₂
  have e₃ := slot_fits h.val a₃ b₃
  have e₄ := slot_fits h.l a₄ b₄
  have e₅ := slot_fits h.tree a₅ b₅
  have e₆ := slot_fits h.ll a₆ b₆
  refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
  · fin_cases i
    · exact e₁.1
    · exact e₂.1
    · exact e₃.1
    · exact e₄.1
    · exact e₅.1
    exact e₆.1
  fin_cases i
  · exact e₁.2
  · exact e₂.2
  · exact e₃.2
  · exact e₄.2
  · exact e₅.2
  exact e₆.2

/-! ## 4. The steps are those of the last prefix processed, the whole label in `recOk` -/

theorem runs_ne (E : Env) (m : Use) (nilT : Quad) (a : Root1) (l : List Root1) (bs : List Pk) :
    runs E m nilT (a :: l) bs ≠ [] := by
  unfold runs
  cases runs E m nilT l bs.tail <;> simp

theorem prefixes_steps (E : Env) (m m' : Use) (nilT : Quad) (a : Root1) (l : List Root1) (pre : List (Option Quad)) :
    ∀ (k j : ℕ) (gm : List Pk) (Ps : List Quad) (sg : List (List Pk)) (mk : List Pk) (S : List Step),
      (prefixes E m m' nilT (a :: l) pre (k+1) (j+1) [] gm Ps sg mk S).1 =
        runs E m nilT ((a :: l).take (j+k+1)) [] := by
  intro k
  induction k with
  | zero =>
    intro j gm Ps sg mk S
    rw [prefixes]
    cases e : runs E m nilT ((a :: l).take (j+1)) (([] : List (List Pk)).headD []) with
    | nil => exact absurd e (runs_ne E m nilT a (l.take j) _)
    | cons s r => exact e.symm
  | succ k ih =>
    intro j gm Ps sg mk S
    rw [prefixes]
    cases e : runs E m nilT ((a :: l).take (j+1)) (([] : List (List Pk)).headD []) with
    | nil => exact absurd e (runs_ne E m nilT a (l.take j) _)
    | cons s r =>
      refine (ih (j+1) _ _ _ _ _).trans ?_
      rw [show j+1+k+1 = j+(k+1)+1 by omega]

/-! ## 5. What the Boolean proves -/

/-- Seven anchors, five stopped rows and five promoted rows of the label `u`. -/
structure RecFacts (u : Forest) (r : Rec) : Prop where
  bare : Bound r.bare (anchored none false u τ)
  deep : ∀ d < 5, ∃ c, r.deep[d]? = some c ∧ Bound c (anchored (some d) false u τ)
  sixth : Bound r.sixth (anchored none true u τ)
  stop : ∀ d < 5, ∃ x, r.stop[d]? = some x ∧ TermFacts (termsOf x.jets) (eventSource false u d)
  prom : ∀ d < 5, ∃ x, r.prom[d]? = some x ∧
    TermFacts (termsOf x.jets) fun y ↦ Eight.pack (rowSix 0 (axisLine y) d u)

/-- For labels of at most 18 nodes, acceptance under the stated hypotheses gives nonemptiness and bounds for seven anchors and both rows at depths 0 through 4. -/
theorem rec_sound (P : PackLaws) {E : Env} (D : LineData E) (B : LineBlocks E) (M : MarkLaw E 18) {u : Forest}
    (le : nodes u ≤ 18) {r : Rec} (ok : recOk E u r = true) : u ≠ .nil ∧ RecFacts u r := by
  obtain ⟨S,hn,R,N,H,Q⟩ := D
  have lt : nodes u < S.n := by omega
  have A := roots_rel P R useN rfl u lt
  have W := roots_line P R H useN rfl u lt
  have hP := ready_line P R H B M (mn := useN) (mp := useP) rfl rfl rfl rfl rfl [] [] u lt le
  have hM := M useN useP [] [] u rfl rfl rfl le
  dsimp only at hP hM
  unfold recOk at ok
  cases e : rootsOf E useN u with
  | nil =>
    rw [e] at ok
    exact absurd ok Bool.false_ne_true
  | cons a l =>
    rw [show rootsOf E ⟨true,useN.f,useN.d,useN.l⟩ u = a :: l from e] at hP hM
    rw [e] at ok A W
    have ne : u ≠ .nil := by
      intro z
      subst z
      exact absurd (e.symm.trans (by rw [rootsOf])) (List.cons_ne_nil a l)
    obtain ⟨name,hl⟩ := A
    have lt' : nodes (forestOf (a :: l)) < S.n := by rw [name]; exact lt
    have T := runs_rel P R useN rfl (k := none) (nil_rel P R useN).T (a :: l) hl lt' []
    have F := prefixes_steps E useN useP (kid E useN .nil).T a l (preTests E (a :: l)) l.length 0 [] [] [] [] []
    rw [List.take_of_length_le (by simp)] at F
    change (prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1
      [] [] [] [] [] []).1 = _ at F
    obtain ⟨b,eb,rb⟩ := hM l.length (by simp)
    rw [List.take_of_length_le (by simp),name] at rb
    dsimp only at ok
    generalize prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1
      [] [] [] [] [] [] = o at ok hP eb F
    obtain ⟨st,Ps,sg,mk⟩ := o
    dsimp only at hP eb F
    rw [← F] at T
    cases st with
    | nil => exact T.elim
    | cons s t =>
      unfold restOf at ok
      simp only [eb,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
      obtain ⟨⟨o₁,o₂⟩,deep⟩ := ok
      have q := T.1.b
      rw [name] at q
      have far : ∀ d < 5, (∃ c, r.deep[d]? = some c ∧ Bound c (anchored (some d) false u τ)) ∧
          (∃ x, r.stop[d]? = some x ∧ TermFacts (termsOf x.jets) (eventSource false u d)) ∧
          ∃ x, r.prom[d]? = some x ∧ TermFacts (termsOf x.jets) fun y ↦ Eight.pack (rowSix 0 (axisLine y) d u) := by
        intro d hd
        have g := deep d hd
        cases en : E.nils[d]? with
        | none =>
          rw [en] at g
          exact absurd g Bool.false_ne_true
        | some q =>
          cases ec : r.deep[d]? with
          | none =>
            rw [en,ec] at g
            exact absurd g Bool.false_ne_true
          | some c =>
            cases ex : r.stop[d]? with
            | none =>
              rw [en,ec,ex] at g
              exact absurd g Bool.false_ne_true
            | some x =>
              cases ey : r.prom[d]? with
              | none =>
                rw [en,ec,ex,ey] at g
                exact absurd g Bool.false_ne_true
              | some y =>
                rw [en,ec,ex,ey] at g
                have hq := N d hd useD rfl
                rw [List.getD_eq_getElem?_getD,en,Option.getD_some] at hq
                have hN : LRel useD q fun y ↦ (rowL (some d) .nil y).A.scale τ := fun _ ↦ Q d hd q en
                have hl' : ∀ a' ∈ a :: l, QRel S useD (nodes a'.c) a'.C fun y ↦ stateK none false a'.c y τ :=
                  fun a' m ↦ (hl a' m).mono (fun _ ↦ rfl) (fun h ↦ (Bool.false_ne_true h).elim)
                    fun h ↦ (Bool.false_ne_true h).elim
                have hc' : ∀ a' ∈ a :: l, LRel useD a'.C fun y ↦ (rowL none a'.c y).K :=
                  fun a' m ↦ (W a' m).mono fun _ ↦ rfl
                have t := runs_rel P R useD rfl hq (a :: l) hl' lt' []
                have w := runs_line P R H useD rfl hq hN (a :: l) hl' hc' lt' []
                obtain ⟨s',z',e',v'⟩ := depth_line P R N H Q B (md := useD) (mq := useQ) rfl rfl rfl rfl hl' hc' lt' hP
                  hd en []
                unfold depthOk at g
                dsimp only at g
                rw [e'] at t w g
                simp only [Bool.and_eq_true] at g
                have b := t.1.b
                have v := stop_line P R H useD rfl hN w
                rw [name] at b v v'
                exact ⟨⟨c,rfl,const_fits one_pos b g.1⟩,⟨x,rfl,row_facts v g.2.1⟩,y,rfl,row_facts v' g.2.2⟩
      exact ⟨ne,const_fits one_pos q o₁,fun d hd ↦ (far d hd).1,const_fits one_pos rb o₂,fun d hd ↦ (far d hd).2.1,
        fun d hd ↦ (far d hd).2.2⟩

end
end Domino.Motif.Eight.Arith.Pack.Stored
