module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.FromChunks
public import Growth1324.Lower.Analytic.Slope.Rows.SiteConstants

/-! # A chunk of labels by position, without stored records

`placesOk` walks over a list of positions. For each position it reads the label and the
rates, evaluates the ten rows of the label, forces every number, adds the rows to the packed sums, and keeps nothing else.
At the end it compares the sums with twenty-five published cells.

The label, the rates and the position of the promoted label are parameters, so this file does not import the tables.

Every read goes through `Option` or a `match`. A missing depth or an empty label gives `false`. A row whose flag is not set
is refused by `addPart` before its numbers are used. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq V6 Env Quad Root1 strictV cellAt runs rootsOf prefixes preTests kid promRow stopRow)
open Arith.Pack.Stored (Row useN useP useD useQ)
noncomputable section
set_option maxRecDepth 8192

/-! ## 1. A row from the evaluator -/

/-- Coefficient `k` of the six coordinates, rounded outward to 20 digits. -/
def cellsV (k : ℕ) (V : V6) : Vec C20 :=
  ⟨cellAt 2 V.empty k,cellAt 2 V.single k,cellAt 2 V.val k,cellAt 2 V.l k,cellAt 2 V.tree k,cellAt 2 V.ll k⟩

def sealV (k : ℕ) (V : V6) (f : Vec C20 → Bool) : Bool :=
  sealCell (cellAt 2 V.empty k) fun a ↦ sealCell (cellAt 2 V.single k) fun b ↦ sealCell (cellAt 2 V.val k) fun c ↦
    sealCell (cellAt 2 V.l k) fun d ↦ sealCell (cellAt 2 V.tree k) fun e ↦ sealCell (cellAt 2 V.ll k) fun g ↦
      f ⟨a,b,c,d,e,g⟩

/-- Value and slope of a row, every end evaluated before the rest. -/
def withRow (V : V6) (k : Row → Bool) : Bool :=
  match strictV V with
  | ⟨a,b,c,d,e,f⟩ => sealV 0 ⟨a,b,c,d,e,f⟩ fun v ↦ sealV 1 ⟨a,b,c,d,e,f⟩ fun s ↦ k ⟨v,s⟩

/-! ## 2. One label -/

/-- The depths `ds` of one label. `w₀`, `w₁` and `w₂` are the masked rate, the masked rate of the promoted label and the
exact rate. -/
def addStates (E : Env) (a : Root1) (l : List Root1) (pre : List (Option Quad)) (Ps : List Quad) (w₀ w₁ w₂ : ℕ → ℕ) :
    List ℕ → Next → Next
  | [], k => k
  | d :: ds, k => fun A R T B S U ↦
    match E.nils[d]? with
    | none => false
    | some q =>
      match runs E useD q (a :: l) [] with
      | [] => false
      | s :: t => nf (w₀ d) fun m ↦ nf (w₁ d) fun p ↦ nf (w₂ d) fun e ↦
        withRow (promRow E useQ a l pre Ps d q s t) fun x ↦ addPart (.ofNat m) (.ofNat p) x A R T fun A R T ↦
          withRow (stopRow E a l q s t d) fun y ↦ addPart (.ofNat e) (.ofNat m) y B S U fun B S U ↦
            addStates E a l pre Ps w₀ w₁ w₂ ds k A R T B S U

/-- The ten rows of one label. The empty label is refused. -/
def addLabel (E : Env) (u : Forest) (w₀ w₁ w₂ : ℕ → ℕ) (k : Next) : Next := fun A R T B S U ↦
  match rootsOf E useN u with
  | [] => false
  | a :: l =>
    match prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1 [] [] [] [] [] [] with
    | (_,Ps,_,_) => addStates E a l (preTests E (a :: l)) Ps w₀ w₁ w₂ [0,1,2,3,4] k A R T B S U

/-! ## 3. A list of positions -/

/-- Evaluation of a label before the rest. -/
def sealF : Forest → (Forest → Bool) → Bool
  | .nil, k => k .nil
  | .node c f, k => sealF c fun c ↦ sealF f fun f ↦ k (.node c f)

/-- `lab` gives the label at a position, `rate` the rates, `up` the position of the promoted label. -/
def addPlaces (E : Env) (lab : ℕ → Forest) (rate : Bool → ℕ → ℕ → ℕ) (up : ℕ → ℕ) : List ℕ → Next → Next
  | [], k => k
  | i :: I, k => fun A R T B S U ↦ nf i fun i ↦ sealF (lab i) fun u ↦ nf (up i) fun p ↦
    addLabel E u (rate true i) (rate true p) (rate false i) (addPlaces E lab rate up I k) A R T B S U

/-- THE BOOLEAN OF ONE CHUNK. It stores the published cells and nothing else. -/
def placesOk (E : Env) (lab : ℕ → Forest) (rate : Bool → ℕ → ℕ → ℕ) (up : ℕ → ℕ) (I : List ℕ) (c : Wide) : Bool :=
  addPlaces E lab rate up I (fun A R T B S U ↦ nf (Nat.mul 5 I.length) fun n ↦
    outOk n A R T c.prom && (outOk n B S U c.stop && massOk n T c.mass)) 0 0 0 0 0 0

end
end Domino.Motif.Eight.Trajectory.SlopePage
