import Growth1324.Lower.Check.FiniteRecord
import Growth1324.Lower.Finite.Copies.Stored.AllCopies
import Growth1324.Lower.Finite.Renewal.EightySites
import Growth1324.Shared.Radius

/-! # Section 4.1, the data of the lower bound and the conditions (L1), (L2) and (L3) -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind
open Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Domino.Motif.Bind.Ticks.Real (ps seed)
open Domino.Motif.Bind.Ticks.Full (sheet)
noncomputable section

def g : ℝ := 11000001 / 1000000
def z : ℝ := 1 / g
def χ : ℝ := joint z [] []
def g₀ : ℝ := g - χ
def labels : Finset Forest := Rule.Real.menu.labels
def law : Frozen Rule.Real.menu := LowerTop.packet.law
def β : ℝ := law.base
def nonemptyLabel (G : Forest) : Prop := G ∈ labels ∧ G ≠ .nil

def L1 : Prop :=
  Forest.nil ∈ labels ∧ Forest.node .nil .nil ∈ labels ∧
  (∀ G ∈ labels, promote G ∈ labels) ∧
  (∀ G ∈ labels, ∀ F ∈ Context.gaps G ++ [G], F ∈ labels) ∧
  0 < β ∧
  ∀ G, nonemptyLabel G → ∀ m : Bool, ∀ i : ℕ, i ≤ 4 → β ≤ law.rate m G i

abbrev Rep := Fin ps.length
abbrev PaidRow := Fin sheet.rows.length
def rep (i : Rep) : Code := (ps.get i).1
def B (i : Rep) : ℝ := ((ps.get i).2.budget : ℝ) / 10^16
def px (i : Rep) : ℝ := Chart.xCoord (ps := ps) i
def py (i : Rep) : ℝ := Chart.yCoord (ps := ps) i
def X (i : Rep) : ℝ := Transport.project (px i) (py i)
def origin (j : Option PaidRow) : Rep :=
  Domino.Motif.Bind.Assembly.home (ps := ps)
    (Domino.Motif.Bind.Assembly.sourceOf (ps := ps) sheet seed j)
def row (j : PaidRow) : Copy.Line := sheet.rows.get j
def factorQ (j : PaidRow) : ℚ := ((row j).tick : ℚ) / 10^16
def mass (j : PaidRow) : ℝ :=
  (Domino.Motif.Bind.Assembly.budgetOf (ps := ps) sheet seed (some j) : ℝ) / 10^16
def paid (G : Forest) : Prop :=
  nonemptyLabel G ∧ ∃ j : PaidRow, (row j).label = Context.code G

def deletion (j : PaidRow) : Prop :=
  let p := (row j).label
  let ks := (row j).path
  let i := origin (some j)
  (∃ G, nonemptyLabel G ∧ Context.code G = p) ∧ rep i ≠ [] ∧
  (∀ t : Fin ks.length, 0 < ks.get t ∧
    ks.get t < (Copy.erases p (ks.take t.val)).length) ∧
  Wider (rep i) (Copy.erases p ks) ∧
  (factorQ j : ℝ) ≤ Copy.product root8 p ks ∧
  0 < mass j ∧ mass j ≤ B i * (factorQ j : ℝ)

def L2 : Prop :=
  rep (origin none) = [] ∧
  (∀ i : Rep, (∃ F : Forest, Context.code F = rep i) ∧
    0 < B i ∧ X i ∈ Transport.scores) ∧
  (∀ i j : Rep, B i * B j * Real.exp (px i * px j + py i * py j) ≤
    paired z g₀ (rep i) (rep j)) ∧
  ∀ j : PaidRow, deletion j

abbrev GapState := Option (ℕ × Forest × Bool)
def valid : GapState → Prop
  | none => True
  | some t => t.1 ≤ 4 ∧ nonemptyLabel t.2.1

def nextGap : GapState → GapState
  | none => none
  | some (i,G,m) => if i < 4 then some (i+1,G,m) else none

def stateRate : GapState → ℝ
  | none => β
  | some (i,G,m) => law.rate m G i

def entryAt (G : Forest) (k : ℕ) : Bool × Forest :=
  (Context.trace G).getD k (false,Forest.nil)

def possible (m : Bool) (G : Forest) : ℕ → Set GapState
  | 0 => {s | s = none ∨ ∃ (i : ℕ) (F : Forest) (b : Bool),
      s = some (i,F,b) ∧ nonemptyLabel F ∧ i ≤ 4 ∧ (1 ≤ i ∨ m = true)}
  | k+1 =>
    let t := entryAt G (k+1)
    if t.2 = .nil then nextGap '' (possible m G k)
    else if m = true ∧ t.1 = true then
      {s | ∃ (F : Forest) (b : Bool),
        nonemptyLabel F ∧ Promotes F t.2 ∧ s = some (0,F,b)}
    else {some (0,t.2,false)}

def u (m : Bool) (G : Forest) (k : ℕ) : ℝ :=
  sSup (stateRate '' (possible m G k))
def leastHat (h : GapState → ℚ) (m : Bool) (G : Forest) (k : ℕ) : ℝ :=
  sInf ((fun s : GapState ↦ (h s : ℝ)) '' (possible m G k))

def aEmpty (d : Rep → ℚ) : ℝ := χ + B (origin none) * (d (origin none) : ℝ)
def barNu (d : Rep → ℚ) (p : Code) : ℝ :=
  ∑ j : Option PaidRow, LowerTop.assignment.table z g₀ p j * (d (origin j) : ℝ)
def o (G : Forest) (k : ℕ) : ℝ :=
  (if k+1 = nodes G then χ else 0) +
    retained z (part (Context.code G) k (nodes G)) [] / g₀
def bill (d : Rep → ℚ) (G : Forest) (k : ℕ) : ℝ :=
  barNu d (part (Context.code G) k (nodes G)) -
    ∑ l ∈ Finset.Ioo k (nodes G), barNu d (part (Context.code G) k l) * o G l

def IsValue (d : Rep → ℚ) (G : Forest) (U e : ℕ → ℝ) (v : ℝ) : Prop :=
  ∃ V : ℕ → ℝ, V 0 = 0 ∧ V (nodes G) = v ∧
    (∀ k ≤ nodes G, 0 ≤ V k) ∧
    ∀ k < nodes G, 0 < U k ∧ 0 ≤ e k ∧
      V (k+1) ≤ V k / U k + (o G k + bill d G k) + o G k * e k

def Floors (d : Rep → ℚ) (h : GapState → ℚ) (m : Bool) (G : Forest)
    (e : ℕ → ℝ) : Prop :=
  (∀ k < nodes G, 0 ≤ e k) ∧ e 0 ≤ leastHat h m G 0 ∧
  ∀ k : ℕ, 1 ≤ k → k < nodes G →
    let F := (entryAt G k).2
    let q := leastHat h m G k
    if F = .nil then
      e k ≤ max q ((aEmpty d + χ * e (k-1)) / u m G k - 1)
    else
      ∃ v : ℝ, IsValue d F (fun j ↦ u m G (k - nodes F + j))
        (fun j ↦ e (k - nodes F + j)) v ∧ e k ≤ max q (v / u m G k - 1)

def G1 (a : Fin 80) (d : Rep → ℚ) : Prop :=
  ∀ i, 0 ≤ d i ∧ (d i : ℝ) ≤
    Real.exp (Transport.Gibbs.discount (X i - Transport.Gibbs.site a))
def G2 (h : GapState → ℚ) : Prop :=
  (∀ s, valid s → 0 ≤ h s) ∧ h none ≤ 1
def G3 (d : Rep → ℚ) : Prop :=
  ∀ G, paid G → 0 ≤ o G 0 + bill d G 0
def G4 (d : Rep → ℚ) (h : GapState → ℚ) : Prop :=
  (1 + (h none : ℝ)) * β ≤ aEmpty d + χ * (h none : ℝ) ∧
  ∀ G, nonemptyLabel G → ∀ m : Bool, h none ≤ h (some (4,G,m))
def G5 (d : Rep → ℚ) (h : GapState → ℚ) : Prop :=
  ∀ G, nonemptyLabel G → ∀ m : Bool, ∀ i : ℕ, i ≤ 3 →
    (1 + (h (some (i+1,G,m)) : ℝ)) * law.rate m G (i+1) ≤
      aEmpty d + χ * (h (some (i,G,m)) : ℝ)
def G6 (d : Rep → ℚ) (h : GapState → ℚ) : Prop :=
  ∀ G, nonemptyLabel G → ∀ m : Bool,
    ∃ (e : ℕ → ℝ) (v : ℝ), Floors d h m G e ∧ IsValue d G (u m G) e v ∧
      (1 + (h (some (0,G,m)) : ℝ)) * law.rate m G 0 ≤ v
def L3 : Prop :=
  ∀ a : Fin 80, ∃ (d : Rep → ℚ) (h : GapState → ℚ),
    G1 a d ∧ G2 h ∧ G3 d ∧ G4 d h ∧ G5 d h ∧ G6 d h

end
end PaperLower
