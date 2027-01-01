module

public import Growth1324.Lower.TreeCoefficients.LowerRecipe
public import Growth1324.Lower.TreeCoefficients.Form

@[expose] public section

/-!
# Claims: which address stands for which task

A claim gives a form for each task of the recursion. `Claims.Closed` is the list of local conditions on the
claims. One list `coord` of shapes names the inputs of the sheet and its outputs.
-/

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap AlignedTransfer TreeGaps ProductRows Form
open scoped Classical
noncomputable section
variable {B : Library} (L : ReadingMap B)

/-- The form is contained in the offer, or it names one row whose terms are. -/
def Reach {n : ℕ} (T : Sheet n) (f g : Form) : Prop :=
  f.Within g ∨ ∃ e i r, f = [(1, e, [T.first + i])] ∧ T.rows[i]? = some r ∧ (times (pow e) (ofRow r)).Within g

structure Claims (B : Library) where
  rest : Forest → Forest → Forest → Bool → Form
  peel : Forest → Forest → Forest → Form
  restart : Forest → Forest → Form
  start : Index B → Form
  /-- the start divided by 1 - U -/
  full : Index B → Form
  aligned : List B.shape → List B.shape → Form
  /-- the constant, by number, for an output letter and an input letter -/
  cell : B.shape → B.shape → Option ℕ
  /-- for 1 / (1 - U) and for 1 / (1 - discount) -/
  inverse : Form × Form
  shifts : (A H D : Forest) → Finset (Shift A H)
  starts : Finset (Index B)

namespace Claims
variable {n : ℕ} (c : Claims B) (coord : Fin n → Index B)

def opening : Forest → Forest → Forest → Bool → Form
  | [], a::H, S, _ => times (pow (-1)) (c.rest (children a) H S false)
  | a::A, H, S, true => c.rest (promote (a::A)) H S false
  | _, _, _, _ => []
def base (A H S : Forest) (p : Bool) : Form :=
  if A = [] ∧ S = [] then (if H = [] then pow 0 else []) else c.opening A H S p
def back (A S : Forest) : Form :=
  if S = [] then pow 0 else if A ≠ [] ∧ ∀ a ∈ S, children a = [] then pow S.length else []
def close (A H S : Forest) : Form := c.peel A H S ++ times (back A S) (c.restart A H)
def guarded (A S : Forest) (f : Form) : Form := if A = [] ∧ S = [] then [] else f
def cellForm (d a : B.shape) : Form := match c.cell d a with | some i => [(1, 0, [1 + n + i])] | none => []

/-- The same list `coord` names the inputs, in `restart`, and the outputs, in `output`. For a wrong list these
conditions can fail. -/
structure Closed (h : ℝ) (T : Sheet n) : Prop where
  child : ∀ A H D, ∀ d ∈ c.shifts A H D, d.val.child = D
  rest : ∀ A H S p, Reach T (c.rest A H S p) (c.base A H S p ++ guarded A S (c.close A H S))
  nil : ∀ A H, c.peel A H [] = []
  peel : ∀ A H a S, Reach T (c.peel A H (a::S)) (times (pow (if A = [] then 0 else 1))
    ((if [] = children a then c.base A H S true ++ guarded A S (c.peel A H S) else []) ++
      (c.shifts A H (children a)).toList.flatMap fun d => c.rest d.val.active d.val.tail S true))
  restart : ∀ A H, Reach T (c.restart A H) (times (if A = [] then pow 0 else c.inverse.2)
    ((List.finRange n).flatMap fun j => times [(1, 0, [1 + j.val])] (c.peel A H (L.forest (coord j).val))))
  start : ∀ i, Reach T (c.start i) (times (pow i.val.length)
    (c.opening [] (L.forest i.val) [] false ++ c.close [] (L.forest i.val) []))
  full : ∀ i, Reach T (c.full i) (times (c.start i) c.inverse.1)
  alignedNil : c.aligned [] [] = pow 0
  aligned : ∀ d J a I, Reach T (c.aligned (d::J) (a::I)) (times (c.cellForm (n := n) d a) (c.aligned J I))
  unequal : ∀ J I, J.length ≠ I.length → c.aligned J I = []
  /-- Proved with `PositiveCircuit.geom32_le`. The two inverse inequalities must hold for every solution `y` of
  the rows. For a linked sheet, the row equations neither assign nor read values at addresses
  at or above `T.size`. -/
  inverse : ∀ v, Inside v → ∀ y, T.Values h (v ∘ coord) y →
    c.inverse.1.value h y ≤ (1 - U v)⁻¹ ∧ c.inverse.2.value h y ≤ (1 - discount h v)⁻¹
  output : ∀ j, Reach T [(1, (T.out j).1, [(T.out j).2])]
    (c.starts.toList.flatMap fun I => times (c.aligned (coord j).val I.val) (c.full I))

end Claims
end
end Growth1324.Lower.TreeCoefficients
