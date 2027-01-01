module

public import Growth1324.Lower.ProductRows.Local
public import Growth1324.Lower.ProductRows.Packed
public import Growth1324.Lower.IntegerSplit.Replay

@[expose] public section

/-!
# Sheets of rows

A sheet has the coordinates as inputs, constants, and rows. A row is a factor times a sum of products.
`Sheet.Accepted` lists the integer tests of a sheet with its loads and payments. `Sheet.extended` is the
map on all shapes that a sheet gives with an injective list of coordinates: the outputs on the list and
zero elsewhere.
-/

namespace Growth1324.Lower.ProductRows
open IntegerSplit
open scoped Classical
noncomputable section

/-- The product mult * h ^ exp * y left * y right. -/
structure Term where
  mult : ℕ
  exp : ℤ
  left : ℕ
  right : ℕ

structure Row where
  factor : ℕ
  terms : List Term

/-- Addresses: 0 is the number one, 1 to n are the coordinates, then the constants, then the rows. The first `fixed`
rows use no coordinate. All other rows carry a load. Values are integers in units of 1 / scale. -/
structure Sheet (n : ℕ) where
  scale : ℕ
  loss : ℕ
  constants : List ℕ
  rows : List Row
  fixed : ℕ
  /-- exponent and address of each output -/
  out : Fin n → ℤ × ℕ
  weight : Fin n → ℕ
  /-- stored value at an address -/
  z : ℕ → ℕ
  /-- load of a row, by row number -/
  load : ℕ → ℕ
  power : ℤ → ℕ

namespace Sheet
variable {n : ℕ} (T : Sheet n)

def first := 1 + n + T.constants.length
def size := T.first + T.rows.length
def Fixed (a : ℕ) : Prop := a = 0 ∨ n < a ∧ a < T.first + T.fixed

def Linked : Prop := ∀ i r, T.rows[i]? = some r →
  r.factor < T.first + i ∧ ∀ t ∈ r.terms, 0 < t.mult ∧ t.left < T.first + i ∧ t.right < T.first + i

/-- y solves the rows at the coordinates u. -/
def Values (h : ℝ) (u : Fin n → ℝ) (y : ℕ → ℝ) : Prop :=
  y 0 = 1 ∧ (∀ j : Fin n, y (1 + j.val) = u j) ∧
  (∀ i (c : ℕ), T.constants[i]? = some c → y (1 + n + i) = (c : ℝ) / T.scale) ∧
  ∀ i r, T.rows[i]? = some r → y (T.first + i) =
    y r.factor * (r.terms.map fun t => (t.mult : ℝ) * h ^ t.exp * y t.left * y t.right).sum

def value (h : ℝ) (u : Fin n → ℝ) : ℕ → ℝ := Classical.epsilon (T.Values h u)
def eval (h : ℝ) (u : Fin n → ℝ) (j : Fin n) : ℝ := h ^ (T.out j).1 * T.value h u (T.out j).2

/-- The map on all shapes: the outputs on the list, zero elsewhere. -/
def extended {ι : Type*} (h : ℝ) (coord : Fin n → ι) (v : ι → ℝ) : ι → ℝ :=
  Function.extend coord (T.eval h (v ∘ coord)) 0

/-- A term with its payment and the allowance for rounding up. -/
structure Line extends Term where
  pay : ℕ
  extra : ℕ

variable (lines : ℕ → List Line) (incoming : Fin n → ℕ)

def amount (t : Term) : ℕ := t.mult * T.power t.exp * T.z t.left * T.z t.right
def loaded : List ℕ := (List.range T.rows.length).filter fun i => T.fixed ≤ i
def factorOf (i : ℕ) : ℕ := (T.rows[i]?.map Row.factor).getD 0
/-- All payments, without those to fixed addresses. -/
def entries : List (ℕ × ℕ) :=
  ((T.loaded.flatMap fun i => (T.factorOf i, T.load i) :: (lines i).flatMap fun q => [(q.left, q.pay), (q.right, q.pay)]) ++
    List.ofFn fun j => ((T.out j).2, T.weight j)).filter fun q => ¬ T.Fixed q.1
def demand : List (ℕ × ℕ) :=
  (List.ofFn fun j : Fin n => (1 + j.val, incoming j)) ++ T.loaded.map fun i => (T.first + i, T.load i)
def charge : ℕ := (T.loaded.map fun i => ((lines i).map Line.extra).sum).sum
def outAt (j : Fin n) : ℕ := T.power (T.out j).1 * T.z (T.out j).2 / T.scale

structure Accepted (h : ℝ) : Prop where
  linked : T.Linked
  scale : 0 < T.scale
  price : 0 < h
  powers : ∀ e, (T.power e : ℝ) / T.scale ≤ h ^ e
  one : T.z 0 = T.scale
  positive : ∀ a < T.size, 0 < T.z a
  inputs : ∀ j : Fin n, T.z (1 + j.val) ≤ T.scale
  constants : ∀ i c, T.constants[i]? = some c → T.z (1 + n + i) = c
  row : ∀ i r, T.rows[i]? = some r →
    T.z (T.first + i) * T.scale ^ 3 ≤ T.z r.factor * (r.terms.map T.amount).sum
  fixed : ∀ i r, T.rows[i]? = some r → i < T.fixed →
    T.Fixed r.factor ∧ ∀ t ∈ r.terms, T.Fixed t.left ∧ T.Fixed t.right
  shares : ∀ i r, T.rows[i]? = some r → T.fixed ≤ i →
    (lines i).map Line.toTerm = r.terms ∧ ((lines i).map Line.pay).sum = T.load i ∧
    ∀ q ∈ lines i, q.pay * (r.terms.map T.amount).sum ≤ (T.load i + q.extra) * T.amount q.toTerm
  /-- obtained from one comparison of two numbers by `packed_tally` -/
  accounts : ∀ a, tally (T.entries lines) a = tally (T.demand incoming) a
  outputs : ∀ j, (T.out j).2 < T.size ∧ 0 < T.outAt j
  enough : ∀ j, T.weight j ≤ incoming j
  score : 0 < (∑ j, (gain (T.weight j) (T.outAt j) (T.z (1 + j.val)) -
    (T.loss : ℤ) * ((incoming j : ℤ) - T.weight j))) - (T.charge lines : ℤ)

/-- A solution of the rows, address by address. A reference to a later address counts as zero. -/
def solution (h : ℝ) (u : Fin n → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 1
  else if p : a - 1 < n then u ⟨a - 1, p⟩
  else if a < T.first then (T.constants.getD (a - (1 + n)) 0 : ℝ) / T.scale
  else match T.rows[a - T.first]? with
    | none => 0
    | some r => (if _q : r.factor < a then solution h u r.factor else 0) * (r.terms.map fun t =>
        (t.mult : ℝ) * h ^ t.exp * (if _q : t.left < a then solution h u t.left else 0) *
          (if _q : t.right < a then solution h u t.right else 0)).sum
termination_by a
decreasing_by all_goals assumption

theorem solution_values (h : ℝ) (u : Fin n → ℝ) (link : T.Linked) : T.Values h u (T.solution h u) := by
  refine ⟨by rw [solution]; simp, fun j => ?_, fun i c e => ?_, fun i r e => ?_⟩
  · rw [solution]
    simp [j.isLt]
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp e
    have a1 : ¬ 1 + n + i = 0 := by omega
    have a2 : ¬ 1 + n + i - 1 < n := by omega
    have a3 : 1 + n + i < T.first := by unfold first; omega
    rw [solution]
    simp [a2, a3, List.getD, lt]
  · have a0 : 1 + n ≤ T.first := Nat.le_add_right _ _
    have a1 : ¬ T.first + i = 0 := by omega
    have a2 : ¬ T.first + i - 1 < n := by omega
    have a3 : ¬ T.first + i < T.first := by omega
    obtain ⟨f, ts⟩ := link i r e
    conv_lhs => rw [solution]
    simp only [a1, a2, a3, ite_false, dite_false, Nat.add_sub_cancel_left, e, f, dite_true]
    congr 2
    refine List.map_congr_left fun t m => ?_
    simp only [(ts t m).2.1, (ts t m).2.2, dite_true]

/-- The rows have a solution, so `value` is one. -/
theorem value_spec (h : ℝ) (u : Fin n → ℝ) (link : T.Linked) : T.Values h u (T.value h u) :=
  Classical.epsilon_spec ⟨_, T.solution_values h u link⟩

end Sheet
end
end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
