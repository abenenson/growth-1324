import Growth1324.Upper.Check.Contours.Rows.RationalInequalities

/-! A single graph price table suffices for both kinds of read. -/
namespace ContourBinding
open Contour Folded.Order RootBinding

def extend (P : Graph.Word → ℕ) (k : Word) : ℕ :=
  match k with
  | true :: w => P (current (Sites.readWord [] (true :: w)))
  | _ => P k

theorem on_graph (P : Graph.Word → ℕ) {v : Graph.Word} (hv : v ∈ Graph.codes) :
    extend P v = P v := by
  cases v with
  | nil => rfl
  | cons b w =>
    cases b with
    | false => rfl
    | true =>
      rw [Graph.codes_mem] at hv
      rcases hv with h | h <;> have z := h.1 <;> simp [Graph.need] at z

theorem on_stack (P : Graph.Word → ℕ) (i : State) :
    extend P (suffix i.val) = P (current i.val) := by
  obtain ⟨s,r⟩ := i
  change extend P (suffix s) = P (current s)
  cases s using List.reverseRecOn with
  | nil => rfl
  | append_singleton a w =>
    have d := (Sites.decode r).1
    rw [(orientation a w).1] at d ⊢
    change P (current (Sites.readWord [] (true :: w))) = _
    rw [d]

/-- Preserve the original q, g and feature tables. -/
def withPrices (B : Book) (P : Graph.Word → ℕ) : Book :=
  { B with H := extend P, expiry := fun i => oldest i.val }

theorem keys_constructed (B : Book) (P : Graph.Word → ℕ) (i : State) :
    keysOK (withPrices B P) i = true := by
  rw [keysOK,decide_eq_true_eq]
  exact ⟨rfl,(on_stack P i).trans (on_graph P (current_member i)).symm⟩

theorem due_constructed (B : Book) (P : Graph.Word → ℕ) (i : State) :
    (expected (withPrices B P) i).ho = (Charge.expire i.val).map (fun w => P (bits w)) := by
  change (oldest i.val).map (extend P) = _
  have k := oldest_eq i.val
  cases e : Charge.expire i.val with
  | none => rw [e] at k; simp [k]
  | some w =>
    rw [e,Option.map_some] at k
    rw [k,Option.map_some,Option.map_some,on_graph P (oldest_member i k).1]

def price (P : Graph.Word → ℕ) (w : Graph.Word) : ℚ := (P w : ℚ) / U
/-- Acceptance with the extended price book gives the contour tests for the original graph prices. -/
theorem original_prices {B : Book} {T : Tree} {P : Graph.Word → ℕ}
    (ok : accept (withPrices B P) T = true) :
    Charge.Tests (bias ok) (price P) (g (withPrices B P) T) y := by
  let b := withPrices B P
  have same {v : Graph.Word} (hv : v ∈ Graph.codes) : price P v = H b v := by
    change (P v : ℚ) / U = (extend P v : ℚ) / U
    rw [on_graph P hv]
  have eq (i : State) : Charge.val (price P) i.val = Charge.val (H b) i.val :=
    same (current_member i)
  have a := tests ok
  refine ⟨a.positive,a.unit,a.pos,a.close,?_,?_⟩
  · intro i e
    have up : Charge.val (price P) (O i.val) = Charge.val (H b) (O i.val) := eq (advance i)
    rw [up,eq i]
    exact a.ordinary i e
  intro i w e
  have up : Charge.val (price P) (O i.val) = Charge.val (H b) (O i.val) := eq (advance i)
  have k : oldest i.val = some (bits w) := by simp [oldest_eq,e]
  rw [up,eq i,same (oldest_member i k).1]
  exact a.expiring i w e

end ContourBinding
