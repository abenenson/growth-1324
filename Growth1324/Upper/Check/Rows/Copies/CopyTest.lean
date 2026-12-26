import Growth1324.Upper.Check.Rows.Copies.CopyFields
import Growth1324.Upper.Check.Rows.Copies.CopyNorm

open Coefficient Assembly Packed
namespace CopyZ

variable {n : ℕ} (b : PayCheck.Book n) (P : Policy) (M : Transfer n)
    (D : Layout M.m) (v : FreeRound.Vec) (G : ℤ) (w : FreeRound.Vec)

def matchesTransfer := M.H = (fun i => dyad D.h (D.H i)) ∧ M.V = dyad D.e D.V

def formedZ := norm D v G && PayCheck.every (fieldZ P M D v G w)

def compareZ : Option FreeRound.Vec → Bool
  | none => false
  | some r => formedZ P M D v G r

theorem combine (width : ℕ) (out : FreeRound.Vec) (f g : Field → Bool)
    (eq : ∀ j, f j = true ↔ (width ≤ j.val → j.val < 20 → out j = 0) ∧ g j = true) :
    PayCheck.every f = true ↔ padded width out = true ∧ PayCheck.every g = true := by
  constructor
  · intro all
    have each (j : Field) := (eq j).mp (PayCheck.all_sites.mp all j)
    refine ⟨?_,PayCheck.all_sites.mpr fun j => (each j).2⟩
    unfold padded
    apply decide_eq_true
    exact fun j => (each j).1
  rintro ⟨pad,all⟩
  unfold padded at pad
  rw [decide_eq_true_eq] at pad
  exact PayCheck.all_sites.mpr fun j => (eq j).mpr ⟨pad j,PayCheck.all_sites.mp all j⟩

theorem fieldsSpec (hv : M.V = dyad D.e D.V) (hf : factor b P M = true) :
    PayCheck.every (fieldZ P M D v G w) = true ↔
    padded P.width w = true ∧
    PayCheck.every (fun j : Field => if j = 0 ∨ 20 ≤ j.val then
      ceilingOK (major P M (unpack v) (value D.g G) j) (unpack w j)
    else decide (major P M (unpack v) (value D.g G) j = unpack w j)) = true := by
  exact combine P.width w _ _ (fieldSpec b P M D v G w hf hv)

theorem boundSpec (hh : M.H = (fun i => dyad D.h (D.H i)))
    (h : ready D = true) (g : fits D v = true) :
    norm D v G = true ↔
      (G < base D.beta ∧ BlockZ.room D.t M.m D.b (q D G) = true) ∧
      (0 ≤ value D.g G ∧ Coefficient.sq (fun i => eval (unpack v) (M.H i)) ≤ (value D.g G)^2) := by
  rw [hh]
  exact mirrorSpec D v G h g

theorem formedSpec (bind : matchesTransfer M D) (hf : factor b P M = true)
    (h : ready D = true) (g : fits D v = true) :
    formedZ P M D v G w = true ↔
      (G < base D.beta ∧ BlockZ.room D.t M.m D.b (q D G) = true) ∧
      formed P M (unpack v) (value D.g G) w = true := by
  have a := boundSpec M D v G bind.1 h g
  have u := fieldsSpec b P M D v G w bind.2 hf
  simp only [formedZ,formed,Bool.and_eq_true,decide_eq_true_eq,a,u,and_assoc]

/-- Given the transfer match, factor check, readiness and input bounds, the integer comparison is equivalent to the size and room guards together with compareCopy. -/
theorem compareSpec (bind : matchesTransfer M D) (hf : factor b P M = true)
    (h : ready D = true) (g : fits D v = true) (r : Option FreeRound.Vec) :
    compareZ P M D v G r = true ↔
      (G < base D.beta ∧ BlockZ.room D.t M.m D.b (q D G) = true) ∧
      compareCopy P M v (value D.g G) r = true := by
  cases r with
  | none => simp [compareZ,compareCopy]
  | some w => exact formedSpec b P M D v G w bind hf h g

end CopyZ
