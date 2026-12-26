import Growth1324.Upper.Check.Basis.BasisTest

namespace BasisHostile
open BasisZ PayPack

def single (x : ℤ) : FreeRound.Vec := fun j => if j = 25 then x else 0

def testColumns : PayShare.Columns :=
  ⟨0,1,fun _ => (0,0),fun j => (single 5 j + offset,|single 5 j|),fun _ => (0,0)⟩

theorem field25 (x : ℤ) :
    mix testColumns.thin offset testColumns.phiThin (single x) = (x*5,|x| * 5) := by
  simp [mix,testColumns,single,ite_mul,abs_ite]
  ring

theorem scale_live :
    column testColumns 5 (single 1) (fun _ : Fin 1 => 5) = true ∧
    column testColumns (5*2^40) (single 1) (fun _ : Fin 1 => 5*2^40) = false ∧
    column testColumns 5 (single 2) (fun _ : Fin 1 => 5) = false ∧
    column testColumns 5 (single (-1)) (fun _ : Fin 1 => -5) = true ∧
    column testColumns 4 (single 1) (fun _ : Fin 1 => 5) = false := by
  simp only [column,field25]
  decide +kernel

theorem denominator :
    Coefficient.eval (Coefficient.unpack (single 5)) (Assembly.dyad 0 (single 1)) = 5 / 2^40 ∧
    Coefficient.eval (Coefficient.unpack (single 5)) (Assembly.dyad 0 (single 1)) ≠ 5 ∧
    Coefficient.eval (Coefficient.unpack (single 5)) (Assembly.dyad 1 (single 1)) = 5 / 2^41 := by
  have h : FreeRound.dot (single 1) (single 5) = 5 := by
    simp [FreeRound.dot,single,ite_mul]
  norm_num [evalDyad,h]

theorem cancellation :
    (1 : ℤ) + (-1) = 0 ∧
    BasisPack.check 152 2 1 (1+Packed.base 152) (0,0)
      (fun i => if i = 0 then 1 else -1) = false := by
  decide +kernel

theorem strict :
    BasisPack.check 152 1 1 1 (1,Packed.base 152 - 2) (fun _ => 1) = true ∧
    BasisPack.check 152 1 1 1 (1,Packed.base 152 - 1) (fun _ => 1) = false := by
  decide +kernel

theorem carry_alias :
    Packed.pack 3 2 (fun i => if i = 0 then 8 else -1) = 0 ∧
    BasisPack.check 3 2 0 9 (0,8) (fun _ => 0) = false := by
  decide +kernel

theorem empty {n : ℕ} (T : Tables n 0) (C : PayShare.Columns) : check T C = true :=
  PayCheck.all_sites.mpr fun _ => PayCheck.all_sites.mpr fun j => Fin.elim0 j

theorem tail {b : PayCheck.Book 16796} (C : PayShare.Columns) (h : Source C b)
    (β : ℤ) (v : FreeRound.Vec) (g : Fin 16796 → ℤ)
    (bad : FreeRound.dot v (b.φ 16795) ≠ g 16795) : column C β v g ≠ true := by
  intro ok
  have eq := ((BasisPack.check_iff h.1 (mixSpec h.1 h.2 v)).mp
    (show BasisPack.check 152 16796 β C.thin (mix C.thin offset C.phiThin v)
      (extendZ g) = true from ok)).2 (16795 : Fin 16796).val (Fin.isLt _)
  rw [atIndex,extendZ,dite_eq_left (Fin.isLt _)] at eq
  exact bad eq

end BasisHostile
