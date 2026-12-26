import Growth1324.Upper.Rounding.Dyadic.SlackBound

/-! Small exact boundary and mutation checks. -/
namespace Folded.Order.Arithmetic
open Error Packed

def ceilingLane (s t : ℕ) (b x : ℤ) : Slice :=
  ⟨s,1,0,(fun _ => x),(fun _ => .up),b,x,b,(delta t .up).toNat,low s 1 t⟩

theorem strict_up_carry :
    upOK (ceilingLane 4 2 0 12) 2 12 = true ∧
    fitsAll 4 1 (fun _ => 13) = true ∧ upOK (ceilingLane 4 2 0 13) 2 13 = false ∧
    upOK (ceilingLane 4 2 0 14) 2 14 = false := by
  decide

theorem signed_up_edges :
    upOK (ceilingLane 4 2 1 (-4)) 2 (-4) = true ∧ result (ceilingLane 4 2 1 (-4)) 2 = -1 ∧
    upOK (ceilingLane 4 2 1 (-5)) 2 (-5) = false ∧
    result (ceilingLane 4 2 1 (-3)) 2 = 0 ∧ rd 2 .nearest (-3) = -1 ∧
    result (ceilingLane 4 2 1 1) 2 = 1 ∧ rd 2 .nearest 1 = 0 := by
  decide

theorem exact_up_zero :
    upOK (ceilingLane 3 0 2 (-2)) 0 (-2) = true ∧
    result (ceilingLane 3 0 2 (-2)) 0 = -2 ∧
    upOK {ceilingLane 3 0 2 (-2) with modes := fun _ => .nearest} 0 (-2) = false := by
  decide

theorem bad_up_constants :
    upOK {ceilingLane 5 2 1 2 with offsets := 2} 2 2 = false ∧
    upOK {ceilingLane 5 2 1 2 with mask := 0} 2 2 = false ∧
    upOK {ceilingLane 5 2 1 2 with input := 1} 2 2 = false := by
  decide
/-- Five values of `rawSlack`, at equality and next to it. -/
theorem reject_missing_unit :
    rawSlack 2 1 = 0 ∧ rawSlack 2 2 = -1 ∧ rawSlack 2 0 = 1 ∧
    rawSlack 1 (-1) = 0 ∧ rawSlack 1 (-2) = 1 := by
  decide

def blockOf (s m : ℕ) (x : Packed.Vec) (h : ℤ) : Square :=
  ⟨reflected m,x,h,pack s (2*m) (mirror m x) + base (s*(2*m))*h,
   (pack s (2*m+2*m-1) (fun _ => base (s-1))).toNat⟩

def edge (x : ℤ) := blockOf 50 1 (fun _ => x) 0

def oneOK (x sl : ℤ) := squareOK (Equiv.refl (Fin 1)) (fun _ => x) (edge x) 50 20 sl

theorem sign_before_square :
    squareRead 50 1 (edge 0).input (edge 0).offsets = 0 ∧
    oneOK 0 0 = false ∧ oneOK 0 (-1) = false ∧ oneOK 0 1 = true := by
  decide

theorem exact_quarter :
    oneOK (2^20-2^18) 1 = true ∧ oneOK (2^20-2^18+1) 1 = false ∧
    oneOK (-(2^20-2^18)) 1 = true ∧ oneOK (-(2^20-2^18)-1) 1 = false := by
  decide

def opposite : Packed.Vec := fun i => if i = 0 then 1 else -1

def pairOK (C : Square) (s w : ℕ) :=
  squareOK (Equiv.refl (Fin 2)) (fun i => opposite i.val) C s w 1

theorem signed_center :
    opposite 0 + opposite 1 = 0 ∧
    pairOK (blockOf 6 2 opposite (-3)) 6 1 = true ∧
    squareRead 6 2 (blockOf 6 2 opposite (-3)).input (blockOf 6 2 opposite (-3)).offsets = 4 := by
  decide

def wrongPair := {blockOf 6 2 opposite 0 with
  input := pack 6 4 (fun j => opposite (j%2))}

theorem false_small_center :
    squareRead 6 2 wrongPair.input wrongPair.offsets = -4 ∧
    compareSquare wrongPair 6 2 1 = true ∧ pairOK wrongPair 6 1 = false := by
  decide

theorem reject_omissions :
    pairOK {blockOf 6 2 opposite 0 with tags := [0,1,1]} 6 1 = false ∧
    pairOK {blockOf 6 2 opposite 0 with input := pack 6 3 (mirror 2 opposite)} 6 1 = false ∧
    pairOK {blockOf 6 2 opposite 0 with offsets := 0} 6 1 = false := by
  decide

theorem equal_values_wrong_tags :
    squareOK (Equiv.refl (Fin 2)) (fun _ => 0)
      {blockOf 6 2 (fun _ => 0) 0 with tags := [0,1,0,1]} 6 1 1 = false ∧
    squareOK (Equiv.refl (Fin 2)) (fun _ => 0)
      {blockOf 6 2 (fun _ => 0) 0 with tags := [0,0,0,0]} 6 1 1 = false := by
  decide

theorem reject_stride_equality :
    squareRoom 6 2 1 = true ∧ squareRoom 5 2 1 = false ∧
    pairOK (blockOf 5 2 opposite 0) 5 1 = false ∧
    squareRoom 20 0 1 = false ∧ squareRoom 0 1 0 = false := by
  decide

theorem reject_at_cap :
    squareOK (Equiv.refl (Fin 1)) (fun _ => -2) (blockOf 6 1 (fun _ => -2) 0) 6 1 1 = false ∧
    squareOK (Equiv.refl (Fin 1)) (fun _ => 2) (blockOf 6 1 (fun _ => 2) 0) 6 1 1 = false := by
  decide

theorem wrong_coordinate :
    squareOK (Equiv.refl (Fin 2)) (fun i => opposite (1-i.val))
      (blockOf 6 2 opposite 0) 6 1 1 = false := by
  decide

def toyPlan : Plan :=
  ⟨20,3,0,(fun _ => .up),0,0,0,0,(fun _ _ => 0)⟩

def toyRow (p u x : ℤ) : BudgetRow :=
  ⟨ceilingLane 5 1 4 p,ceilingLane 36 30 8 (scaledToken u),edge x⟩

def toyCheck (p u x : ℤ) (r : BudgetRow) :=
  rowOK (Equiv.refl (Fin 1)) toyPlan 1 20 p u (fun _ => x) r

theorem signed_row_cancellation :
    rawSlack (-1) (-5) = 1 ∧ toyCheck (-3) (-5) 786432 (toyRow (-3) (-5) 786432) = true ∧
    toyCheck (-3) (-5) 786433 (toyRow (-3) (-5) 786433) = false ∧
    toyCheck (-3) (-4) 0 (toyRow (-3) (-4) 0) = false := by
  decide

theorem reject_substitution :
    toyCheck 3 0 1 (toyRow 3 0 1) = true ∧ toyCheck 3 1 1 (toyRow 3 0 1) = false ∧
    toyCheck 4 0 1 (toyRow 3 0 1) = false ∧ toyCheck 3 0 (-1) (toyRow 3 0 1) = false := by
  decide

def toyPlace (lane : ℕ) (x word : ℤ) :=
  placement (Equiv.refl (Fin 1)) toyPlan (fun _ =>
    ⟨ceilingLane 5 1 4 3,ceilingLane 36 30 8 0,
      {ceilingLane 50 0 0 1 with
        lane := lane
        count := 3
        input := word
        fields := fun i => if i = 1 then x else 1}⟩) (toyRow 3 0 1)

theorem reject_detached_word :
    toyPlace 0 1 (edge 1).input = true ∧ toyPlace 0 1 0 = false ∧
    toyPlace 1 1 (edge 1).input = false ∧ toyPlace 0 0 (edge 1).input = false := by
  decide

end Folded.Order.Arithmetic
