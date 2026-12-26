module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.LiteralLists

/-! # The value series, one order at a time

`jet` finds each coefficient from the ones before it and builds a new site at each
order. Here one check proves one coefficient, from literal earlier ones. `jet_from` puts the checks together. It says
that the interval series equals the first `k+1` pairs of the list mapped by `cellOfInts`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest
noncomputable section
set_option maxRecDepth 4096

/-- Check coefficient `j+1` using the first `j+1` pairs of integer endpoints. -/
def orderOk (a : Num) (j : ℕ) (L : Ints) : Bool :=
  sameL [nextCo a j ⟨(L.take (j+1)).map cellOfInts⟩] ((L.drop (j+1)).take 1)

theorem jet_from {a v : Num} {L : Ints} (first : sameL [v] (L.take 1) = true) (k : ℕ)
    (h : ∀ j < k, orderOk a j L = true) : jet a v k = ⟨(L.take (k+1)).map cellOfInts⟩ := by
  induction k with
  | zero => exact congrArg Ser.mk (sameL_eq first)
  | succ k ih =>
    have e := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have n := sameL_eq (h k (Nat.lt_succ_self k))
    rw [← e] at n
    have t : L.take (k+1+1) = L.take (k+1) ++ (L.drop (k+1)).take 1 := List.take_add
    rw [t,List.map_append,← n]
    exact congrArg (fun l ↦ Ser.mk (l ++ [nextCo a k (jet a v k)])) (congrArg Ser.list e)

end
end Domino.Motif.Eight.Arith.Pack
