module

public import Growth1324.Lower.Finite.Prices.Bounds.ExponentialGrid
public import Growth1324.Lower.Finite.Prices.Packing.SharedRows

/-! # Triangular integer prices for a list of codes and marks

The proposed lower bounds allow arithmetic on the price side and
the profile side to be checked independently on identical indices.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

abbrev Quote := Nat → Nat → Nat

def compareAll (ps : List (Code × Mark)) (f : Quote) (test : Mark → Mark → Nat → Bool) :=
  ps.zipIdx.all fun (p,i) ↦ (ps.take (i+1)).zipIdx.all fun (q,j) ↦
    test p.2 q.2 (f i j)

def authenticate (ps : List (Code × Mark)) (f : Quote) (h : Params) (db : Cache) :=
  ps.zipIdx.all fun (p,i) ↦ (ps.take (i+1)).zipIdx.all fun (q,j) ↦
    lhs h db p.1 q.1 == some (f i j)

end Domino.Checker.Direct.Chart
