module

public import Growth1324.Lower.Finite.Prices.Layout.ChartLayout
public import Growth1324.Lower.Finite.Prices.Packing.SharedRows

/-! # Correctness of shorter-row sharing -/
@[expose] public section
namespace Domino.Checker.Direct.Chart.Grid

variable (g : Grid) (back : Bool) (i j k : ℕ)

theorem vector_congr {f p : ℕ → Box} (eq : ∀ u < k, f u = p u) :
    vector f k = vector p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vector,vector,ih (fun u h ↦ eq u (by omega)),eq k (by omega)]

theorem borrow_eq {s : ℕ → ℕ → Box}
    (ok : ∀ i j, s i j = vector (g.operand back i j) k) :
    g.borrow back i j k s = vector (g.operand back i j) k := by
  simp only [borrow,atNat_eq,aligned,every_iff,Nat.beq_eq]
  split
  · rename_i same
    rw [ok]
    refine vector_congr _ fun u hu ↦ ?_
    simp only [operand,← same u hu]
  rfl

theorem bank_eq : g.bank back k i j = vector (g.operand back i j) k := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => rw [bank,borrow_eq _ _ _ _ _ ih,vector]

theorem use_eq (mask : Bool) :
    g.useBank back mask k i j =
      vector (g.operand back i j) (if mask then k else k+1) := by
  unfold useBank
  split
  · exact borrow_eq _ _ _ _ _ (fun a b ↦ bank_eq g back a b k)
  exact bank_eq ..

theorem cachedCut_eq : g.cachedCut i j k = g.cut i j k := by
  simp only [cachedCut,cut,atNat_eq,use_eq]
  rfl

theorem sweep_eq :
    sweep (g.cachedCut i j) k = g.combine i j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sweep,combine,ih,cachedCut_eq]

theorem cached_eq (h : Params) : g.cached h = g.verify h := by
  have e : g.cachedCell h = g.cell h := by
    funext a b
    simp only [cachedCell,sweep_eq]
    rfl
  rw [cached,e]
  rfl

end Domino.Checker.Direct.Chart.Grid
