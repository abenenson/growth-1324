module

public import Growth1324.Lower.Finite.Prices.Packing.SharedColumns
public import Growth1324.Lower.Finite.Prices.Packing.SharedRowsCorrect
public import Growth1324.Lower.Finite.Prices.Packing.SharedRows
public import Growth1324.Lower.Finite.Prices.Layout.OrderedPrices
public import Growth1324.Lower.Finite.Prices.Bounds.ExponentialGridSound

/-! # Soundness and coverage of a triangular price table -/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

namespace Ledger
variable (d : Ledger)

theorem fetch_eq {α : Type} (f : Code → α) (p : Code) : d.fetch f p = f p := by
  simp only [fetch,atNat_eq,beq_iff_eq]
  split
  · rename_i h
    rw [h]
  rfl

theorem paths_eq (n : ℕ) : d.paths n = ways d.h d.db n := by
  induction n with
  | zero =>
    funext p
    rw [paths,ways]
  | succ n ih =>
    funext p
    rw [paths,ways]
    simp only [fetch_eq,ih]

theorem line_eq : d.line = Direct.row d.h d.db := by
  funext p
  simp only [line,Direct.row,fetch_eq,paths_eq]

theorem eval_eq (p q : Code) : d.eval p q = lhs d.h d.db p q := by
  simp only [eval,lhs,fetch_eq,line_eq,moment]

theorem verify_eq (ps : List (Code × Mark)) (f : Quote) :
    d.verify ps f = authenticate ps f d.h d.db := by
  unfold verify authenticate
  congr 1
  funext a
  simp only [columnOk,eval_eq]

variable {d} {ps : List (Code × Mark)} {f : Quote} {m n : ℕ}

theorem extend (a : d.block ps f 0 m = true) (b : d.block ps f m n = true) :
    d.block ps f 0 (m+n) = true := by
  simp only [block,List.drop_zero,List.take_add,List.all_append,Bool.and_eq_true] at a b ⊢
  exact ⟨a,b⟩

theorem cover (h : d.block ps f 0 n = true) (size : ps.length ≤ n) :
    authenticate ps f d.h d.db = true := by
  rw [← verify_eq]
  simpa only [block,List.drop_zero,List.take_of_length_le (show ps.zipIdx.length ≤ n by
    simpa using size),verify] using h

end Ledger

variable {ps : List (Code × Mark)} {g : Grid} {h : Params} {f : Quote}
    {r : ℝ} {x y : Code → ℕ}

theorem interpolated {db : Cache} {w : Values} (m : Model h db w r)
    (lower : authenticate ps f h db = true) (upper : compareAll ps f Chord.check = true) :
    Scores w h.g r ps := by
  rintro ⟨p,i⟩ hi q hq
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  have jq : (q,j) ∈ (ps.take (i+1)).zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  have eq : lhs h db p.1 q.1 = some (f i j) :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp lower _ hi) _ jq)
  have up : Chord.check p.2 q.2 (f i j) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp upper _ hi) _ jq
  exact (Chord.check_ok up).trans (m.lhs_ok eq)

theorem priced (lower : authenticate ps f h (g.cache x y) = true)
    (upper : compareAll ps f fastPair = true) : g.prices h x y ps = true := by
  apply List.all_eq_true.mpr
  rintro ⟨p,i⟩ hi
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  have jq : (q,j) ∈ (ps.take (i+1)).zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  have eq : lhs h (g.cache x y) p.1 q.1 = some (f i j) :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp lower _ hi) _ jq)
  change test h (g.cache x y) p q = true
  rw [test,eq]
  exact List.all_eq_true.mp (List.all_eq_true.mp upper _ hi) _ jq

theorem funded_scores (root : SmallRoot h.g r) (hr : h.Valid r) (cells : g.verify h = true)
    (lower : authenticate ps f h (g.cache x y) = true) (upper : compareAll ps f fastPair = true)
    (legal : ∀ i, Whole (ps.get i).1) :
    (menu ps legal).Checked (rate h.g) (den h.g r) :=
  scores root hr cells (priced lower upper) legal

end
end Domino.Checker.Direct.Chart
