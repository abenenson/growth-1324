module

public import Growth1324.Lower.Finite.Prices.Quotes.MixedTerms
public import Growth1324.Lower.Finite.Prices.Packing.SharedColumnsSound
public import Growth1324.Lower.Data.Prices.Packs.Lines

/-! # A price as a sum over two stored lines

The line of a code lists its root parts with their weights. `Direct.lhs` computes a price from two lines and the mixed terms of
their parts. Given two matching lines with part indices below 2,475, `lhs_line` gives the price as a weighted sum of floored inner sums, divided by 10^32 and rounded down.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct (Code lhs mixed unit)
open Checker.Direct.Chart
open Growth1324.Lower
export QuoteLanes (one size partOf weight sumAt priceAt)
open Bind.Rule.Lanes (lane)

/-- The line of row `j`: its parts with weights of 104 bits. -/
noncomputable def line (j : ℕ) : ℕ := Data.PriceLines.get j

theorem lines_run : Data.PriceLines.run 0 = 2400 := by decide +kernel
/-- Every line is stored. -/
theorem line_stored {j : ℕ} (hj : j < 2400) : ∃ w, Data.PriceLines.find j = some w :=
  Bank.run_find lines_run (by decide) j (Nat.zero_le _) hj

/-- The list that a line stands for. -/
noncomputable def entries (l : ℕ) : List (Code × ℕ) :=
  (List.range (size l)).map fun t ↦ (code (partOf 104 l t),weight 104 l t)

/-- All parts of a line have numbers below `n`. -/
def partsIn (n l : ℕ) : Bool := atNat (size l) fun k ↦ every k fun t ↦ Nat.blt (partOf 104 l t) n

theorem partsIn_get {n l t : ℕ} (h : partsIn n l = true) (ht : t < size l) : partOf 104 l t < n := by
  rw [partsIn,atNat_eq] at h
  exact Nat.blt_eq.mp (Grid.every_iff.mp h t ht)

/-! ## Folds -/

theorem fold_sum {α : Type} {l : List α} {step : ℕ → α → Option ℕ} {k : α → ℕ}
    (h : ∀ x ∈ l, ∀ s, step s x = some (s+k x)) (s : ℕ) : l.foldlM step s = some (s+(l.map k).sum) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons,h x List.mem_cons_self s]
    change l.foldlM step (s+k x) = _
    rw [ih fun y hy ↦ h y (List.mem_cons_of_mem x hy),List.map_cons,List.sum_cons,Nat.add_assoc]

theorem range_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ,List.map_singleton,List.sum_singleton]

theorem entries_sum (l : ℕ) (f : Code × ℕ → ℕ) :
    ((entries l).map f).sum = ∑ t ∈ Finset.range (size l), f (code (partOf 104 l t),weight 104 l t) := by
  rw [entries,List.map_map,range_sum]
  rfl

theorem entries_mem {l : ℕ} {x : Code × ℕ} (h : x ∈ entries l) :
    ∃ t < size l, x = (code (partOf 104 l t),weight 104 l t) := by
  obtain ⟨t,ht,e⟩ := List.mem_map.mp h
  exact ⟨t,List.mem_range.mp ht,e.symm⟩

/-! ## The price -/

/-- **A price from two stored lines.** -/
theorem lhs_line {p q : Code} {l m : ℕ} (hp : Checker.Direct.row MenuPage.config db p = some (entries l))
    (hq : Checker.Direct.row MenuPage.config db q = some (entries m)) (inl : partsIn 2475 l = true)
    (inm : partsIn 2475 m = true) : lhs MenuPage.config db p q =
      some ((∑ s ∈ Finset.range (size m), weight 104 m s*(sumAt 104 term l (partOf 104 m s)/one))/
        100000000000000000000000000000000) := by
  have inner (s : ℕ) (hs : s < size m) : (entries l).foldlM (fun (v : ℕ) (i : Code × ℕ) ↦ do
      let e ← mixed MenuPage.config db i.1 (code (partOf 104 m s))
      return v+i.2*e) 0 = some (sumAt 104 term l (partOf 104 m s)) := by
    have cell (t : ℕ) (ht : t < size l) := mixed_at (partsIn_get inl ht) (partsIn_get inm hs)
    let k : Code × ℕ → ℕ := fun i ↦ i.2*(mixed MenuPage.config db i.1 (code (partOf 104 m s))).getD 0
    rw [fold_sum (k := k),Nat.zero_add,entries_sum]
    · refine congrArg some (Finset.sum_congr rfl fun t ht ↦ ?_)
      change weight 104 l t*_ = _
      rw [cell t (Finset.mem_range.mp ht),Option.getD_some]
    · intro x hx v
      obtain ⟨t,ht,rfl⟩ := entries_mem hx
      change ((mixed MenuPage.config db (code (partOf 104 l t)) (code (partOf 104 m s))).bind fun e ↦ some (v+weight 104 l t*e)) =
        some (v+weight 104 l t*(mixed MenuPage.config db (code (partOf 104 l t)) (code (partOf 104 m s))).getD 0)
      rw [cell t ht]
      rfl
  let total : Code × ℕ → ℕ := fun j ↦ j.2*(((entries l).foldlM (m := Option) (fun (v : ℕ) (i : Code × ℕ) ↦ do
      let e ← mixed MenuPage.config db i.1 j.1
      return v+i.2*e) 0).getD 0/unit)
  have outer : (entries m).foldlM (fun (s : ℕ) (j : Code × ℕ) ↦ do
      let u ← (entries l).foldlM (fun (v : ℕ) (i : Code × ℕ) ↦ do
        let e ← mixed MenuPage.config db i.1 j.1
        return v+i.2*e) 0
      return s+j.2*(u/unit)) 0 =
        some (∑ s ∈ Finset.range (size m), weight 104 m s*(sumAt 104 term l (partOf 104 m s)/one)) := by
    rw [fold_sum (k := total),Nat.zero_add,entries_sum]
    · refine congrArg some (Finset.sum_congr rfl fun s hs ↦ ?_)
      change weight 104 m s*(Option.getD _ 0/unit) = _
      rw [inner s (Finset.mem_range.mp hs),Option.getD_some]
      rfl
    · intro x hx v
      obtain ⟨s,hs,rfl⟩ := entries_mem hx
      have e := inner s hs
      change (Option.bind _ fun u ↦ some (v+weight 104 m s*(u/unit))) = some (v+weight 104 m s*(Option.getD _ 0/unit))
      rw [e]
      rfl
  unfold lhs
  rw [hp,hq]
  change (Option.bind _ fun r ↦ some (r/unit/(unit/Checker.scale))) = _
  rw [outer]
  change some _ = some _
  rw [Nat.div_div_eq_div_mul]
  rfl

/-! ## A block of the ledger -/

/-- The ledger of the payment. -/
noncomputable def ledger : Ledger := ⟨key,colHint,db,MenuPage.config⟩

/-- The stored lines are those of the menu `ps`. -/
def Lined (ps : List (Code × Checker.Mark)) : Prop :=
  ∀ (j : ℕ) (x : Code × Checker.Mark), ps[j]? = some x → j < 2400 ∧ Checker.Direct.row MenuPage.config db x.1 = some (entries (line j)) ∧
    partsIn 2475 (line j) = true

/-- **The payment of a range of rows** from the prices of its pairs. -/
theorem block_of {ps : List (Code × Checker.Mark)} (lined : Lined ps) {f : Quote} {a k : ℕ}
    (paid : ∀ i, a ≤ i → i < a+k → ∀ j ≤ i, (∑ s ∈ Finset.range (size (line j)), weight 104 (line j) s*
      (sumAt 104 term (line i) (partOf 104 (line j) s)/one))/100000000000000000000000000000000 = f i j) :
    ledger.block ps f a k = true := by
  refine List.all_eq_true.mpr fun x hx ↦ ?_
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hx
  have small : n < k := by
    by_contra c
    rw [List.getElem?_take_eq_none (Nat.not_lt.mp c)] at hn
    exact absurd hn (by simp)
  rw [List.getElem?_take_of_lt small,List.getElem?_drop,List.getElem?_zipIdx,Option.map_eq_some_iff] at hn
  obtain ⟨p,hp,rfl⟩ := hn
  refine List.all_eq_true.mpr fun y hy ↦ ?_
  obtain ⟨q,j⟩ := y
  have hq := List.mem_zipIdx_iff_getElem?.mp hy
  have le : j < 0+(a+n)+1 := by
    by_contra c
    rw [List.getElem?_take_eq_none (Nat.not_lt.mp c)] at hq
    exact absurd hq (by simp)
  rw [List.getElem?_take_of_lt le] at hq
  obtain ⟨_,rp,np⟩ := lined _ p hp
  obtain ⟨_,rq,nq⟩ := lined _ q hq
  change (ledger.eval p.1 q.1 == some (f (0+(a+n)) j)) = true
  rw [Ledger.eval_eq,beq_iff_eq]
  change lhs MenuPage.config db p.1 q.1 = _
  rw [lhs_line rp rq np nq,paid (a+n) (Nat.le_add_right a n) (by omega) j (by omega),Nat.zero_add]

end Domino.Motif.TreeChart
