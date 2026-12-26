module

public import Growth1324.Lower.Finite.Prices.Packing.SharedColumnsSound
public import Growth1324.Lower.Finite.Pages.Shards.CheckedPrices

/-! # Complete rows of a menu, with the chart hidden in the proof

`stored_checked` reads one chart for every row of its menu: its premise `payment` is `authenticate`
over the whole list, and its premise `cover` starts at row 0. So it cannot take one page of a longer
menu with that page's own chart.

`RowsPaid` states the comparisons of a range of complete rows and names no chart, quote or shard.
`stored_rows` checks the whole menu for legality and uses a chart equality and page tests. Pages with different charts are
joined by `RowsPaid.join`, and all rows together give `Prices.Checked`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
open Domino.Shard.Cut (Pack packsOk packs_paid)
open Domino.Shard.Cut.Cover (linesOk linesOk_get lineOk_elim spotsOk_get)
noncomputable section

/-- The rows `a, …, a+m-1` of `ps`, each compared with itself and every earlier row. -/
def RowsPaid (ps : List (Code × Mark)) (z e : ℝ) (a m : ℕ) : Prop :=
  ∀ i j : Fin ps.length, a ≤ i.val → i.val < a+m → j ≤ i →
    ((ps.get i).2.budget:ℝ)/scale * (((ps.get j).2.budget:ℝ)/scale) *
      exp (((dot (ps.get i).2 (ps.get j).2 : ℤ):ℝ)/scale) ≤ paired z e (ps.get i).1 (ps.get j).1

namespace RowsPaid
variable {ps : List (Code × Mark)} {z e : ℝ} {a m k : ℕ}

/-- Adjacent ranges join. The two proofs may use different charts. -/
theorem join (u : RowsPaid ps z e a m) (v : RowsPaid ps z e (a+m) k) :
    RowsPaid ps z e a (m+k) := by
  intro i j lo hi le
  rcases Nat.lt_or_ge i.val (a+m) with h|h
  · exact u i j lo h le
  · exact v i j h (by omega) le

/-- A paid range wholly within the original menu stays paid when later rows are appended. -/
theorem append (u : RowsPaid ps z e a m) (size : a+m ≤ ps.length) (qs : List (Code × Mark)) :
    RowsPaid (ps ++ qs) z e a m := by
  intro i j lo hi le
  have li : i.val < ps.length := by omega
  have lj : j.val < ps.length := lt_of_le_of_lt le li
  have ei : (ps ++ qs).get i = ps.get ⟨i.val,li⟩ := List.getElem_append_left li
  have ej : (ps ++ qs).get j = ps.get ⟨j.val,lj⟩ := List.getElem_append_left lj
  rw [ei,ej]
  exact u ⟨i.val,li⟩ ⟨j.val,lj⟩ lo hi le

/-- All rows give every ordered comparison of the menu. -/
theorem checked {g : ℕ} {r : ℝ} (root : SmallRoot g r) (u : RowsPaid ps (rate g) (den g r) 0 m)
    (size : ps.length ≤ m) (legal : ∀ i, Whole (ps.get i).1) :
    (menu ps legal).Checked (rate g) (den g r) := by
  let b := menu ps legal
  have lower (i j : Fin ps.length) (le : j ≤ i) :
      b.budget i*b.budget j*exp (b.score i j) ≤
        paired (rate g) (den g r) (b.code i) (b.code j) :=
    u i j (Nat.zero_le _) (by have := i.isLt; omega) le
  intro i j
  rcases le_total j i with h|h
  · exact lower i j h
  have sym : b.score i j = b.score j i := by
    rw [show b = menu ps legal from rfl,score_eq,score_eq]
    ring
  rw [paired_flip root,mul_comm ((menu ps legal).budget i),sym]
  exact lower j i h

/-- The same at a rational target, for any parameters that pass its check. -/
theorem checked_at {n d : ℕ} {h : Params} (ok : rationalTarget n d h = true)
    (u : RowsPaid ps ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) 0 m)
    (size : ps.length ≤ m) (legal : ∀ i, Whole (ps.get i).1) :
    (menu ps legal).Checked ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) := by
  obtain ⟨root,_,eq⟩ := rationalTarget_ok ok
  have same : den h.g (small h.g) = (n:ℝ)/d - joint ((d:ℝ)/n) [] [] := by
    rw [den_eq root,eq,inv_div]
  rw [← same,← eq] at u ⊢
  exact checked root u size legal

end RowsPaid

variable {ps : List (Code × Mark)} {n d Cs Fs a m : ℕ} {f : Quote} {g : Grid}
  {x y : Code → ℕ} {b : Ledger} {w : Tier.Wide} {l : Tier.Ladder} {K : List Pack}
  {ls : List Shard.Cut.Cover.Line}

/-- One page: rows `a, …, a+m-1` from a chart, quotes, shards and positions of that page only. -/
theorem page_rows (ok : rationalTarget n d b.h = true) (legal : ∀ i, Whole (ps.get i).1)
    (cells : g.verify b.h = true) (reads : b.db = g.cache x y)
    (payment : b.block ps f a m = true) (bank : w.check l = true)
    (short : (Tier.Cost.shortBank Cs Fs).check w = true) (packed : packsOk Cs Fs K = true)
    (cover : linesOk f (K.map Pack.shard) (ps.map Prod.snd) a
      (((ps.map Prod.snd).drop a).take m) ls = true) :
    RowsPaid ps (rate b.h.g) (den b.h.g (small b.h.g)) a m := by
  obtain ⟨root,valid,_⟩ := rationalTarget_ok ok
  have law := Values.solves b.h.g (small b.h.g)
  have model : Model b.h b.db (Values.solution b.h.g (small b.h.g)) (small b.h.g) :=
    ⟨law,valid,by rw [reads]; exact Grid.safe law valid cells x y⟩
  intro i j lo hi le
  have at_i : a + (i.val-a) = i.val := Nat.add_sub_of_le lo
  have get (k : Fin ps.length) : (ps.map Prod.snd)[k.val]? = some (ps.get k).2 := by
    rw [List.getElem?_map,List.getElem?_eq_getElem k.isLt]
    rfl
  have row : (ps.get i,i.val) ∈ (ps.zipIdx.drop a).take m := by
    apply List.mem_of_getElem? (i := i.val-a)
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,at_i,List.getElem?_zipIdx,
      List.getElem?_eq_getElem i.isLt]
    simp
  have col : (ps.get j,j.val) ∈ (ps.take (i.val+1)).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
    exact List.getElem?_eq_getElem j.isLt
  have quote : lhs b.h b.db (ps.get i).1 (ps.get j).1 = some (f i.val j.val) := by
    have h : (b.eval (ps.get i).1 (ps.get j).1 == some (f i.val j.val)) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp payment _ row) _ col
    rw [Ledger.eval_eq] at h
    exact beq_iff_eq.mp h
  have real := model.lhs_ok quote
  rw [pairing root (legal i) (legal j)] at real
  have here : (((ps.map Prod.snd).drop a).take m)[i.val-a]? = some (ps.get i).2 := by
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,at_i]
    exact get i
  obtain ⟨line,h⟩ := linesOk_get cover here
  rw [at_i] at h
  obtain ⟨s,hs,c,hc,spots⟩ := lineOk_elim h
  have there : ((ps.map Prod.snd).take (i.val+1))[j.val]? = some (ps.get j).2 := by
    rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
    exact get j
  obtain ⟨p,hp,k,hk,bi,bj,score,cap⟩ := spotsOk_get spots there
  rw [Nat.zero_add] at cap
  obtain ⟨pos,_,paid⟩ := packs_paid bank short packed s hs
  have lane := Shard.lane_quote pos (((paid.2 c hc).2 p hp).2 k hk) cap
  rw [bi,bj,score,← scale_D] at lane
  exact lane.trans real

/-- The page at the rational target `n/d`. Every premise but `reads` is a finite Boolean, and `reads`
holds by definition for a ledger built on the chart. The conclusion names the rows only. -/
theorem stored_rows (ok : rationalTarget n d b.h = true) (whole : wholeOk ps = true)
    (cells : g.verify b.h = true) (reads : b.db = g.cache x y)
    (payment : b.block ps f a m = true) (bank : w.check l = true)
    (short : (Tier.Cost.shortBank Cs Fs).check w = true) (packed : packsOk Cs Fs K = true)
    (cover : linesOk f (K.map Pack.shard) (ps.map Prod.snd) a
      (((ps.map Prod.snd).drop a).take m) ls = true) :
    RowsPaid ps ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) a m := by
  obtain ⟨root,_,eq⟩ := rationalTarget_ok ok
  have result := page_rows ok (legal_of whole) cells reads payment bank short packed cover
  rwa [den_eq root,eq,inv_div] at result

end
end Domino.Checker.Direct.Chart
