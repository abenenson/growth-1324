module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.AllPages
public import Growth1324.Lower.Finite.Prices.Quotes.Pages.PairLanes
public import Growth1324.Lower.Finite.Pages.CompleteRows
public import Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence

/-! # The two page premises of `stored_rows` for all 2,400 rows

`packed` and `cover` are the premises `packsOk` and `linesOk` for every range of whole groups of four rows, on the
real quotes and partners. `rows_paid` puts them into `stored_rows`. What is left is in its statement: the marks of
the menu, the target, the codes, the chart, agreement of ledger and chart reads, the group bound and payment of the quotes.

Presence comes first. All 90,038 words of quotes and all 38 partner records are stored under consecutive keys, each
word of quotes has at most 2,560 bits, and every short page has a stored list.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.PageCells.Paid
open Checker (Mark)
open Checker.Direct.Chart (Bank)
open Shard.Cut (Pack packsOk)
open Shard.Cut.Cover (linesOk)
open Full (span span_get)
open Groups (packs packs_ok)
open Lines (marks lines lines_ok quote_of fits)
open Growth1324.Lower

/-! ## Presence, before any arithmetic -/

theorem quotes_run : Data.Quotes.all.run 0 = 90038 := by decide +kernel
theorem quotes_fit : fits 2560 Data.Quotes.all = true := by decide +kernel
theorem partners_run : Data.Shards.Partners.run 0 = 38 := by decide +kernel
theorem lists_run : span (fun i ↦ Nat.ble (Nat.add (Nat.mul 64 (Nat.div i 64)) 63) i ||
    (Data.ShortLists.find (Nat.add (Nat.mul 38 i) (Nat.div i 64))).isSome) 2400 0 = true := by decide +kernel

/-- The word of every quote of the 2,400 rows is stored. -/
theorem quote_stored {i j : ℕ} (hi : i < 2400) (hj : j ≤ i) :
    ∃ w, Data.Quotes.all.find ((i*(i+1)/2+j)/32) = some w := by
  have top : i*(i+1) ≤ 2399*2400 := Nat.mul_le_mul (by omega) (by omega)
  exact Bank.run_find quotes_run (by decide) _ (Nat.zero_le _) (by omega)

/-- The record of every partner is stored. -/
theorem partner_stored {j : ℕ} (hj : j < 2400) : ∃ w, Data.Shards.Partners.find (j/64) = some w :=
  Bank.run_find partners_run (by decide) _ (Nat.zero_le _) (by omega)

/-- The list of every page that is not full is stored. -/
theorem list_stored {i : ℕ} (hi : i < 2400) (short : ¬ 64*(i/64)+63 ≤ i) :
    ∃ w, Data.ShortLists.find (38*i+i/64) = some w := by
  have h := span_get lists_run (Nat.zero_le i) (by omega)
  rcases Bool.or_eq_true_iff.mp h with a|b
  · exact absurd (Nat.le_of_ble_eq_true a) short
  · exact Option.isSome_iff_exists.mp b

/-! ## The premises `packed` and `cover` -/

/-- The shards of the groups `g, …, g+k-1`, computed from the three tables. -/
noncomputable def shards (g k : ℕ) : List Pack := packs Data.Quotes.all Data.Shards.Partners Data.ShortLists g k
/-- The quotes of the menu, read from the table. -/
noncomputable def price : Checker.Direct.Chart.Quote := quote Data.Quotes.all
/-- The marks of the 2,400 rows, read from the partner table. -/
noncomputable def menu : List Mark := marks Data.Shards.Partners

theorem packed {g k : ℕ} (room : g+k ≤ 600) :
    packsOk Shard.Cut.Bank.shortC Shard.Cut.Bank.shortF (shards g k) = true :=
  packs_ok (fun _ hi ↦ Units.full hi) (fun _ hi ↦ Units.last hi) room

theorem cover {g k : ℕ} (room : g+k ≤ 600) : linesOk price ((shards g k).map Pack.shard) menu (4*g)
    ((menu.drop (4*g)).take (4*k)) (lines g k) = true := lines_ok room (quote_of quotes_fit)

/-! ## The theorem with both premises supplied -/

open Checker.Direct (Code) in
open Checker.Direct.Chart (RowsPaid stored_rows wholeOk rationalTarget) in
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump in
/-- **Rows `4*g, …, 4*(g+k)-1` are paid**, from premises that no page test covers. -/
theorem rows_paid {ps : List (Code × Mark)} (same : ps.map Prod.snd = menu) {n d : ℕ}
    {t : Checker.Direct.Chart.Grid} {x y : Code → ℕ} {b : Checker.Direct.Chart.Ledger} (ok : rationalTarget n d b.h = true) (whole : wholeOk ps = true) (cells : t.verify b.h = true)
    (reads : b.db = t.cache x y) {g k : ℕ} (room : g+k ≤ 600)
    (payment : b.block ps price (4*g) (4*k) = true) :
    RowsPaid ps ((d:ℝ)/n) ((n:ℝ)/d - joint ((d:ℝ)/n) [] []) (4*g) (4*k) :=
  stored_rows ok whole cells reads payment Shard.Cut.Bank.bank_ok Shard.Cut.Bank.short_ok (packed room)
    (by rw [same]; exact cover room)

/-! ## Every pair has its own paid lane

This part does not use `rows_paid` or any premise about the menu, the chart or the payment of the quotes. -/

open Lines (markAt page_at lane_is) in
open Shard.Cut.Cover (LaneIs) in
/-- Pair `(i,j)` with `j ≤ i < 2400` is lane `j%64` of page `j/64` in column `i%4` of shard `i/4`. The lane holds the
two marks, its credit is at most the quote, and it is paid. -/
theorem pair_lane {i j : ℕ} (hi : i < 2400) (hj : j ≤ i) : ∃ K, (shards 0 600)[i/4]? = some K ∧
    ∃ c, K.shard.cols[i%4]? = some c ∧ ∃ p, c.pages[j/64]? = some p ∧ j%64 < p.n ∧
      LaneIs (markAt Data.Shards.Partners i) (markAt Data.Shards.Partners j) (price i j) 1 c p (j%64) ∧
        Shard.Paid (p.rate 1 c (j%64)) (p.debit (j%64)) (p.credit 1 c (j%64)) (p.score c (j%64)) := by
  let q := Data.Quotes.all
  let P := Data.Shards.Partners
  let L := Data.ShortLists
  let ps := ((Groups.pages (i/4)).map fun x ↦ Groups.pageVal q P L (ownVal P i) i x.1 x.2).map Prod.fst
  obtain ⟨m,at_,lt,small⟩ := page_at (g := i/4) (j := j) (by omega)
  have shard : (shards 0 600)[i/4]? = some (Groups.pack q P L (i/4)) := by
    rw [shards,packs,List.getElem?_map,List.getElem?_range (by omega),Option.map_some,Nat.zero_add]
  have row : (Groups.rows (i/4))[i%4]? = some i := by
    have h : i%4 < 4 := Nat.mod_lt _ (by decide)
    have e : 4*(i/4)+i%4 = i := Nat.div_add_mod i 4
    unfold Groups.rows
    generalize i/4 = u at *
    generalize i%4 = v at *
    subst e
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  have col : (Groups.pack q P L (i/4)).shard.cols[i%4]? = some {ownVal P i with pages := ps} := by
    change (((Groups.rows (i/4)).map fun i' ↦ tie (ownVal P i') ((Groups.pages (i/4)).map fun x ↦
      Groups.pageVal q P L (ownVal P i') i' x.1 x.2)).map Prod.fst)[i%4]? = _
    rw [List.getElem?_map,List.getElem?_map,row]
    rfl
  have page : ps[j/64]? = some (Groups.pageVal q P L (ownVal P i) i (j/64) m).1 := by
    rw [List.getElem?_map,List.getElem?_map,at_]
    rfl
  have n : (Groups.pageVal q P L (ownVal P i) i (j/64) m).1.n = m := by rw [Groups.pageVal,Full.computed_page]
  have cap : quotesVal q i (j/64) (j%64) ≤ price i j := by
    unfold price
    exact quote_of quotes_fit i hi j hj
  have lane := lane_is (q := q) (P := P) (L := L) (i := i) (n := j/64) lt small cap ps
  have e : 64*(j/64)+j%64 = j := by omega
  rw [e] at lane
  have inside : (Groups.pack q P L (i/4)).shard ∈ (shards 0 600).map Pack.shard :=
    List.mem_map_of_mem (List.mem_of_getElem? shard)
  obtain ⟨_,_,paid⟩ := Shard.Cut.packs_paid Shard.Cut.Bank.bank_ok Shard.Cut.Bank.short_ok
    (packed (g := 0) (k := 600) (Nat.le_refl _)) _ inside
  exact ⟨_,shard,_,col,_,page,by rw [n]; exact lt,lane,
    ((paid.2 _ (List.mem_of_getElem? col)).2 _ (List.mem_of_getElem? page)).2 _ (by rw [n]; exact lt)⟩

open Lines (markAt) in
/-- The real price inequality for every pair with `j ≤ i < 2400`. -/
theorem pair_paid {i j : ℕ} (hi : i < 2400) (hj : j ≤ i) :
    ((markAt Data.Shards.Partners i).budget:ℝ)/Matched.D*(((markAt Data.Shards.Partners j).budget:ℝ)/Matched.D)*
      Real.exp ((Checker.dot (markAt Data.Shards.Partners i) (markAt Data.Shards.Partners j):ℝ)/Matched.D) ≤
        (price i j:ℝ)/Matched.D := by
  obtain ⟨_,_,c,_,p,_,_,⟨bi,bj,score,cap⟩,paid⟩ := pair_lane hi hj
  have h := Shard.Cut.Cover.capped_real (s := ⟨1,[]⟩) Nat.one_pos paid cap
  rw [bi,bj,score] at h
  exact h

/-- Different pairs have different positions. -/
theorem place_inj {i j k l : ℕ} (h : (i/4,i%4,j/64,j%64) = (k/4,k%4,l/64,l%64)) : i = k ∧ j = l := by
  simp only [Prod.mk.injEq] at h
  omega

/-- The pairs `(i,j)` with `j ≤ i < 2400`. -/
def pairs : Finset ((_ : ℕ) × ℕ) := (Finset.range 2400).sigma fun i ↦ Finset.range (i+1)

theorem pairs_mem {i j : ℕ} : ⟨i,j⟩ ∈ pairs ↔ i < 2400 ∧ j ≤ i := by
  simp only [pairs,Finset.mem_sigma,Finset.mem_range]
  omega

/-! ## Lanes and pairs by kind of page

Full pages hold 64 pairs. A grouped page has 64 lanes, some of them for later rows of its group of four. A short page
has fewer lanes. Row `i` has `(i+1)/64` full pages, and at most one page of another kind. -/

def groupedLanes (i : ℕ) : ℕ := if 60 ≤ i%64 ∧ i%64 < 63 then 64 else 0
def groupedPairs (i : ℕ) : ℕ := if 60 ≤ i%64 ∧ i%64 < 63 then i%64+1 else 0
def shortLanes (i : ℕ) : ℕ := if i%64 < 60 then Groups.size i else 0
def shortPairs (i : ℕ) : ℕ := if i%64 < 60 then i%64+1 else 0

/-- The pairs of a row, by kind. -/
theorem row_pairs (i : ℕ) : i+1 = 64*((i+1)/64)+groupedPairs i+shortPairs i := by
  unfold groupedPairs shortPairs
  split_ifs <;> omega

/-- The lanes of a row in its shard, by kind. -/
theorem row_lanes (i : ℕ) :
    ((Groups.pages (i/4)).map Prod.snd).sum = 64*((i+1)/64)+groupedLanes i+shortLanes i := by
  have s : ((Groups.pages (i/4)).map Prod.snd).sum = 64*(i/4/16)+(4*(i/4%16)+4) := by
    have all (n : ℕ) : (((List.range n).map fun k ↦ (k,64)).map Prod.snd).sum = 64*n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih]
        change 64*n+64 = 64*(n+1)
        omega
    rw [Groups.pages,List.map_append,List.sum_append,all]
    rfl
  rw [s]
  unfold groupedLanes shortLanes
  rw [Groups.size_of rfl]
  split_ifs <;> omega

/-- Starting at `s`, add `f 0 + … + f (n-1)` in one pass. -/
def total (f : Nat → Nat) : Nat → Nat → Nat
  | 0,s => s
  | k+1,s => Checker.Direct.Chart.atNat (Nat.add s (f k)) fun s ↦ total f k s

theorem total_eq (f : ℕ → ℕ) (n s : ℕ) : total f n s = s+∑ i ∈ Finset.range n, f i := by
  induction n generalizing s with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ k ih =>
    rw [total,Checker.Direct.Chart.atNat_eq,ih,Finset.sum_range_succ]
    change s+f k+_ = _
    omega

theorem sum_of {f : ℕ → ℕ} {n c : ℕ} (h : total f n 0 = c) : ∑ i ∈ Finset.range n, f i = c := by
  rw [← h,total_eq,Nat.zero_add]

/-- **2,881,200 pairs.** -/
theorem pairs_card : pairs.card = 2881200 := by
  rw [pairs,Finset.card_sigma]
  simp only [Finset.card_range]
  exact sum_of (by decide +kernel)

/-- 43,845 full pages with 2,806,080 lanes, all of them pairs. -/
theorem full_count : ∑ i ∈ Finset.range 2400, (i+1)/64 = 43845 ∧
    ∑ i ∈ Finset.range 2400, 64*((i+1)/64) = 2806080 :=
  ⟨sum_of (by decide +kernel),sum_of (by decide +kernel)⟩
/-- 7,104 lanes on the 111 grouped pages, 6,882 of them pairs. -/
theorem grouped_count : ∑ i ∈ Finset.range 2400, groupedLanes i = 7104 ∧
    ∑ i ∈ Finset.range 2400, groupedPairs i = 6882 := ⟨sum_of (by decide +kernel),sum_of (by decide +kernel)⟩
/-- 71,616 lanes on the 2,252 short pages, 68,238 of them pairs. -/
theorem short_count : ∑ i ∈ Finset.range 2400, shortLanes i = 71616 ∧
    ∑ i ∈ Finset.range 2400, shortPairs i = 68238 := ⟨sum_of (by decide +kernel),sum_of (by decide +kernel)⟩

end Domino.Motif.PageCells.Paid
