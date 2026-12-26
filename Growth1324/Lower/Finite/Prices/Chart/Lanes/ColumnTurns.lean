module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.ChartEntries

/-! # The turns of a column from the rows on two chains

The words on a chain stand side by side, with 6144 bits for each row. `column_eq` turns one column of
them into the vector that a product needs.
-/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 20000
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes
open Finset

variable {g : Grid} {s : Store} {z : Bool} {i m w : ℕ}

theorem pack_one (L : ℕ) (f : ℕ → ℕ) : pack L 1 f = f 0 := by
  rw [pack,sum_range_one,Nat.mul_zero,pow_zero,Nat.mul_one]

theorem pack_succ (L N : ℕ) (f : ℕ → ℕ) : pack L (N+1) f = pack L N f + f N * 2^(L*N) := sum_range_succ _ _

theorem prefixes_eq (chain : ∀ k < m, (g.row ((g.row i).x (k+1))).x k = (g.row i).x k) (a : ℕ) :
    ∀ k ≤ m, prefixes g s z k ((g.row i).x k) a =
      pack 6144 (k+1) fun t ↦ half (step g s z t ((g.row i).x t)) a := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_add,pack_one]; rfl
  | succ k ih =>
    intro hk
    have e : prefixes g s z (k+1) ((g.row i).x (k+1)) a =
        atNat ((g.row ((g.row i).x (k+1))).x k) (fun p ↦ prefixes g s z k p a) +
          Nat.shiftLeft (half (step g s z (k+1) ((g.row i).x (k+1))) a) (6144*(k+1)) := rfl
    rw [e,atNat_eq,chain k hk,ih (Nat.le_of_succ_le hk),shl_eq,pack_succ 6144 (k+1)]

theorem suffixes_eq (chain : ∀ k < w, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k) (a : ℕ) :
    ∀ k ≤ w, suffixes g s z k ((g.row i).y k) a =
      pack 6144 (k+1) fun t ↦ half (edge s z ((g.row i).y t)) a := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_add,pack_one]; rfl
  | succ k ih =>
    intro hk
    have e : suffixes g s z (k+1) ((g.row i).y (k+1)) a =
        atNat ((g.row ((g.row i).y (k+1))).y k) (fun p ↦ suffixes g s z k p a) +
          Nat.shiftLeft (half (edge s z ((g.row i).y (k+1))) a) (6144*(k+1)) := rfl
    rw [e,atNat_eq,chain k hk,ih (Nat.le_of_succ_le hk),shl_eq,pack_succ 6144 (k+1)]

theorem tails_eq (le : w ≤ m) (chain : ∀ k < w, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k)
    (flat : ∀ k, w ≤ k → k ≤ m → (g.row i).y k = (g.row i).y w) (a : ℕ) :
    tails g s z m w i a = pack 6144 (m+1) fun k ↦ half (edge s z ((g.row i).y k)) a := by
  have e : tails g s z m w i a = atNat ((g.row i).y w) fun u ↦
      suffixes g s z w u a + half (edge s z u) a * repeats m w := rfl
  have r : repeats m w = ∑ k ∈ range (m-w), 2^(6144*(w+1+k)) := by
    rw [repeats,sumTo_eq]
    exact sum_congr rfl fun k _ ↦ (shl_eq _ _).trans (Nat.one_mul _)
  have c : half (edge s z ((g.row i).y w)) a * ∑ k ∈ range (m-w), 2^(6144*(w+1+k)) =
      ∑ k ∈ range (m-w), half (edge s z ((g.row i).y (w+1+k))) a * 2^(6144*(w+1+k)) := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [flat (w+1+k) (by omega) (by have := mem_range.mp hk; omega)]
  rw [e,atNat_eq,suffixes_eq chain a w le_rfl,r,c,show m+1 = w+1+(m-w) by omega]
  exact (Finset.sum_range_add _ _ _).symm

/-- The increments of one column along the prefixes. -/
theorem incs_eq (d : Read g s z i) (fits : RowFits g i) {r : ℕ} (hr : r < g.breadth) :
    incs g s z (g.row i).key.length i r =
      pack 272 ((g.row i).key.length+1) fun k ↦ inc (s.on g) (side z) i k r := by
  have e : incs g s z (g.row i).key.length i r = atNat (r/32) fun a ↦
      column (prefixes g s z (g.row i).key.length i a) (r%32) := rfl
  have p := prefixes_eq (s := s) (z := z) (fun k hk ↦ (fits.chain k hk).2) (r/32) _ le_rfl
  rw [fits.stop] at p
  rw [e,atNat_eq,p,column_eq fits.size _ (fun _ _ ↦ half_lt _ _) (Nat.mod_lt _ (by decide))]
  refine pack_congr fun k hk ↦ ?_
  rw [half_cell,d.inc_cell k (by omega) r hr]

/-- The totals of one column along the tails. -/
theorem sufs_eq (d : Read g s z i) (fits : RowFits g i)
    (chain : ∀ k < letter g i, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k) {l : ℕ} (hl : l < g.breadth) :
    sufs g s z (g.row i).key.length (letter g i) i l =
      pack 272 ((g.row i).key.length+1) fun k ↦ suf (s.on g) (side z) i k l := by
  have e : sufs g s z (g.row i).key.length (letter g i) i l = atNat (l/32) fun a ↦
      column (tails g s z (g.row i).key.length (letter g i) i a) (l%32) := rfl
  rw [e,atNat_eq,tails_eq fits.last_le chain fits.flat,
    column_eq fits.size _ (fun _ _ ↦ half_lt _ _) (Nat.mod_lt _ (by decide))]
  refine pack_congr fun k hk ↦ ?_
  rw [half_cell,d.suf_cell k (by omega) l hl]

/-- The changes of the totals, and the order that the test gives. -/
theorem rises_eq (d : Read g s z i) (fits : RowFits g i)
    (chain : ∀ k < letter g i, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k) {l : ℕ} (hl : l < g.breadth)
    (ht : (g.col l).x 1 < g.breadth) (ok : riseOk g s z (g.row i).key.length (letter g i) i l = true) :
    (∀ k ≤ (g.row i).key.length,
      suf (s.on g) (side z) i k ((g.col l).x 1) ≤ suf (s.on g) (side z) i k l) ∧
    rises g s z (g.row i).key.length (letter g i) i l =
      pack 272 ((g.row i).key.length+1) fun k ↦ rise (s.on g) (side z) i k l := by
  have big (j : ℕ) (hj : j < g.breadth) : ∀ k < (g.row i).key.length+1,
      suf (s.on g) (side z) i k j < 2^271 := fun k hk ↦
    (d.suf_bound k (by omega) j hj).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have big' (j : ℕ) (hj : j < g.breadth) : ∀ k < (g.row i).key.length+1,
      suf (s.on g) (side z) i k j < 2^272 := fun k hk ↦
    (big j hj k hk).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have len := fits.size
  have lt (j : ℕ) (hj : j < g.breadth) : pack 272 ((g.row i).key.length+1)
      (fun k ↦ suf (s.on g) (side z) i k j) < 2^(272*19) :=
    (packLt (big' j hj)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  have small (j : ℕ) (hj : j < g.breadth) : ∀ k < 19, lane 272 (pack 272 ((g.row i).key.length+1)
      (fun k ↦ suf (s.on g) (side z) i k j)) k < 2^(272-1) := by
    intro k _
    rw [lanePack 272 _ _ (big' j hj) k]
    split
    · exact big j hj k (by assumption)
    · exact Nat.two_pow_pos _
  have test : apart 272 19 128 (sufs g s z (g.row i).key.length (letter g i) i l)
      (sufs g s z (g.row i).key.length (letter g i) i ((g.col l).x 1)) = true := by
    rwa [riseOk,atNat_eq] at ok
  rw [sufs_eq d fits chain hl,sufs_eq d fits chain ht] at test
  have order : ∀ k ≤ (g.row i).key.length,
      suf (s.on g) (side z) i k ((g.col l).x 1) ≤ suf (s.on g) (side z) i k l := by
    intro k hk
    have x := ((apartIff 272 19 128 _ _ (by decide) (lt l hl) (lt _ ht) (small l hl) (small _ ht)).mp test
      k (by omega)).1
    rwa [pack_lane (big' l hl) (by omega),pack_lane (big' _ ht) (by omega)] at x
  refine ⟨order,?_⟩
  have e : rises g s z (g.row i).key.length (letter g i) i l = atNat ((g.col l).x 1) fun t ↦
      sufs g s z (g.row i).key.length (letter g i) i l - sufs g s z (g.row i).key.length (letter g i) i t := rfl
  rw [e,atNat_eq,sufs_eq d fits chain hl,sufs_eq d fits chain ht,
    pack_sub fun k hk ↦ order k (Nat.le_of_lt_succ hk)]
  rfl

theorem turned_eq (j : ℕ) (l : List ℕ) : turned g s z m w i j l =
    (l.map fun v ↦ incs g s z m i ((g.col j).x v) * rises g s z m w i ((g.col j).y v)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have e : turned g s z m w i j (v::l) = turned g s z m w i j l +
        atNat ((g.col j).x v) fun r ↦ atNat ((g.col j).y v) fun l ↦
          incs g s z m i r * rises g s z m w i l := rfl
    rw [e,atNat_eq,atNat_eq,ih,List.map_cons,List.sum_cons,Nat.add_comm]

/-- The middle digit holds the changes of all turns. -/
theorem turns_eq {q : Plan} (d : Read g s z i) (fits : RowFits g i) (plan : q.Fits g)
    (chain : ∀ k < letter g i, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k) {j : ℕ} (hj : j < g.breadth)
    (ok : ∀ v ∈ q.turns j, riseOk g s z (g.row i).key.length (letter g i) i ((g.col j).y v) = true) :
    nth 272 (turned g s z (g.row i).key.length (letter g i) i j (q.turns j)) (g.row i).key.length =
      ((q.turns j).map fun v ↦ change (s.on g) (side z) i ((g.col j).x v) ((g.col j).y v)).sum := by
  have at_ (v : ℕ) (hv : v ∈ q.turns j) : (g.col j).x v < g.breadth ∧ (g.col j).y v < g.breadth ∧
      (g.col ((g.col j).y v)).x 1 < g.breadth := by
    have r := plan.inner j hj v hv
    have a := plan.reads j hj v r.2.le
    refine ⟨a.1,a.2,?_⟩
    have pos : 0 < (g.col j).key.length := by omega
    have t := plan.tail j hj pos
    have ht : q.tail j < g.breadth := by
      rw [t.1]; exact (plan.reads j hj 1 pos).1
    rw [plan.turn j hj v hv]
    exact (plan.reads _ ht (v-1) (by omega)).2
  have short : (q.turns j).length ≤ 18 := by
    rw [← List.toFinset_card_of_nodup (plan.distinct j hj),← card_range 18]
    refine card_le_card fun v hv ↦ ?_
    have r := plan.inner j hj v (List.mem_toFinset.mp hv)
    have n := plan.size j hj
    rw [mem_range]
    omega
  have e : (q.turns j).map (fun v ↦ incs g s z (g.row i).key.length i ((g.col j).x v) *
        rises g s z (g.row i).key.length (letter g i) i ((g.col j).y v)) =
      (q.turns j).map fun v ↦
        pack 272 ((g.row i).key.length+1) (fun k ↦ inc (s.on g) (side z) i k ((g.col j).x v)) *
        pack 272 ((g.row i).key.length+1) (fun k ↦ rise (s.on g) (side z) i k ((g.col j).y v)) :=
    List.map_congr_left fun v hv ↦ by
      rw [incs_eq d fits (at_ v hv).1,(rises_eq d fits chain (at_ v hv).2.1 (at_ v hv).2.2 (ok v hv)).2]
  rw [nth_eq,turned_eq,e]
  exact digit_eq fits.size _ (plan.distinct j hj) short
    (fun v k ↦ inc (s.on g) (side z) i k ((g.col j).x v)) (fun v k ↦ rise (s.on g) (side z) i k ((g.col j).y v))
    fun v hv k hk ↦ ⟨d.inc_bound hk (at_ v hv).1,(Nat.sub_le _ _).trans_lt (d.suf_bound k hk _ (at_ v hv).2.1)⟩

end Domino.Checker.Direct.Chart.Whole.Rowwise
