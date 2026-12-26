module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.RowNumbers
public import Growth1324.Lower.Finite.Prices.Chart.Store.StoredDifferences

/-! # What the tests of the words say about the entries of the chart

`Line` is what one row of words gives. `Read` collects it for all rows that row `i` reads, in the terms
`inc`, `pre` and `suf` of the interface.
-/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 20000
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes
open Finset

theorem side_end (z : Bool) : side z = Box.lo ∨ side z = Box.hi := by cases z <;> simp [side]

/-! ## One word -/

section
variable {s : Store} {u b v : ℕ}

theorem wordOk_iff : wordOk s u b = true ↔
    s.word u b < 2^12288 ∧ clear (high s u b) topMask = true := by
  rw [wordOk,Bool.and_eq_true,Nat.blt_eq]; rfl

theorem high_def (s : Store) (u b : ℕ) :
    high s u b = low s u b + (s.word u b - low s u b) / 2^128 := by
  change low s u b + Nat.shiftRight (s.word u b - low s u b) 128 = _
  rw [shr_eq]

theorem low_le (s : Store) (u b : ℕ) : low s u b ≤ s.word u b := Nat.and_le_left

theorem edge_lt (ok : wordOk s u b = true) (z : Bool) : edge s z u b < 2^(192*64) := by
  have w := (wordOk_iff.mp ok).1
  have l := low_le s u b
  cases z
  · exact l.trans_lt w
  · have h := high_def s u b
    have d := Nat.div_le_self (s.word u b - low s u b) (2^128)
    change high s u b < 2^12288
    omega

/-- The two ends of a cell of a word. -/
theorem edge_box (ok : wordOk s u b = true) (hv : v < 64) (z : Bool) :
    lane 192 (edge s z u b) v = side z (box (lane 192 (s.word u b) v)) := by
  have w := (wordOk_iff.mp ok).1
  have parts : lane 192 (low s u b) v = lane 192 (s.word u b) v % 2^128 ∧
      lane 192 (high s u b) v = lane 192 (s.word u b) v % 2^128 + lane 192 (s.word u b) v / 2^128 :=
    laneSplit 128 64 64 (s.word u b) (by decide) (by norm_num) w v hv
  have form (x : ℕ) (hx : x < 2^192) : box x = ⟨x % 2^128,x % 2^128+x / 2^128⟩ := by
    have top : x / 2^128 % 2^64 = x / 2^128 := Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add]; exact hx)
    have e : box x = ⟨x % 2^128,x % 2^128+Nat.shiftRight x 128 % 2^64⟩ := rfl
    rw [e,shr_eq,top]
  rw [form _ (laneLt _ _ _)]
  cases z
  · exact parts.1
  · exact parts.2

theorem edge_small (ok : wordOk s u b = true) (hv : v < 64) (z : Bool) :
    lane 192 (edge s z u b) v < 2^128 := by
  have top : lane 192 (high s u b) v < 2^128 :=
    (clearIff 192 64 128 (high s u b) (by decide) (by decide)).mp (wordOk_iff.mp ok).2 v hv
  cases z
  · have parts : lane 192 (low s u b) v = lane 192 (s.word u b) v % 2^128 :=
      (laneSplit 128 64 64 (s.word u b) (by decide) (by norm_num) (wordOk_iff.mp ok).1 v hv).1
    change lane 192 (low s u b) v < 2^128
    rw [parts]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact top

theorem box_mod (x : ℕ) : box (x % 2^192) = box x := box_low (Nat.mod_mod _ _)

/-- With step 64 and the first cell matching `s.zero`, every total is a cell of its word. -/
theorem total_cell (step : s.step = 64) (first : s.word u 0 % 2^192 = s.zero u % 2^192) (j : ℕ) :
    s.total u j = box (lane 192 (s.word u (j/64)) (j%64)) := by
  rcases eq_or_ne j 0 with rfl|ne
  · change box (s.zero u) = box (s.word u 0 / 2^(192*0) % 2^192)
    rw [Nat.mul_zero,pow_zero,Nat.div_one,first,box_mod]
  · unfold Store.total
    rw [beq_off ne,Bool.cond_false,cut_def,step,shr_eq,← box_mod]
    rfl

end

/-! ## One row of words -/

/-- The words of row `u` in the first `n` columns. -/
structure Line (s : Store) (n u : ℕ) : Prop where
  word : ∀ b < wordCount n, wordOk s u b = true
  cell : ∀ z, ∀ j < n, lane 192 (edge s z u (j/64)) (j%64) = side z (s.total u j)
  bound : ∀ z, ∀ j < n, side z (s.total u j) < 2^128

theorem count_lt {n j : ℕ} (hj : j < n) : j/64 < wordCount n := by
  change j/64 < (n+63)/64
  omega

theorem line_of {s : Store} {n u : ℕ} (step : s.step = 64) (ok : lineOk s n u = true) : Line s n u := by
  simp only [lineOk,Bool.and_eq_true,Nat.beq_eq,Grid.every_iff] at ok
  obtain ⟨first,words⟩ := ok
  have cell (z : Bool) (j : ℕ) (hj : j < n) :
      lane 192 (edge s z u (j/64)) (j%64) = side z (s.total u j) := by
    rw [edge_box (words _ (count_lt hj)) (by omega),total_cell step first]
  refine ⟨words,cell,fun z j hj ↦ ?_⟩
  rw [← cell z j hj]
  exact edge_small (words _ (count_lt hj)) (by omega) z

section
variable {g : Grid} {s : Store} {n k u b v : ℕ}

/-- The increments of a row are differences without a borrow. -/
theorem step_cell (here : wordOk s u b = true) (prev : wordOk s ((g.row u).x k) b = true)
    (ok : riseWord g s k u b = true) (hv : v < 64) (z : Bool) :
    lane 192 (edge s z ((g.row u).x k) b) v ≤ lane 192 (edge s z u b) v ∧
      lane 192 (step g s z (k+1) u b) v =
        lane 192 (edge s z u b) v - lane 192 (edge s z ((g.row u).x k) b) v := by
  have each : apart 192 64 128 (edge s z u b) (edge s z ((g.row u).x k) b) = true := by
    simp only [riseWord,atNat_eq,Bool.and_eq_true] at ok
    cases z
    · exact ok.1
    · exact ok.2
  have small (w : ℕ) (hw : wordOk s w b = true) (t : ℕ) (ht : t < 64) :
      lane 192 (edge s z w b) t < 2^(192-1) :=
    (edge_small hw ht z).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have order := (apartIff 192 64 128 _ _ (by decide) (edge_lt here z) (edge_lt prev z)
    (small _ here) (small _ prev)).mp each
  refine ⟨(order v hv).1,?_⟩
  have e : step g s z (k+1) u b = edge s z u b - edge s z ((g.row u).x k) b := by
    change atNat ((g.row u).x k) (fun p ↦ edge s z u b - edge s z p b) = _
    rw [atNat_eq]
  rw [e]
  exact laneSub 192 64 _ _ (edge_lt here z) (edge_lt prev z) (fun t ht ↦ (order t ht).1) v hv

end

/-! ## All rows that row `i` reads -/

/-- The entries of row `i` as cells of words. `p` is `side z`. -/
structure Read (g : Grid) (s : Store) (z : Bool) (i : ℕ) : Prop where
  inc_cell : ∀ k ≤ (g.row i).key.length, ∀ j < g.breadth,
    lane 192 (step g s z k ((g.row i).x k) (j/64)) (j%64) = inc (s.on g) (side z) i k j
  inc_small : ∀ k ≤ (g.row i).key.length, ∀ b < wordCount g.breadth, ∀ v < 64,
    lane 192 (step g s z k ((g.row i).x k) b) v < 2^128
  pre_cell : ∀ k ≤ (g.row i).key.length, ∀ j < g.breadth,
    lane 192 (edge s z ((g.row i).x k) (j/64)) (j%64) = pre (s.on g) (side z) i k j
  pre_small : ∀ k ≤ (g.row i).key.length, ∀ b < wordCount g.breadth, ∀ v < 64,
    lane 192 (edge s z ((g.row i).x k) b) v < 2^128
  suf_cell : ∀ k ≤ (g.row i).key.length, ∀ j < g.breadth,
    lane 192 (edge s z ((g.row i).y k) (j/64)) (j%64) = suf (s.on g) (side z) i k j
  suf_small : ∀ k ≤ (g.row i).key.length, ∀ b < wordCount g.breadth, ∀ v < 64,
    lane 192 (edge s z ((g.row i).y k) b) v < 2^128
  pre_bound : ∀ k ≤ (g.row i).key.length, ∀ j < g.breadth, pre (s.on g) (side z) i k j < 2^128
  suf_bound : ∀ k ≤ (g.row i).key.length, ∀ j < g.breadth, suf (s.on g) (side z) i k j < 2^128
  climb : ∀ k < (g.row i).key.length, ∀ j < g.breadth,
    pre (s.on g) (side z) i k j + inc (s.on g) (side z) i (k+1) j = pre (s.on g) (side z) i (k+1) j
  inc_head : ∀ k ≤ (g.row i).key.length, headStep g s z k ((g.row i).x k) = inc (s.on g) (side z) i k 0
  pre_head : ∀ k ≤ (g.row i).key.length, head s z ((g.row i).x k) = pre (s.on g) (side z) i k 0
  suf_head : ∀ k ≤ (g.row i).key.length, head s z ((g.row i).y k) = suf (s.on g) (side z) i k 0

theorem Read.inc_bound {g : Grid} {s : Store} {z : Bool} {i : ℕ} (d : Read g s z i) {k j : ℕ}
    (hk : k ≤ (g.row i).key.length) (hj : j < g.breadth) : inc (s.on g) (side z) i k j < 2^128 := by
  rw [← d.inc_cell k hk j hj]
  exact d.inc_small k hk _ (count_lt hj) _ (Nat.mod_lt _ (by decide))

theorem read_of {g : Grid} {s : Store} {i : ℕ} (z : Bool) (zero : RowZero g s) (fits : RowFits g i)
    (wide : 0 < g.breadth) (xs : ∀ k ≤ (g.row i).key.length, Line s g.breadth ((g.row i).x k))
    (ys : ∀ k ≤ (g.row i).key.length, Line s g.breadth ((g.row i).y k))
    (chain : ∀ k < (g.row i).key.length, chainOk g s k ((g.row i).x (k+1)) = true) : Read g s z i := by
  have total (u j : ℕ) (hj : j < g.breadth) : ((s.on g).get u j).total = s.total u j :=
    store_total g s zero u j hj
  have nonzero (k : ℕ) (hk : k < (g.row i).key.length) : (g.row i).x (k+1) ≠ 0 := by
    intro e
    have len := (fits.chain k hk).1
    rw [e,fits.empty] at len
    exact Nat.succ_ne_zero k len.symm
  have last (k : ℕ) (hk : k < (g.row i).key.length) (j : ℕ) :
      inc (s.on g) (side z) i (k+1) j =
        side z (s.total ((g.row i).x (k+1)) j) - side z (s.total ((g.row i).x k) j) := by
    have e := last_eq g s j (nonzero k hk)
    rw [(fits.chain k hk).1,Nat.add_sub_cancel,(fits.chain k hk).2] at e
    change side z ((s.on g).get ((g.row i).x (k+1)) j).last = _
    rw [e]
    cases z <;> rfl
  have first (j : ℕ) : inc (s.on g) (side z) i 0 j = side z ((s.on g).get ((g.row i).x 0) j).total := by
    change side z ((s.on g).get ((g.row i).x 0) j).last = _
    rw [fits.start.1]; rfl
  have pres (k j : ℕ) (hj : j < g.breadth) :
      pre (s.on g) (side z) i k j = side z (s.total ((g.row i).x k) j) := congrArg (side z) (total _ j hj)
  have sufs (k j : ℕ) (hj : j < g.breadth) :
      suf (s.on g) (side z) i k j = side z (s.total ((g.row i).y k) j) := congrArg (side z) (total _ j hj)
  have moved (k : ℕ) (hk : k < (g.row i).key.length) (b : ℕ) (hb : b < wordCount g.breadth) (v : ℕ)
      (hv : v < 64) := by
    have ok := Grid.every_iff.mp (chain k hk) b hb
    have here := (xs (k+1) hk).word b hb
    have prev := (xs k hk.le).word b hb
    rw [← (fits.chain k hk).2] at prev
    have e := step_cell (g := g) here prev ok hv z
    rw [(fits.chain k hk).2] at e
    exact e
  have order (k : ℕ) (hk : k < (g.row i).key.length) (j : ℕ) (hj : j < g.breadth) :
      side z (s.total ((g.row i).x k) j) ≤ side z (s.total ((g.row i).x (k+1)) j) := by
    have e := (moved k hk _ (count_lt hj) (j%64) (Nat.mod_lt _ (by decide))).1
    rwa [(xs k hk.le).cell z j hj,(xs (k+1) hk).cell z j hj] at e
  refine
    { inc_cell := ?_, inc_small := ?_
      pre_cell := fun k hk j hj ↦ ((xs k hk).cell z j hj).trans (pres k j hj).symm
      pre_small := fun k hk b hb v hv ↦ edge_small ((xs k hk).word b hb) hv z
      suf_cell := fun k hk j hj ↦ ((ys k hk).cell z j hj).trans (sufs k j hj).symm
      suf_small := fun k hk b hb v hv ↦ edge_small ((ys k hk).word b hb) hv z
      pre_bound := fun k hk j hj ↦ by rw [pres k j hj]; exact (xs k hk).bound z j hj
      suf_bound := fun k hk j hj ↦ by rw [sufs k j hj]; exact (ys k hk).bound z j hj
      climb := ?_, inc_head := ?_
      pre_head := fun k _ ↦ (pres k 0 wide).symm
      suf_head := fun k _ ↦ (sufs k 0 wide).symm }
  · intro k hk j hj
    cases k with
    | zero =>
      rw [first,total _ j hj]
      exact (xs 0 hk).cell z j hj
    | succ k =>
      rw [(moved k hk _ (count_lt hj) (j%64) (Nat.mod_lt _ (by decide))).2,last k hk j,
        (xs k (Nat.le_of_succ_le hk)).cell z j hj,(xs (k+1) hk).cell z j hj]
  · intro k hk b hb v hv
    cases k with
    | zero => exact edge_small ((xs 0 hk).word b hb) hv z
    | succ k =>
      rw [(moved k hk b hb v hv).2]
      exact (Nat.sub_le _ _).trans_lt (edge_small ((xs (k+1) hk).word b hb) hv z)
  · intro k hk j hj
    rw [last k hk j,pres k j hj,pres (k+1) j hj]
    exact Nat.add_sub_of_le (order k hk j hj)
  · intro k hk
    cases k with
    | zero =>
      rw [first,total _ 0 wide]; rfl
    | succ k =>
      rw [last k hk 0]
      change atNat ((g.row ((g.row i).x (k+1))).x k) (fun p ↦ head s z ((g.row i).x (k+1)) - head s z p) = _
      rw [atNat_eq,(fits.chain k hk).2]; rfl

end Domino.Checker.Direct.Chart.Whole.Rowwise
