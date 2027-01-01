module

public import Growth1324.Forest.StationaryLower.Phase
public import Growth1324.Forest.Bundle
public import Growth1324.Forest.RowLaw

@[expose] public section

/-! # Reading the two rows in the stream alphabet

Within either row, zero denotes an open and one a close.
-/

noncomputable section
open Finset
namespace Growth1324.Forest.StationaryLower
open RowLaw Bundle.Letter

def decode (i : Fin 4) : Bundle.Letter :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def encode : Bundle.Letter → Fin 4
  | a => 0
  | b => 1
  | c => 2
  | d => 3

theorem decode_encode (u : Bundle.Letter) : decode (encode u) = u := by cases u <;> rfl

def read (x : W 4) (n : ℕ) : Bundle.Letters :=
  List.ofFn fun j : Fin n ↦ decode (x j.val)

def bits (y : W 2) (n : ℕ) : Trace.Bits :=
  List.ofFn fun j : Fin n ↦ decide (y j.val = 0)

def view (i : Fin 2) : Bundle.View := if i = 0 then Bundle.left else Bundle.right

theorem read_add (x : W 4) (m n : ℕ) : read x (m+n) = read x m ++ read (shift m x) n := by
  unfold read
  rw [List.ofFn_add]
  rfl

theorem read_get {x : W 4} {j n : ℕ} (hj : j < n) :
    (read x n)[j]? = some (decode (x j)) := by
  rw [List.getElem?_eq_getElem (by simpa [read] using hj)]
  simp [read]

theorem read_length (x : W 4) (n : ℕ) : (read x n).length = n := List.length_ofFn

theorem read_row (i : Fin 2) (x : W 4) (n : ℕ) :
    Bundle.row (view i) (read x n) = bits (stream i x) (rank i x n) := by
  have one (u : Fin 4) : view i (decode u) =
      if row u = i then some (decide (sign u = 0)) else none := by
    fin_cases i <;> fin_cases u <;> rfl
  induction n with
  | zero => simp [read, Bundle.row, bits, rank]
  | succ n ih =>
    have r : read (shift n x) 1 = [decode (x n)] := by simp [read, shift]
    rw [read_add, r, Bundle.row, List.filterMap_append, ← Bundle.row, ih,
      List.filterMap_cons, one, rank_succ]
    by_cases e : row (x n) = i
    · rw [ite_eq_left e, ite_eq_left e]
      unfold bits
      rw [List.ofFn_add]
      simp [stream_at i x e]
    · simp [e]

theorem read_rank (i : Fin 2) (x : W 4) (n : ℕ) :
    rank i x n = (Bundle.row (view i) (read x n)).length := by
  rw [read_row, bits, List.length_ofFn]

theorem read_count (x : W 4) (n : ℕ) (u : Fin 4) :
    (∑ j ∈ range n, if x j = u then (1 : ℝ) else 0) =
      ((Bundle.row (view (row u)) (read x n)).count (decide (sign u = 0)) : ℝ) := by
  induction n with
  | zero => simp [read, Bundle.row]
  | succ n ih =>
    have r : read (shift n x) 1 = [decode (x n)] := by simp [read, shift]
    rw [sum_range_succ, ih, read_add, r, Bundle.row, Bundle.row, List.filterMap_append,
      List.count_append, Nat.cast_add]
    congr 1
    generalize x n = v
    fin_cases u <;> fin_cases v <;> norm_num [view, row, sign, decode, Bundle.left,
      Bundle.right, List.filterMap_cons]

theorem read_level (x : W 4) (n : ℕ) (f : Bundle.View) (g : Fin 4 → ℤ)
    (h : ∀ u, Trace.balance (f (decode u)).toList = g u) (t : ℕ) (ht : t ≤ n) :
    Bundle.level f (read x n) t = ∑ j : Fin n, if j.val < t then g (x j.val) else 0 := by
  induction t with
  | zero => simp [Bundle.level, Bundle.row, Trace.balance]
  | succ t ih =>
    rw [Bundle.level_step f (read_get (x := x) (n := n) ht), h, ih (by omega)]
    have e : g (x t) = ∑ j : Fin n, if j = (⟨t, ht⟩ : Fin n) then g (x j.val) else 0 := by
      simp
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.ext_iff]
    split_ifs <;> omega

theorem no_pair (x : W 4) {n : ℕ} (pass : Bundle.Passing (read x n)) :
    ¬ badPair (pref n x) := by
  rintro ⟨rfl, _, bad⟩
  have adj := pass.1 0 _ _ (read_get (by decide)) (read_get (by decide))
  change (x 1 = 1 ∧ row (x 0) ≠ 0) ∨ (x 0 = 2 ∧ row (x 1) ≠ 1) at bad
  generalize x 0 = u at adj bad
  generalize x 1 = v at adj bad
  fin_cases u <;> fin_cases v <;> simp_all [Bundle.Adj, decode, row]

theorem no_witness (x : W 4) {n : ℕ} (pass : Bundle.Passing (read x n)) :
    ¬ witness (pref n x) := by
  rintro ⟨⟨hn, ha⟩, hl, hr⟩
  change x 0 = 0 at ha
  have h0 : (read x n)[0]? = some a := by rw [read_get hn, ha]; rfl
  have base (f) : Bundle.level f (read x n) 0 = 0 := by
    simp [Bundle.level, Bundle.row, Trace.balance]
  have alive : Bundle.Alive (read x n) 0 n := by
    rintro (_|t) ht le
    · omega
    rw [base, read_level x n Bundle.left earlierStep (by intro u; fin_cases u <;> rfl) _ le]
    have e : Iic (⟨t,le⟩ : Fin n) = univ.filter (fun j : Fin n ↦ j.val < t+1) := by
      ext j
      simp [Fin.le_def]
    specialize hl ⟨t,le⟩
    rw [e, sum_filter] at hl
    exact hl
  have r := pass.2 0 n h0 (Nat.zero_le n) (read_length x n).symm.le alive
  rw [base, read_level x n Bundle.right laterStep (by intro u; fin_cases u <;> rfl) _ le_rfl] at r
  simp only [Fin.isLt, ite_true] at r
  exact hr.not_ge r

end Growth1324.Forest.StationaryLower
