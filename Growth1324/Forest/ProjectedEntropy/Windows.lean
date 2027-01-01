module

public import Growth1324.Forest.ProjectedEntropy.Upper

@[expose] public section

/-! Coding a retained window by the offset and the nonempty blocks it
meets. Once the window is full the decoder stops, so even the block
count can be omitted. -/

noncomputable section
open Finset Real
namespace Growth1324.Forest.ProjectedEntropy
open RowLaw Entropy

variable {T s : ℕ}

def piece (i : Fin 2) (T : ℕ) (x : W 4) (k : ℕ) :=
  delete i (pref T (shift (k*T) x))

def edge (i : Fin 2) (T : ℕ) (x : W 4) (k : ℕ) := rank i x (k*T)

theorem edge_next (i : Fin 2) (T : ℕ) (x : W 4) (k : ℕ) :
    edge i T x (k+1) = edge i T x k + (piece i T x k).1.val := by
  simp only [edge, piece, delete_pref, project, Nat.succ_mul, rank_add]

theorem piece_letter (i : Fin 2) (T : ℕ) (x : W 4) (k j : ℕ)
    (h : j < (piece i T x k).1.val) :
    pad (piece i T x k).2 j = stream i x (edge i T x k + j) := by
  revert h
  rw [piece, delete_pref]
  intro h
  rw [pad, dite_eq_left h]
  change stream i (shift (k*T) x) j = _
  rw [stream_shift]
  rfl

def splice (s o : ℕ) (a : Projected T) (v : Word 2 (s - (a.1.val - o))) : Word 2 s :=
  fun u ↦ if h : o + u.val < a.1.val then pad a.2 (o + u.val)
    else v ⟨u.val - (a.1.val - o), by omega⟩

theorem splice_win (i : Fin 2) (T : ℕ) (x : W 4) (k l s : ℕ)
    (h : max l (edge i T x k) < edge i T x (k+1)) :
    splice s (l - edge i T x k) (piece i T x k)
      (win (s - ((piece i T x k).1.val - (l - edge i T x k)))
        (stream i x) (max l (edge i T x (k+1)))) =
      win s (stream i x) (max l (edge i T x k)) := by
  have he := edge_next i T x k
  funext u
  unfold splice win pref shift
  split
  · next ht => rw [piece_letter i T x k _ ht]; congr 1; omega
  · congr 1
    dsimp only
    omega

def charge (μ : Projected T → ℝ) (i : Fin 2) (x : W 4) (l r k : ℕ) : ℝ :=
  if l < edge i T x (k+1) ∧ edge i T x k < r ∧ 0 < (piece i T x k).1.val
    then -log (μ (piece i T x k)) else 0

def Covers (μ : Projected T → ℝ) (i : Fin 2) (s : ℕ) (q : ℕ → Word 2 s → ℝ) : Prop :=
  ∀ (N k l r : ℕ) (x : W 4), s = r - max l (edge i T x k) →
    r ≤ edge i T x (k+N) → (∀ j < N, 0 < μ (piece i T x (k+j))) →
    ∃ o ≤ T-1, (l ≤ edge i T x k → o = 0) ∧
    let v := q o (win s (stream i x) (max l (edge i T x k)))
    0 < v ∧ -log v ≤ ∑ j ∈ range N, charge μ i x l r (k+j)

variable {μ : Projected T → ℝ} (hn : ∀ a, 0 ≤ μ a) (hm : ∑ a, μ a = 1)
include hn hm

theorem charge_nn (i : Fin 2) (x : W 4) (l r k : ℕ) : 0 ≤ charge μ i x l r k := by
  unfold charge
  split
  · exact cost_nonneg hn hm.le _
  · exact le_rfl

theorem mixture (s : ℕ) (hs : 0 < s) (q : ∀ n, n < s → Word 2 n → ℝ)
    (hq : ∀ n h w, 0 ≤ q n h w) (ht : ∀ n h, ∑ w, q n h w ≤ 1) :
    ∃ p : ℕ → Word 2 s → ℝ, (∀ o w, 0 ≤ p o w) ∧ (∀ o, ∑ w, p o w ≤ 1) ∧
      ∀ (o : ℕ) (a : Projected T) (ha : o < a.1.val) (v : Word 2 (s - (a.1.val - o))),
        μ a * q _ (by omega) v ≤ p o (splice s o a v) := by
  let part (o : ℕ) (a : Projected T) (w : Word 2 s) :=
    if h : o < a.1.val then μ a * push (splice s o a) (q _ (by omega)) w else 0
  have nn (o) (a) (w) : 0 ≤ part o a w := by
    unfold part
    split
    · exact mul_nonneg (hn _) (push_nonneg _ (hq _ _) _)
    · exact le_rfl
  refine ⟨fun o w ↦ ∑ a, part o a w, fun o w ↦ sum_nonneg fun a _ ↦ nn o a w, ?_, ?_⟩
  · intro o
    rw [sum_comm, ← hm]
    refine sum_le_sum fun a _ ↦ ?_
    by_cases h : o < a.1.val
    · simp only [part, dite_eq_left h, ← mul_sum, mass_push]
      exact mul_le_of_le_one_right (hn _) (ht _ _)
    · simpa [part, h] using hn a
  intro o a ha v
  refine le_trans ?_ (single_le_sum (fun b _ ↦ nn o b (splice s o a v)) (mem_univ a))
  simp only [part, dite_eq_left ha]
  exact mul_le_mul_of_nonneg_left (le_push _ (hq _ _) v) (hn a)

theorem window_code (i : Fin 2) (s : ℕ) :
    ∃ p : ℕ → Word 2 s → ℝ, (∀ o w, 0 ≤ p o w) ∧ (∀ o, ∑ w, p o w ≤ 1) ∧
      Covers μ i s p := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
  by_cases hs : s = 0
  · subst s
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ ↦ by simp, ?_⟩
    intro N k l r x _ _ _
    refine ⟨0, Nat.zero_le _, fun _ ↦ rfl, one_pos, ?_⟩
    simp only [log_one, neg_zero]
    exact sum_nonneg fun _ _ ↦ charge_nn hn hm _ _ _ _ _
  choose q hq ht hcov using ih
  obtain ⟨p, hp, hmass, take⟩ := mixture hn hm s (Nat.pos_of_ne_zero hs)
    (fun n h ↦ q n h 0) (fun n h ↦ hq n h 0) (fun n h ↦ ht n h 0)
  refine ⟨p, hp, hmass, ?_⟩
  intro N
  induction N with
  | zero =>
    intro k l r x hr he
    rw [Nat.add_zero] at he
    omega
  | succ N ind =>
    intro k l r x hr he hpos
    have he' : r ≤ edge i T x (k+1+N) := by rwa [show k+1+N = k+N.succ by omega]
    have hpos' (j : ℕ) (hj : j < N) : 0 < μ (piece i T x (k+1+j)) := by
      rw [show k+1+j = k+(j+1) by omega]
      exact hpos _ (by omega)
    have e := edge_next i T x k
    rw [sum_range_succ', Nat.add_zero]
    rw [show (∑ j ∈ range N, charge μ i x l r (k+(j+1))) =
        ∑ j ∈ range N, charge μ i x l r (k+1+j) from
      sum_congr rfl fun j _ ↦ congrArg (charge μ i x l r) (by omega)]
    by_cases h : max l (edge i T x k) < edge i T x (k+1)
    · let o := l - edge i T x k
      have ho : o < (piece i T x k).1.val := by unfold o; omega
      let n := s - ((piece i T x k).1.val - o)
      have lt : n < s := by unfold n; omega
      have eq : n = r - max l (edge i T x (k+1)) := by unfold n o; omega
      obtain ⟨d, _, hd, rest⟩ := hcov n lt N (k+1) l r x eq he' hpos'
      rw [hd (by omega)] at rest
      dsimp only at rest
      have le := take o (piece i T x k) ho (win n (stream i x) (max l (edge i T x (k+1))))
      unfold n o at le
      rw [splice_win i T x k l s h] at le
      have ha : 0 < μ (piece i T x k) := hpos 0 (by omega)
      have hv := mul_pos ha rest.1
      refine ⟨o, by have := (piece i T x k).1.isLt; omega, Nat.sub_eq_zero_of_le,
        hv.trans_le le, (neg_le_neg (log_le_log hv le)).trans ?_⟩
      rw [log_mul ha.ne' rest.1.ne', charge, ite_eq_left (by omega)]
      exact (by linarith only [rest.2])
    · obtain ⟨d, hd, hz, rest⟩ := ind (k+1) l r x (by omega) he' hpos'
      dsimp only at rest
      rw [show max l (edge i T x (k+1)) = max l (edge i T x k) by omega] at rest
      exact ⟨d, hd, fun hl ↦ hz (by omega), rest.1,
        rest.2.trans (le_add_of_nonneg_right (charge_nn hn hm _ _ _ _ _))⟩

end Growth1324.Forest.ProjectedEntropy
