import Growth1324.Upper.Rounding.Error.RoundedSteps

/-! Packed single-field clients for the operation bindings and raw energy test. -/
noncomputable section
namespace Folded.Error
open Packed Finset

variable {a w q up close z offsets mask l : ℕ} {bias : ℤ} {m : ℕ → Mode}
  {x y : Packed.Vec}

/-- Only the mix branch reads a packed update. The fixed branch must copy. -/
theorem reserve_read (r : Fin 8) (hℓ : l < w) (Y : Fin 8 → ℤ)
    (bind : ∀ t, t < 7 → y (w*t+l) = Y (closeSource t))
    (ha : 0 < a) (hq : q < Q)
    (hx : Encodes (30+a) (w*7+w) bias x up)
    (hy : Encodes (30+a) (w*7) bias y close)
    (hz : Encodes (30+a) w bias (fun _ => 0) z)
    (vx : Fits a (w*7+w) (fun j => x j + bias)) (vy : Fits a (w*7) (fun j => y j + bias))
    (vb : 0 ≤ bias ∧ bias < base a)
    (ho : (offsets : ℤ) = pack (30+a) (w*7+w) (fun j => delta 30 (m j)))
    (hl : mask = low (30+a) (w*7+w) 30) (mode : m (w*r.val+l) = .nearest)
    {fixed : Prop} (nf : ¬ fixed) :
    Rule fixed q (x (w*(Floor.inc r).val+l)) (takeClose Y r)
      (valueAt (30+a) (w*r.val+l) bias (Packed.token ((30+a)*w) 7 q up close z offsets mask)) := by
  rw [eight_read r hℓ Y bind ha hq hx hy hz vx vy vb ho hl, mode]
  exact ⟨fun h => False.elim (nf h),fun _ => rfl⟩

theorem copy_rule {fixed : Prop} (h : fixed) (u v : ℤ) :
    Rule fixed q u v v := by
  exact ⟨fun _ => rfl, fun hn => False.elim (hn h)⟩

theorem free_read (ha : 0 < a) (hq : q < Q) (hi : l < w)
    (hx : Encodes (30+a) w bias x up) (hy : Encodes (30+a) w bias y close)
    (vx : Fits a w (fun j => x j + bias)) (vy : Fits a w (fun j => y j + bias))
    (ho : (offsets : ℤ) = pack (30+a) w (fun j => delta 30 (m j)))
    (hl : mask = low (30+a) w 30) (mode : m l = .nearest)
    {fixed : Prop} (nf : ¬ fixed) :
    Rule fixed q (x l) (y l) (valueAt (30+a) l bias (step q up close offsets mask)) := by
  have hr := read (step_ok hq hx hy vx vy ho hl ha) (widen (step_fits hq vx vy m)) hi
  rw [hr, mode]
  exact ⟨fun h => False.elim (nf h), fun _ => rfl⟩

/-- Shifts strictly smaller than the stride, including zero, with both range checks. -/
theorem nearest_read {s n t : ℕ} {input b : ℤ} (ht : t < s)
    (hx : input = pack s n x) (hb : bias = pack s n (fun _ => b))
    (ho : (offsets : ℤ) = pack s n (fun j => delta t (m j)))
    (hl : mask = low s n t) (h : Fits s n (fun j => x j + base t * b))
    (hadj : Fits s n (adjusted t b m x)) (hi : l < n) (mode : m l = .nearest) :
    valueAt s l b (roundInt t input bias offsets mask) = rd t .nearest (x l) := by
  rw [read_round ht hx hb ho hl h hadj hi, mode]
  split
  · subst t
    exact (zero_shift _ _).symm
  rfl

theorem squares_sum (n : ℕ) (v : Packed.Vec) :
    squares n v = ∑ i ∈ range n, v i ^ 2 := by
  unfold squares
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ, sq]

/-- Bind the reflected layout through a bijection. Higher lanes are unrestricted. -/
theorem square_test {L : Type} [Fintype L] {n s : ℕ} {input high : ℤ} {off : ℕ}
    (X : L → ℤ) (sl : ℤ) (idx : Fin n ≃ L) (bind : ∀ i : Fin n, x i.val = X (idx i))
    (hn : 0 < n) (hs : 0 < s) (hx : ∀ i, i < n → (x i).natAbs < 2^w)
    (hc : 2*n * 2^(2*w) < 2^(s-1))
    (hin : input = pack s (2*n) (mirror n x) + base (s*(2*n)) * high)
    (hb : (off : ℤ) = pack s (2*n+2*n-1) (fun _ => base (s-1)))
    (sign : 2^18 ≤ sl * 2^20)
    (check : squareRead s n input off ≤ 2 * (sl * 2^20 - 2^18)^2) :
    Test X sl := by
  rw [extract hn hs hx hc hin hb, squares_sum, ← Fin.sum_univ_eq_sum_range] at check
  have he : (∑ i : Fin n, x i.val ^ 2) = ∑ k, X k ^ 2 := by
    simp only [bind]
    exact idx.sum_comp (fun k => X k ^ 2)
  rw [he] at check
  exact ⟨sign, by omega⟩

end Folded.Error
