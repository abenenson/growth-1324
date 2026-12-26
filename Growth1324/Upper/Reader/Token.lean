import Growth1324.Upper.Reader.StoppedPaths.StopTimes

open Filter Topology Function Signed Signed.Gap Signed.Gap.RealGap
namespace ScanToken

variable {S I : Type}

/-- An open continues. A close either returns a destination or kills the path. -/
structure Machine (S I : Type) where
  q : S → ℚ
  up : S → S
  dest : S → Option I
  lo : ∀ s, 0 ≤ q s
  hi : ∀ s, q s < 1

def put (d : Option I) (w : ℚ) (r : Row I) : Row I :=
  match d with
  | none => r
  | some j => (j,w) :: r

def scale (a : ℚ) (r : Row I) : Row I := r.map fun p ↦ (p.1, a * p.2)

variable (M : Machine S I)

/-- At zero fuel the remaining mass goes to the current destination, or dies if there is none.
The series theorem requires proof that this fuel reaches a fixed state. -/
def edges : ℕ → S → Row I
  | 0, s => put (M.dest s) 1 []
  | n+1, s => put (M.dest s) (1-M.q s) (scale (M.q s) (edges n (M.up s)))

def live : ℕ → S → ℚ
  | 0, _ => 1
  | n+1, s => M.q s * live n (M.up s)

theorem product (t : ℕ) (s : S) :
    live M t s = ∏ k ∈ Finset.range t, M.q (M.up^[k] s) := by
  induction t generalizing s with
  | zero => simp [live]
  | succ t ih =>
    rw [live, ih, Finset.prod_range_succ', mul_comm]
    rfl

def first (s : S) (t : ℕ) : ℚ :=
  live M t s * (1 - M.q (M.up^[t] s))

def pay (Y : I → ℝ) (d : Option I) : ℝ := d.elim 0 Y

noncomputable def term (Y : I → ℝ) (s : S) (t : ℕ) : ℝ :=
  (first M s t : ℝ) * pay Y (M.dest (M.up^[t] s))

theorem nonnegative (n : ℕ) (s : S) : ∀ e ∈ edges M n s, 0 ≤ e.2 := by
  induction n generalizing s with
  | zero =>
    cases h : M.dest s <;> simp [edges, h, put]
  | succ n ih =>
    have h : ∀ e ∈ scale (M.q s) (edges M n (M.up s)), 0 ≤ e.2 := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      exact mul_nonneg (M.lo s) (ih _ p hp)
    rw [edges]
    cases M.dest s with
    | none => exact h
    | some j =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact sub_nonneg.mpr (M.hi s).le
      exact h e he

theorem scaleMass (a : ℚ) (r : Row I) : mass (scale a r) = a * mass r := by
  induction r with
  | nil => simp [scale, mass]
  | cons p r ih =>
    obtain ⟨j,w⟩ := p
    change a * w + mass (scale a r) = a * (w + mass r)
    rw [ih, mul_add]

theorem massBound (n : ℕ) (s : S) : mass (edges M n s) ≤ 1 := by
  induction n generalizing s with
  | zero => cases h : M.dest s <;> simp [edges, h, put, mass]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (M.up s)) (M.lo s)
    rw [mul_one] at h
    rw [edges]
    cases M.dest s with
    | none =>
      rw [put, scaleMass]
      exact h.trans (M.hi s).le
    | some j =>
      rw [put, mass, scaleMass]
      linarith only [h]

theorem law {α : ℚ} (ha : 0 < α) (hb : α ≤ 1) (n : ℕ) (enter : I → S) :
    Law α (fun i ↦ edges M n (enter i)) := by
  exact ⟨ha, hb, fun i ↦ nonnegative M n (enter i), fun i ↦ massBound M n (enter i)⟩

theorem scaleRow (Y : I → ℝ) (a : ℚ) (r : Row I) :
    row Y (scale a r) = (a : ℝ) * row Y r := by
  induction r with
  | nil => simp [row, scale]
  | cons p r ih =>
    obtain ⟨j,w⟩ := p
    change ((a*w : ℚ) : ℝ) * Y j + row Y (scale a r) =
      (a : ℝ) * ((w : ℝ) * Y j + row Y r)
    rw [Rat.cast_mul, mul_assoc, ih, mul_add]

theorem putRow (Y : I → ℝ) (d : Option I) (w : ℚ) (r : Row I) :
    row Y (put d w r) = (w : ℝ) * pay Y d + row Y r := by
  cases d <;> simp [pay, put, row]

theorem recurrence (Y : I → ℝ) (s : S) (n : ℕ) :
    row Y (edges M (n+1) s) = (1 - (M.q s : ℝ)) * pay Y (M.dest s) +
      (M.q s : ℝ) * row Y (edges M n (M.up s)) := by
  rw [edges, putRow, scaleRow, Rat.cast_sub, Rat.cast_one]

def Stable (n : ℕ) (s : S) : Prop := M.up (M.up^[n] s) = M.up^[n] s

theorem loopLive {s : S} (h : M.up s = s) (t : ℕ) : live M t s = M.q s ^ t := by
  induction t with
  | zero => simp [live]
  | succ t ih => rw [live, h, ih, pow_succ']

theorem vanishing (s : S) {n : ℕ} (h : Stable M n s) :
    Tendsto (fun t ↦ (live M t s : ℝ)) atTop (𝓝 0) := by
  induction n generalizing s with
  | zero =>
    change M.up s = s at h
    simp only [loopLive M h, Rat.cast_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Rat.cast_nonneg.mpr (M.lo s))
      (by exact_mod_cast M.hi s)
  | succ n ih =>
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [live, Rat.cast_mul, mul_zero] using
      (ih (M.up s) h).const_mul (M.q s : ℝ)

/-- The identity holds before choosing a destination, for arbitrary real signed tests. -/
theorem histories (Y : I → ℝ) (s : S) {n : ℕ} (h : Stable M n s) :
    HasSum (term M Y s) (row Y (edges M n s)) := by
  induction n generalizing s with
  | zero =>
    change M.up s = s at h
    have lt : (M.q s : ℝ) < 1 := by exact_mod_cast M.hi s
    have g := (hasSum_geometric_of_lt_one (Rat.cast_nonneg.mpr (M.lo s)) lt).mul_right
      ((1 - (M.q s : ℝ)) * pay Y (M.dest s))
    rw [inv_mul_cancel_left₀ (sub_pos.mpr lt).ne'] at g
    rw [edges, putRow]
    unfold term
    simpa only [first, loopLive M h, iterate_fixed h, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_one, mul_assoc, row, List.map_nil, List.sum_nil, add_zero, one_mul]
      using g
  | succ n ih =>
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, recurrence]
    have z : term M Y s 0 = (1 - (M.q s : ℝ)) * pay Y (M.dest s) := by
      simp [term, first, live]
    rw [z, add_sub_cancel_left]
    simpa only [term, first, live, iterate_succ_apply, Rat.cast_mul, mul_assoc] using
      (ih (M.up s) h).mul_left (M.q s : ℝ)

theorem castAct (X : Pay I) (r : Row I) : (act X r : ℝ) = row (liftPay X) r := by
  induction r with
  | nil => simp [act, row]
  | cons p r ih =>
    obtain ⟨j,w⟩ := p
    rw [act, Rat.cast_add, Rat.cast_mul, ih]
    rfl

/-- Every occurrence contributes, even when destinations coincide. -/
def entry [DecidableEq I] (r : Row I) (j : I) : ℚ :=
  act (fun i ↦ if i = j then 1 else 0) r

theorem fiber [DecidableEq I] (s : S) {n : ℕ} (h : Stable M n s) (j : I) :
    HasSum (fun t ↦ if M.dest (M.up^[t] s) = some j then (first M s t : ℝ) else 0)
      (entry (edges M n s) j : ℝ) := by
  unfold entry
  rw [castAct]
  refine (histories M _ s h).congr_fun ?_
  intro t
  unfold term
  cases M.dest (M.up^[t] s) with
  | none => simp [pay]
  | some i =>
    by_cases e : i = j <;> simp [pay, liftPay, e]

theorem unroll (Y : I → ℝ) (n : ℕ) (fixed : ∀ s, Stable M n s) (s : S) :
    row Y (edges M n s) = (1 - (M.q s : ℝ)) * pay Y (M.dest s) +
      (M.q s : ℝ) * row Y (edges M n (M.up s)) := by
  rw [← recurrence]
  exact (histories M Y s (fixed s)).unique
    (histories M Y s (n := n+1) (fixed (M.up s)))

theorem collapse (Y : I → ℝ) (n : ℕ) {s : S} (h : M.up s = s) :
    row Y (edges M n s) = pay Y (M.dest s) := by
  have hs : Stable M n s := by
    unfold Stable
    rw [iterate_fixed h, h]
  have e := (histories M Y s hs).unique (histories M Y s (n := 0) h)
  rw [e, edges, putRow]
  simp [row]

end ScanToken
