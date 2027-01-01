module

public import Growth1324.Upper.Equations.Stored
public import Growth1324.Upper.LongNumbers.Networks
public import Growth1324.Upper.Equations.Meaning.Rows

@[expose] public section

/-! # Programs that move fields

A program of the packed check that only moves fields is `Moving`: every field of the result is one field of the input,
or empty, and which one does not depend on the content. This holds for the copies, for the networks and for block moves
whose targets are disjoint, and the kernel tests it on the masks: `copyOK`, `swapOK` and `homeOK`. One run on the field
numbers 1, 2, 3, … then says where everything goes: `Moving.apply`. The expected numbers come from the table of the
forests, so a wrong mask makes the comparison `tableIs` fail. -/

open Finset

namespace Growth1324.Upper

/-- `run` moves the N fields of 128 bits, whatever they hold. -/
def Moving (N : ℕ) (run : ℕ → ℕ) : Prop := ∃ σ, Routes 128 N run σ

variable {N : ℕ}

theorem arrive_lt {σ : ℕ → Option ℕ} (inside : ∀ k < N, ∀ j, σ k = some j → j < N) {f : ℕ → ℕ} {b : ℕ} (pos : 0 < b)
    (hf : ∀ k < N, f k < b) : ∀ k < N, arrive σ f k < b := fun k hk => by
  unfold arrive
  cases e : σ k with
  | none => exact pos
  | some j => exact hf j (inside k hk j e)

theorem moving_id (N : ℕ) : Moving N fun x => x := ⟨some, fun k hk j hj => by cases hj; exact hk, fun _ _ => rfl⟩

theorem moving_zero (N : ℕ) : Moving N fun _ => 0 :=
  ⟨fun _ => none, fun _ _ _ hj => (Option.some_ne_none _ hj.symm).elim, fun _ _ => (fields_zero 128 N).symm⟩

theorem Moving.comp {r s : ℕ → ℕ} (hr : Moving N r) (hs : Moving N s) : Moving N fun x => s (r x) := by
  obtain ⟨σ, inσ, hσ⟩ := hr
  obtain ⟨τ, inτ, hτ⟩ := hs
  refine ⟨fun k => (τ k).bind σ, fun k hk j hj => ?_, fun f hf => ?_⟩
  · obtain ⟨m, hm, hj⟩ := Option.bind_eq_some_iff.1 hj
    exact inσ m (inτ k hk m hm) j hj
  · beta_reduce
    rw [hσ f hf, hτ _ (arrive_lt inσ (Nat.two_pow_pos _) hf)]
    refine fields_congr fun k _ => ?_
    simp only [arrive]
    cases τ k <;> rfl

/-- Two moves with disjoint targets. The test runs both on a number with 1 in every field. -/
theorem Moving.add {r s : ℕ → ℕ} (hr : Moving N r) (hs : Moving N s)
    (apart : r (ones 128 N) &&& s (ones 128 N) = 0) : Moving N fun x => r x + s x := by
  obtain ⟨σ, inσ, hσ⟩ := hr
  obtain ⟨τ, inτ, hτ⟩ := hs
  have one : ∀ k < N, (fun _ : ℕ => 1) k < 2 ^ 128 := fun _ _ => by norm_num
  rw [ones, hσ _ one, hτ _ one, fields_and (arrive_lt inσ (Nat.two_pow_pos _) one)
    (arrive_lt inτ (Nat.two_pow_pos _) one)] at apart
  have never := fields_inj (fun k hk => Nat.and_lt_two_pow _ (arrive_lt inτ (Nat.two_pow_pos _) one k hk))
    (fun _ _ => Nat.two_pow_pos _) (apart.trans (fields_zero 128 N).symm)
  refine ⟨fun k => (σ k).or (τ k), fun k hk j hj => ?_, fun f hf => ?_⟩
  · dsimp only at hj
    cases e : σ k with
    | none => rw [e, Option.none_or] at hj; exact inτ k hk j hj
    | some m => rw [e, Option.some_or] at hj; exact inσ k hk j (e.trans hj)
  · beta_reduce
    rw [hσ f hf, hτ f hf, fields_add]
    refine fields_congr fun k hk => ?_
    have := never k hk
    unfold arrive at this ⊢
    beta_reduce
    cases e : σ k with
    | none => simp
    | some m =>
      cases e' : τ k with
      | none => simp
      | some m' => simp [e, e'] at this

/-- Rounding commutes with a move. -/
theorem Moving.round {r : ℕ → ℕ} (hr : Moving N r) {f : ℕ → ℕ} (hf : ∀ k < N, f k < 2 ^ 128) {g : ℕ → ℕ} (zero : g 0 = 0)
    (small : ∀ k < N, g (f k) < 2 ^ 128) :
    ∃ h : ℕ → ℕ, (∀ k < N, h k < 2 ^ 128) ∧ r (fields 128 f N) = fields 128 h N ∧
      r (fields 128 (fun k => g (f k)) N) = fields 128 (fun k => g (h k)) N := by
  obtain ⟨σ, inσ, hσ⟩ := hr
  refine ⟨arrive σ f, arrive_lt inσ (Nat.two_pow_pos _) hf, hσ f hf, ?_⟩
  rw [hσ _ small]
  refine fields_congr fun k _ => ?_
  unfold arrive
  cases σ k with
  | none => exact zero.symm
  | some j => rfl

/-! ## The masks -/

/-- `M` consists of whole fields. -/
def wholeOK (N M : ℕ) : Bool :=
  Nat.beq (Nat.mul (Nat.land M (Table.repeated N 1)) 340282366920938463463374607431768211455) M

theorem repeated_ones (N : ℕ) : Table.repeated N 1 = ones 128 N := repeated_eq N 1

theorem wholeOK_spec {M : ℕ} (h : wholeOK N M = true) : Whole 128 N M := by
  have := Nat.eq_of_beq_eq_true h
  rw [repeated_ones] at this
  exact this

/-- A distance in bits that is a number of fields. -/
def fieldwise (k : ℕ) : Bool := Nat.beq (Nat.mul 128 (Nat.div k 128)) k

/-- The test of a copying step. -/
def copyOK (N : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  and (fieldwise p.1) (and (and (wholeOK N p.2.1) (wholeOK N p.2.2))
    (and (Nat.blt (Nat.shiftLeft p.2.2 p.1) (Nat.pow 2 (Nat.mul 128 N)))
      (Nat.beq (Nat.land p.2.1 (Nat.shiftLeft p.2.2 p.1)) 0)))

/-- The test of a step of a network. -/
def swapOK (N : ℕ) (p : ℕ × ℕ) : Bool :=
  and (fieldwise p.1) (and (wholeOK N p.2)
    (and (Nat.blt (Nat.shiftLeft p.2 p.1) (Nat.pow 2 (Nat.mul 128 N)))
      (Nat.beq (Nat.land p.2 (Nat.shiftLeft p.2 p.1)) 0)))

theorem copy_moving {k A B : ℕ} (h : copyOK N (k, A, B) = true) : Moving N (Table.copyStep k A B) := by
  simp only [copyOK, fieldwise, Bool.and_eq_true] at h
  obtain ⟨hk, ⟨hA, hB⟩, inside, apart⟩ := h
  have hk : 128 * (k / 128) = k := Nat.eq_of_beq_eq_true hk
  have inside : B <<< k < 2 ^ (128 * N) := by simpa [Nat.blt_eq] using inside
  have apart : A &&& (B <<< k) = 0 := Nat.eq_of_beq_eq_true apart
  obtain ⟨σ, hσ⟩ := copy_routes (w := 128) (n := N) (d := k / 128) (keep := A) (move := B) (by norm_num)
    ⟨wholeOK_spec hA, wholeOK_spec hB, by rwa [hk], by rwa [hk]⟩
  refine ⟨σ, ?_⟩
  have e : (Step.copy (k / 128) A B).run 128 = Table.copyStep k A B := by
    funext x
    rw [Step.run, hk]
    rfl
  rwa [e] at hσ

theorem swap_moving {k A : ℕ} (h : swapOK N (k, A) = true) : Moving N (Table.exchange k A) := by
  simp only [swapOK, fieldwise, Bool.and_eq_true] at h
  obtain ⟨hk, hA, inside, apart⟩ := h
  have hk : 128 * (k / 128) = k := Nat.eq_of_beq_eq_true hk
  have inside : A <<< k < 2 ^ (128 * N) := by simpa [Nat.blt_eq] using inside
  have apart : A &&& (A <<< k) = 0 := Nat.eq_of_beq_eq_true apart
  obtain ⟨σ, hσ⟩ := swap_routes (w := 128) (n := N) (d := k / 128) (low := A) (by norm_num)
    ⟨wholeOK_spec hA, by rwa [hk], by rwa [hk]⟩
  refine ⟨σ, ?_⟩
  have e : (Step.swap (k / 128) A).run 128 = Table.exchange k A := by
    funext x
    rw [Step.run, hk]
    rfl
  rwa [e] at hσ

theorem stretch_moving {l : List (ℕ × ℕ × ℕ)} (h : l.all (copyOK N) = true) : Moving N (Table.stretch l) := by
  induction l with
  | nil => exact moving_id N
  | cons p l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact (copy_moving h.1).comp (ih h.2)

theorem route_moving {l : List (ℕ × ℕ)} (h : l.all (swapOK N) = true) : Moving N (Table.route l) := by
  induction l with
  | nil => exact moving_id N
  | cons p l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact (swap_moving h.1).comp (ih h.2)

/-! ## Block moves -/

/-- One marked part, moved up or down. -/
def movePart (p : ℕ × Bool × ℕ) (x : ℕ) : ℕ :=
  cond p.2.1 (Nat.shiftLeft (Nat.land x p.1) p.2.2) (Nat.shiftRight (Nat.land x p.1) p.2.2)

theorem moveHome_cons (x v : ℕ) (p : ℕ × Bool × ℕ) (l : List (ℕ × Bool × ℕ)) :
    Table.moveHome x (p :: l) v = Table.moveHome x l (v + movePart p x) := rfl

theorem moveHome_add (x v : ℕ) (l : List (ℕ × Bool × ℕ)) :
    Table.moveHome x l v = v + Table.moveHome x l 0 := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => rw [moveHome_cons, ih, moveHome_cons, ih (0 + _), Nat.zero_add, Nat.add_assoc]

/-- The test of block moves. `o` has the number 1 in the fields that are already occupied. -/
def homeOK (N : ℕ) : List (ℕ × Bool × ℕ) → ℕ → Bool
  | [], _ => true
  | p :: l, o =>
    let z := movePart p (Table.repeated N 1)
    and (and (and (fieldwise p.2.2) (wholeOK N p.1))
        (and (cond p.2.1 (Nat.blt (Nat.shiftLeft p.1 p.2.2) (Nat.pow 2 (Nat.mul 128 N))) true)
          (Nat.beq (Nat.land o z) 0)))
      (homeOK N l (Nat.add o z))

theorem part_moving {p : ℕ × Bool × ℕ} (hk : fieldwise p.2.2 = true) (hM : wholeOK N p.1 = true)
    (inside : cond p.2.1 (Nat.blt (Nat.shiftLeft p.1 p.2.2) (Nat.pow 2 (Nat.mul 128 N))) true = true) :
    Moving N (movePart p) := by
  obtain ⟨M, up, k⟩ := p
  dsimp only at hk hM inside
  have hk : 128 * (k / 128) = k := Nat.eq_of_beq_eq_true hk
  have hM := wholeOK_spec hM
  cases up with
  | true =>
    have inside : M <<< k < 2 ^ (128 * N) := by simpa [Nat.blt_eq] using inside
    obtain ⟨σ, hσ⟩ := copy_routes (w := 128) (n := N) (d := k / 128) (keep := 0) (move := M) (by norm_num)
      ⟨by simp [Whole], hM, by rwa [hk], by simp⟩
    refine ⟨σ, ?_⟩
    have e : (Step.copy (k / 128) 0 M).run 128 = movePart (M, true, k) := by
      funext x
      rw [Step.run, hk, Nat.and_zero, Nat.zero_add]
      rfl
    rwa [e] at hσ
  | false =>
    obtain ⟨P, rfl⟩ := hM.exists_full (by norm_num)
    classical
    refine ⟨fun j => if j + k / 128 < N ∧ P (j + k / 128) then some (j + k / 128) else none, ?_, fun f hf => ?_⟩
    · intro j _ i hi
      dsimp only at hi
      split at hi
      · rename_i h
        cases hi
        exact h.1
      · cases hi
    · change (fields 128 f N &&& full 128 P N) >>> k = _
      rw [and_full P hf, ← hk, shift_down _ fun j hj => by split; exacts [hf j hj, Nat.two_pow_pos _], hk]
      refine fields_congr fun j _ => ?_
      by_cases a : j + k / 128 < N <;> by_cases b : P (j + k / 128) <;> simp [arrive, a, b]

theorem home_moving {l : List (ℕ × Bool × ℕ)} {v : ℕ → ℕ} (hv : Moving N v)
    (h : homeOK N l (v (Table.repeated N 1)) = true) : Moving N fun x => Table.moveHome x l (v x) := by
  induction l generalizing v with
  | nil => exact hv
  | cons p l ih =>
    simp only [homeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hM⟩, inside, apart⟩, rest⟩ := h
    refine ih (v := fun x => v x + movePart p x) (hv.add (part_moving hk hM inside) ?_) rest
    rw [← repeated_ones]
    exact Nat.eq_of_beq_eq_true apart

/-! ## Masks for 64 bits -/

/-- The mask of whole fields for a mask of 64 bits in each marked field. -/
def widen (N M : ℕ) : ℕ :=
  Nat.mul (Nat.land M (Table.repeated N 1)) 340282366920938463463374607431768211455

/-- `M` has 64 full bits in some of the fields, and nothing else. -/
def halfOK (N M : ℕ) : Bool :=
  Nat.beq (Nat.land (Table.repeated N 18446744073709551615) (widen N M)) M

open scoped Classical in
theorem widen_full (N M : ℕ) : widen N M = full 128 (fun k => M / 2 ^ (128 * k) % 2 = 1) N := by
  change (M &&& Table.repeated N 1) * (2 ^ 128 - 1) = _
  rw [repeated_ones, and_ones (by norm_num), Nat.mul_comm, fields_mul, full]
  refine fields_congr fun k _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ (128 * k)) with e | e <;> simp [e]

theorem wholeOK_widen (N M : ℕ) : wholeOK N (widen N M) = true := by
  have h : (widen N M &&& ones 128 N) * (2 ^ 128 - 1) = widen N M := by
    classical
    rw [widen_full, full, ones, fields_and (fun k _ => full_field_lt (fun k => M / 2 ^ (128 * k) % 2 = 1) k)
      fun _ _ => by norm_num, Nat.mul_comm, fields_mul]
    refine fields_congr fun k _ => ?_
    split <;> simp
  rw [← repeated_ones] at h
  exact Nat.beq_eq ▸ h

theorem and_half {M : ℕ} (h : halfOK N M = true) (x : ℕ) :
    x &&& M = (x &&& Table.repeated N (2 ^ 64 - 1)) &&& widen N M := by
  have e : Table.repeated N (2 ^ 64 - 1) &&& widen N M = M := Nat.eq_of_beq_eq_true h
  rw [Nat.and_assoc, e]

theorem and_repeated {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ 128) :
    fields 128 f n &&& Table.repeated n (2 ^ 64 - 1) = fields 128 (fun k => f k % 2 ^ 64) n := by
  rw [repeated_eq, and_full64 hf]

/-- The moves of `moveUp` as block moves. -/
def widened (N : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × Bool × ℕ) := l.map fun p => (widen N p.1, true, p.2)

theorem moveUp_eq {l : List (ℕ × ℕ)} (h : (l.all fun p => halfOK N p.1) = true) (x v : ℕ) :
    Table.moveUp x l v = Table.moveHome (x &&& Table.repeated N (2 ^ 64 - 1)) (widened N l) v := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have e : x &&& p.1 = (x &&& Table.repeated N (2 ^ 64 - 1)) &&& widen N p.1 := and_half h.1 x
    have step : Table.moveUp x (p :: l) v = Table.moveUp x l (v + (x &&& p.1) <<< p.2) := rfl
    rw [step, ih h.2, e]
    rfl

/-! ## The run on the field numbers -/

/-- The numbers 1, 2, 3, … in `2^k` fields. -/
def counting : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.add (counting k) (Nat.shiftLeft
      (Nat.add (counting k) (Nat.mul (Nat.pow 2 k) (Table.repeated (Nat.pow 2 k) 1))) (Nat.mul 128 (Nat.pow 2 k)))

theorem counting_eq (k : ℕ) : counting k = fields 128 (fun j => j + 1) (2 ^ k) := by
  induction k with
  | zero => simp [counting, fields]
  | succ k ih =>
    change counting k + (counting k + 2 ^ k * Table.repeated (2 ^ k) 1) <<< (128 * 2 ^ k) = _
    rw [pow_succ, Nat.mul_two, fields_split, ih, repeated_eq, fields_mul, fields_add, Nat.shiftLeft_eq,
      Nat.mul_comm _ (2 ^ (128 * 2 ^ k))]
    refine congrArg (fun e => fields 128 (fun j => j + 1) (2 ^ k) + 2 ^ (128 * 2 ^ k) * e) (fields_congr fun j _ => ?_)
    ring

/-- `f`, with empty fields from the place n on. -/
def padded (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := if k < n then f k else 0

theorem fields_padded {n : ℕ} (h : n ≤ N) (f : ℕ → ℕ) : fields 128 (padded n f) N = fields 128 f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fields_extend (f := padded n f) d fun k hk _ => ite_eq_right (not_lt.2 hk)]
  exact fields_congr fun k hk => ite_eq_left hk

theorem padded_lt {n b : ℕ} {f : ℕ → ℕ} (pos : 0 < b) (hf : ∀ k < n, f k < b) (k : ℕ) : padded n f k < b := by
  unfold padded
  split
  · exact hf k ‹_›
  · exact pos

/-- **One run on the field numbers says where everything goes.** -/
theorem Moving.apply {K n : ℕ} (hK : K < 100) (hn : n ≤ 2 ^ K) {run : ℕ → ℕ} (h : Moving (2 ^ K) run) {τ : ℕ → ℕ}
    (hτ : ∀ k < n, τ k ≤ 2 ^ K) (e : run (counting K) = fields 128 τ n) {f : ℕ → ℕ} (hf : ∀ k < 2 ^ K, f k < 2 ^ 128) :
    run (fields 128 f (2 ^ K)) = fields 128 (fun k => if τ k = 0 then 0 else f (τ k - 1)) n := by
  obtain ⟨σ, inside, hσ⟩ := h
  have room : 2 ^ K < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [counting_eq, hσ _ fun k hk => by omega, ← fields_padded hn] at e
  have number := fields_inj (arrive_lt inside (Nat.two_pow_pos _) fun k hk => by omega)
    (fun k _ => padded_lt (Nat.two_pow_pos _) (fun k hk => (hτ k hk).trans_lt room) k) e
  rw [hσ f hf, ← fields_padded hn fun k => if τ k = 0 then 0 else f (τ k - 1)]
  refine fields_congr fun k hk => ?_
  have value := number k hk
  have pad : ∀ g : ℕ → ℕ, padded n g k = if k < n then g k else 0 := fun _ => rfl
  rw [pad] at value ⊢
  cases s : σ k with
  | none =>
    simp only [arrive, s, Option.elim_none] at value ⊢
    by_cases lt : k < n
    · rw [ite_eq_left lt] at value ⊢
      rw [ite_eq_left value.symm]
    · rw [ite_eq_right lt]
  | some j =>
    simp only [arrive, s, Option.elim_some] at value ⊢
    by_cases lt : k < n
    · rw [ite_eq_left lt] at value ⊢
      rw [ite_eq_right (by omega), ← value, Nat.add_sub_cancel]
    · rw [ite_eq_right lt] at value
      omega

/-! ## The comparison with the table -/

/-- The long number `x` has the field `e r` for the row r of each forest with fewer than `a` vertices, and these numbers
are at most `b`. -/
def tableIs (a b : ℕ) (e : Row → ℕ) (x : ℕ) : Bool :=
  and (Nat.beq x (packFast 13 128 ((table a).map e))) ((table a).all fun r => Nat.ble (e r) b)

/-- A value for each forest with fewer than `a` vertices, as a long number. -/
noncomputable def long (a : ℕ) (f : Domino.Forest → ℕ) : ℕ := fields 128 (fun k => f (forestAt k)) (first a 0)

theorem table_all {a : ℕ} (ha : a ≤ 10) {p : Row → Bool} (h : (table a).all p = true) {F : Domino.Forest}
    (hF : size F < a) : p (rowOf F) = true := by
  rw [map_rowOf ha, List.all_eq_true] at h
  exact h _ (List.mem_map.2 ⟨place F, List.mem_range.2 (place_lt.2 hF), by rw [forestAt_place]⟩)

theorem tableIs_spec {a b x : ℕ} (ha : a ≤ 10) {e : Row → ℕ} (h : tableIs a b e x = true) :
    x = long a (fun F => e (rowOf F)) ∧ ∀ F, size F < a → e (rowOf F) ≤ b := by
  obtain ⟨eq, le⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨(Nat.eq_of_beq_eq_true eq).trans (fields_table ha 13 e), fun F hF => Nat.le_of_ble_eq_true (table_all ha le hF)⟩

theorem long_congr {a : ℕ} {f g : Domino.Forest → ℕ} (h : ∀ F, size F < a → f F = g F) : long a f = long a g :=
  fields_congr fun _ hk => h _ (size_forestAt.2 hk)

theorem long_inj {a : ℕ} {f g : Domino.Forest → ℕ} (hf : ∀ F, size F < a → f F < 2 ^ 128)
    (hg : ∀ F, size F < a → g F < 2 ^ 128) (e : long a f = long a g) : ∀ F, size F < a → f F = g F := fun F hF => by
  have := fields_inj (fun k hk => hf _ (size_forestAt.2 hk)) (fun k hk => hg _ (size_forestAt.2 hk)) e _ (place_lt.2 hF)
  rwa [forestAt_place] at this

theorem long_add (a : ℕ) (f g : Domino.Forest → ℕ) : long a f + long a g = long a fun F => f F + g F :=
  fields_add 128 _ _ _

theorem long_mul (a c : ℕ) (f : Domino.Forest → ℕ) : c * long a f = long a fun F => c * f F := fields_mul 128 _ _ _

/-- One run of a move on the field numbers, compared with the table. -/
theorem Moving.table {K a : ℕ} (hK : K < 100) (ha : a ≤ 10) (hn : first a 0 ≤ 2 ^ K) {run : ℕ → ℕ}
    (h : Moving (2 ^ K) run) {e : Row → ℕ} (test : tableIs a (2 ^ K) e (run (counting K)) = true) {f : ℕ → ℕ}
    (hf : ∀ k < 2 ^ K, f k < 2 ^ 128) :
    run (fields 128 f (2 ^ K)) = long a fun F => if e (rowOf F) = 0 then 0 else f (e (rowOf F) - 1) := by
  obtain ⟨eq, le⟩ := tableIs_spec ha test
  exact h.apply hK hn (fun k hk => le _ (size_forestAt.2 hk)) eq hf

end Growth1324.Upper
