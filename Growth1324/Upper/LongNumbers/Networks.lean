module

public import Growth1324.Upper.LongNumbers.Operations

/-! # Networks move fields without regard to their content

A network is a list of steps on a long number. A copy step keeps some fields and copies some fields up by a fixed
distance. A swap step exchanges some fields with those a fixed distance above. The masks of a step select whole fields,
and `Step.Valid` tests this on the numbers. Then every field of the result is one field of the input, or zero, and
which one does not depend on the content. So one run on the field numbers `1, 2, …, n` proves where everything goes:
`network`. The same run is enough for a batch of vectors side by side: `network_lanes`. -/

@[expose] public section
open Finset

namespace Growth1324.Upper

/-! ## Steps -/

/-- A step of a network. `d` is a distance in fields, and the other numbers are masks. -/
inductive Step
  /-- Keep the fields in `keep`, and copy those in `move` up by `d`. -/
  | copy (d keep move : ℕ)
  /-- Exchange each field in `low` with the one `d` above. -/
  | swap (d low : ℕ)

/-- What a step does to a long number with fields of `w` bits. -/
def Step.run (w : ℕ) : Step → ℕ → ℕ
  | .copy d keep move, x => (x &&& keep) + ((x &&& move) <<< (w * d))
  | .swap d low, x =>
    x ^^^ (((x >>> (w * d)) ^^^ x) &&& low) ^^^ ((((x >>> (w * d)) ^^^ x) &&& low) <<< (w * d))

/-- The number 1 in each of `n` fields. -/
def ones (w n : ℕ) : ℕ := fields w (fun _ => 1) n

/-- The number `M` consists of whole fields: each of the `n` fields is empty or full. -/
def Whole (w n M : ℕ) : Prop := (M &&& ones w n) * (2 ^ w - 1) = M

/-- The masks consist of whole fields, no field leaves the number, and no two fields arrive at the same place. -/
def Step.Valid (w n : ℕ) : Step → Prop
  | .copy d keep move =>
    Whole w n keep ∧ Whole w n move ∧ move <<< (w * d) < 2 ^ (w * n) ∧ keep &&& (move <<< (w * d)) = 0
  | .swap d low => Whole w n low ∧ low <<< (w * d) < 2 ^ (w * n) ∧ low &&& (low <<< (w * d)) = 0

instance (w n M : ℕ) : Decidable (Whole w n M) := inferInstanceAs (Decidable ((M &&& ones w n) * (2 ^ w - 1) = M))

instance (w n : ℕ) : DecidablePred (Step.Valid w n)
  | .copy d keep move => inferInstanceAs (Decidable (Whole w n keep ∧ Whole w n move ∧
      move <<< (w * d) < 2 ^ (w * n) ∧ keep &&& (move <<< (w * d)) = 0))
  | .swap d low => inferInstanceAs (Decidable (Whole w n low ∧
      low <<< (w * d) < 2 ^ (w * n) ∧ low &&& (low <<< (w * d)) = 0))

/-- Run the steps in the order of the list. -/
def runNet (w : ℕ) (net : List Step) (x : ℕ) : ℕ := net.foldl (fun x s => s.run w x) x

/-! ## Whole fields -/

open scoped Classical

variable {w n : ℕ}

/-- A mask with the full fields where `P` holds. -/
noncomputable def full (w : ℕ) (P : ℕ → Prop) (n : ℕ) : ℕ := fields w (fun k => if P k then 2 ^ w - 1 else 0) n

theorem and_ones (hw : 0 < w) (M n : ℕ) :
    M &&& ones w n = fields w (fun k => M / 2 ^ (w * k) % 2) n := by
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  induction n generalizing M with
  | zero => simp [ones, fields]
  | succ n ih =>
    have next := ih (M / 2 ^ w)
    unfold ones at next ⊢
    rw [fields_cons, fields_cons, and_cons _ one, next, Nat.and_one_is_mod,
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hw.ne')]
    simp [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.add_comm]

theorem Whole.exists_full (hw : 0 < w) {M : ℕ} (h : Whole w n M) : ∃ P : ℕ → Prop, M = full w P n := by
  refine ⟨fun k => M / 2 ^ (w * k) % 2 = 1, ?_⟩
  unfold Whole at h
  rw [and_ones hw, Nat.mul_comm, fields_mul] at h
  rw [full]
  refine h.symm.trans (fields_congr fun k _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ (w * k)) with e | e <;> simp [e]

theorem full_field_lt (P : ℕ → Prop) (k : ℕ) : (if P k then 2 ^ w - 1 else 0) < 2 ^ w := by
  have := Nat.two_pow_pos w
  split <;> omega

theorem full_lt (P : ℕ → Prop) (n : ℕ) : full w P n < 2 ^ (w * n) := fields_lt fun k _ => full_field_lt P k

theorem and_full {f : ℕ → ℕ} (P : ℕ → Prop) (hf : ∀ k < n, f k < 2 ^ w) :
    fields w f n &&& full w P n = fields w (fun k => if P k then f k else 0) n := select_fields w n f P hf

/-- A mask that stays inside the number after a shift has no field near the end. -/
theorem full_room (hw : 0 < w) {P : ℕ → Prop} {d : ℕ} (h : full w P n <<< (w * d) < 2 ^ (w * n)) :
    ∀ k < n, P k → k + d < n := by
  intro k hk hP
  by_contra out
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  have term : (if P k then 2 ^ w - 1 else 0) * 2 ^ (w * k) ≤ full w P n :=
    single_le_sum (f := fun k => (if P k then 2 ^ w - 1 else 0) * 2 ^ (w * k)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hk)
  rw [ite_eq_left hP] at term
  have low : 2 ^ (w * k) ≤ full w P n := (Nat.le_mul_of_pos_left _ (by omega)).trans term
  rw [Nat.shiftLeft_eq] at h
  have := Nat.mul_le_mul_right (2 ^ (w * d)) low
  rw [← pow_add, ← Nat.mul_add] at this
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left w (Nat.le_of_not_lt out))
  omega

/-- The fields that a mask selects, moved up. -/
theorem shift_selected {f : ℕ → ℕ} {P : ℕ → Prop} {d : ℕ} (room : ∀ k < n, P k → k + d < n) :
    fields w (fun k => if P k then f k else 0) n <<< (w * d) =
      fields w (fun k => if d ≤ k ∧ P (k - d) then f (k - d) else 0) n := by
  rw [move_fields w n d, ← fields_extend (n := n) d]
  · refine fields_congr fun k _ => ?_
    by_cases h : k < d
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.not_lt.1 h]
  · intro k low high
    refine ite_eq_right fun h => ?_
    have := room (k - d) (by omega) h.2
    omega

/-- Two masks with no common bit have no common field. -/
theorem full_disjoint (hw : 0 < w) {P Q : ℕ → Prop} {d : ℕ} (room : ∀ k < n, Q k → k + d < n)
    (h : full w P n &&& (full w Q n <<< (w * d)) = 0) : ∀ k < n, P k → ¬ (d ≤ k ∧ Q (k - d)) := by
  have one : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  intro k hk hP hQ
  have shifted : full w Q n <<< (w * d) = full w (fun k => d ≤ k ∧ Q (k - d)) n := by
    unfold full
    refine (shift_selected (w := w) (f := fun _ => 2 ^ w - 1) room).trans (fields_congr fun k _ => ?_)
    by_cases h : d ≤ k ∧ Q (k - d) <;> simp [h]
  rw [shifted, full, and_full _ fun k _ => full_field_lt P k] at h
  have := fields_inj (fun k _ => by split; exacts [full_field_lt P k, Nat.two_pow_pos w])
    (fun _ _ => Nat.two_pow_pos w) (h.trans (fields_zero w n).symm) k hk
  rw [ite_eq_left hQ, ite_eq_left hP] at this
  omega

theorem shift_down {f : ℕ → ℕ} (d : ℕ) (hf : ∀ k < n, f k < 2 ^ w) :
    fields w f n >>> (w * d) = fields w (fun k => if k + d < n then f (k + d) else 0) n := by
  let g : ℕ → ℕ := fun k => if k < n then f k else 0
  have small : ∀ k, g k < 2 ^ w := fun k => by
    by_cases h : k < n
    · simpa [g, h] using hf k h
    · simp [g, h]
  have extended : fields w f n = fields w g (d + n) := by
    rw [Nat.add_comm, fields_extend d fun k h _ => by simp [g, Nat.not_lt.2 h]]
    exact fields_congr fun k h => by simp [g, h]
  rw [extended, fields_split, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (fields_lt fun k _ => small k), Nat.zero_add]
  exact fields_congr fun k _ => by simp only [g, Nat.add_comm d k]

/-! ## Each step is a route -/

/-- The content that arrives in field `k`, if `σ k` says where it comes from. -/
def arrive (σ : ℕ → Option ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := (σ k).elim 0 f

/-- `run` moves the `n` fields along `σ`, whatever they hold. -/
def Routes (w n : ℕ) (run : ℕ → ℕ) (σ : ℕ → Option ℕ) : Prop :=
  (∀ k < n, ∀ j, σ k = some j → j < n) ∧
    ∀ f : ℕ → ℕ, (∀ k < n, f k < 2 ^ w) → run (fields w f n) = fields w (arrive σ f) n

theorem copy_routes (hw : 0 < w) {d keep move : ℕ} (h : (Step.copy d keep move).Valid w n) :
    ∃ σ, Routes w n ((Step.copy d keep move).run w) σ := by
  obtain ⟨hA, hB, inside, apart⟩ := h
  obtain ⟨A, rfl⟩ := hA.exists_full hw
  obtain ⟨B, rfl⟩ := hB.exists_full hw
  have room := full_room hw inside
  have apart := full_disjoint hw room apart
  refine ⟨fun k => if A k then some k else if d ≤ k ∧ B (k - d) then some (k - d) else none, ?_, ?_⟩
  · intro k hk j hj
    dsimp only at hj
    split at hj
    · cases hj; exact hk
    · split at hj
      · cases hj; omega
      · cases hj
  · intro f hf
    rw [Step.run, and_full A hf, and_full B hf, shift_selected room, fields_add]
    refine fields_congr fun k hk => ?_
    by_cases a : A k
    · simp [arrive, a, apart k hk a]
    · by_cases b : d ≤ k ∧ B (k - d) <;> simp [arrive, a, b]

theorem swap_routes (hw : 0 < w) {d low : ℕ} (h : (Step.swap d low).Valid w n) :
    ∃ σ, Routes w n ((Step.swap d low).run w) σ := by
  obtain ⟨hA, inside, apart⟩ := h
  obtain ⟨A, rfl⟩ := hA.exists_full hw
  have room := full_room hw inside
  have apart := full_disjoint hw room apart
  refine ⟨fun k => if A k then some (k + d) else if d ≤ k ∧ A (k - d) then some (k - d) else some k, ?_, ?_⟩
  · intro k hk j hj
    dsimp only at hj
    split at hj
    · cases hj; exact room k hk ‹_›
    · split at hj <;> cases hj <;> omega
  · intro f hf
    have above : ∀ k < n, (if k + d < n then f (k + d) else 0) < 2 ^ w := fun k _ => by
      split
      exacts [hf _ ‹_›, Nat.two_pow_pos w]
    have mixed : ∀ k < n, (if k + d < n then f (k + d) else 0) ^^^ f k < 2 ^ w := fun k hk =>
      Nat.xor_lt_two_pow (above k hk) (hf k hk)
    have chosen : ∀ k < n, (if A k then (if k + d < n then f (k + d) else 0) ^^^ f k else 0) < 2 ^ w := fun k hk => by
      split
      exacts [mixed k hk, Nat.two_pow_pos w]
    have moved : ∀ k < n, (if d ≤ k ∧ A (k - d) then
        (if k - d + d < n then f (k - d + d) else 0) ^^^ f (k - d) else 0) < 2 ^ w := fun k hk => by
      split
      exacts [mixed (k - d) (by omega), Nat.two_pow_pos w]
    rw [Step.run, shift_down d hf, fields_xor above hf, and_full A mixed, shift_selected room, fields_xor hf chosen,
      fields_xor (fun k hk => Nat.xor_lt_two_pow (hf k hk) (chosen k hk)) moved]
    refine fields_congr fun k hk => ?_
    by_cases a : A k
    · have := room k hk a
      simp [arrive, a, apart k hk a, this, Nat.xor_comm (f (k + d)), ← Nat.xor_assoc]
    · by_cases b : d ≤ k ∧ A (k - d)
      · have e : k - d + d = k := Nat.sub_add_cancel b.1
        simp [arrive, a, b, e, hk, ← Nat.xor_assoc]
      · simp [arrive, a, b]

theorem net_routes (hw : 0 < w) {net : List Step} (h : ∀ s ∈ net, s.Valid w n) : ∃ σ, Routes w n (runNet w net) σ := by
  induction net with
  | nil => exact ⟨some, fun k hk j hj => by cases hj; exact hk, fun f _ => rfl⟩
  | cons s net ih =>
    obtain ⟨σ, inσ, hσ⟩ : ∃ σ, Routes w n (s.run w) σ := by
      cases s with
      | copy d keep move => exact copy_routes hw (h _ List.mem_cons_self)
      | swap d low => exact swap_routes hw (h _ List.mem_cons_self)
    obtain ⟨τ, inτ, hτ⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    refine ⟨fun k => (τ k).bind σ, fun k hk j hj => ?_, fun f hf => ?_⟩
    · obtain ⟨m, hm, hj⟩ := Option.bind_eq_some_iff.1 hj
      exact inσ m (inτ k hk m hm) j hj
    · have small : ∀ k < n, arrive σ f k < 2 ^ w := fun k hk => by
        unfold arrive
        cases e : σ k with
        | none => exact Nat.two_pow_pos w
        | some j => exact hf j (inσ k hk j e)
      change runNet w net (s.run w (fields w f n)) = _
      rw [hσ f hf, hτ _ small]
      refine fields_congr fun k _ => ?_
      simp only [arrive]
      cases τ k <;> rfl

/-! ## One run on the field numbers -/

/-- **One run on the field numbers proves where everything goes.** The input holds the numbers 1 to n, and zero stands
for an empty field. If the run gives the fields `τ`, then on any input field `k` receives the content of field
`τ k - 1`, or zero if `τ k = 0`. -/
theorem network (hw : 0 < w) (hn : n < 2 ^ w) {net : List Step} (valid : ∀ s ∈ net, s.Valid w n) {τ : ℕ → ℕ}
    (hτ : ∀ k < n, τ k < 2 ^ w) (run : runNet w net (fields w (fun k => k + 1) n) = fields w τ n)
    {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w) :
    runNet w net (fields w f n) = fields w (fun k => if τ k = 0 then 0 else f (τ k - 1)) n := by
  obtain ⟨σ, inside, hσ⟩ := net_routes hw valid
  have numbers : ∀ k < n, arrive σ (fun k => k + 1) k = τ k := by
    rw [hσ _ fun k hk => by omega] at run
    refine fields_inj (fun k hk => ?_) hτ run
    unfold arrive
    cases e : σ k with
    | none => exact Nat.two_pow_pos w
    | some j => have := inside k hk j e; exact (show j + 1 ≤ n by omega).trans_lt hn
  rw [hσ f hf]
  refine fields_congr fun k hk => ?_
  rw [← numbers k hk]
  unfold arrive
  cases σ k <;> simp

/-! ## Batches -/

/-- The step with its masks repeated for `b` vectors of `n` fields each. -/
def Step.batch (w n b : ℕ) : Step → Step
  | .copy d keep move => .copy d (keep * ones (w * n) b) (move * ones (w * n) b)
  | .swap d low => .swap d (low * ones (w * n) b)

theorem mul_ones (W M b : ℕ) : M * ones W b = fields W (fun _ => M) b := by
  rw [ones, fields_mul]
  simp

theorem Whole.lt {M : ℕ} (hw : 0 < w) (h : Whole w n M) : M < 2 ^ (w * n) := by
  obtain ⟨P, rfl⟩ := h.exists_full hw
  exact full_lt P n

/-- A repeated step works on every vector of the batch by itself. -/
theorem batch_run (hw : 0 < w) {s : Step} (h : s.Valid w n) {b : ℕ} {x : ℕ → ℕ} (hx : ∀ j < b, x j < 2 ^ (w * n)) :
    (s.batch w n b).run w (fields (w * n) x b) = fields (w * n) (fun j => s.run w (x j)) b := by
  cases s with
  | copy d keep move =>
    obtain ⟨hA, hB, _, _⟩ := h
    simp only [Step.batch, Step.run, mul_ones]
    rw [fields_and hx fun _ _ => hA.lt hw, fields_and hx fun _ _ => hB.lt hw, Nat.shiftLeft_eq,
      Nat.mul_comm _ (2 ^ (w * d)), fields_mul, fields_add]
    exact fields_congr fun j _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm (2 ^ (w * d))]
  | swap d low =>
    obtain ⟨hA, inside, _⟩ := h
    have room : low * 2 ^ (w * d) < 2 ^ (w * n) := by rwa [Nat.shiftLeft_eq] at inside
    have small := hA.lt hw
    have one : ∀ j < b, ((x j >>> (w * d)) &&& low) < 2 ^ (w * n) := fun j _ => Nat.and_lt_two_pow _ small
    have two : ∀ j < b, (x j &&& low) < 2 ^ (w * n) := fun j _ => Nat.and_lt_two_pow _ small
    have mixed : ∀ y, ((y >>> (w * d)) ^^^ y) &&& low ≤ low := fun y => Nat.and_le_right
    simp only [Step.batch, Step.run, mul_ones]
    have inner : (fields (w * n) x b >>> (w * d) ^^^ fields (w * n) x b) &&& fields (w * n) (fun _ => low) b =
        fields (w * n) (fun j => ((x j >>> (w * d)) ^^^ x j) &&& low) b := by
      rw [Nat.and_xor_distrib_right, fields_shift_and _ hx fun _ _ => room, fields_and hx fun _ _ => small,
        fields_xor one two]
      exact fields_congr fun j _ => Nat.and_xor_distrib_right.symm
    have up : ∀ j, (((x j >>> (w * d)) ^^^ x j) &&& low) <<< (w * d) < 2 ^ (w * n) := fun j => by
      rw [Nat.shiftLeft_eq]
      exact (Nat.mul_le_mul_right _ (mixed (x j))).trans_lt room
    have shifted : fields (w * n) (fun j => ((x j >>> (w * d)) ^^^ x j) &&& low) b <<< (w * d) =
        fields (w * n) (fun j => (((x j >>> (w * d)) ^^^ x j) &&& low) <<< (w * d)) b := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ (w * d)), fields_mul]
      exact fields_congr fun j _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm (2 ^ (w * d))]
    have mixed' : ∀ j, ((x j >>> (w * d)) ^^^ x j) &&& low < 2 ^ (w * n) := fun j => (mixed (x j)).trans_lt small
    rw [inner, shifted, fields_xor hx fun j _ => mixed' j,
      fields_xor (fun j hj => Nat.xor_lt_two_pow (hx j hj) (mixed' j)) fun j _ => up j]

/-- A batch runs like its single vectors. -/
theorem batch_runNet (hw : 0 < w) {net : List Step} (h : ∀ s ∈ net, s.Valid w n) {b : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : ∀ j < b, ∀ k < n, f j k < 2 ^ w) :
    runNet w (net.map (Step.batch w n b)) (fields (w * n) (fun j => fields w (f j) n) b) =
      fields (w * n) (fun j => runNet w net (fields w (f j) n)) b := by
  induction net generalizing f with
  | nil => rfl
  | cons s net ih =>
    obtain ⟨σ, inside, hσ⟩ : ∃ σ, Routes w n (runNet w [s]) σ :=
      net_routes hw fun t ht => h t (by rw [List.mem_singleton.1 ht]; exact List.mem_cons_self)
    have small : ∀ j < b, ∀ k < n, arrive σ (f j) k < 2 ^ w := fun j hj k hk => by
      unfold arrive
      cases e : σ k with
      | none => exact Nat.two_pow_pos w
      | some m => exact hf j hj m (inside k hk m e)
    have single : ∀ j < b, s.run w (fields w (f j) n) = fields w (arrive σ (f j)) n := fun j hj => hσ (f j) (hf j hj)
    change runNet w (net.map (Step.batch w n b)) ((s.batch w n b).run w _) = _
    rw [batch_run hw (h s List.mem_cons_self) fun j hj => fields_lt (hf j hj),
      fields_congr single, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) small]
    refine fields_congr fun j hj => ?_
    rw [← single j hj]
    rfl

/-- **One run on the field numbers of a single vector is enough for a batch.** -/
theorem network_lanes (hw : 0 < w) (hn : n < 2 ^ w) {net : List Step} (valid : ∀ s ∈ net, s.Valid w n) {τ : ℕ → ℕ}
    (hτ : ∀ k < n, τ k < 2 ^ w) (run : runNet w net (fields w (fun k => k + 1) n) = fields w τ n)
    {b : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ j < b, ∀ k < n, f j k < 2 ^ w) :
    runNet w (net.map (Step.batch w n b)) (fields (w * n) (fun j => fields w (f j) n) b) =
      fields (w * n) (fun j => fields w (fun k => if τ k = 0 then 0 else f j (τ k - 1)) n) b := by
  rw [batch_runNet hw valid hf]
  exact fields_congr fun j hj => network hw hn valid hτ run (hf j hj)

/-- A small case: four fields with four bits each. The first step copies field 0 to field 2 and leaves field 1, and the
second step exchanges fields 0 and 1. The run on the numbers 1 to 4 gives 2, 1, 1, 0. -/
example {f : ℕ → ℕ} (hf : ∀ k < 4, f k < 2 ^ 4) :
    runNet 4 [.copy 2 0x00ff 0x000f, .swap 1 0x000f] (fields 4 f 4) = f 1 + f 0 * 2 ^ 4 + f 0 * 2 ^ 8 := by
  rw [network (τ := fun k => [2, 1, 1, 0].getD k 0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hf]
  simp [fields, sum_range_succ]

/-- The test refuses two fields that arrive at the same place, and a mask that cuts a field. -/
example : ¬ (Step.copy 1 0x00f0 0x000f).Valid 4 4 ∧ ¬ (Step.swap 1 0x0007).Valid 4 4 := by decide +kernel

end Growth1324.Upper
