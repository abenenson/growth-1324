module

public import Growth1324.Upper.Equations.Descents
public import Tests.Paper.Upper.OneGap

@[expose] public section

/-! # First descents

The lemma on first descents with formula `eq:descents`.

The library gives the sum of H_g(F,i) over all g as a value of the process, and `WordSums` gives the same value as a
sum over words. To separate the numbers g, the probability s of a further token is varied. A word of ℱ_g(F) has |F|
letters a and g + 1 letters d, so its weight depends on s through the factor (1-s)^|F| s^(g+1). The numbers H_g(F,i)
have the same factor. Two power series that agree for all s between 0 and 1 have the same coefficients. -/

noncomputable section
open Growth1324.Upper Finset
open Growth1324.Upper.Survival (enc)
open scoped Classical

namespace PaperUpper

/-! ## The words -/

/-- ℱ_g(F): the legal words that end with d, have the first row ⟨F⟩ and have the second row ⟨G⟩− for some forest G
with g vertices. -/
structure FirstDescent (F : Domino.Forest) (g : ℕ) (z : List (Fin 4)) : Prop where
  legal : Legal z
  ends : z.getLast? = some 3
  first_row : rowOne z = enc F
  second_row : ∃ G, size G = g ∧ rowTwo z = enc G ++ [1]

/-- Forests with a closing sign after each. -/
def tower : List Domino.Forest → List (Fin 2)
  | [] => []
  | G :: L => enc G ++ 1 :: tower L

theorem rest_tower (z : List (Fin 4)) : ∀ (p : Fin 4) x m st, Rest True p x m st z → ∀ k : ℕ, m + st.sum = k →
    ∃ L, L.length = k + 1 ∧ rowTwo z = tower L := by
  induction z with
  | nil => intro p x m st h; exact absurd trivial h.1
  | cons e z ih =>
    intro p x m st h k hk
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · exact ih _ _ _ _ ((rest_a _ _ _ _ _).1 h).2.2 k (by simpa using hk)
    · cases st with
      | nil => exact ih _ _ _ _ ((rest_b_nil _ _ _ _).1 h).2.2.2 k hk
      | cons n st => exact ih _ _ _ _ ((rest_b_cons _ _ _ _ _ _).1 h).2.2.2 k (by simpa [add_assoc] using hk)
    · obtain ⟨L, hl, hL⟩ := ih _ _ _ _ ((rest_c _ _ _ _ _).1 h) (k + 1) (by
        push_cast
        rw [← hk]
        ring)
      obtain ⟨G, L, rfl⟩ := List.exists_cons_of_length_pos (show 0 < L.length by omega)
      obtain ⟨G', L, rfl⟩ := List.exists_cons_of_length_pos (show 0 < L.length by simp at hl; omega)
      refine ⟨.node G G' :: L, by simpa using hl, ?_⟩
      change 0 :: rowTwo z = _
      rw [hL]
      simp [tower, enc]
    · rcases Survival.enat_cases m with rfl | ⟨j, rfl⟩
      · obtain ⟨_, _, rfl, rfl⟩ := (rest_d_zero _ _ _ _).1 h
        obtain rfl : k = 0 := by simpa using hk.symm
        exact ⟨[.nil], rfl, rfl⟩
      · have pos : k ≠ 0 := by
          rintro rfl
          simp at hk
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
        have hk' : j + st.sum = k := by
          have : j + st.sum + 1 = (k : ℕ∞) + 1 := by
            rw [add_right_comm, hk]
            push_cast
            rfl
          exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) this
        obtain ⟨L, hl, hL⟩ := ih _ _ _ _ ((rest_d_succ _ _ _ _ _).1 h) k hk'
        refine ⟨.nil :: L, by simpa using hl, ?_⟩
        change 1 :: rowTwo z = _
        rw [hL]
        rfl

/-- The reserves seen from outside, where nothing older is pending. -/
def Outside (m : ℕ∞) (st : List ℕ∞) (M : ℕ∞) (L : List ℕ∞) : Prop :=
  (st = [] ∧ M = ⊤ ∧ L = []) ∨ ∃ l k, st = l ++ [k] ∧ M = m ∧ L = l ++ [⊤]

theorem rest_fits (z : List (Fin 4)) : ∀ (p : Fin 4) x m st, Rest True p x m st z → ∀ M L, Outside m st M L →
    Survival.Fits p M L z := by
  induction z with
  | nil => intro p x m st _ M L _; trivial
  | cons e z ih =>
    intro p x m st h M L o
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · obtain ⟨hp, _, h⟩ := (rest_a _ _ _ _ _).1 h
      simp only [Survival.Fits, ite_true]
      refine ⟨hp, ih _ _ _ _ h _ _ (.inr ?_)⟩
      rcases o with ⟨rfl, rfl, rfl⟩ | ⟨l, k, rfl, rfl, rfl⟩
      · exact ⟨[], m, rfl, rfl, rfl⟩
      · exact ⟨M :: l, k, rfl, rfl, rfl⟩
    · simp only [Survival.Fits, one_ne_zero, ite_false, ite_true]
      cases st with
      | nil =>
        obtain ⟨hp, hp', _, h⟩ := (rest_b_nil _ _ _ _).1 h
        rcases o with ⟨_, rfl, rfl⟩ | ⟨l, k, hl, _⟩
        · exact ⟨hp, hp', ih _ _ _ _ h _ _ (.inl ⟨rfl, rfl, rfl⟩)⟩
        · simp at hl
      | cons n st =>
        obtain ⟨hp, hp', _, h⟩ := (rest_b_cons _ _ _ _ _ _).1 h
        rcases o with ⟨hl, _⟩ | ⟨l, k, hl, rfl, rfl⟩
        · simp at hl
        · cases l with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact ⟨hp, hp', ih _ _ _ _ h _ _ (.inl ⟨rfl, by simp, rfl⟩)⟩
          | cons a l =>
            simp only [List.cons_append, List.cons.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            exact ⟨hp, hp', ih _ _ _ _ h _ _ (.inr ⟨l, k, rfl, rfl, rfl⟩)⟩
    · simp only [Survival.Fits, Fin.reduceEq, ite_false, ite_true]
      refine ih _ _ _ _ ((rest_c _ _ _ _ _).1 h) _ _ ?_
      rcases o with ⟨rfl, rfl, rfl⟩ | ⟨l, k, rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, by simp, rfl⟩
      · exact .inr ⟨l, k, rfl, rfl, rfl⟩
    · simp only [Survival.Fits, Fin.reduceEq, ite_false]
      rcases Survival.enat_cases m with rfl | ⟨j, rfl⟩
      · obtain ⟨_, _, rfl, rfl⟩ := (rest_d_zero _ _ _ _).1 h
        rcases o with ⟨_, rfl, rfl⟩ | ⟨l, k, hl, _⟩
        · exact ⟨by simp, trivial⟩
        · simp at hl
      · have h := (rest_d_succ _ _ _ _ _).1 h
        rcases o with ⟨rfl, rfl, rfl⟩ | ⟨l, k, rfl, rfl, rfl⟩
        · exact ⟨by simp, ih _ _ _ _ h _ _ (.inl ⟨rfl, by simp, rfl⟩)⟩
        · rw [Survival.enat_pred]
          exact ⟨by simp, ih _ _ _ _ h _ _ (.inr ⟨l, k, rfl, rfl, rfl⟩)⟩

theorem rest_row (z : List (Fin 4)) : ∀ (p : Fin 4) x m st, Rest True p x m st z →
    rowOne z = x ∧ z.getLast? = some 3 := by
  induction z with
  | nil => intro p x m st h; exact absurd trivial h.1
  | cons e z ih =>
    have tail : ∀ {x : List (Fin 2)} {a : Fin 2}, x.head? = some a → a :: x.tail = x := by
      intro x a h
      cases x with
      | nil => simp at h
      | cons b x => obtain rfl : b = a := by simpa using h
                    rfl
    have ends : z.getLast? = some 3 → (e :: z).getLast? = some 3 := fun h => by simp [List.getLast?_cons, h]
    intro p x m st h
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · obtain ⟨_, hx, h⟩ := (rest_a _ _ _ _ _).1 h
      obtain ⟨h1, h2⟩ := ih _ _ _ _ h
      exact ⟨by rw [← tail hx, ← h1]; rfl, ends h2⟩
    · cases st with
      | nil =>
        obtain ⟨_, _, hx, h⟩ := (rest_b_nil _ _ _ _).1 h
        obtain ⟨h1, h2⟩ := ih _ _ _ _ h
        exact ⟨by rw [← tail hx, ← h1]; rfl, ends h2⟩
      | cons n st =>
        obtain ⟨_, _, hx, h⟩ := (rest_b_cons _ _ _ _ _ _).1 h
        obtain ⟨h1, h2⟩ := ih _ _ _ _ h
        exact ⟨by rw [← tail hx, ← h1]; rfl, ends h2⟩
    · obtain ⟨h1, h2⟩ := ih _ _ _ _ ((rest_c _ _ _ _ _).1 h)
      exact ⟨h1, ends h2⟩
    · rcases Survival.enat_cases m with rfl | ⟨j, rfl⟩
      · obtain ⟨_, rfl, _, rfl⟩ := (rest_d_zero _ _ _ _).1 h
        exact ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := ih _ _ _ _ ((rest_d_succ _ _ _ _ _).1 h)
        exact ⟨h1, ends h2⟩

/-- A word that never falls below its start, followed by the letter d at which it does. -/
theorem rest_of_fits (z : List (Fin 4)) : ∀ (p : Fin 4) x m l, Survival.Fits p m (l ++ [⊤]) z → rowOne z = x →
    (∀ v, v <+: x → v.count 1 ≤ v.count 0 + l.length) → x.count 1 = x.count 0 + l.length →
    m + l.sum + z.count 2 = z.count 3 → Rest True p x m l (z ++ [3]) := by
  induction z with
  | nil =>
    intro p x m l _ hx _ hc hs
    obtain rfl : x = [] := by simpa [rowOne] using hx.symm
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using hc.symm)
    obtain rfl : m = 0 := by simpa using hs
    exact (rest_d_zero _ _ _ _).2 ⟨trivial, rfl, rfl, rfl⟩
  | cons e z ih =>
    intro p x m l hf hx hv hc hs
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · simp only [Survival.Fits, ite_true] at hf
      obtain rfl : x = 0 :: rowOne z := hx.symm
      refine (rest_a _ _ _ _ _).2 ⟨hf.1, rfl, ih 0 _ 0 (m :: l) hf.2 rfl (fun v hw => ?_) ?_ ?_⟩
      · have := hv (0 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hw⟩))
        simp at this ⊢
        omega
      · simp at hc ⊢
        omega
      · simpa using hs
    · obtain rfl : x = 1 :: rowOne z := hx.symm
      cases l with
      | nil =>
        have := hv [1] (List.prefix_cons_iff.2 (.inr ⟨[], rfl, List.nil_prefix⟩))
        simp at this
      | cons n l =>
        simp only [Survival.Fits, one_ne_zero, ite_false, ite_true, List.cons_append] at hf
        refine (rest_b_cons _ _ _ _ _ _).2 ⟨hf.1, hf.2.1, rfl, ih 1 _ (m + n) l hf.2.2 rfl (fun v hw => ?_) ?_ ?_⟩
        · have := hv (1 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hw⟩))
          simp at this ⊢
          omega
        · simp at hc ⊢
          omega
        · simpa [add_assoc] using hs
    · simp only [Survival.Fits, Fin.reduceEq, ite_false, ite_true] at hf
      refine (rest_c _ _ _ _ _).2 (ih 2 x (m + 1) l hf hx hv hc ?_)
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero] at hs
      push_cast at hs
      rw [← hs]
      ring
    · simp only [Survival.Fits, Fin.reduceEq, ite_false] at hf
      obtain ⟨j, rfl⟩ := (Survival.enat_cases m).resolve_left hf.1
      rw [Survival.enat_pred] at hf
      refine (rest_d_succ _ _ _ _ _).2 (ih 3 x j l hf.2 hx hv hc ?_)
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero] at hs
      push_cast at hs
      refine ENat.add_left_injective_of_ne_top (n := 1) (by simp) ?_
      beta_reduce
      rw [← hs]
      ring

/-- The first descents are the words of the second kind. -/
theorem firstDescent_iff (F : Domino.Forest) (g : ℕ) (z : List (Fin 4)) :
    FirstDescent F g z ↔ Rest True 0 (enc F) 0 [] z ∧ z.count 2 = g := by
  constructor
  · rintro ⟨legal, ends, first, G, rfl, second⟩
    obtain ⟨z, rfl⟩ : ∃ u, z = u ++ [3] := by
      rcases List.eq_nil_or_concat z with rfl | ⟨u, e, rfl⟩
      · simp at ends
      · obtain rfl : e = 3 := by simpa using ends
        exact ⟨u, by simp⟩
    have r1 : rowOne z = enc F := by simpa [rowOne] using first
    have r2 : rowTwo z = enc G := by
      rw [rowTwo_append] at second
      exact List.append_cancel_right (show rowTwo z ++ [1] = _ from second)
    have c2 := (count_rowTwo z).1
    have c3 := (count_rowTwo z).2
    rw [r2, Survival.count_enc] at c2
    rw [r2, balanced_enc, Survival.count_enc] at c3
    refine ⟨?_, by simp; omega⟩
    have open_legal : Legal (0 :: z) := by
      intro w hw bad
      rcases List.infix_cons_iff.1 hw with hw | hw
      · cases w with
        | nil => rcases bad with h | h | h | ⟨h, _⟩ <;> simp at h
        | cons a t =>
          rcases List.prefix_cons_iff.1 hw with h | ⟨t', h, ht⟩
          · simp at h
          · simp only [List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases bad with h | h | h | ⟨_, _, hc⟩
            · simp at h
            · simp at h
            · simp at h
            · obtain ⟨r, hr⟩ := ht
              have pre : rowTwo t <+: enc G := by
                rw [← r2, ← hr, rowTwo_append]
                exact List.prefix_append _ _
              have := prefix_enc G _ pre
              rw [(count_rowTwo t).1, (count_rowTwo t).2] at this
              simp at hc
              omega
      · exact Legal.part legal (List.infix_append' [] z [3]) w hw bad
    exact rest_of_fits z 0 _ 0 [] ((legal_open_iff z).1 open_legal) r1 (by simpa using prefix_enc F)
      (by simpa using balanced_enc F) (by simp; omega)
  · rintro ⟨h, hg⟩
    obtain ⟨r1, ends⟩ := rest_row z _ _ _ _ h
    obtain ⟨L, hl, hL⟩ := rest_tower z _ _ _ _ h 0 (by simp)
    obtain ⟨G, rfl⟩ := List.length_eq_one_iff.1 hl
    have fits := rest_fits z _ _ _ _ h ⊤ [] (.inl ⟨rfl, rfl, rfl⟩)
    have legal : Legal z := by
      refine legal_of_fits ?_
      cases z with
      | nil => trivial
      | cons e z =>
        unfold Survival.Fits at fits ⊢
        simpa using fits
    have second : rowTwo z = enc G ++ [1] := hL
    refine ⟨legal, ends, r1, G, ?_, second⟩
    rw [← Survival.count_enc, ← hg, ← (count_rowTwo z).1, second]
    simp

/-- Those that do not begin with a. -/
theorem rest_two_iff (F : Domino.Forest) (z : List (Fin 4)) :
    Rest True 2 (enc F) 0 [] z ↔ Rest True 0 (enc F) 0 [] z ∧ z.head? ≠ some 0 := by
  cases z with
  | nil => simp [Rest]
  | cons e z =>
    have no : (enc F).head? ≠ some 1 := by cases F <;> simp [enc]
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · simp [rest_a]
    · simp [rest_b_nil, no]
    · simp [rest_c]
    · rw [show (0 : ℕ∞) = 0 from rfl, rest_d_zero, rest_d_zero]
      simp

theorem length_counts (z : List (Fin 4)) : z.length = z.count 0 + z.count 1 + z.count 2 + z.count 3 := by
  induction z with
  | nil => rfl
  | cons e z ih => rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem FirstDescent.counts {F : Domino.Forest} {g : ℕ} {z : List (Fin 4)} (h : FirstDescent F g z) :
    z.count 0 = size F ∧ z.count 1 = size F ∧ z.count 2 = g ∧ z.count 3 = g + 1 := by
  obtain ⟨_, _, first, G, rfl, second⟩ := h
  have b := balanced_enc G
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (count_rowOne z).1, first, Survival.count_enc]
  · rw [← (count_rowOne z).2, first, balanced_enc, Survival.count_enc]
  · rw [← (count_rowTwo z).1, second, ← Survival.count_enc]
    simp
  · rw [← (count_rowTwo z).2, second, ← Survival.count_enc]
    simp [b]

/-- The finite set ℱ_g(F). Its words have the length 2|F| + 2g + 1. -/
def descents (F : Domino.Forest) (g : ℕ) : Finset (List (Fin 4)) :=
  ((univ : Finset (Fin (2 * size F + 2 * g + 1) → Fin 4)).image List.ofFn).filter (FirstDescent F g)

theorem mem_descents {F : Domino.Forest} {g : ℕ} {z : List (Fin 4)} : z ∈ descents F g ↔ FirstDescent F g z := by
  rw [descents, mem_filter, mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hl : z.length = 2 * size F + 2 * g + 1 := by
    obtain ⟨h0, h1, h2, h3⟩ := h.counts
    rw [length_counts, h0, h1, h2, h3]
    ring
  refine ⟨fun j => z.get (j.cast hl.symm), mem_univ _, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun n h1 h2 => ?_
  rw [List.getElem_ofFn]
  rfl

/-! ## Power series -/

/-- A power series that is zero for all t between 0 and 1 has the coefficients 0. -/
theorem coeff_zero {d : ℕ → ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun g => d g * t ^ g) 0) : ∀ n, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have shifted : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun j => d (j + n) * t ^ j) 0 := by
      intro t t0 t1
      have h1 := (hasSum_nat_add_iff' (f := fun g => d g * t ^ g) n).2 (h t t0 t1)
      rw [sum_eq_zero fun g hg => by rw [ih g (mem_range.1 hg), zero_mul], sub_zero] at h1
      have h2 := h1.mul_right (t ^ n)⁻¹
      rw [zero_mul] at h2
      refine h2.congr_fun fun j => ?_
      rw [pow_add]
      field_simp
    have first : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun j => d (j + 1 + n) * t ^ (j + 1)) (-d n) := by
      intro t t0 t1
      have h1 := (hasSum_nat_add_iff' (f := fun g => d (g + n) * t ^ g) 1).2 (shifted t t0 t1)
      simpa using h1
    have half := (first (1 / 2) (by norm_num) (by norm_num)).summable.abs
    set M := ∑' j, |d (j + 1 + n) * (1 / 2) ^ (j + 1)| with hM
    have M0 : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
    have small : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → |d n| ≤ 2 * t * M := by
      intro t t0 t1
      have h1 := first t t0 (by linarith)
      rw [← abs_neg, ← h1.tsum_eq, ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (half.hasSum.mul_left (2 * t)) fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos t0 _),
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)]
      have : t ^ (j + 1) ≤ 2 * t * (1 / 2) ^ (j + 1) := by
        rw [pow_succ, pow_succ]
        have := pow_le_pow_left₀ t0.le t1 j
        nlinarith
      calc |d (j + 1 + n)| * t ^ (j + 1) ≤ |d (j + 1 + n)| * (2 * t * (1 / 2) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    by_contra hd
    have pos : 0 < |d n| := abs_pos.2 hd
    have t0 : 0 < min (1 / 2) (|d n| / (4 * (M + 1))) := lt_min (by norm_num) (by positivity)
    have := small _ t0 (min_le_left _ _)
    have le : min (1 / 2) (|d n| / (4 * (M + 1))) * (4 * (M + 1)) ≤ |d n| := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith

variable (R : Reader)

/-- The reader with another probability t of a further token. -/
def withToken (t : ℝ) (t0 : 0 < t) (t1 : t < 1) : Reader := { R with s := t, s_pos := t0, s_lt := t1 }

/-- The product of the factors q and 1 - q in a weight. -/
def choices : Mask → List (Fin 4) → ℝ
  | _, [] => 1
  | i, e :: z =>
    if e = 0 then choices i z else if e = 1 then choices i z
    else if e = 2 then R.q i * choices (up i) z else (1 - R.q i) * choices (down i) z

theorem weight_choices (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (z : List (Fin 4)) : ∀ i,
    weight (withToken R t t0 t1) i z = (1 - t) ^ z.count 0 * t ^ z.count 3 * choices R i z := by
  induction z with
  | nil => intro i; simp [weight, choices]
  | cons e z ih =>
    intro i
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · rw [weight_a, ih]
      simp [choices, withToken, Reader.α, pow_succ]
      ring
    · rw [weight_b, ih]
      simp [choices]
    · rw [weight_c, ih]
      simp [choices, withToken]
      ring
    · rw [weight_d, ih]
      simp [choices, withToken, pow_succ]
      ring

theorem withToken_self : withToken R R.s R.s_pos R.s_lt = R := rfl

/-- The numbers D and H contain the probability of a token as the words do. -/
theorem descents_scale (t : ℝ) (t0 : 0 < t) (t1 : t < 1) (g : ℕ) :
    (∀ F i, D (withToken R t t0 t1) g F i * (R.α ^ size F * R.s ^ (g + 1)) =
      D R g F i * ((1 - t) ^ size F * t ^ (g + 1))) ∧
    ∀ F i, H (withToken R t t0 t1) g F i * (R.α ^ size F * R.s ^ (g + 1)) =
      H R g F i * ((1 - t) ^ size F * t ^ (g + 1)) := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have first : ∀ F i, D (withToken R t t0 t1) g F i * (R.α ^ size F * R.s ^ (g + 1)) =
        D R g F i * ((1 - t) ^ size F * t ^ (g + 1)) := by
      intro F i
      cases g with
      | zero =>
        cases F with
        | nil =>
          rw [D_zero_nil, D_zero_nil]
          simp only [withToken, size]
          ring
        | node c f => rw [D_zero_node, D_zero_node, zero_mul, zero_mul]
      | succ g =>
        rw [D_succ, D_succ, mul_assoc, mul_assoc, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
        change R.q i * _ = R.q i * _
        congr 2
        refine List.map_congr_left fun p hp => ?_
        have hs : size F = size p.1 + size p.2 := by
          rw [← Survival.size_join]
          congr 1
          clear ih
          induction F generalizing p with
          | nil => rw [cuts, List.mem_singleton] at hp; rw [hp]; rfl
          | node c f _ ihf =>
            rw [cuts, List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | ⟨r, hr, rfl⟩
            · rfl
            · rw [ihf r hr]; rfl
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun a ha => ?_
        have ha' : a ≤ g := Nat.lt_succ_iff.1 (mem_range.1 ha)
        have e1 := (ih a (by omega)).1 p.1 (up i)
        have e2 := (ih (g - a) (by omega)).2 p.2 (fall a (up i))
        have hg : g + 1 + 1 = (a + 1) + (g - a + 1) := by omega
        rw [hs, hg]
        simp only [pow_add _ (size p.1), pow_add _ (a + 1)]
        linear_combination (H (withToken R t t0 t1) (g - a) p.2 (fall a (up i)) *
          (R.α ^ size p.2 * R.s ^ (g - a + 1))) * e1 +
          (D R a p.1 (up i) * ((1 - t) ^ size p.1 * t ^ (a + 1))) * e2
    refine ⟨first, fun F i => ?_⟩
    induction F using join_induction with
    | nil => rw [H_nil, H_nil]; exact first _ i
    | node c f ihF =>
      rw [H_node, H_node, add_mul, add_mul, first]
      congr 1
      have hs : size (.node c f) = size (c.join f) + 1 := by rw [Survival.size_join]; simp [size]
      rw [hs, pow_succ, pow_succ]
      change (1 - t) * _ * _ = _
      linear_combination ((1 - t) * R.α) * ihF

/-- If the sum over all g is a sum over words for every reader, then each number is the sum over its words. -/
theorem grade (n : ℕ) (P : List (Fin 4) → Prop) (S : ℕ → Finset (List (Fin 4)))
    (hP : ∀ z, P z → z.count 0 = n ∧ z.count 3 = z.count 2 + 1) (hS : ∀ g z, z ∈ S g ↔ P z ∧ z.count 2 = g) (i : Mask)
    (X : Reader → ℕ → ℝ)
    (scale : ∀ t t0 t1 g, X (withToken R t t0 t1) g * (R.α ^ n * R.s ^ (g + 1)) =
      X R g * ((1 - t) ^ n * t ^ (g + 1)))
    (total : ∀ R' : Reader, ∃ V, HasSum (X R') V ∧ HasSum (fun z => if P z then weight R' i z else 0) V) (g : ℕ) :
    X R g = ∑ z ∈ S g, weight R i z := by
  have a0 : ∀ g, 0 < R.α ^ n * R.s ^ (g + 1) := fun g =>
    mul_pos (pow_pos (Survival.α_pos R) _) (pow_pos R.s_pos _)
  let b (g : ℕ) : ℝ := ∑ z ∈ S g, choices R i z
  let c (g : ℕ) : ℝ := X R g / (R.α ^ n * R.s ^ (g + 1))
  have words : ∀ t t0 t1 g, ∑ z ∈ S g, weight (withToken R t t0 t1) i z = b g * ((1 - t) ^ n * t ^ (g + 1)) := by
    intro t t0 t1 g
    rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz, hg⟩ := (hS g z).1 hz
    obtain ⟨h0, h3⟩ := hP z hz
    rw [weight_choices, h0, h3, hg]
    ring
  have key : ∀ g, c g - b g = 0 := by
    refine coeff_zero fun t t0 t1 => ?_
    obtain ⟨V, h1, h2⟩ := total (withToken R t t0 t1)
    have h3 : HasSum (fun g => b g * ((1 - t) ^ n * t ^ (g + 1))) V := by
      refine (h2.tsum_fiberwise fun z => z.count 2).congr_fun fun g => ?_
      rw [← words t t0 t1 g, tsum_subtype ((fun z : List (Fin 4) => z.count 2) ⁻¹' {g})
        fun z => if P z then weight (withToken R t t0 t1) i z else 0]
      rw [tsum_eq_sum (s := S g) fun z hz => ?_]
      · refine sum_congr rfl fun z hz => ?_
        obtain ⟨hz, hg⟩ := (hS g z).1 hz
        rw [Set.indicator_of_mem (show z ∈ _ from hg), ite_eq_left hz]
      · by_cases hg : z.count 2 = g
        · rw [Set.indicator_of_mem (show z ∈ _ from hg), ite_eq_right fun h => hz ((hS g z).2 ⟨h, hg⟩)]
        · exact Set.indicator_of_notMem (show z ∉ _ from hg) _
    have h4 : HasSum (fun g => c g * ((1 - t) ^ n * t ^ (g + 1))) V := h1.congr_fun fun g => by
      rw [div_mul_eq_mul_div, div_eq_iff (a0 g).ne']
      exact (scale t t0 t1 g).symm
    have h5 := (h4.sub h3).mul_right ((1 - t) ^ n * t)⁻¹
    rw [sub_self, zero_mul] at h5
    refine h5.congr_fun fun g => ?_
    have : 0 < 1 - t := sub_pos.2 t1
    rw [pow_succ]
    field_simp
  have e := words R.s R.s_pos R.s_lt g
  rw [withToken_self] at e
  rw [e, ← sub_eq_zero.1 (key g)]
  exact (div_mul_cancel₀ _ (a0 g).ne').symm

/-! ## The sums over all g -/

theorem endValue_falls (R : Reader) (f : Mask → ℝ) : (fun n => endValue True R f n []) = Survival.fallVal R f := by
  funext n j
  simp [endValue]

theorem total_descents (R : Reader) (F : Domino.Forest) (i : Mask) :
    ∃ V, HasSum (fun g => H R g F i) V ∧
      HasSum (fun z => if Rest True 0 (enc F) 0 [] z then weight R i z else 0) V := by
  refine ⟨Survival.descVal R F (fun _ => 1) 0 i, ?_, ?_⟩
  · have := (summable_H R F i).hasSum
    have e := ((Survival.descentEqs R).first_descent F (fun _ => 1) i).1
    simp only [Survival.total, mul_one] at e
    rwa [e] at this
  · have h := hasSum_rest True R (fun _ => 1) 0 (by decide) (by decide) (enc F) 0 [] i
    rw [run_forest, endValue_falls] at h
    simp only [term, mul_one] at h
    exact h

theorem total_firsts (R : Reader) (F : Domino.Forest) (i : Mask) :
    ∃ V, HasSum (fun g => D R g F i) V ∧
      HasSum (fun z => if Rest True 2 (enc F) 0 [] z then weight R i z else 0) V := by
  refine ⟨Survival.midVal R F (fun _ => 1) 0 i, ?_, ?_⟩
  · have := (summable_D R F i).hasSum
    have e := ((Survival.descentEqs R).first_descent F (fun _ => 1) i).2
    simp only [Survival.total, mul_one] at e
    rwa [e] at this
  · have value : restSum True R (fun _ => 1) 2 (enc F) 0 [] i = Survival.midVal R F (fun _ => 1) 0 i := by
      cases F with
      | nil =>
        change restSum True R (fun _ => 1) 2 [] 0 [] i = _
        rw [restSum_end True R _ 2 (.inl trivial)]
        simp [endValue, Survival.midVal]
      | node c f =>
        change restSum True R (fun _ => 1) 2 (0 :: (enc c ++ 1 :: enc f)) 0 [] i = _
        rw [restSum_token, Survival.midVal]
        congr 2
        funext m j
        rw [restSum_eq_run True R _ _ 0 (by decide) (by decide),
          Survival.run_enc_aux R c (1 :: enc f) enc rfl (fun _ _ => rfl)]
        congr 1
        funext n j
        rw [Survival.run_close]
        change Survival.run R (enc f) _ (n + m) [] j = _
        rw [run_forest, endValue_falls, add_comm]
        rfl
    have s := (restSum_bound True R (f := fun _ => 1) (C := 1) (by simp) 2 (enc F) 0 [] i).1.hasSum
    have e : (∑' z, if Rest True 2 (enc F) 0 [] z then term R (fun _ => 1) i z else 0) =
        Survival.midVal R F (fun _ => 1) 0 i := value
    rw [e] at s
    simpa [term] using s

/-! ## The lemma -/

/-- **Lemma (First descents), part (i).** The number H_g(F,i) is the sum of W_i(z) over all z in ℱ_g(F), and D_g(F,i)
is the part of this sum that belongs to the words that do not begin with a. The set ℱ_g(F) is finite. -/
theorem lemma_descents_i (g : ℕ) (F : Domino.Forest) :
    ∃ S : Finset (List (Fin 4)), (∀ z, z ∈ S ↔ FirstDescent F g z) ∧
      ∀ i, H R g F i = ∑ z ∈ S, weight R i z ∧ D R g F i = ∑ z ∈ S with z.head? ≠ some 0, weight R i z := by
  refine ⟨descents F g, fun z => mem_descents, fun i => ⟨?_, ?_⟩⟩
  · refine grade R (size F) (Rest True 0 (enc F) 0 []) (descents F) (fun z hz => ?_) (fun g z => ?_) i
      (fun R g => H R g F i) (fun t t0 t1 g => (descents_scale R t t0 t1 g).2 F i) (fun R' => total_descents R' F i) g
    · have := ((firstDescent_iff F _ z).2 ⟨hz, rfl⟩).counts
      exact ⟨this.1, this.2.2.2⟩
    · rw [mem_descents, firstDescent_iff]
  · refine grade R (size F) (Rest True 2 (enc F) 0 []) (fun g => (descents F g).filter fun z => z.head? ≠ some 0)
      (fun z hz => ?_) (fun g z => ?_) i
      (fun R g => D R g F i) (fun t t0 t1 g => (descents_scale R t t0 t1 g).1 F i) (fun R' => total_firsts R' F i) g
    · have := ((firstDescent_iff F _ z).2 ⟨((rest_two_iff F z).1 hz).1, rfl⟩).counts
      exact ⟨this.1, this.2.2.2⟩
    · rw [mem_filter, mem_descents, firstDescent_iff, rest_two_iff]
      tauto

theorem sum_cuts_tsum {X : ℕ → Domino.Forest → ℝ} (hX : ∀ F, Summable fun g => X g F) {C : ℝ} (F : Domino.Forest)
    (h : ∀ n, ((cuts F).map fun p => ∑ g ∈ range n, X g p.1).sum ≤ C) :
    ((cuts F).map fun p => ∑' g, X g p.1).sum ≤ C := by
  have lim : Filter.Tendsto (fun n => ((cuts F).map fun p => ∑ g ∈ range n, X g p.1).sum) Filter.atTop
      (nhds ((cuts F).map fun p => ∑' g, X g p.1).sum) := by
    generalize cuts F = l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((hX p.1).hasSum.tendsto_sum_nat).add ih
  exact le_of_tendsto' lim h

/-- **Lemma (First descents), part (ii).** For every forest F and every state i the sum of H_g(I,i) over all cuts
F = IJ and all g is at most 1. The series converge. The same sum of the numbers D_g(I,i) is at most s. -/
theorem lemma_descents_ii (F : Domino.Forest) (i : Mask) :
    (∀ I, Summable fun g => H R g I i) ∧ ((cuts F).map fun p => ∑' g, H R g p.1 i).sum ≤ 1 ∧
    (∀ I, Summable fun g => D R g I i) ∧ ((cuts F).map fun p => ∑' g, D R g p.1 i).sum ≤ R.s :=
  ⟨fun I => summable_H R I i, sum_cuts_tsum (fun I => summable_H R I i) F fun n => (prefix_masses R n).2 F i,
    fun I => summable_D R I i, sum_cuts_tsum (fun I => summable_D R I i) F fun n => (prefix_masses R n).1 F i⟩

/-- Formula `eq:descents`, the definition of D_g and H_g by recursion. The sum runs over the cuts F = IJ. -/
theorem eq_descents (F A B : Domino.Forest) (i : Mask) (g : ℕ) :
    D R 0 .nil i = R.s * (1 - R.q i) ∧ (F ≠ .nil → D R 0 F i = 0) ∧
    D R (g + 1) F i = R.q i * ((cuts F).map fun p =>
      ∑ k ∈ range (g + 1), D R k p.1 (up i) * H R (g - k) p.2 (fall k (up i))).sum ∧
    H R g .nil i = D R g .nil i ∧
    H R g (.node A B) i = R.α * H R g (A.join B) i + D R g (.node A B) i :=
  ⟨D_zero_nil R i, fun h => D_zero_of_ne R h i, D_succ R g F i, H_nil R g i, H_node R g A B i⟩

end PaperUpper

/-- info: 'PaperUpper.lemma_descents_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_descents_i

/-- info: 'PaperUpper.lemma_descents_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_descents_ii

/-- info: 'PaperUpper.eq_descents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_descents
