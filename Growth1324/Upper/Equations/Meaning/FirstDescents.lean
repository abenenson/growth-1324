module

public import Growth1324.Upper.Equations.Meaning.Climb
public import Growth1324.Upper.Equations.Meaning.Slots

@[expose] public section

/-! # What the tests of the first descents say

`descentOK` tests the columns of the two states with the same state after an opening. `C_equations` and `c_equations`
read these tests as equations for every forest with at most eight vertices. The sums over the cuts stay below `2^124`,
so that no field overflows and no rounding loses a digit. For the end state 0 this uses `c_site`: at a site the values
fall by a factor 2/3 with each vertex. -/

open Finset

namespace Growth1324.Upper

/-! ## States -/

theorem fallen_eq (i : Mask) (g : ℕ) : Table.fallen i.val g = (fall g i).val := by
  change ((down i).val <<< g) % 512 = 2 ^ g * (down i).val % 512
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem opened_eq (i : Mask) : Table.opened i.val = (up i).val := rfl

theorem closed_eq (i : Mask) : Table.closed i.val = (down i).val := rfl

theorem fallen_beq (i : Mask) (g : ℕ) : Nat.beq (Table.fallen i.val g) 0 = decide (fall g i = 0) := by
  rw [fallen_eq, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  exact Fin.val_eq_zero_iff

/-- A state after a descent is a site. -/
theorem site_fall (g : ℕ) (i : Mask) : Site (fall g i) := by
  have h : ∀ i : Mask, 2 ∣ (down i).val := by decide +kernel
  change 2 ^ g * (down i).val % 512 % 2 = 0
  have := (h i).mul_left (2 ^ g)
  omega

/-- No end state is left out: a descent that starts one opening later and has at most g vertices ends in another state
than 0, if this holds for the descent with g + 1 vertices. -/
theorem fall_up_ne {g : ℕ} {i : Mask} (h : fall (g + 1) i ≠ 0) : ∀ a ≤ g, fall a (up i) ≠ 0 := by
  intro a ha zero
  have step : ∀ (i : Mask) (a : Fin 8), fall a (up i) = 0 → fall (a + 1) i = 0 := by decide +kernel
  have small := lt_of_fall h
  have e : 2 ^ (a + 1) * (down i).val % 512 = 0 := congrArg Fin.val (step i ⟨a, by omega⟩ zero)
  refine h (Fin.ext ?_)
  change 2 ^ (g + 1) * (down i).val % 512 = 0
  rw [show g + 1 = g - a + (a + 1) by omega, pow_add, Nat.mul_assoc]
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e).mul_left _)

/-! ## The lists of terms -/

theorem startColumns_eq (L : Table.Layout) (C : ℕ → ℕ → ℕ) (k : Mask) (l : List ℕ) :
    Table.startColumns L C k.val l = (l.filter fun g => fall g k ≠ 0).map fun g =>
      (g, (fall g k).val, C k.val g, Table.spread L (C k.val g)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [Table.startColumns, fallen_beq, ih, fallen_eq]
    by_cases h : fall g k = 0
    · rw [decide_eq_true h, Bool.cond_true, List.filter_cons_of_neg (by simpa using h)]
    · rw [decide_eq_false h, Bool.cond_false, List.filter_cons_of_pos (by simpa using h), List.map_cons]

theorem termsBelow_eq (H : ℕ → ℕ → ℕ) (g : ℕ) {l : List ℕ} (sorted : l.Pairwise (· < ·)) (T : ℕ → ℕ × ℕ × ℕ) :
    Table.termsBelow H g (l.map fun a => (a, T a)) =
      (l.filter fun a => a < g).map fun a => ((T a).2.1, (T a).2.2, H (T a).1 (g - 1 - a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨least, sorted⟩ := List.pairwise_cons.1 sorted
    have b : Nat.blt a g = decide (a < g) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
    rw [List.map_cons, Table.termsBelow, b, ih sorted]
    by_cases h : a < g
    · rw [decide_eq_true h, Bool.cond_true, List.filter_cons_of_pos (by simpa using h), List.map_cons]
      rfl
    · rw [decide_eq_false h, Bool.cond_false, List.filter_eq_nil_iff.2]
      · rfl
      · intro c hc
        obtain rfl | hc := List.mem_cons.1 hc
        · simpa using h
        · have := least c hc
          simp only [decide_eq_true_eq]
          omega

theorem termsZero_eq (h : ℕ → ℕ) (l : List ℕ) (T : ℕ → ℕ × ℕ × ℕ) :
    Table.termsZero h (l.map fun a => (a, T a)) = l.map fun a => ((T a).2.1, (T a).2.2, h (T a).1) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Table.termsZero, ih, List.map_cons]

theorem list_sum_range (n : ℕ) (e : ℕ → ℕ) : ((List.range n).map e).sum = ∑ j ∈ range n, e j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The numbers of second-row vertices whose descents end in another state than 0. -/
def reach (k : Mask) : List ℕ := (List.range 8).filter fun g => fall g k ≠ 0

theorem mem_reach {k : Mask} {g : ℕ} : g ∈ reach k ↔ g < 8 ∧ fall g k ≠ 0 := by simp [reach]

theorem reach_sorted (k : Mask) : (reach k).Pairwise (· < ·) := List.pairwise_lt_range.filter _

theorem reach_length (k : Mask) : (reach k).length ≤ 8 := (List.length_filter_le _ _).trans (by simp)

theorem sum_reach (k : Mask) (e : ℕ → ℕ) :
    ((reach k).map e).sum = ∑ g ∈ range 8, if fall g k = 0 then 0 else e g := by
  rw [reach, sum_filter_map, list_sum_range]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : fall g k = 0 <;> simp [h]

theorem sum_below {k : Mask} {g : ℕ} (hg : g < 8) (away : ∀ a ≤ g, fall a k ≠ 0) (e : ℕ → ℕ) :
    (((reach k).filter fun a => a < g + 1).map e).sum = ∑ a ∈ range (g + 1), e a := by
  have sub : (range 8).filter (fun a => a < g + 1) = range (g + 1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [sum_filter_map, sum_reach, ← sub, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a < g + 1
  · rw [ite_eq_right (away a (by omega)), ite_eq_left h]
  · rw [ite_eq_right h, ite_self]

/-! ## Bounds -/

theorem sum_cuts_le {f : Domino.Forest × Domino.Forest → ℕ} {F : Domino.Forest} {b d : ℕ}
    (left : f (F, .nil) ≤ b + d) (other : ∀ p ∈ cuts F, p.2 ≠ .nil → f p ≤ b) :
    ((cuts F).map f).sum ≤ (trees F + 1) * b + d := by
  have r0 : rear 0 F = .nil := trees_eq_zero.1 (by rw [trees_rear, Nat.zero_min])
  have f0 : front 0 F = F := by
    have h := join_front_rear 0 F
    rwa [r0, Domino.Forest.join_nil] at h
  rw [sum_cuts, sum_range_succ', f0, r0]
  have := sum_le_card_nsmul (range (trees F)) (fun j => f (front (j + 1) F, rear (j + 1) F)) b fun j hj => by
    refine other _ (mem_cuts.2 (join_front_rear _ F)) fun e => ?_
    have := trees_rear (j + 1) F
    rw [show rear (j + 1) F = .nil from e] at this
    have := mem_range.1 hj
    simp only [trees] at *
    omega
  rw [card_range, smul_eq_mul] at this
  rw [Nat.succ_mul]
  omega

theorem size_of_mem_cuts {F : Domino.Forest} {p : Domino.Forest × Domino.Forest} (h : p ∈ cuts F) :
    size p.1 + size p.2 = size F := by rw [← mem_cuts.1 h, size_join]

/-! ## The setting -/

/-- The data of the program, and the values forest by forest. -/
structure DescentSetting (T : Table.DescentData) (C : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (N : Entries) (K : Columns) : Prop where
  mask : T.mask = Table.repeated (first 9 0) (2 ^ 64 - 1)
  layout : LayoutSpec T.layout 12 9
  levels : ∀ t < 8, levelOK T.layout 12 9 t = true
  ups : upsOK 12 9 1 T.ups = true
  ups_length : T.ups.length = 8
  s : T.s = N.s
  α : T.alpha = N.α
  q : ∀ i : Mask, T.q i.val = N.q i
  C : ∀ i : Mask, ∀ g < 8, C i.val g = long 9 fun F => K.C g F i
  c : ∀ i : Mask, c i.val = long 9 fun F => K.c F i
  C_le : ∀ g < 8, ∀ F i, size F < 9 → K.C g F i ≤ 2 ^ 59
  c_le : ∀ F i, size F < 9 → K.c F i ≤ 2 ^ 59
  c_site : ∀ F i, size F < 9 → Site i → K.c F i * 3 ^ size F ≤ 2 ^ 59 * 2 ^ size F

variable {T : Table.DescentData} {C : ℕ → ℕ → ℕ} {c : ℕ → ℕ} {N : Entries} {K : Columns}

theorem Entries.α_le (N : Entries) : N.α ≤ 2 ^ 26 := by have := N.α_high; omega

theorem Entries.q_le' (N : Entries) (i : Mask) : N.q i ≤ 2 ^ 26 := by have := N.q_le i; omega

theorem Entries.s_le (N : Entries) : N.s ≤ 2 ^ 26 := by have := N.split; omega

theorem Entries.close_le (N : Entries) (i : Mask) : N.close i ≤ 2 ^ 60 :=
  calc N.s * (2 ^ 26 - N.q i) * 2 ^ 8 ≤ 2 ^ 26 * 2 ^ 26 * 2 ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul N.s_le (Nat.sub_le _ _))
    _ = 2 ^ 60 := by norm_num

theorem firstClosing_eq (S : DescentSetting T C c N K) (i : Mask) : Table.firstClosing T.s (T.q i.val) = N.close i := by
  rw [S.s, S.q]
  change (N.s * (2 ^ 26 - N.q i)) <<< 8 = _
  rw [Nat.shiftLeft_eq]
  rfl

/-- At a site the values for the end state 0 are smaller for a nonempty forest. -/
theorem c_nonempty (S : DescentSetting T C c N K) {F : Domino.Forest} (hF : size F < 9) (h : F ≠ .nil) {i : Mask}
    (hi : Site i) : 3 * K.c F i ≤ 2 * 2 ^ 59 := by
  have pos : size F ≠ 0 := fun e => h (trees_eq_zero.1 (Nat.le_zero.1 (e ▸ trees_le_size F)))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have site := S.c_site F i hF hi
  have le : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
  rw [hm, Nat.succ_eq_add_one, pow_succ, pow_succ] at site
  refine Nat.le_of_mul_le_mul_right (c := 3 ^ m) ?_ (Nat.pow_pos (by norm_num))
  calc 3 * K.c F i * 3 ^ m = K.c F i * (3 ^ m * 3) := by ring
    _ ≤ 2 ^ 59 * (2 ^ m * 2) := site
    _ ≤ 2 ^ 59 * (3 ^ m * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
    _ = 2 * 2 ^ 59 * 3 ^ m := by ring

/-! ## The sums over the cuts -/

/-- The sum of `Columns.first` before the rounding. -/
def endSum (K : Columns) (g : ℕ) (k : Mask) (F : Domino.Forest) : ℕ :=
  ((cuts F).map fun p => ∑ a ∈ range (g + 1), K.C a p.1 k * K.C (g - a) p.2 (fall a k)).sum

/-- The sum of `Columns.firstZero` before the rounding. -/
def zeroSum (K : Columns) (k : Mask) (F : Domino.Forest) : ℕ :=
  ((cuts F).map fun p => nearNat (fun a => K.C a p.1 k) (K.c p.2) k + K.c p.1 k * K.c p.2 0).sum

theorem endSum_le (S : DescentSetting T C c N K) {g : ℕ} (hg : g < 7) (k : Mask) {F : Domino.Forest} (hF : size F < 9) :
    endSum K g k F ≤ 63 * 2 ^ 118 := by
  have each : ∀ p ∈ cuts F, ∑ a ∈ range (g + 1), K.C a p.1 k * K.C (g - a) p.2 (fall a k) ≤ 7 * 2 ^ 118 := fun p hp => by
    have := size_of_mem_cuts hp
    have := sum_le_card_nsmul (range (g + 1)) (fun a => K.C a p.1 k * K.C (g - a) p.2 (fall a k)) (2 ^ 59 * 2 ^ 59)
      fun a ha => by
        have := mem_range.1 ha
        exact Nat.mul_le_mul (S.C_le a (by omega) _ _ (by omega)) (S.C_le _ (by omega) _ _ (by omega))
    rw [card_range, smul_eq_mul] at this
    refine this.trans ?_
    calc (g + 1) * (2 ^ 59 * 2 ^ 59) ≤ 7 * (2 ^ 59 * 2 ^ 59) := Nat.mul_le_mul_right _ (by omega)
      _ = 7 * 2 ^ 118 := by norm_num
  have le := trees_le_size F
  have := sum_cuts_le (d := 0) (each (F, .nil) (mem_cuts.2 (Domino.Forest.join_nil F))) fun p hp _ => each p hp
  refine this.trans ?_
  calc (trees F + 1) * (7 * 2 ^ 118) + 0 ≤ 9 * (7 * 2 ^ 118) := Nat.mul_le_mul_right _ (by omega)
    _ = 63 * 2 ^ 118 := by norm_num

theorem near_le {X f : ℕ → ℕ} {x y : ℕ} (hX : ∀ g < 8, X g ≤ x) (hf : ∀ g < 8, f g ≤ y) (k : Mask) :
    (∑ g ∈ range 8, if fall g k = 0 then 0 else X g * f g) ≤ 8 * (x * y) := by
  have := sum_le_card_nsmul (range 8) (fun g => if fall g k = 0 then 0 else X g * f g) (x * y) fun g hg => by
    have := mem_range.1 hg
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul (hX g this) (hf g this)
  rwa [card_range, smul_eq_mul] at this

theorem zeroSum_le (S : DescentSetting T C c N K) (k : Mask) {F : Domino.Forest} (hF : size F < 9) :
    zeroSum K k F ≤ 57 * 2 ^ 118 := by
  have each : ∀ p ∈ cuts F, ∀ y, (∀ i, Site i → K.c p.2 i ≤ y) →
      nearNat (fun a => K.C a p.1 k) (K.c p.2) k + K.c p.1 k * K.c p.2 0 ≤ 9 * (2 ^ 59 * y) := fun p hp y hy => by
    have := size_of_mem_cuts hp
    have a := near_le (X := fun a => K.C a p.1 k) (f := fun g => K.c p.2 (fall g k)) (fun g hg => S.C_le g hg _ _ (by omega))
      (fun g _ => hy _ (site_fall g k)) k
    have b := Nat.mul_le_mul (S.c_le p.1 k (by omega)) (hy 0 rfl)
    unfold nearNat
    beta_reduce
    omega
  have le := trees_le_size F
  have := sum_cuts_le (f := fun p => nearNat (fun a => K.C a p.1 k) (K.c p.2) k + K.c p.1 k * K.c p.2 0) (F := F)
    (b := 6 * 2 ^ 118) (d := 3 * 2 ^ 118)
    ((each (F, .nil) (mem_cuts.2 (Domino.Forest.join_nil F)) (2 ^ 59) fun i _ => S.c_le _ i (by simp [size])).trans
      (by norm_num)) fun p hp h => by
        have := size_of_mem_cuts hp
        refine (each p hp (2 * 2 ^ 59 / 3) fun i hi => ?_).trans (by norm_num)
        rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_comm]
        exact c_nonempty S (by omega) h hi
  refine this.trans ?_
  calc (trees F + 1) * (6 * 2 ^ 118) + 3 * 2 ^ 118 ≤ 9 * (6 * 2 ^ 118) + 3 * 2 ^ 118 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = 57 * 2 ^ 118 := by norm_num

theorem levels_eight (S : DescentSetting T C c N K) : ∀ t < 9 - 1, levelOK T.layout 12 9 t = true := S.levels

/-- The terms for the descents with g + 1 second-row vertices. -/
theorem endTerms (S : DescentSetting T C c N K) {g : ℕ} (hg : g < 7) {k : Mask} (away : ∀ a ≤ g, fall a k ≠ 0) :
    Table.descentSum T.mask T.layout (Table.termsBelow C (g + 1) (Table.startColumns T.layout C k.val Table.eight)) =
      long 9 fun F => endSum K g k F / 2 ^ 60 := by
  let us := ((reach k).filter fun a => a < g + 1).map fun a =>
    ((fun F => K.C a F k : Domino.Forest → ℕ), (fun F => K.C (g - a) F (fall a k) : Domino.Forest → ℕ))
  have eight : Table.eight = List.range 8 := by decide
  have list : Table.termsBelow C (g + 1) (Table.startColumns T.layout C k.val Table.eight) = terms T.layout 9 us := by
    rw [startColumns_eq, eight]
    refine (termsBelow_eq C (g + 1) (reach_sorted k) fun a => ((fall a k).val, C k.val a,
      Table.spread T.layout (C k.val a))).trans ?_
    rw [terms, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨ha, _⟩ := List.mem_filter.1 ha
    have := (mem_reach.1 ha).1
    simp only [Function.comp_apply]
    rw [S.C k a this, Nat.add_sub_cancel, S.C (fall a k) (g - a) (by omega)]
  have short : Short 9 us := fun u hu F hF => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    have := (mem_reach.1 (List.mem_filter.1 ha).1).1
    exact ⟨(S.C_le a this F k hF).trans_lt (by norm_num), (S.C_le (g - a) (by omega) F _ hF).trans_lt (by norm_num)⟩
  have pair : ∀ I J, pairSum us I J = ∑ a ∈ range (g + 1), K.C a I k * K.C (g - a) J (fall a k) := fun I J => by
    rw [pairSum, List.map_map]
    exact sum_below (by omega) away fun a => K.C a I k * K.C (g - a) J (fall a k)
  have small : ∀ I J, size I < 9 → size J < 9 → pairSum us I J < 2 ^ 128 := fun I J hI hJ => by
    rw [pair]
    have := sum_le_card_nsmul (range (g + 1)) (fun a => K.C a I k * K.C (g - a) J (fall a k)) (2 ^ 59 * 2 ^ 59)
      fun a ha => by
        have := mem_range.1 ha
        exact Nat.mul_le_mul (S.C_le a (by omega) _ _ hI) (S.C_le _ (by omega) _ _ hJ)
    rw [card_range, smul_eq_mul] at this
    refine this.trans_lt ?_
    calc (g + 1) * (2 ^ 59 * 2 ^ 59) ≤ 7 * (2 ^ 59 * 2 ^ 59) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 128 := by norm_num
  have sum : Table.cutSum T.layout (terms T.layout 9 us) = long 9 (endSum K g k) := by
    rw [cutSum_eq S.layout (by norm_num) (by norm_num) (by norm_num) (levels_eight S) short small]
    simp only [pair]
    rfl
  rw [Table.descentSum, list, sum, S.mask]
  refine roundDown_exact (by norm_num) (fun F hF => (endSum_le S hg k hF).trans_lt (by norm_num)) fun F hF => ?_
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 60)]
  exact (endSum_le S hg k hF).trans_lt (by norm_num)

/-- The terms for the descents that end in the state 0. -/
theorem zeroTerms (S : DescentSetting T C c N K) (k : Mask) :
    Table.descentSum T.mask T.layout ((c k.val, Table.spread T.layout (c k.val), c 0) ::
      Table.termsZero c (Table.startColumns T.layout C k.val Table.eight)) =
      long 9 fun F => zeroSum K k F / 2 ^ 60 := by
  let us := ((fun F => K.c F k : Domino.Forest → ℕ), (fun F => K.c F 0 : Domino.Forest → ℕ)) :: (reach k).map fun a =>
    ((fun F => K.C a F k : Domino.Forest → ℕ), (fun F => K.c F (fall a k) : Domino.Forest → ℕ))
  have eight : Table.eight = List.range 8 := by decide
  have list : (c k.val, Table.spread T.layout (c k.val), c 0) ::
      Table.termsZero c (Table.startColumns T.layout C k.val Table.eight) = terms T.layout 9 us := by
    have tail : Table.termsZero c (Table.startColumns T.layout C k.val Table.eight) =
        (reach k).map fun a => (C k.val a, Table.spread T.layout (C k.val a), c (fall a k).val) := by
      rw [startColumns_eq, eight]
      exact termsZero_eq c (reach k) fun a => ((fall a k).val, C k.val a, Table.spread T.layout (C k.val a))
    have zero : c 0 = long 9 fun F => K.c F 0 := S.c 0
    rw [tail, terms, List.map_cons, List.map_map, zero, S.c k]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    simp only [Function.comp_apply]
    rw [S.C k a (mem_reach.1 ha).1, S.c]
  have short : Short 9 us := fun u hu F hF => by
    obtain rfl | hu := List.mem_cons.1 hu
    · exact ⟨(S.c_le F k hF).trans_lt (by norm_num), (S.c_le F 0 hF).trans_lt (by norm_num)⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      exact ⟨(S.C_le a (mem_reach.1 ha).1 F k hF).trans_lt (by norm_num), (S.c_le F _ hF).trans_lt (by norm_num)⟩
  have pair : ∀ I J, pairSum us I J = nearNat (fun a => K.C a I k) (K.c J) k + K.c I k * K.c J 0 := fun I J => by
    rw [pairSum, List.map_cons, List.sum_cons, List.map_map, Nat.add_comm]
    exact congrArg (· + _) (sum_reach k fun a => K.C a I k * K.c J (fall a k))
  have small : ∀ I J, size I < 9 → size J < 9 → pairSum us I J < 2 ^ 128 := fun I J hI hJ => by
    rw [pair, nearNat]
    have a := near_le (X := fun a => K.C a I k) (f := fun g => K.c J (fall g k)) (fun g hg => S.C_le g hg _ _ hI)
      (fun g _ => S.c_le _ _ hJ) k
    have b := Nat.mul_le_mul (S.c_le I k hI) (S.c_le J 0 hJ)
    refine (Nat.add_le_add a b).trans_lt (by norm_num)
  have sum : Table.cutSum T.layout (terms T.layout 9 us) = long 9 (zeroSum K k) := by
    rw [cutSum_eq S.layout (by norm_num) (by norm_num) (by norm_num) (levels_eight S) short small]
    simp only [pair]
    rfl
  rw [Table.descentSum, list, sum, S.mask]
  refine roundDown_exact (by norm_num) (fun F hF => (zeroSum_le S k hF).trans_lt (by norm_num)) fun F hF => ?_
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 60)]
  exact (zeroSum_le S k hF).trans_lt (by norm_num)

/-! ## The equations -/

theorem endsOK_spec {i : ℕ} {l : List (ℕ × ℕ)} (h : Table.endsOK T C i l = true) : ∀ p ∈ l, Table.fallen i p.1 ≠ 0 →
    Table.stored T.mask T.alpha T.ups i (cond (Nat.beq p.1 0) (Table.firstClosing T.s (T.q i))
      (Table.roundDown T.mask 26 (p.2 * T.q i))) = C i p.1 := by
  induction l with
  | nil => intro p hp; cases hp
  | cons r l ih =>
    simp only [Table.endsOK, Bool.and_eq_true] at h
    intro p hp away
    obtain rfl | hp := List.mem_cons.1 hp
    · have b : Nat.beq (Table.fallen i p.1) 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact away
      have h := h.1
      rw [b, Bool.cond_false] at h
      exact Nat.eq_of_beq_eq_true h
    · exact ih h.2 p hp away

/-- The two tests for the state i, from the test for the state after an opening. -/
theorem descentOK_spec {i : Mask} (h : Table.descentOK T C c (up i).val = true) :
    Table.endsOK T C i.val (Table.eight.map fun g => (g, Table.descentSum T.mask T.layout
      (Table.termsBelow C g (Table.startColumns T.layout C (up i).val Table.eight)))) = true ∧
    Table.zeroOK T c i.val (Table.descentSum T.mask T.layout
      ((c (up i).val, Table.spread T.layout (c (up i).val), c 0) ::
        Table.termsZero c (Table.startColumns T.layout C (up i).val Table.eight))) = true := by
  simp only [Table.descentOK, Bool.and_eq_true] at h
  have hi := i.isLt
  have e : (up i).val = (2 * i.val + 1) % 512 := rfl
  obtain a | a : Nat.div (up i).val 2 = i.val ∨ Nat.add (Nat.div (up i).val 2) 256 = i.val := by
    change (up i).val / 2 = i.val ∨ (up i).val / 2 + 256 = i.val
    omega
  · rw [a] at h
    exact h.1
  · rw [a] at h
    exact h.2

/-- **The equations for the descents that end in another state than 0.** -/
theorem C_equations (S : DescentSetting T C c N K) {i : Mask} (test : Table.descentOK T C c (up i).val = true) {g : ℕ}
    (away : fall g i ≠ 0) :
    (¬ Site i → ∀ F, size F < 9 → K.C g F i = K.first N g F i) ∧ (Site i → K.C g .nil i = K.first N g .nil i ∧
      ∀ A B, size (.node A B) < 9 →
        K.C g (.node A B) i = K.C g (A.join B) i * N.α / 2 ^ 26 + K.first N g (.node A B) i) := by
  have hg := lt_of_fall away
  have here := endsOK_spec (descentOK_spec test).1 _ (List.mem_map.2 ⟨g, by
    rw [show Table.eight = List.range 8 by decide]; exact List.mem_range.2 hg, rfl⟩) (by
      rw [fallen_eq]; exact fun e => away (Fin.ext e))
  dsimp only at here
  have value : cond (Nat.beq g 0) (Table.firstClosing T.s (T.q i.val)) (Table.roundDown T.mask 26
      (Table.descentSum T.mask T.layout (Table.termsBelow C g
        (Table.startColumns T.layout C (up i).val Table.eight)) * T.q i.val)) = long 9 (fun F => K.first N g F i) ∧
      ∀ F, size F < 9 → K.first N g F i < 2 ^ 64 := by
    cases g with
    | zero =>
      have e : ∀ F, K.first N 0 F i = if F = .nil then N.close i else 0 := fun _ => rfl
      refine ⟨?_, fun F _ => ?_⟩
      · rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, firstClosing_eq S, ← long_nil (a := 9) (by norm_num) (N.close i)]
        exact long_congr fun F _ => (e F).symm
      · have := N.close_le i
        rw [e]
        split <;> omega
    | succ g =>
      have quot : ∀ F, size F < 9 → endSum K g (up i) F / 2 ^ 60 < 2 ^ 64 := fun F hF => by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 60)]
        exact (endSum_le S (by omega) _ hF).trans_lt (by norm_num)
      have prod : ∀ F, size F < 9 → N.q i * (endSum K g (up i) F / 2 ^ 60) < 2 ^ 26 * 2 ^ 64 := fun F hF =>
        (Nat.mul_le_mul_right _ (N.q_le' i)).trans_lt (Nat.mul_lt_mul_of_pos_left (quot F hF) (Nat.two_pow_pos 26))
      have e : ∀ F, K.first N (g + 1) F i = N.q i * (endSum K g (up i) F / 2 ^ 60) / 2 ^ 26 := fun F => by
        rw [Nat.mul_comm]
        rfl
      have low : ∀ F, size F < 9 → N.q i * (endSum K g (up i) F / 2 ^ 60) / 2 ^ 26 < 2 ^ 64 := fun F hF => by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 26), Nat.mul_comm (2 ^ 64)]
        exact prod F hF
      refine ⟨?_, fun F hF => by rw [e]; exact low F hF⟩
      rw [show Nat.beq (g + 1) 0 = false from rfl, Bool.cond_false, endTerms S (by omega) (fall_up_ne away), S.q, S.mask,
        Nat.mul_comm, long_mul, roundDown_exact (by norm_num) (fun F hF => (prod F hF).trans (by norm_num)) low]
      exact long_congr fun F _ => (e F).symm
  rw [value.1, S.C i g hg, S.mask, S.α] at here
  obtain ⟨odd, even⟩ := stored_spec (K := 12) (by norm_num) (by norm_num) (by norm_num) S.layout.count_le N.α_le S.ups
    S.ups_length value.2 (fun F hF => (S.C_le g hg F i hF).trans_lt (by norm_num)) here
  exact ⟨odd, even⟩

/-- **The equations for the descents that end in the state 0.** -/
theorem c_equations (S : DescentSetting T C c N K) {i : Mask} (test : Table.descentOK T C c (up i).val = true) :
    (¬ Site i → ∀ F, size F < 9 → K.c F i = K.firstZero N F i) ∧ (Site i → K.c .nil i = K.firstZero N .nil i ∧
      ∀ A B, size (.node A B) < 9 →
        K.c (.node A B) i = K.c (A.join B) i * N.α / 2 ^ 26 + K.firstZero N (.node A B) i) := by
  have here : Table.stored T.mask T.alpha T.ups i.val (Table.roundDown T.mask 26 (Table.descentSum T.mask T.layout
      ((c (up i).val, Table.spread T.layout (c (up i).val), c 0) :: Table.termsZero c
        (Table.startColumns T.layout C (up i).val Table.eight)) * T.q i.val) +
      cond (Nat.beq (Table.closed i.val) 0) (Table.firstClosing T.s (T.q i.val)) 0) = c i.val :=
    Nat.eq_of_beq_eq_true (descentOK_spec test).2
  have quot : ∀ F, size F < 9 → zeroSum K (up i) F / 2 ^ 60 ≤ 57 * 2 ^ 58 := fun F hF =>
    (Nat.div_le_div_right (zeroSum_le S _ hF)).trans (by norm_num)
  have prod : ∀ F, size F < 9 → N.q i * (zeroSum K (up i) F / 2 ^ 60) ≤ 2 ^ 26 * (57 * 2 ^ 58) := fun F hF =>
    Nat.mul_le_mul (N.q_le' i) (quot F hF)
  have low : ∀ F, size F < 9 → N.q i * (zeroSum K (up i) F / 2 ^ 60) / 2 ^ 26 ≤ 57 * 2 ^ 58 := fun F hF =>
    (Nat.div_le_div_right (prod F hF)).trans (by norm_num)
  have close : cond (Nat.beq (Table.closed i.val) 0) (Table.firstClosing T.s (T.q i.val)) 0 =
      long 9 fun F => if F = .nil ∧ down i = 0 then N.close i else 0 := by
    rw [firstClosing_eq S, closed_eq]
    by_cases h : down i = 0
    · have b : Nat.beq (down i).val 0 = true := by rw [h]; rfl
      rw [b, Bool.cond_true]
      refine (long_nil (a := 9) (by norm_num) (N.close i)).symm.trans (long_congr fun F _ => ?_)
      by_cases h' : F = .nil <;> simp [h, h']
    · have b : Nat.beq (down i).val 0 = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
        exact fun e => h (Fin.ext e)
      rw [b, Bool.cond_false]
      refine ((long_congr (g := fun _ => 0) fun F _ => ?_).trans (fields_zero 128 _)).symm
      simp [h]
  have e : ∀ F, K.firstZero N F i = N.q i * (zeroSum K (up i) F / 2 ^ 60) / 2 ^ 26 +
      if F = .nil ∧ down i = 0 then N.close i else 0 := fun F => by
    rw [Nat.mul_comm]
    rfl
  have value : ∀ F, size F < 9 → K.firstZero N F i < 2 ^ 64 := fun F hF => by
    have := low F hF
    have := N.close_le i
    rw [e]
    split <;> omega
  rw [close, zeroTerms S, S.q, S.mask, Nat.mul_comm, long_mul, roundDown_exact (by norm_num)
    (fun F hF => (prod F hF).trans_lt (by norm_num)) (fun F hF => (low F hF).trans_lt (by norm_num)), long_add,
    ← long_congr fun F _ => e F, S.c i, S.α] at here
  obtain ⟨odd, even⟩ := stored_spec (K := 12) (by norm_num) (by norm_num) (by norm_num) S.layout.count_le N.α_le S.ups
    S.ups_length value (fun F hF => (S.c_le F i hF).trans_lt (by norm_num)) here
  exact ⟨odd, even⟩

end Growth1324.Upper
