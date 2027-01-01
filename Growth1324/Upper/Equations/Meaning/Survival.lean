module

public import Growth1324.Upper.Equations.Meaning.Prices
public import Growth1324.Upper.Equations.Meaning.FirstDescents

@[expose] public section

/-! # What the tests of survival say

`survivalOK` tests one site. `survival_equations` reads this test as equations for every forest with at most nine
vertices: no partial sum is negative, the survival value of a forest with a new first root is the gap of a partial sum,
the first function plus `1/2` lies between 0 and 1, and the values of the first gap belong to this function. -/

open Finset

namespace Growth1324.Upper

/-! ## The setting -/

/-- The data of the program, and the values forest by forest. -/
structure SurvivalSetting (T : Table.SurvivalData) (C : ℕ → ℕ → ℕ) (c Z Y : ℕ → ℕ) (N : Entries) (K : Columns) :
    Prop where
  mask : T.mask = Table.repeated (first 10 0) (2 ^ 64 - 1)
  guard : T.guard = Table.repeated (first 10 0) (2 ^ 100)
  ones : T.ones = Table.repeated (first 10 0) 1
  wide : T.wide = Table.repeated (2 ^ 14) (2 ^ 64 - 1)
  layout : LayoutSpec T.layout 14 10
  levels : ∀ t < 9, levelOK T.layout 14 10 t = true
  marks : ∀ t < 9, marksOK T.layout 13 10 t = true
  prices : ∃ price : ℕ → ℕ, pricesOK T.prices 13 10 price = true ∧ ∀ i : Mask, price i.val = N.r i
  places : first 10 0 ≤ 2 ^ 13
  s : T.s = N.s
  α : T.alpha = N.α
  q : ∀ i : Mask, T.q i.val = N.q i
  C : ∀ i : Mask, ∀ g < 8, C i.val g = long 9 fun F => K.C g F i
  c : ∀ i : Mask, c i.val = long 9 fun F => K.c F i
  Z : ∀ i : Mask, Site i → Z i.val = long 10 fun F => K.Y 0 F i
  Y : ∀ i : Mask, Site i → Y i.val = long 10 fun F => K.Y 1 F i
  C_le : ∀ g < 8, ∀ F i, size F < 9 → K.C g F i ≤ 2 ^ 59
  c_le : ∀ F i, size F < 9 → K.c F i ≤ 2 ^ 59
  Z_le : ∀ F i, size F < 10 → Site i → K.Y 0 F i ≤ 2 ^ 60
  Y_le : ∀ F i, size F < 10 → Site i → K.Y 1 F i ≤ 2 ^ 60

variable {T : Table.SurvivalData} {C : ℕ → ℕ → ℕ} {c Z Y : ℕ → ℕ} {N : Entries} {K : Columns}

/-! ## The row of a site -/

/-- The values of the forests with at most eight vertices. -/
def upToEight (f : Domino.Forest → ℕ) (F : Domino.Forest) : ℕ := if size F < 9 then f F else 0

theorem long_upToEight (f : Domino.Forest → ℕ) : long 9 f = long 10 (upToEight f) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show first 9 0 ≤ first 10 0 by rw [first_nine, first_ten]; norm_num)
  rw [long, long, hd, fields_extend (f := fun k => upToEight f (forestAt k)) d fun k hk _ =>
    ite_eq_right fun h => absurd (size_forestAt.1 h) (not_lt.2 hk)]
  exact fields_congr fun k hk => (ite_eq_left (size_forestAt.2 hk)).symm

/-- The entries of the row of the site i: the end state, the column, and the survival values at the end state. -/
def rowEntries (K : Columns) (i : Mask) : List (ℕ × (Domino.Forest → ℕ) × (Domino.Forest → ℕ)) :=
  (0, upToEight fun F => K.c F i, fun F => K.Y 0 F 0) ::
    (reach i).map fun g => ((fall g i).val, upToEight fun F => K.C g F i, fun F => K.Y 0 F (fall g i))

theorem siteRow_eq (S : SurvivalSetting T C c Z Y N K) (i : Mask) : Table.siteRow T.layout C c i.val =
    (rowEntries K i).map fun e => (e.1, long 10 e.2.1, Table.spread T.layout (long 10 e.2.1)) := by
  have eight : Table.eight = List.range 8 := by decide
  rw [Table.siteRow, startColumns_eq, eight, rowEntries, List.map_cons, List.map_map, List.map_map, S.c,
    long_upToEight]
  refine congrArg _ (List.map_congr_left fun g hg => ?_)
  simp only [Function.comp_apply]
  rw [S.C i g (mem_reach.1 hg).1, long_upToEight]

theorem rowEntries_Z (S : SurvivalSetting T C c Z Y N K) (i : Mask) : ∀ e ∈ rowEntries K i, Z e.1 = long 10 e.2.2 := by
  intro e he
  obtain rfl | he := List.mem_cons.1 he
  · exact S.Z 0 rfl
  · obtain ⟨g, _, rfl⟩ := List.mem_map.1 he
    exact S.Z _ (site_fall g i)

theorem rowTerms_eq {L : Table.Layout} {a : ℕ} (es : List (ℕ × (Domino.Forest → ℕ) × (Domino.Forest → ℕ)))
    (h : ∀ e ∈ es, Z e.1 = long a e.2.2) :
    Table.rowTerms Z (es.map fun e => (e.1, long a e.2.1, Table.spread L (long a e.2.1))) =
      terms L a (es.map fun e => e.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, Table.rowTerms, ih fun e he => h e (List.mem_cons_of_mem _ he), h e List.mem_cons_self,
      List.map_cons]
    rfl

theorem emptyCuts_eq {L : Table.Layout} {a : ℕ} (h1 : 1 ≤ a)
    (es : List (ℕ × (Domino.Forest → ℕ) × (Domino.Forest → ℕ))) (h : ∀ e ∈ es, Z e.1 = long a e.2.2)
    (short : Short a (es.map fun e => e.2)) (x : ℕ) :
    Table.emptyCuts Z (es.map fun e => (e.1, long a e.2.1, Table.spread L (long a e.2.1))) x =
      x + long a (pairSum (es.map fun e => e.2) .nil) := by
  induction es generalizing x with
  | nil =>
    have zero : long a (pairSum [] .nil) = 0 := fields_zero 128 _
    change x = x + long a (pairSum [] .nil)
    rw [zero, Nat.add_zero]
  | cons e es ih =>
    have here := short e.2 List.mem_cons_self
    rw [List.map_cons, Table.emptyCuts, ih (fun e he => h e (List.mem_cons_of_mem _ he))
      fun u hu => short u (List.mem_cons_of_mem _ hu), h e List.mem_cons_self]
    change x + long a e.2.2 * Table.head (long a e.2.1) + _ = _
    rw [head_long h1 fun F hF => (here F hF).1, Nat.mul_comm, long_mul, Nat.add_assoc, long_add]
    rfl

theorem row_short (S : SurvivalSetting T C c Z Y N K) (i : Mask) : Short 10 ((rowEntries K i).map fun e => e.2) := by
  intro u hu F hF
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
  have cut : ∀ f : Domino.Forest → ℕ, (∀ F, size F < 9 → f F ≤ 2 ^ 59) → upToEight f F < 2 ^ 64 := fun f hf => by
    unfold upToEight
    split
    · exact (hf F ‹_›).trans_lt (by norm_num)
    · exact Nat.two_pow_pos _
  obtain rfl | he := List.mem_cons.1 he
  · exact ⟨cut _ fun F hF => S.c_le F i hF, (S.Z_le F 0 hF rfl).trans_lt (by norm_num)⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    exact ⟨cut _ fun F hF => S.C_le g (mem_reach.1 hg).1 F i hF,
      (S.Z_le F _ hF (site_fall g i)).trans_lt (by norm_num)⟩

theorem row_pair (K : Columns) (i : Mask) {I : Domino.Forest} (hI : size I < 9) (J : Domino.Forest) :
    pairSum ((rowEntries K i).map fun e => e.2) I J = K.descend I (K.Y 0 J) i := by
  rw [rowEntries, List.map_cons, List.map_map, pairSum, List.map_cons, List.sum_cons, List.map_map, Nat.add_comm]
  have e : ∀ f : Domino.Forest → ℕ, upToEight f I = f I := fun _ => ite_eq_left hI
  have tail := sum_reach i fun g => K.C g I i * K.Y 0 J (fall g i)
  unfold Columns.descend nearNat
  rw [← tail]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_)) ?_
  · exact congrArg (· * _) (e fun F => K.C g F i)
  · exact congrArg (· * _) (e fun F => K.c F i)

theorem descend_le (S : SurvivalSetting T C c Z Y N K) (i : Mask) {I J : Domino.Forest} (hI : size I < 9)
    (hJ : size J < 10) : K.descend I (K.Y 0 J) i ≤ 9 * 2 ^ 119 := by
  have a := near_le (X := fun g => K.C g I i) (f := fun g => K.Y 0 J (fall g i)) (fun g hg => S.C_le g hg _ _ hI)
    (fun g _ => S.Z_le J _ hJ (site_fall g i)) i
  have b := Nat.mul_le_mul (S.c_le I i hI) (S.Z_le J 0 hJ rfl)
  unfold Columns.descend nearNat
  exact (Nat.add_le_add a b).trans (by norm_num)

theorem row_small (S : SurvivalSetting T C c Z Y N K) (i : Mask) (I J : Domino.Forest) (hJ : size J < 10) :
    pairSum ((rowEntries K i).map fun e => e.2) I J < 2 ^ 128 := by
  by_cases h : size I < 9
  · rw [row_pair K i h]
    exact (descend_le S i h hJ).trans_lt (by norm_num)
  · have zero : pairSum ((rowEntries K i).map fun e => e.2) I J = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      have e0 : ∀ f : Domino.Forest → ℕ, upToEight f I = 0 := fun _ => ite_eq_right h
      obtain rfl | he := List.mem_cons.1 he
      · dsimp only; rw [e0, Nat.zero_mul]
      · obtain ⟨g, _, rfl⟩ := List.mem_map.1 he
        dsimp only
        rw [e0, Nat.zero_mul]
    rw [zero]
    exact Nat.two_pow_pos _

/-! ## The partial sums -/

/-- What the cut with an empty left part takes away. -/
def emptyLoss (K : Columns) (i : Mask) (F : Domino.Forest) : ℕ := K.descend .nil (K.Y 0 F) i / 2 ^ 60

/-- What the cut with j trees on the right takes away. -/
def cutLoss (K : Columns) (i : Mask) (j : ℕ) (F : Domino.Forest) : ℕ :=
  K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60

theorem gone_eq (K : Columns) (i : Mask) (t : ℕ) (F : Domino.Forest) :
    gone (emptyLoss K i) (cutLoss K i) t F = K.taken t F i := rfl

theorem loss_le (S : SurvivalSetting T C c Z Y N K) (i : Mask) {I J : Domino.Forest} (hI : size I < 9)
    (hJ : size J < 10) : K.descend I (K.Y 0 J) i / 2 ^ 60 ≤ 9 * 2 ^ 59 :=
  (Nat.div_le_div_right (descend_le S i hI hJ)).trans (by norm_num)

theorem size_front_lt {j : ℕ} {F : Domino.Forest} (hF : size F < 10) (h1 : 0 < j) (hj : j < trees F) :
    size (front j F) < 9 := by
  have := size_front_rear j F
  have := trees_le_size (rear j F)
  rw [trees_rear] at this
  omega

theorem taken_lt (S : SurvivalSetting T C c Z Y N K) (i : Mask) (t : ℕ) {F : Domino.Forest} (hF : size F < 10) :
    K.taken t F i < 2 ^ 100 := by
  have one : (if t < trees F then K.descend .nil (K.Y 0 F) i / 2 ^ 60 else 0) ≤ 9 * 2 ^ 59 := by
    split
    · exact loss_le S i (by simp [size]) hF
    · exact Nat.zero_le _
  have more := sum_le_card_nsmul (Ioo t (trees F)) (fun j => K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60)
    (9 * 2 ^ 59) fun j hj => by
      have hj := mem_Ioo.1 hj
      have := size_front_rear j F
      exact loss_le S i (size_front_lt hF (by omega) hj.2) (by omega)
  have card : (Ioo t (trees F)).card ≤ 9 := by
    have := trees_le_size F
    rw [Nat.card_Ioo]
    omega
  have := Nat.mul_le_mul_right (9 * 2 ^ 59) card
  rw [smul_eq_mul] at more
  unfold Columns.taken
  omega

theorem head_add (x : ℕ) (f : Domino.Forest → ℕ) :
    x + long 10 f = long 10 fun F => (if F = .nil then x else 0) + f F := by
  rw [← long_add, long_nil (by norm_num)]

/-- What the program finds for the site i. -/
structure SurvivalValues (N : Entries) (K : Columns) (T : Table.SurvivalData) (i : Mask) (out : ℕ × ℕ × Bool) :
    Prop where
  taken_le : ∀ t F, size F < 10 → K.taken t F i ≤ K.Y 0 F i
  arguments : out.1 = long 10 fun F => if F = .nil then 2 ^ 60 else K.part (trees F - 1) (unroot F) i
  child : out.2.1 &&& T.mask = long 10 fun F => K.part 0 F i

theorem survival_values (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i)
    (ok : (Table.survival T.layout T.mask T.guard T.wide Z (Table.siteRow T.layout C c i.val) (Z i.val)).2.2 = true) :
    SurvivalValues N K T i
      (Table.survival T.layout T.mask T.guard T.wide Z (Table.siteRow T.layout C c i.val) (Z i.val)) := by
  have len : T.layout.levels.length = 9 := S.layout.length
  have short := row_short S i
  have small := fun I J (_ : size I < 10) hJ => row_small S i I J hJ
  have home : ∀ t < T.layout.levels.length, Table.moveHome (Table.roundDown T.wide 60 (Table.route T.layout.network
      (Table.innerCuts T.layout (Table.rowTerms Z (Table.siteRow T.layout C c i.val)) 0))) (level T.layout t).blocks 0 =
        long 10 fun F => if t + 1 < trees F then cutLoss K i (t + 1) F else 0 := fun t ht => by
    rw [S.wide, siteRow_eq S, rowTerms_eq _ (rowEntries_Z S i),
      level_round S.layout (by norm_num) (by norm_num) (by norm_num) (S.levels t (len ▸ ht)) short small]
    refine long_congr fun F hF => ?_
    by_cases h : t + 1 < trees F
    · have left := size_front_lt hF (Nat.succ_pos t) h
      have := size_front_rear (t + 1) F
      rw [ite_eq_left h, ite_eq_left h, row_pair K i left]
      exact Nat.mod_eq_of_lt ((loss_le S i left (by omega)).trans_lt (by norm_num))
    · rw [ite_eq_right h, ite_eq_right h]
  have empty : Table.roundDown T.mask 60 (Table.emptyCuts Z (Table.siteRow T.layout C c i.val) 0) =
      long 10 (emptyLoss K i) := by
    rw [siteRow_eq S, emptyCuts_eq (by norm_num) _ (rowEntries_Z S i) short, Nat.zero_add, S.mask,
      long_congr fun F _ => row_pair K i (by simp [size]) F]
    exact roundDown_exact (by norm_num) (fun F hF => (descend_le S i (by simp [size]) hF).trans_lt (by norm_num))
      fun F hF => (loss_le S i (by simp [size]) hF).trans_lt (by norm_num)
  have keep : ∀ t < T.layout.levels.length, long 10 (emptyLoss K i) &&& (level T.layout t).keep =
      long 10 fun F => if t < trees F then emptyLoss K i F else 0 := fun t ht => by
    have low : ∀ F, size F < 10 → emptyLoss K i F < 2 ^ 64 := fun F hF =>
      (loss_le S i (by simp [size]) hF).trans_lt (by norm_num)
    rw [keep_eq (by norm_num) (S.marks t (len ▸ ht)), long_marked fun F hF => (low F hF).trans (by norm_num)]
    refine long_congr fun F hF => ?_
    rw [Nat.mod_eq_of_lt (low F hF)]
  have begin : long 10 (fun F => ∑ j ∈ Ioo T.layout.levels.length (trees F), cutLoss K i j F) = 0 := by
    refine (long_congr (g := fun _ => 0) fun F hF => ?_).trans (fields_zero 128 _)
    have := trees_le_size F
    rw [len, Ioo_eq_empty_of_le (by omega), sum_empty]
  have shape : Table.survival T.layout T.mask T.guard T.wide Z (Table.siteRow T.layout C c i.val) (Z i.val) =
      Table.partialSums T.guard (Table.roundDown T.wide 60 (Table.route T.layout.network
        (Table.innerCuts T.layout (Table.rowTerms Z (Table.siteRow T.layout C c i.val)) 0)))
        (long 10 (emptyLoss K i)) (long 10 fun F => K.Y 0 F i + 2 ^ 100) T.layout.levels
        (long 10 fun F => ∑ j ∈ Ioo T.layout.levels.length (trees F), cutLoss K i j F) (2 ^ 60) 0 true := by
    rw [begin, ← empty, ← long_add 10 (fun F => K.Y 0 F i) fun _ => 2 ^ 100, ← S.Z i hi, ← repeated_long, ← S.guard]
    rfl
  rw [shape] at ok ⊢
  obtain ⟨one, two, three⟩ := partialSums_eq (z := fun F => K.Y 0 F i) home keep
    (fun t F hF => taken_lt S i t hF) T.guard (pre := []) rfl (2 ^ 60) 0 true
  have le : ∀ t F, size F < 10 → K.taken t F i ≤ K.Y 0 F i := fun t F hF => by
    by_cases ht : t < 9
    · have flag := (three ok).2 t (len ▸ ht)
      rw [S.guard] at flag
      exact (guard_iff (fun F hF => taken_lt S i t hF) fun F hF =>
        (S.Z_le F i hF hi).trans_lt (by norm_num)).1 flag F hF
    · have := trees_le_size F
      unfold Columns.taken
      rw [ite_eq_right (by omega), Ioo_eq_empty_of_le (by omega), sum_empty]
      exact Nat.zero_le _
  have low : ∀ t F, size F < 10 → (K.Y 0 F i + 2 ^ 100 - gone (emptyLoss K i) (cutLoss K i) t F) % 2 ^ 64 =
      K.part t F i := fun t F hF =>
    guard_mod (le t F hF) ((S.Z_le F i hF hi).trans_lt (by norm_num))
  have fits : ∀ t F, size F < 10 → K.Y 0 F i + 2 ^ 100 - gone (emptyLoss K i) (cutLoss K i) t F < 2 ^ 128 :=
    fun t F hF => by
      have := S.Z_le F i hF hi
      omega
  refine ⟨le, ?_, ?_⟩
  · have move : ∀ t ∈ range T.layout.levels.length, Table.moveUp (long 10 fun F => K.Y 0 F i + 2 ^ 100 -
        gone (emptyLoss K i) (cutLoss K i) t F) (level T.layout t).moves 0 =
          long 10 fun F => if trees F = t + 1 then K.part t (unroot F) i else 0 := fun t ht => by
      rw [level_moves (by norm_num) (by norm_num) S.places (S.marks t (len ▸ mem_range.1 ht)) (fits t)]
      refine long_congr fun F hF => ?_
      rw [low t _ (by rw [size_unroot]; omega)]
    have gather : ∀ (n : ℕ) (f : ℕ → Domino.Forest → ℕ), ∑ t ∈ range n, long 10 (f t) = long 10 fun F =>
        ∑ t ∈ range n, f t F := fun n f => by
      induction n with
      | zero => exact (fields_zero 128 _).symm
      | succ n ih => rw [sum_range_succ, ih, long_add]; exact long_congr fun F _ => (sum_range_succ _ _).symm
    rw [one, sum_congr rfl move, gather]
    rw [head_add]
    refine long_congr fun F hF => ?_
    have := trees_le_size F
    by_cases h : F = .nil
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, sum_eq_zero fun t _ => ite_eq_right (by simp [trees]), Nat.add_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero fun e => h (trees_eq_zero.1 e)
      rw [ite_eq_right h, ite_eq_right h, Nat.zero_add, sum_eq_single m (fun t _ ht => ite_eq_right (by omega))
        fun out => absurd (mem_range.2 (by omega)) out, ite_eq_left hm, hm, Nat.succ_sub_one]
  · rw [two, len, ite_eq_right (by norm_num), S.mask, long_low (fits 0)]
    exact long_congr fun F hF => low 0 F hF

/-! ## The equation of a gap -/

theorem site_down (i : Mask) : Site (down i) := by
  have h : ∀ i : Mask, (down i).val % 2 = 0 := by decide +kernel
  exact h i

theorem token_le {n : ℕ} (hY : ∀ F i, size F < 10 → Site i → K.Y n F i ≤ 2 ^ 60) {F : Domino.Forest} (hF : size F < 10)
    (m : ℕ) (i : Mask) : K.token N n F m i ≤ 2 ^ 60 := by
  induction m generalizing i with
  | zero => exact hY F 510 hF rfl
  | succ m ih =>
    have hq := N.q_le' i
    have total : K.token N n F m (up i) * N.q i + K.Y n F (down i) * (2 ^ 26 - N.q i) ≤
        2 ^ 60 * 2 ^ 26 := by
      calc _ ≤ 2 ^ 60 * N.q i + 2 ^ 60 * (2 ^ 26 - N.q i) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (ih _)) (Nat.mul_le_mul_right _ (hY F _ hF (site_down i)))
        _ = 2 ^ 60 * 2 ^ 26 := by rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
    exact Nat.div_le_of_le_mul (total.trans_eq (Nat.mul_comm _ _))

theorem mix_eq {x z : Domino.Forest → ℕ} {u v : ℕ} (hx : ∀ F, size F < 10 → x F < 2 ^ 64)
    (hz : ∀ F, size F < 10 → z F < 2 ^ 64) (huv : u + v = 2 ^ 26) :
    Table.mix (Table.repeated (first 10 0) (2 ^ 64 - 1)) (long 10 x) u (long 10 z) v =
      long 10 fun F => (x F * u + z F * v) / 2 ^ 26 := by
  have le : ∀ F, size F < 10 → u * x F + v * z F < 2 ^ 64 * 2 ^ 26 := fun F hF => by
    calc u * x F + v * z F ≤ u * (2 ^ 64 - 1) + v * (2 ^ 64 - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hx F hF)))
            (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hz F hF)))
      _ = 2 ^ 26 * (2 ^ 64 - 1) := by rw [← Nat.add_mul, huv]
      _ < 2 ^ 64 * 2 ^ 26 := by norm_num
  change Table.roundDown _ 26 (long 10 x * u + long 10 z * v) = _
  rw [Nat.mul_comm (long 10 x), Nat.mul_comm (long 10 z), long_mul, long_mul, long_add,
    roundDown_exact (by norm_num) (fun F hF => (le F hF).trans (by norm_num)) fun F hF => by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 26)]; exact le F hF]
  exact long_congr fun F _ => by rw [Nat.mul_comm u, Nat.mul_comm v]

theorem token_eq_long {n : ℕ} {W q : ℕ → ℕ} (hq : ∀ i : Mask, q i.val = N.q i)
    (hW : ∀ i : Mask, Site i → W i.val = long 10 fun F => K.Y n F i)
    (hY : ∀ F i, size F < 10 → Site i → K.Y n F i ≤ 2 ^ 60) (m : ℕ) (i : Mask) :
    Table.token (Table.repeated (first 10 0) (2 ^ 64 - 1)) q W m i.val = long 10 fun F => K.token N n F m i := by
  induction m generalizing i with
  | zero => exact hW 510 rfl
  | succ m ih =>
    rw [Table.token, opened_eq, closed_eq, ih, hq, hW _ (site_down i)]
    exact mix_eq (fun F hF => (token_le hY hF m _).trans_lt (by norm_num))
      (fun F hF => (hY F _ hF (site_down i)).trans_lt (by norm_num)) (Nat.add_sub_cancel' (N.q_le' i))

/-- The values of a gap satisfy their equation, forest by forest. -/
theorem gapOK_spec (S : SurvivalSetting T C c Z Y N K) {n : ℕ} {W : ℕ → ℕ}
    (hW : ∀ i : Mask, Site i → W i.val = long 10 fun F => K.Y n F i)
    (hY : ∀ F i, size F < 10 → Site i → K.Y n F i ≤ 2 ^ 60) {i : Mask} (hi : Site i) {f : Domino.Forest → ℕ}
    (hf : ∀ F, size F < 10 → f F < 2 ^ 64)
    (test : Table.gapOK T.mask T.s T.alpha (W i.val) (long 10 f) (Table.token T.mask T.q W 9 i.val) = true) :
    ∀ F, size F < 10 → K.Y n F i = K.gapOf N n F (f F) i := by
  have test := Nat.eq_of_beq_eq_true test
  have sum : N.α + N.s = 2 ^ 26 := (Nat.add_comm _ _).trans N.split
  have low : ∀ F, size F < 10 → K.token N n F 9 i < 2 ^ 64 := fun F hF => (token_le hY hF 9 i).trans_lt (by norm_num)
  rw [S.mask, token_eq_long S.q hW hY, S.s, S.α, mix_eq hf low sum, hW i hi] at test
  refine fun F hF => (long_inj (fun F hF => ?_) (fun F hF => (hY F i hF hi).trans_lt (by norm_num)) test F hF).symm
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 26)]
  calc f F * N.α + K.token N n F 9 i * N.s ≤ 2 ^ 64 * N.α + 2 ^ 64 * N.s :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hf F hF).le) (Nat.mul_le_mul_right _ (low F hF).le)
    _ = 2 ^ 64 * 2 ^ 26 := by rw [← Nat.mul_add, sum]
    _ < 2 ^ 128 * 2 ^ 26 := by norm_num

/-! ## The first function -/

/-- What the forest without its last vertex takes away. -/
def priceLoss (N : Entries) (K : Columns) (i : Mask) (F : Domino.Forest) : ℕ :=
  if F = .nil then 0 else N.r (before 1 F) * K.part 0 (trim F) i / 2 ^ 26

/-- The first function before the subtraction. -/
def firstGain (K : Columns) (i : Mask) (F : Domino.Forest) : ℕ :=
  (if F = .nil then 0 else K.part 0 F i) + (2 ^ 59 + 2 ^ 34)

theorem part_le (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (t : ℕ) {F : Domino.Forest}
    (hF : size F < 10) : K.part t F i ≤ 2 ^ 60 := (Nat.sub_le _ _).trans (S.Z_le F i hF hi)

theorem priceLoss_le (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) {F : Domino.Forest}
    (hF : size F < 10) : priceLoss N K i F ≤ 2 ^ 60 := by
  unfold priceLoss
  split
  · exact Nat.zero_le _
  · refine Nat.div_le_of_le_mul (Nat.mul_le_mul (N.r_le _) (part_le S hi 0 ?_))
    rw [size_trim]
    omega

theorem firstFunction_eq (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) :
    Table.firstFunction T (long 10 fun F => K.part 0 F i) =
      long 10 fun F => firstGain K i F + 2 ^ 100 - priceLoss N K i F := by
  obtain ⟨price, test, hr⟩ := S.prices
  have low : ∀ F, size F < 10 → K.part 0 F i < 2 ^ 64 := fun F hF => (part_le S hi 0 hF).trans_lt (by norm_num)
  have sub : ∀ F, size F < 10 → size (trim F) < 10 := fun F hF => by rw [size_trim]; omega
  have gain : (long 10 fun F => K.part 0 F i) &&& T.prices.nonempty =
      long 10 fun F => if F = .nil then 0 else K.part 0 F i := by
    rw [nonempty_eq (by norm_num) test, long_marked fun F hF => (low F hF).trans (by norm_num)]
    refine long_congr fun F hF => ?_
    rw [Nat.mod_eq_of_lt (low F hF)]
    by_cases h : F = .nil <;> simp [h]
  have paid : Table.roundDown T.mask 26 (Table.pay (Table.route T.prices.network (Table.stretch T.prices.copies
      (long 10 fun F => K.part 0 F i)) &&& T.prices.nonempty) T.prices.digits 0 0) = long 10 (priceLoss N K i) := by
    have trimmed : ∀ F, size F < 10 → (if F ≠ .nil then K.part 0 (trim F) i else 0) < 2 ^ 64 := fun F hF => by
      split
      · exact low _ (sub F hF)
      · exact Nat.two_pow_pos _
    have product : ∀ F, (if F ≠ .nil then K.part 0 (trim F) i else 0) *
        (if F = .nil then 0 else price (before 1 F).val) =
          if F = .nil then 0 else N.r (before 1 F) * K.part 0 (trim F) i := fun F => by
      by_cases h : F = .nil
      · simp [h]
      · rw [ite_eq_left h, ite_eq_right h, ite_eq_right h, hr, Nat.mul_comm]
    have quot : ∀ F, (if F = .nil then 0 else N.r (before 1 F) * K.part 0 (trim F) i) / 2 ^ 26 =
        priceLoss N K i F := fun F => by
      unfold priceLoss
      split
      · exact Nat.zero_div _
      · rfl
    rw [trim_run (by norm_num) (by norm_num) S.places test low, pay_eq (by norm_num) (by norm_num) test trimmed,
      long_congr fun F _ => product F, S.mask, roundDown_exact (by norm_num) (fun F hF => ?_) fun F hF => ?_]
    · exact long_congr fun F _ => quot F
    · split
      · exact Nat.two_pow_pos _
      · exact (Nat.mul_le_mul (N.r_le _) (part_le S hi 0 (sub F hF))).trans_lt (by norm_num)
    · rw [quot]
      exact (priceLoss_le S hi hF).trans_lt (by norm_num)
  have shape : Table.firstFunction T (long 10 fun F => K.part 0 F i) =
      (((long 10 fun F => K.part 0 F i) &&& T.prices.nonempty) + (2 ^ 59 + 2 ^ 34) * T.ones + T.guard) -
        Table.roundDown T.mask 26 (Table.pay (Table.route T.prices.network (Table.stretch T.prices.copies
          (long 10 fun F => K.part 0 F i)) &&& T.prices.nonempty) T.prices.digits 0 0) := rfl
  rw [shape, gain, paid, S.ones, S.guard, repeated_long, repeated_long, long_mul, long_add, long_add,
    long_sub fun F hF => (priceLoss_le S hi hF).trans (by omega)]
  exact long_congr fun F _ => by rw [Nat.mul_one]; rfl

/-! ## The equations -/

/-- **What the test of one site says.** -/
structure SiteEquations (N : Entries) (K : Columns) (i : Mask) : Prop where
  taken_le : ∀ t F, size F < 10 → K.taken t F i ≤ K.Y 0 F i
  Y_root : ∀ t F, size F < 9 → t ≤ trees F → K.Y 0 (root t F) i = K.gapOf N 0 (root t F) (K.part t F i) i
  start_nonneg : ∀ F, F ≠ .nil → size F < 10 →
    N.r (before 1 F) * K.part 0 (trim F) i / 2 ^ 26 ≤ K.part 0 F i + 2 ^ 59 + 2 ^ 34
  start_le : ∀ F, F ≠ .nil → size F < 10 → K.start N F i ≤ 2 ^ 60
  Y_one : ∀ F, F ≠ .nil → size F < 10 → K.Y 1 F i = K.gapOf N 1 F (K.start N F i) i

theorem land_eq (x y : ℕ) : Nat.land x y = x &&& y := rfl

theorem ones_mul (S : SurvivalSetting T C c Z Y N K) : Nat.mul Table.one60 T.ones = long 10 fun _ => 2 ^ 60 := by
  have one : Table.one60 = 2 ^ 60 := by norm_num [Table.one60]
  rw [Nat.mul_eq, one, S.ones, repeated_long, long_mul]
  exact long_congr fun _ _ => Nat.mul_one _

/-- The results of the test, with the long numbers of the program replaced by values. -/
structure TestValues (N : Entries) (K : Columns) (T : Table.SurvivalData) (Z Y : ℕ → ℕ) (i : Mask) : Prop where
  taken_le : ∀ t F, size F < 10 → K.taken t F i ≤ K.Y 0 F i
  gap_zero : Table.gapOK T.mask T.s T.alpha (Z i.val)
    (long 10 fun F => if F = .nil then 2 ^ 60 else K.part (trees F - 1) (unroot F) i)
    (Table.token T.mask T.q Z 9 i.val) = true
  guarded : Nat.beq ((long 10 fun F => firstGain K i F + 2 ^ 100 - priceLoss N K i F) &&& T.guard) T.guard = true
  upper : Table.fieldsLe T.guard ((long 10 fun F => firstGain K i F + 2 ^ 100 - priceLoss N K i F) &&& T.mask)
    (Nat.mul Table.one60 T.ones) = true
  gap_one : Table.gapOK T.mask T.s T.alpha (Y i.val)
    ((long 10 fun F => firstGain K i F + 2 ^ 100 - priceLoss N K i F) &&& T.mask)
    (Table.token T.mask T.q Y 9 i.val) = true

theorem test_values (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i)
    (test : Table.survivalOK T C c Z Y i.val = true) : TestValues N K T Z Y i := by
  simp only [Table.survivalOK, Table.between, land_eq, Bool.and_eq_true] at test
  obtain ⟨⟨ok, gap0⟩, ⟨nonneg, bounded⟩, gap1⟩ := test
  obtain ⟨le, arguments, child⟩ := survival_values S hi ok
  rw [child, firstFunction_eq S hi] at nonneg bounded gap1
  rw [arguments] at gap0
  exact ⟨le, gap0, nonneg, bounded, gap1⟩

theorem firstGain_le (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) {F : Domino.Forest}
    (hF : size F < 10) : firstGain K i F ≤ 2 ^ 60 + (2 ^ 59 + 2 ^ 34) := by
  have := part_le S hi 0 hF
  unfold firstGain
  split <;> omega

theorem priceLoss_le_gain (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i) :
    ∀ F, size F < 10 → priceLoss N K i F ≤ firstGain K i F := by
  have nonneg := Nat.eq_of_beq_eq_true test.guarded
  rw [S.guard] at nonneg
  exact (guard_iff (fun F hF => (priceLoss_le S hi hF).trans_lt (by norm_num)) fun F hF =>
    (firstGain_le S hi hF).trans_lt (by norm_num)).1 nonneg

theorem first_low (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i) :
    (long 10 fun F => firstGain K i F + 2 ^ 100 - priceLoss N K i F) &&& T.mask =
      long 10 fun F => firstGain K i F - priceLoss N K i F := by
  have fits : ∀ F, size F < 10 → firstGain K i F + 2 ^ 100 - priceLoss N K i F < 2 ^ 128 := fun F hF =>
    (Nat.sub_le _ _).trans_lt ((Nat.add_le_add_right (firstGain_le S hi hF) _).trans_lt (by norm_num))
  rw [S.mask, long_low fits]
  exact long_congr fun F hF =>
    guard_mod (priceLoss_le_gain S hi test F hF) ((firstGain_le S hi hF).trans_lt (by norm_num))

theorem first_small (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (F : Domino.Forest)
    (hF : size F < 10) : firstGain K i F - priceLoss N K i F < 2 ^ 64 :=
  (Nat.sub_le _ _).trans_lt ((firstGain_le S hi hF).trans_lt (by norm_num))

theorem first_le_one (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i) :
    ∀ F, size F < 10 → firstGain K i F - priceLoss N K i F ≤ 2 ^ 60 := by
  have upper := test.upper
  rw [first_low S hi test, ones_mul S, S.guard, repeated_eq] at upper
  have le := (fieldsLe_iff (fun k hk => (first_small S hi _ (size_forestAt.2 hk)).trans (by norm_num))
    fun _ _ => by norm_num).1 upper
  intro F hF
  have := le _ (place_lt.2 hF)
  rwa [forestAt_place] at this

theorem first_eq_start (N : Entries) (K : Columns) (i : Mask) {F : Domino.Forest} (h : F ≠ .nil) :
    firstGain K i F - priceLoss N K i F = K.start N F i := by
  unfold firstGain priceLoss Columns.start
  rw [ite_eq_right h, ite_eq_right h, Nat.add_assoc (K.part 0 F i)]

theorem root_equation (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i)
    {t : ℕ} {F : Domino.Forest} (hF : size F < 9) (ht : t ≤ trees F) :
    K.Y 0 (root t F) i = K.gapOf N 0 (root t F) (K.part t F i) i := by
  have small : ∀ F, size F < 10 → (if F = .nil then 2 ^ 60 else K.part (trees F - 1) (unroot F) i) < 2 ^ 64 :=
    fun F hF => by
      split
      · norm_num
      · exact (part_le S hi _ (by rw [size_unroot]; omega)).trans_lt (by norm_num)
  have e := gapOK_spec S S.Z S.Z_le hi small test.gap_zero (root t F) (by rw [size_root]; omega)
  have ne : root t F ≠ .nil := by rw [root]; simp
  rwa [ite_eq_right ne, trees_root ht, unroot_root, Nat.add_sub_cancel] at e

theorem first_equation (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i)
    {F : Domino.Forest} (h : F ≠ .nil) (hF : size F < 10) : K.Y 1 F i = K.gapOf N 1 F (K.start N F i) i := by
  have one := test.gap_one
  rw [first_low S hi test] at one
  rw [← first_eq_start N K i h]
  exact gapOK_spec S S.Y S.Y_le hi (first_small S hi) one F hF

theorem first_nonneg (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i) (test : TestValues N K T Z Y i)
    {F : Domino.Forest} (h : F ≠ .nil) (hF : size F < 10) :
    N.r (before 1 F) * K.part 0 (trim F) i / 2 ^ 26 ≤ K.part 0 F i + 2 ^ 59 + 2 ^ 34 := by
  have le := priceLoss_le_gain S hi test F hF
  unfold firstGain priceLoss at le
  rw [ite_eq_right h, ite_eq_right h, ← Nat.add_assoc] at le
  exact le

theorem survival_equations (S : SurvivalSetting T C c Z Y N K) {i : Mask} (hi : Site i)
    (test : Table.survivalOK T C c Z Y i.val = true) : SiteEquations N K i := by
  have values := test_values S hi test
  exact ⟨values.taken_le, fun _ _ hF ht => root_equation S hi values hF ht, fun _ h hF => first_nonneg S hi values h hF,
    fun F h hF => first_eq_start N K i h ▸ first_le_one S hi values F hF, fun _ h hF => first_equation S hi values h hF⟩

end Growth1324.Upper
