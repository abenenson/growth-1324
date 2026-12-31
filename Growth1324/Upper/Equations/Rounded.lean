module

public import Growth1324.Upper.Order.PartialSums

/-! # Rounded values: the statements

The packed check stores one natural number for each forest, state and column, a multiple of `2^(-60)`. This file says
which equations the stored numbers satisfy, forest by forest and with every rounding. No long number occurs here. -/

@[expose] public section
open Domino Finset

namespace Growth1324.Upper

/-! ## The table -/

/-- The numbers of the table, multiples of `2^(-26)`, with the inequalities that `states_ok` and `numbers_ok` prove. -/
structure Entries where
  s : ℕ
  α : ℕ
  u : ℕ
  t : ℕ
  q : Mask → ℕ
  r : Mask → ℕ
  h : Mask → ℕ
  split : s + α = 2 ^ 26
  α_low : 39 * 2 ^ 26 ≤ 100 * α
  α_high : 100 * α ≤ 40 * 2 ^ 26
  q_pos : ∀ i, 0 < q i
  q_le : ∀ i, 100 * q i ≤ 52 * 2 ^ 26
  r_pos : ∀ i, 0 < r i
  r_le : ∀ i, r i ≤ 2 ^ 26
  r_zero : r 0 = 2 ^ 26
  h_pos : ∀ i, 0 < h i
  opened : ∀ i, u * r i * h (up i) ≤ 2 ^ 26 * q i * h i
  closed : ∀ i, t * h (down i) ≤ (2 ^ 26 - q i) * h i
  bound : 100 * (2 ^ 26) ^ 4 < 1197 * α * s * u * t

/-- The reader with these numbers: `s`, `q` and `r` divided by `2^26`. The other fields follow from the inequalities. -/
noncomputable def Entries.reader (N : Entries) : Reader where
  s := N.s / 2 ^ 26
  q i := N.q i / 2 ^ 26
  r i := N.r i / 2 ^ 26
  s_pos := by
    have h : 0 < N.s := by have := N.split; have := N.α_high; omega
    positivity
  s_lt := by
    have h : N.s < 2 ^ 26 := by have := N.split; have := N.α_low; omega
    rw [div_lt_one (by positivity)]
    exact_mod_cast h
  q_pos i := by have := N.q_pos i; positivity
  q_lt i := by
    have h : N.q i < 2 ^ 26 := by have := N.q_le i; omega
    rw [div_lt_one (by positivity)]
    exact_mod_cast h
  r_pos i := by have := N.r_pos i; positivity
  r_le i := by
    rw [div_le_one (by positivity)]
    exact_mod_cast N.r_le i
  r_zero := by rw [N.r_zero]; norm_num

/-! ## The stored numbers -/

/-- `C g F i` is the stored value for the first descents with `g` second-row vertices, if `fall g i ≠ 0`. It belongs to
`D` for an odd state `i` and to `H` for a site. `c F i` is the same for all descents that end in the state 0. `Y 0` are the
survival values `free`, and `Y 1` to `Y 7` the values of the seven gaps, all at the sites. -/
structure Columns where
  C : ℕ → Domino.Forest → Mask → ℕ
  c : Domino.Forest → Mask → ℕ
  Y : ℕ → Domino.Forest → Mask → ℕ

variable (N : Entries) (K : Columns)

/-- The sum over the descents from `i` that end in another state than 0. -/
def nearNat (X : ℕ → ℕ) (f : Mask → ℕ) (i : Mask) : ℕ := ∑ g ∈ range 8, if fall g i = 0 then 0 else X g * f (fall g i)

/-- The descents from the site `i` over the forest `I`, applied to `f`, before the rounding. -/
def Columns.descend (I : Domino.Forest) (f : Mask → ℕ) (i : Mask) : ℕ :=
  nearNat (fun g => K.C g I i) f i + K.c I i * f 0

/-- `s (1 - q i)`. -/
def Entries.close (i : Mask) : ℕ := N.s * (2 ^ 26 - N.q i) * 2 ^ 8

/-- The rounded value of `D g F i`, from the columns of the state `up i`. -/
def Columns.first (g : ℕ) (F : Domino.Forest) (i : Mask) : ℕ :=
  match g with
  | 0 => if F = .nil then N.close i else 0
  | g + 1 => ((cuts F).map fun p => ∑ a ∈ range (g + 1), K.C a p.1 (up i) * K.C (g - a) p.2 (fall a (up i))).sum
      / 2 ^ 60 * N.q i / 2 ^ 26

/-- The rounded value of `restD F i`. -/
def Columns.firstZero (F : Domino.Forest) (i : Mask) : ℕ :=
  ((cuts F).map fun p => nearNat (fun a => K.C a p.1 (up i)) (K.c p.2) (up i) + K.c p.1 (up i) * K.c p.2 0).sum
      / 2 ^ 60 * N.q i / 2 ^ 26 + if F = .nil ∧ down i = 0 then N.close i else 0

/-- What is taken away for all cuts with more than `t` trees on the right. Each product is rounded by itself. -/
def Columns.taken (t : ℕ) (F : Domino.Forest) (i : Mask) : ℕ :=
  (if t < trees F then K.descend .nil (K.Y 0 F) i / 2 ^ 60 else 0) +
    ∑ j ∈ Ioo t (trees F), K.descend (front j F) (K.Y 0 (rear j F)) i / 2 ^ 60

/-- The rounded value of `partialSum t F i`. For `t = 0` it belongs to `child F i`. -/
def Columns.part (t : ℕ) (F : Domino.Forest) (i : Mask) : ℕ := K.Y 0 F i - K.taken t F i

/-- The rounded token for the gap values `Y n F`. Nine openings lead to the state 511. -/
def Columns.token (n : ℕ) (F : Domino.Forest) : ℕ → Mask → ℕ
  | 0, _ => K.Y n F 510
  | m + 1, i => (Columns.token n F m (up i) * N.q i + K.Y n F (down i) * (2 ^ 26 - N.q i)) / 2 ^ 26

/-- The rounded values of a gap with the argument `f`, if the values are `Y n F`. -/
def Columns.gapOf (n : ℕ) (F : Domino.Forest) (f : ℕ) (i : Mask) : ℕ := (f * N.α + K.token N n F 9 i * N.s) / 2 ^ 26

/-- The first function plus `1/2`, with the allowance `2^34`. -/
def Columns.start (F : Domino.Forest) (i : Mask) : ℕ :=
  K.part 0 F i + 2 ^ 59 + 2 ^ 34 - N.r (before 1 F) * K.part 0 (trim F) i / 2 ^ 26

/-- The gap values `Y n F` after `j` descents. -/
def Columns.power (n : ℕ) (F : Domino.Forest) : ℕ → Mask → ℕ
  | 0, i => K.Y n F i
  | j + 1, i => K.descend .nil (Columns.power n F j) i / 2 ^ 60

/-- Upper values for the probability of `j` descents. -/
def Columns.chance : ℕ → Mask → ℕ
  | 0, _ => 2 ^ 60
  | j + 1, i => K.descend .nil (Columns.chance j) i / 2 ^ 60 + 1

/-- The function after the gap `n`, plus `1/2`. Subtraction stops at zero. -/
def Columns.next (n : ℕ) (F : Domino.Forest) (i : Mask) : ℕ :=
  K.Y n F i + 2 ^ 24 + (Icc 1 9).sup fun j => K.chance j i / 2 + 2 ^ 20 - K.power n F j i

/-! ## The equations -/

/-- What the tests of the ranges, of the first descents and of survival say. -/
structure StartEquations : Prop where
  C_le : ∀ g F i, size F ≤ 8 → fall g i ≠ 0 → K.C g F i ≤ 2 ^ 59
  c_le : ∀ F i, size F ≤ 8 → K.c F i ≤ 2 ^ 59
  Y_le : ∀ n F i, n ≤ 7 → size F ≤ 9 → Site i → K.Y n F i ≤ 2 ^ 60
  /-- The value for the end state 0 is at most `1/2 (2/3)^|F|` at the sites. -/
  c_site : ∀ F i, size F ≤ 8 → Site i → K.c F i * 3 ^ size F ≤ 2 ^ 59 * 2 ^ size F
  C_odd : ∀ g F i, size F ≤ 8 → ¬ Site i → fall g i ≠ 0 → K.C g F i = K.first N g F i
  C_nil : ∀ g i, Site i → fall g i ≠ 0 → K.C g .nil i = K.first N g .nil i
  C_node : ∀ g A B i, size (.node A B) ≤ 8 → Site i → fall g i ≠ 0 →
    K.C g (.node A B) i = K.C g (A.join B) i * N.α / 2 ^ 26 + K.first N g (.node A B) i
  c_odd : ∀ F i, size F ≤ 8 → ¬ Site i → K.c F i = K.firstZero N F i
  c_nil : ∀ i, Site i → K.c .nil i = K.firstZero N .nil i
  c_node : ∀ A B i, size (.node A B) ≤ 8 → Site i →
    K.c (.node A B) i = K.c (A.join B) i * N.α / 2 ^ 26 + K.firstZero N (.node A B) i
  /-- No partial sum is negative. -/
  taken_le : ∀ t F i, size F ≤ 9 → Site i → K.taken t F i ≤ K.Y 0 F i
  Y_nil : ∀ i, Site i → K.Y 0 .nil i = 2 ^ 60
  Y_root : ∀ t F i, size F ≤ 8 → t ≤ trees F → Site i → K.Y 0 (root t F) i = K.gapOf N 0 (root t F) (K.part t F i) i
  /-- The first function plus `1/2` lies between 0 and 1. -/
  start_nonneg : ∀ F i, F ≠ .nil → size F ≤ 9 → Site i →
    N.r (before 1 F) * K.part 0 (trim F) i / 2 ^ 26 ≤ K.part 0 F i + 2 ^ 59 + 2 ^ 34
  start_le : ∀ F i, F ≠ .nil → size F ≤ 9 → Site i → K.start N F i ≤ 2 ^ 60
  Y_one : ∀ F i, F ≠ .nil → size F ≤ 9 → Site i → K.Y 1 F i = K.gapOf N 1 F (K.start N F i) i

/-- What the tests of the seven gaps say. -/
structure GapEquations : Prop where
  /-- One descent over the empty forest has probability at most 1. -/
  row_le : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60
  next_le : ∀ n F i, 1 ≤ n → n ≤ 6 → F ≠ .nil → size F ≤ 9 → Site i → K.next n F i ≤ 2 ^ 60
  Y_next : ∀ n F i, 1 ≤ n → n ≤ 6 → F ≠ .nil → size F ≤ 9 → Site i → K.Y (n + 1) F i = K.gapOf N (n + 1) F (K.next n F i) i
  last : ∀ F i, F ≠ .nil → size F ≤ 9 → Site i → K.next 7 F i ≤ 2 ^ 59

/-! ## The stored numbers of the packed check -/

/-- The value of the forest `F` in a long number with 128 bits for each forest. -/
def value (x : ℕ) (F : Domino.Forest) : ℕ := x / 2 ^ (128 * place F) % 2 ^ 128

end Growth1324.Upper
