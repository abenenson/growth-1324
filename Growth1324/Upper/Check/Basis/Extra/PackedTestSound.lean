import Growth1324.Upper.Check.Basis.Extra.PackedTest

/-! The packed site test is the shared site test `ExtraShare.site` over 48 columns, together
with its width check.

A joined word is linear in its lanes, so each packed sum is the join of the 48 sums of
`ExtraShare.walked`. The width check `fits` keeps every lane below its top bit. Then one subtraction
compares all lanes. -/

set_option exponentiation.threshold 512

namespace ExtraSites
open ExtraShare PayWalk
open P9Leaf (force each field)
open Decode (join join_succ join_lt field_join field_def force_eq)

/-! ### Joined words are linear -/

section Join
variable {b : ℕ}

theorem join_add (f g : ℕ → ℕ) : ∀ n, join b f n + join b g n = join b (fun j => f j + g j) n
  | 0 => rfl
  | n+1 => by
      rw [join_succ,join_succ,join_succ,← join_add f g n]
      ring

theorem join_mul (c : ℕ) (f : ℕ → ℕ) : ∀ n, c * join b f n = join b (fun j => c * f j) n
  | 0 => rfl
  | n+1 => by
      rw [join_succ,join_succ,← join_mul c f n]
      ring

theorem mul_join (c : ℕ) (f : ℕ → ℕ) : ∀ n, join b f n * c = join b (fun j => f j * c) n
  | 0 => Nat.zero_mul c
  | n+1 => by
      rw [join_succ,join_succ,← mul_join c f n]
      ring

theorem join_congr {f g : ℕ → ℕ} : ∀ {n : ℕ}, (∀ j, j < n → f j = g j) → join b f n = join b g n
  | 0, _ => rfl
  | n+1, h => by
      rw [join_succ,join_succ,join_congr fun j hj => h j (Nat.lt_succ_of_lt hj),
        h n (Nat.lt_succ_self n)]

theorem lane_bit {f : ℕ → ℕ} {n j c : ℕ} (h : ∀ i, i < n → f i < 2^b) (hj : j < n) (hc : c < b) :
    (join b f n).testBit (b*j+c) = (f j).testBit c := by
  rw [← field_join h hj,field_def,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [hc,decide_true,Bool.true_and]

theorem bit_index {f : ℕ → ℕ} {n p : ℕ} (h : ∀ i, i < n → f i < 2^b)
    (hp : (join b f n).testBit p = true) : p < b*n := by
  by_contra g
  have small : join b f n < 2^p := (join_lt h).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_not_lt g))
  rw [Nat.testBit_lt_two_pow small] at hp
  exact Bool.false_ne_true hp

end Join

theorem pile_dot (ρ : ℕ → Row) (y : Row) :
    (pile ρ).dot y = join 448 (fun j => (ρ j).dot y) 48 := by
  simp only [Row.dot,pile,Nat.add_eq,Nat.mul_eq,mul_join,join_add]

theorem mul_ones (c : ℕ) : c * ones = join 448 (fun _ => c) 48 :=
  (join_mul c (fun _ => 1) 48).trans (join_congr fun _ _ => Nat.mul_one c)

/-! ### One subtraction compares 48 lanes -/

theorem lane_iff {T l r : ℕ} (hl : l < T) : T ≤ r + T - l ↔ l ≤ r := by omega

theorem below_iff {L R : ℕ → ℕ} (hL : ∀ j, j < 48 → L j < 2^447) (hR : ∀ j, j < 48 → R j < 2^447) :
    below tops (join 448 L 48) (join 448 R 48) = true ↔ ∀ j, j < 48 → L j ≤ R j := by
  have two : (2:ℕ)^448 = 2^447 + 2^447 := by rw [← two_mul,← pow_succ']
  have hT : ∀ i, i < 48 → (fun _ : ℕ => (2:ℕ)^447) i < 2^448 := fun _ _ =>
    Nat.pow_lt_pow_right (by decide) (by decide)
  have t : tops = join 448 (fun _ => (2:ℕ)^447) 48 := rfl
  have e : join 448 R 48 + tops - join 448 L 48 = join 448 (fun j => R j + 2^447 - L j) 48 := by
    have s : join 448 L 48 + join 448 (fun j => R j + 2^447 - L j) 48 = join 448 R 48 + tops := by
      rw [t,join_add,join_add]
      refine join_congr fun i hi => ?_
      have := hL i hi
      exact Nat.add_sub_cancel' (this.le.trans (Nat.le_add_left _ _))
    exact Nat.sub_eq_of_eq_add' s.symm
  have hD : ∀ i, i < 48 → (fun j => R j + 2^447 - L j) i < 2^448 := fun i hi => by
    have := hR i hi
    rw [two]
    exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right this _)
  have b : below tops (join 448 L 48) (join 448 R 48) = true ↔
      join 448 (fun j => R j + 2^447 - L j) 48 &&& tops = tops := by
    rw [← e]
    exact iff_of_eq Nat.beq_eq
  rw [b]
  constructor
  · intro h j hj
    have z := congrArg (fun w => Nat.testBit w (448*j+447)) h
    have one : tops.testBit (448*j+447) = true := by
      rw [t,lane_bit hT hj (by decide)]
      exact Nat.testBit_two_pow_self
    simp only [Nat.testBit_and,one,Bool.and_true] at z
    rw [lane_bit hD hj (by decide)] at z
    exact (lane_iff (hL j hj)).mp (Nat.ge_two_pow_of_testBit z)
  · intro h
    refine Nat.eq_of_testBit_eq fun p => ?_
    rw [Nat.testBit_and]
    by_cases hp : tops.testBit p = true
    swap
    · rw [Bool.eq_false_iff.mpr hp,Bool.and_false]
    have lt : p < 448*48 := bit_index hT (t ▸ hp)
    obtain ⟨j,c,hj,hc,rfl⟩ : ∃ j c, j < 48 ∧ c < 448 ∧ p = 448*j+c :=
      ⟨p/448,p%448,by omega,by omega,by omega⟩
    rw [hp,Bool.and_true]
    rw [t,lane_bit hT hj hc] at hp
    have hc' : c = 447 := by
      have w : Nat.testBit (2^447) c = true := hp
      rw [Nat.testBit_two_pow] at w
      exact (of_decide_eq_true w).symm
    subst hc'
    rw [lane_bit hD hj hc]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ((lane_iff (hL j hj)).mpr (h j hj))
      (hD j hj)

/-! ### Reading the load -/

theorem held_eq {α : Type} (x : Row) (K : Row → α) : held x K = K x := by
  unfold held
  simp only [force_eq]

theorem fetch_eq (y : Row) (K : Row → Bool) : fetch y K = (y.over && K y.lift) := by
  unfold fetch
  simp only [held_eq]

theorem widen_eq {α : Type} (P : ℕ → Entry) (K : Wide → α) : widen P K = K (wideOf P) := by
  unfold widen
  simp only [held_eq,force_eq]
  rfl

/-- The load of a site, from its row, the rows of its closes and their weights. -/
def loadOf (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) : Load :=
  let p1 := a 0
  let p2 := Nat.mul p1 (a 1)
  let p3 := Nat.mul p2 (a 2)
  let p4 := Nat.mul p3 (a 3)
  let p5 := Nat.mul p4 (a 4)
  let p6 := Nat.mul p5 (a 5)
  let p7 := Nat.mul p6 (a 6)
  let p8 := Nat.mul p7 (a 7)
  let p9 := Nat.mul p8 (a 8)
  let p10 := Nat.mul p9 (a 9)
  ⟨x,D 0,D 1,D 2,D 3,D 4,D 5,D 6,D 7,D 8,D 9,D 10,close 1 (a 0) 9,close p1 (a 1) 8,close p2 (a 2) 7,
    close p3 (a 3) 6,close p4 (a 4) 5,close p5 (a 5) 4,close p6 (a 6) 3,close p7 (a 7) 2,
    close p8 (a 8) 1,close p9 (a 9) 0,Nat.mul 649613804 p10⟩

theorem load_iff {n : ℕ} {u : Fin n → Row} {i : Fin n} {w : Walk n} {K : Load → Bool} :
    load u i w K = true ↔ (u i).over = true ∧
      (∀ t : Fin 11, (u w.cells[t.val].1).over = true) ∧
        K (loadOf (u i).lift (feat u w) (weight w)) = true := by
  unfold load
  simp only [fetch_eq,force_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨ox,o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,hK⟩
    refine ⟨ox,fun t => ?_,hK⟩
    fin_cases t
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
    · exact o5
    · exact o6
    · exact o7
    · exact o8
    · exact o9
    · exact o10
  · rintro ⟨ox,o,hK⟩
    exact ⟨ox,o 0,o 1,o 2,o 3,o 4,o 5,o 6,o 7,o 8,o 9,o 10,hK⟩

/-! ### The packed sums are the joined sums of the shared test -/

/-- The sum at reserve `r`. -/
def Load.part (s : Load) (e : Entry) : ℕ → ℕ
  | 0 => s.a0 e
  | 1 => s.a1 e
  | 2 => s.a2 e
  | 3 => s.a3 e
  | 4 => s.a4 e
  | 5 => s.a5 e
  | 6 => s.a6 e
  | _ => s.a7 e

theorem part_walked (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) (e : Entry) {r : ℕ} (hr : r < 8) :
    (loadOf x D a).part e r = walked (frame x D a) e r := by
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Load.part,Load.a0,Load.a1,Load.a2,Load.a3,Load.a4,Load.a5,Load.a6,Load.a7,Load.t0,
      Load.t1,Load.t2,Load.t3,Load.t4,Load.t5,Load.t6,Load.t7,Load.t8,Load.t9,Load.t10,loadOf,
      walked,frame,ExtraShare.part,close,Row.dot_scale,Row.dot_plus,Nat.add_eq,Nat.mul_eq]

theorem part_join (s : Load) (P : ℕ → Entry) {r : ℕ} (hr : r < 8) :
    s.part (basisOf P) r = join 448 (fun j => s.part (P j) r) 48 := by
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Load.part,Load.a0,Load.a1,Load.a2,Load.a3,Load.a4,Load.a5,Load.a6,Load.a7,Load.t0,
      Load.t1,Load.t2,Load.t3,Load.t4,Load.t5,Load.t6,Load.t7,Load.t8,Load.t9,Load.t10,basisOf,
      pile_dot,Nat.add_eq,Nat.mul_eq,join_mul,join_add]

/-! ### Width -/

/-- The seven stored entries are below `2^64`. -/
def Small (x : Row) : Prop := x.c0 < 2^64 ∧ x.c1 < 2^64 ∧ x.c2 < 2^64 ∧ x.c3 < 2^64 ∧
  x.c4 < 2^64 ∧ x.c5 < 2^64 ∧ x.c6 < 2^64

theorem dot_small {x : Row} (h : Small x) (y : Row) : x.dot y ≤ 2^64 * y.mass := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  have g0 := Nat.mul_le_mul_right y.c0 h0.le
  have g1 := Nat.mul_le_mul_right y.c1 h1.le
  have g2 := Nat.mul_le_mul_right y.c2 h2.le
  have g3 := Nat.mul_le_mul_right y.c3 h3.le
  have g4 := Nat.mul_le_mul_right y.c4 h4.le
  have g5 := Nat.mul_le_mul_right y.c5 h5.le
  have g6 := Nat.mul_le_mul_right y.c6 h6.le
  simp only [Row.dot,Row.mass,Nat.add_eq,Nat.mul_eq,Nat.mul_add]
  exact Nat.add_le_add g0 (Nat.add_le_add g1 (Nat.add_le_add g2 (Nat.add_le_add g3
    (Nat.add_le_add g4 (Nat.add_le_add g5 g6)))))

theorem term_small (c : ℕ) {x : Row} (h : Small x) (y : Row) :
    c * x.dot y ≤ 2^64 * (c * y.mass) := by
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left c (dot_small h y)

theorem get_le (x : Row) (k : ℕ) : x.get k ≤ x.mass := by
  rcases k with _|_|_|_|_|_|k <;> simp only [Row.get,Row.mass,Nat.add_eq] <;> omega

/-- Steps 1 to 10 with any small rows. -/
theorem tail_small (s : Load) {w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Row} (h1 : Small w1)
    (h2 : Small w2) (h3 : Small w3) (h4 : Small w4) (h5 : Small w5) (h6 : Small w6)
    (h7 : Small w7) (h8 : Small w8) (h9 : Small w9) (h10 : Small w10) :
    s.c1 * w1.dot s.d1 + (s.c2 * w2.dot s.d2 + (s.c3 * w3.dot s.d3 + (s.c4 * w4.dot s.d4 +
      (s.c5 * w5.dot s.d5 + (s.c6 * w6.dot s.d6 + (s.c7 * w7.dot s.d7 + (s.c8 * w8.dot s.d8 +
        (s.c9 * w9.dot s.d9 + s.c10 * w10.dot s.d10)))))))) ≤ 2^64 * s.m1 := by
  simp only [Load.m1,Nat.add_eq,Nat.mul_eq,Nat.mul_add]
  exact Nat.add_le_add (term_small _ h1 _) (Nat.add_le_add (term_small _ h2 _)
    (Nat.add_le_add (term_small _ h3 _) (Nat.add_le_add (term_small _ h4 _)
      (Nat.add_le_add (term_small _ h5 _) (Nat.add_le_add (term_small _ h6 _)
        (Nat.add_le_add (term_small _ h7 _) (Nat.add_le_add (term_small _ h8 _)
          (Nat.add_le_add (term_small _ h9 _) (term_small _ h10 _)))))))))

theorem all_small (s : Load) {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Row} (h0 : Small w0)
    (h1 : Small w1) (h2 : Small w2) (h3 : Small w3) (h4 : Small w4) (h5 : Small w5)
    (h6 : Small w6) (h7 : Small w7) (h8 : Small w8) (h9 : Small w9) (h10 : Small w10) :
    s.c0 * w0.dot s.d0 + (s.c1 * w1.dot s.d1 + (s.c2 * w2.dot s.d2 + (s.c3 * w3.dot s.d3 +
      (s.c4 * w4.dot s.d4 + (s.c5 * w5.dot s.d5 + (s.c6 * w6.dot s.d6 + (s.c7 * w7.dot s.d7 +
        (s.c8 * w8.dot s.d8 + (s.c9 * w9.dot s.d9 + s.c10 * w10.dot s.d10))))))))) ≤
          2^64 * s.m0 := by
  have e : 2^64 * s.m0 = 2^64 * (s.c0 * s.d0.mass) + 2^64 * s.m1 := by
    rw [← Nat.mul_add]
    rfl
  rw [e]
  exact Nat.add_le_add (term_small _ h0 _) (tail_small s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)

theorem m1_le (s : Load) : s.m1 ≤ s.m0 := Nat.le_add_left _ _

theorem part_small (s : Load) {e : Entry} (h : ∀ r, Small (e.row r)) {r : ℕ} (hr : r < 8) :
    s.part e r ≤ 2^64 * s.m0 := by
  have h0 : Small e.r0 := h 0
  have h1 : Small e.r1 := h 1
  have h2 : Small e.r2 := h 2
  have h3 : Small e.r3 := h 3
  have h4 : Small e.r4 := h 4
  have h5 : Small e.r5 := h 5
  have h7 : Small e.r7 := h 7
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Load.part,Load.a0,Load.a1,Load.a2,Load.a3,Load.a4,Load.a5,Load.a6,Load.a7,Load.t0,
      Load.t1,Load.t2,Load.t3,Load.t4,Load.t5,Load.t6,Load.t7,Load.t8,Load.t9,Load.t10,Nat.add_eq,
      Nat.mul_eq]
  · exact (tail_small s h0 h1 h2 h3 h4 h5 h7 h7 h7 h7).trans (Nat.mul_le_mul_left _ (m1_le s))
  · exact all_small s h0 h1 h2 h3 h4 h5 h7 h7 h7 h7 h7
  · exact all_small s h1 h2 h3 h4 h5 h7 h7 h7 h7 h7 h7
  · exact all_small s h2 h3 h4 h5 h7 h7 h7 h7 h7 h7 h7
  · exact all_small s h3 h4 h5 h7 h7 h7 h7 h7 h7 h7 h7
  · exact all_small s h4 h5 h7 h7 h7 h7 h7 h7 h7 h7 h7
  · exact all_small s h5 h7 h7 h7 h7 h7 h7 h7 h7 h7 h7
  · exact all_small s h7 h7 h7 h7 h7 h7 h7 h7 h7 h7 h7

theorem own_dot (e : Entry) (r : ℕ) (x : Row) :
    (own e r).dot x = cond (Nat.beq e.owner r) (x.get e.axis) 0 := by
  unfold own
  cases Nat.beq e.owner r
  · simp only [Bool.cond_false,Row.dot,Nat.add_eq,Nat.mul_eq,Nat.zero_mul,Nat.add_zero]
  · generalize e.axis = k
    rcases k with _|_|_|_|_|_|k <;>
      simp only [Bool.cond_true,unit,Row.get,Row.dot,Nat.add_eq,Nat.mul_eq,Nat.zero_mul,
        Nat.one_mul,Nat.add_zero,Nat.zero_add]

theorem own_le (e : Entry) (r : ℕ) (x : Row) : (own e r).dot x ≤ x.mass := by
  rw [own_dot]
  cases Nat.beq e.owner r
  · exact Nat.zero_le _
  · exact get_le _ _

theorem room_left {K M c a p q T : ℕ} (f : K*M + 2^64*(p+q) < T) (hc : c ≤ M) (ha : a ≤ 2^64*p) :
    K*c + (a + 2^63*q) < T := by
  have := Nat.mul_le_mul_left K hc
  omega

theorem room_right {K M y m G k p T : ℕ} (f : K*M + 2^64*(p+G*m) < T) (hy : y ≤ 2^64*m)
    (hk : k ≤ p) : y*G + 2^63*k < T := by
  have g : y*G ≤ 2^64*(G*m) := by
    refine (Nat.mul_le_mul_right G hy).trans_eq ?_
    ring
  omega

/-! ### The packed test is the shared test -/

-- From here on the elaborator does not evaluate the two constant words.
attribute [local irreducible] tops ones

/-- The comparison with all its constants as variables, so that no large number is evaluated. -/
theorem pack_iff {o ρ : ℕ → Row} {x : Row} {A : ℕ → ℕ} {K G F k : ℕ}
    (hL : ∀ j, j < 48 → K * (o j).dot x + (A j + F) < 2^447)
    (hR : ∀ j, j < 48 → (ρ j).dot x * G + k < 2^447) :
    below tops (Nat.add (Nat.mul K ((pile o).dot x)) (Nat.add (join 448 A 48) (Nat.mul F ones)))
      (Nat.add (Nat.mul ((pile ρ).dot x) G) (Nat.mul k ones)) = true ↔
        ∀ j, j < 48 → K * (o j).dot x + (A j + F) ≤ (ρ j).dot x * G + k := by
  simp only [Nat.add_eq,Nat.mul_eq,pile_dot,mul_ones,join_mul,mul_join,join_add]
  exact below_iff hL hR

theorem line_def (W : Wide) (s : Load) (f k : ℕ) (o y : Row) (a : ℕ) : line W s f k o y a =
    below W.top (Nat.add (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 300)) (o.dot s.x))
      (Nat.add a (Nat.mul f W.one))) (Nat.add (Nat.mul (y.dot s.x) (Nat.pow 2 330))
        (Nat.mul k W.one)) := rfl

theorem wide_top (P : ℕ → Entry) : (wideOf P).top = tops := rfl
theorem wide_one (P : ℕ → Entry) : (wideOf P).one = ones := rfl

theorem lines_def (W : Wide) (s : Load) : lines W s = (fits s &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m1) W.o0 W.e.r0 (s.a0 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o1 W.e.r1 (s.a1 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o2 W.e.r2 (s.a2 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o3 W.e.r3 (s.a3 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o4 W.e.r4 (s.a4 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o5 W.e.r5 (s.a5 W.e) &&
    (line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o6 W.e.r6 (s.a6 W.e) &&
      line W s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) s.m0) W.o7 W.e.r7
        (s.a7 W.e)))))))))  := by
  unfold lines
  simp only [force_eq]

theorem column_def (s : Frame) (e : Entry) (x : ℕ) (hx : x = Nat.mul (Nat.mul 466333689655611883520
    (Nat.pow 2 (Nat.mul 30 10))) (s.x.get e.axis)) : ExtraShare.column s e =
      (cell s e x 0 e.r0 s.k0 && (cell s e x 1 e.r1 s.k1 && (cell s e x 2 e.r2 s.k1 &&
        (cell s e x 3 e.r3 s.k1 && (cell s e x 4 e.r4 s.k1 && (cell s e x 5 e.r5 s.k1 &&
          (cell s e x 6 e.r6 s.k1 && cell s e x 7 e.r7 s.k1))))))) := by
  subst hx
  rfl

theorem and8 {b0 b1 b2 b3 b4 b5 b6 b7 : Bool} :
    (b0 && (b1 && (b2 && (b3 && (b4 && (b5 && (b6 && b7))))))) = true ↔ b0 = true ∧ b1 = true ∧
      b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true := by
  simp only [Bool.and_eq_true]

/-- One packed line is the inequality of every column. -/
theorem line_iff{P : ℕ → Entry} {s : Load} {k r : ℕ} (hr : r < 8) {ρ : ℕ → Row}
    (hρ : ∀ j, j < 48 → Small (ρ j)) (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r))
    (hf : fits s = true) (hk : k ≤ s.m0) :
    line (wideOf P) s (Nat.mul (Nat.pow 2 63) s.mx) (Nat.mul (Nat.pow 2 63) k)
      (pile fun j => own (P j) r) (pile ρ) (s.part (basisOf P) r) = true ↔ ∀ j, j < 48 →
        Nat.mul 466333689655611883520 (Nat.pow 2 300) * (own (P j) r).dot s.x +
          (s.part (P j) r + 2^63 * s.mx) ≤ (ρ j).dot s.x * 2^330 + 2^63 * k := by
  unfold fits at hf
  have f : Nat.mul 466333689655611883520 (Nat.pow 2 300) * s.x.mass +
      2^64 * (s.m0 + 2^330 * s.x.mass) < 2^447 := Nat.blt_eq.mp hf
  rw [line_def,wide_top,wide_one,part_join s P hr]
  exact pack_iff (fun j hj => room_left f (own_le _ _ _) (part_small s (small j hj) hr))
    (fun j hj => room_right f (dot_small (hρ j hj) _) hk)

theorem mass_all (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) :
    (frame x D a).t0.mass = (loadOf x D a).m0 := by
  simp only [frame,loadOf,Load.m0,Load.m1,ExtraShare.part,close,Row.mass_plus,Row.mass_scale,
    Nat.add_eq,Nat.mul_eq]

theorem mass_tail (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) :
    (frame x D a).t1.mass = (loadOf x D a).m1 := by
  simp only [frame,loadOf,Load.m1,ExtraShare.part,close,Row.mass_plus,Row.mass_scale,Nat.add_eq,
    Nat.mul_eq]

theorem frame_k0 (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) :
    (frame x D a).k0 = Nat.mul 9223372036854775808 (frame x D a).t1.mass := by
  simp only [frame]

theorem frame_k1 (x : Row) (D : Fin 11 → Row) (a : Fin 11 → ℕ) :
    (frame x D a).k1 = Nat.mul 9223372036854775808 (frame x D a).t0.mass := by
  simp only [frame]

theorem cond_mul(b : Bool) (K g : ℕ) : cond b (K * g) 0 = K * cond b g 0 := by
  cases b
  · rfl
  · rfl

/-- One packed line is the cell of every column. -/
theorem cell_iff {P : ℕ → Entry} {x : Row} {D : Fin 11 → Row} {a : Fin 11 → ℕ} {k q r : ℕ}
    (hr : r < 8) {ρ : ℕ → Row} (hρ : ∀ j, j < 48 → Small (ρ j))
    (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r)) (hf : fits (loadOf x D a) = true)
    (hk : k ≤ (loadOf x D a).m0) (hq : q = Nat.mul 9223372036854775808 k) :
    line (wideOf P) (loadOf x D a) (Nat.mul (Nat.pow 2 63) (loadOf x D a).mx)
      (Nat.mul (Nat.pow 2 63) k) (pile fun j => own (P j) r) (pile ρ)
        ((loadOf x D a).part (basisOf P) r) = true ↔ ∀ j, j < 48 →
    cell (frame x D a) (P j) (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 (Nat.mul 30 10)))
      ((frame x D a).x.get (P j).axis)) r (ρ j) q = true := by
  refine (line_iff hr hρ small hf hk).trans (forall_congr' fun j => forall_congr' fun _ => ?_)
  have kf : (frame x D a).kf = 2^63 * (loadOf x D a).mx :=
    congrArg (Nat.mul 9223372036854775808) (Row.mass_scale x (Nat.pow 2 (Nat.mul 30 11)))
  have y : (ρ j).dot (frame x D a).f = (ρ j).dot x * 2^330 :=
    (Row.dot_scale (ρ j) x (Nat.pow 2 (Nat.mul 30 11))).trans (Nat.mul_comm _ _)
  have o : cond (Nat.beq (P j).owner r) (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2
      (Nat.mul 30 10))) ((frame x D a).x.get (P j).axis)) 0 =
        Nat.mul 466333689655611883520 (Nat.pow 2 300) *
          cond (Nat.beq (P j).owner r) (x.get (P j).axis) 0 := cond_mul _ _ _
  unfold cell
  rw [own_dot,part_walked x D a (P j) hr,kf,y,hq,o]
  exact (iff_of_eq Nat.ble_eq).symm

theorem lines_iff {P : ℕ → Entry} {x : Row} {D : Fin 11 → Row} {a : Fin 11 → ℕ}
    (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r)) :
    lines (wideOf P) (loadOf x D a) = true ↔ fits (loadOf x D a) = true ∧
      ∀ j, j < 48 → ExtraShare.column (frame x D a) (P j) = true := by
  have k0 : (frame x D a).k0 = Nat.mul 9223372036854775808 (loadOf x D a).m1 := by
    rw [frame_k0,mass_tail]
  have k1 : (frame x D a).k1 = Nat.mul 9223372036854775808 (loadOf x D a).m0 := by
    rw [frame_k1,mass_all]
  rw [lines_def,Bool.and_eq_true]
  refine and_congr_right fun hf => and8.trans ?_
  have c0 := cell_iff (r := 0) (ρ := fun j => (P j).r0) (by decide) (fun j hj => small j hj 0)
    small hf (m1_le _) k0
  have c1 := cell_iff (r := 1) (ρ := fun j => (P j).r1) (by decide) (fun j hj => small j hj 1)
    small hf le_rfl k1
  have c2 := cell_iff (r := 2) (ρ := fun j => (P j).r2) (by decide) (fun j hj => small j hj 2)
    small hf le_rfl k1
  have c3 := cell_iff (r := 3) (ρ := fun j => (P j).r3) (by decide) (fun j hj => small j hj 3)
    small hf le_rfl k1
  have c4 := cell_iff (r := 4) (ρ := fun j => (P j).r4) (by decide) (fun j hj => small j hj 4)
    small hf le_rfl k1
  have c5 := cell_iff (r := 5) (ρ := fun j => (P j).r5) (by decide) (fun j hj => small j hj 5)
    small hf le_rfl k1
  have c6 := cell_iff (r := 6) (ρ := fun j => (P j).r6) (by decide) (fun j hj => small j hj 6)
    small hf le_rfl k1
  have c7 := cell_iff (r := 7) (ρ := fun j => (P j).r7) (by decide) (fun j hj => small j hj 7)
    small hf le_rfl k1
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ j hj
    exact (column_def _ _ _ rfl).trans (and8.mpr ⟨c0.mp h0 j hj,c1.mp h1 j hj,c2.mp h2 j hj,
      c3.mp h3 j hj,c4.mp h4 j hj,c5.mp h5 j hj,c6.mp h6 j hj,c7.mp h7 j hj⟩)
  · intro h
    have g := fun j hj => and8.mp ((column_def (frame x D a) (P j) _ rfl).symm.trans (h j hj))
    exact ⟨c0.mpr fun j hj => (g j hj).1,c1.mpr fun j hj => (g j hj).2.1,
      c2.mpr fun j hj => (g j hj).2.2.1,c3.mpr fun j hj => (g j hj).2.2.2.1,
      c4.mpr fun j hj => (g j hj).2.2.2.2.1,c5.mpr fun j hj => (g j hj).2.2.2.2.2.1,
      c6.mpr fun j hj => (g j hj).2.2.2.2.2.2.1,c7.mpr fun j hj => (g j hj).2.2.2.2.2.2.2⟩

/-- **The packed site test is the shared site test together with its width check,** for
basis entries below `2^64`. It accepts no site that the shared test refuses. -/
theorem wide_iff {n : ℕ} {u : Fin n → Row} {P : ℕ → Entry}
    (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r)) {i : Fin n} {w : Walk n} :
    wideSite (wideOf P) u i w = true ↔ ExtraShare.site u P 48 i w = true ∧
      fits (loadOf (u i).lift (feat u w) (weight w)) = true := by
  unfold wideSite
  rw [load_iff,lines_iff small,ExtraShare.site,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.all_eq_true]
  constructor
  · rintro ⟨ox,od,hf,hc⟩
    refine ⟨⟨ox,fun t _ => od t,fun j hj => ?_⟩,hf⟩
    rw [Function.comp_apply]
    exact hc j (List.mem_range.mp hj)
  · rintro ⟨⟨ox,od,hc⟩,hf⟩
    refine ⟨ox,fun t => od t (List.mem_finRange t),hf,fun j hj => ?_⟩
    have c := hc j (List.mem_range.mpr hj)
    rw [Function.comp_apply] at c
    exact c

theorem wide_sound {n : ℕ} {u : Fin n → Row} {P : ℕ → Entry}
    (small : ∀ j, j < 48 → ∀ r, Small ((P j).row r)) {i : Fin n} {w : Walk n}
    (h : wideSite (wideOf P) u i w = true) : ExtraShare.site u P 48 i w = true :=
  ((wide_iff small).mp h).1

end ExtraSites
