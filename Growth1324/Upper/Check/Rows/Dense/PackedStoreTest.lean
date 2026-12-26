import Growth1324.Upper.Check.Rows.Dense.NoCarry

/-! The packed row test equals the signed one, for all raw words.

`packed_eq_signed` has two premises: the closed width check `Lanes.ok`, and at most 48 extra
columns per slot. Nothing is assumed about the raw words themselves. No row is evaluated. -/
namespace P9Leaf
open Finset
/- `2^11520` and `2^7680` occur as extents of the raw words. -/
set_option exponentiation.threshold 12000

/-! ### Loops -/

theorem force_eq {α : Type} (k : ℕ) (f : ℕ → α) : force k f = f k := by
  cases k <;> rfl

theorem sumZ_eq (f : ℕ → ℤ) : ∀ n, sumZ f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n+1 => by
      rw [sum_range_succ, ← sumZ_eq f n]
      rfl

theorem each_iff {p : ℕ → Bool} : ∀ {n : ℕ}, each p n = true ↔ ∀ i, i < n → p i = true
  | 0 => iff_of_true rfl fun _ h => absurd h (Nat.not_lt_zero _)
  | n+1 => by
      change (p n && each p n) = true ↔ _
      rw [Bool.and_eq_true, each_iff]
      constructor
      · rintro ⟨a, b⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact b i h
        · exact a
      · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem addFrom_eq (f : ℕ → ℕ → ℕ) : ∀ (xs : List ℕ) (i : ℕ),
    addFrom f xs i = ∑ l ∈ range xs.length, f (i+l) (nth xs l)
  | [], _ => rfl
  | a :: xs, i => by
      rw [List.length_cons, sum_range_succ']
      change f i a + addFrom f xs (i+1) =
        ∑ l ∈ range xs.length, f (i+(l+1)) (nth xs l) + f i a
      rw [addFrom_eq f xs (i+1), Nat.add_comm (f i a)]
      refine congrArg (· + f i a) (sum_congr rfl fun l _ => ?_)
      rw [show i+1+l = i+(l+1) by omega]

theorem sumFrom_eq (f : ℕ → ℕ → ℤ) : ∀ (xs : List ℕ) (i : ℕ),
    sumFrom f xs i = ∑ l ∈ range xs.length, f (i+l) (nth xs l)
  | [], _ => rfl
  | a :: xs, i => by
      rw [List.length_cons, sum_range_succ']
      change f i a + sumFrom f xs (i+1) =
        ∑ l ∈ range xs.length, f (i+(l+1)) (nth xs l) + f i a
      rw [sumFrom_eq f xs (i+1), Int.add_comm (f i a)]
      refine congrArg (· + f i a) (sum_congr rfl fun l _ => ?_)
      rw [show i+1+l = i+(l+1) by omega]

theorem nth_getD : ∀ (xs : List ℕ) (i : ℕ), nth xs i = xs.getD i 0
  | [], _ => by rw [List.getD_nil]; rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i+1 => by
      rw [List.getD_cons_succ, ← nth_getD xs i]
      rfl

theorem nth_map {f : ℕ → ℕ} {n i : ℕ} (h : i < n) : nth ((List.range n).map f) i = f i := by
  rw [nth_getD, List.getD_eq_getElem?_getD]
  simp [h]

theorem eachFrom_congr {p q : ℕ → Slot → Bool} : ∀ {xs : List Slot} (i : ℕ),
    (∀ j, ∀ z ∈ xs, p j z = q j z) → eachFrom p xs i = eachFrom q xs i
  | [], _, _ => rfl
  | a :: xs, i, h => by
      change (p i a && eachFrom p xs (i+1)) = (q i a && eachFrom q xs (i+1))
      rw [h i a List.mem_cons_self,
        eachFrom_congr (i+1) fun j z hz => h j z (List.mem_cons_of_mem _ hz)]

theorem eachFrom_iff {p : ℕ → Slot → Bool} : ∀ {xs : List Slot} (i : ℕ),
    eachFrom p xs i = true ↔ ∀ (l : ℕ) (h : l < xs.length), p (i+l) xs[l] = true
  | [], _ => iff_of_true rfl fun _ h => absurd h (Nat.not_lt_zero _)
  | a :: xs, i => by
      change (p i a && eachFrom p xs (i+1)) = true ↔ _
      rw [Bool.and_eq_true, eachFrom_iff (i+1)]
      constructor
      · rintro ⟨h, t⟩ (_|l) hl
        · exact h
        · have := t l (Nat.lt_of_succ_lt_succ hl)
          rwa [show i+1+l = i+(l+1) by omega] at this
      · refine fun h => ⟨h 0 (Nat.succ_pos _), fun l hl => ?_⟩
        have := h (l+1) (Nat.succ_lt_succ hl)
        rwa [show i+(l+1) = i+1+l by omega] at this

theorem listGo_eq {α : Type} (f : ℕ → ℕ) (k : List ℕ → α) : ∀ (p : ℕ) (xs : List ℕ),
    listGo f k p xs = k ((List.range p).map f ++ xs)
  | 0, _ => rfl
  | p+1, xs => by
      change force (f p) (fun y => listGo f k p (y :: xs)) = _
      rw [force_eq, listGo_eq f k p, List.range_succ, List.map_append, List.append_assoc]
      rfl

theorem listed_eq {α : Type} (f : ℕ → ℕ) (k : List ℕ → α) (p : ℕ) :
    listed f k p = k ((List.range p).map f) := by
  rw [listed, listGo_eq, List.append_nil]

theorem dotGo_eq (M : ℕ) (fin : ℕ → ℕ → ℤ) : ∀ (xs : List ℕ) (a P T : ℕ),
    dotGo M fin xs a P T =
      fin (P + ∑ r ∈ range xs.length, nth xs r * ((a >>> (48*r)) &&& M))
        (T + ∑ r ∈ range xs.length, ((a >>> (48*r)) &&& M))
  | [], _, _, _ => rfl
  | X :: xs, a, P, T => by
      have s (r : ℕ) : a >>> 48 >>> (48*r) = a >>> (48*(r+1)) := by
        rw [← Nat.shiftRight_add, show 48+48*r = 48*(r+1) by ring]
      change dotGo M fin xs (a >>> 48) (P + X*(a &&& M)) (T + (a &&& M)) = _
      rw [dotGo_eq M fin xs, List.length_cons, sum_range_succ', sum_range_succ']
      simp only [s]
      change fin _ _ = fin (P + (∑ r ∈ range xs.length, nth xs r * ((a >>> (48*(r+1))) &&& M) +
        X * (a &&& M))) (T + (∑ r ∈ range xs.length, ((a >>> (48*(r+1))) &&& M) + (a &&& M)))
      congr 1 <;> ring

/-! ### Fields -/

theorem field_eq (w x i : ℕ) : field w x i = x / 2^(w*i) % 2^w := by
  change (x >>> (w*i)) % 2^w = _
  rw [Nat.shiftRight_eq_div_pow]

theorem field_lt (w x i : ℕ) : field w x i < 2^w := by
  rw [field_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem fld_eq (w x i : ℕ) : fld w x i = (field w x i : ℤ) - ((2^(w-1) : ℕ) : ℤ) :=
  Int.subNatNat_eq_coe

theorem field_trunc {w n c : ℕ} (a : ℕ) (h : c < n) :
    field w (a % 2^(w*n)) c = field w a c := by
  rw [field_eq, field_eq, trunc_lt a h]

theorem field_out {w n c : ℕ} (a : ℕ) (h : n ≤ c) : field w (a % 2^(w*n)) c = 0 := by
  rw [field_eq, trunc_ge a h]

/-! ### The inner products over 160 columns -/

theorem middle_eq (n A gu P T : ℕ) {c : ℕ} (hc : Nat.mul 160 (Nat.pow 2 118) = c) :
    middle n (A+1) gu P T =
      Int.subNatNat ((P >>> n) % (A+1) + c) (2^71 * (T % A) + gu) :=
  (congrArg (fun k => Int.subNatNat (Nat.add (Nat.mod (Nat.shiftRight P n) (A+1)) k)
    (Nat.add (Nat.mul (Nat.pow 2 71) (Nat.mod T (Nat.pred (A+1)))) gu)) hc).trans rfl

theorem dotA_eq {p m : ℕ} (hp : 1 ≤ p) (cov : 160 ≤ p*m) (room : p*m*2^120 < 2^(48*p) - 1)
    (x a : ℕ) {xs : List ℕ}
    (hx : xs = (List.range p).map fun r =>
      horner (2^(48*p)) (fun k => field 72 (x % 2^(72*160)) (p*k+r)) m) :
    dotA (48*p*(m-1)) (2^(48*p)) (comb 48 (48*p) m)
        (2^47 * (addFrom (fun _ X => X) xs 0 % (2^(48*p)-1))) xs a =
      ∑ c ∈ range 160, fld 72 x c * fld 48 a c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
  obtain ⟨A, hA⟩ : ∃ A, 2^(48*p) = A+1 :=
    ⟨2^(48*p)-1, (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm⟩
  have wide : 48 ≤ 48*p := Nat.le_mul_of_pos_right 48 hp
  have len : xs.length = p := by rw [hx, List.length_map, List.length_range]
  have words (r : ℕ) : (a % 2^(48*160)) >>> (48*r) &&& comb 48 (48*p) (n+1) =
      Low (A+1) (fun k => field 48 (a % 2^(48*160)) (p*k+r)) (n+1) := by
    rw [comb_eq (by omega), and_comb wide, ← hA]
    refine congrArg (fun f => Low (2^(48*p)) f (n+1)) (funext fun k => ?_)
    rw [field_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show 48*r + 48*p*k = 48*(p*k+r) by ring]
  have entry (r : ℕ) (hr : r ∈ range p) : nth xs r =
      horner (A+1) (fun k => field 72 (x % 2^(72*160)) (p*k+r)) (n+1) := by
    rw [hx, nth_map (mem_range.mp hr), hA]
  have big : p*(n+1)*2^120 < A := by
    rw [hA] at room
    exact room
  have cap : 160*2^120 < A := lt_of_le_of_lt (Nat.mul_le_mul_right _ cov) big
  have u0 (c : ℕ) (h : 160 ≤ c) : field 72 (x % 2^(72*160)) c = 0 := field_out x h
  have a0 (c : ℕ) (h : 160 ≤ c) : field 48 (a % 2^(48*160)) c = 0 := field_out a h
  -- the middle lane
  have hD : (∑ r ∈ range p, nth xs r *
      ((a % 2^(48*160)) >>> (48*r) &&& comb 48 (48*p) (n+1))) / (A+1)^n % (A+1) =
      ∑ c ∈ range 160, field 72 x c * field 48 a c := by
    have bound : p*((n+1)*(2^48*2^72)) ≤ A := by
      rw [← pow_add, ← Nat.mul_assoc]
      exact big.le
    rw [sum_congr rfl fun r hr => by rw [entry r hr, words r],
      middle_lane (fun r i => (field_lt 48 _ _).le) (fun r i => (field_lt 72 _ _).le) bound,
      regroup (fun c => field 72 (x % 2^(72*160)) c * field 48 (a % 2^(48*160)) c)]
    exact sum_trunc cov (fun c h => by rw [field_trunc x h, field_trunc a h])
      fun c h => by rw [a0 c h, Nat.mul_zero]
  -- the sum of the coefficients
  have hT : (∑ r ∈ range p, ((a % 2^(48*160)) >>> (48*r) &&& comb 48 (48*p) (n+1))) % A =
      ∑ c ∈ range 160, field 48 a c := by
    have e : ∑ r ∈ range p, ((a % 2^(48*160)) >>> (48*r) &&& comb 48 (48*p) (n+1)) ≡
        ∑ c ∈ range 160, field 48 a c [MOD A] := by
      rw [sum_congr rfl fun r _ => words r]
      refine (sum_mod (fun r => low_mod A _ (n+1)) p).trans ?_
      rw [regroup (fun c => field 48 (a % 2^(48*160)) c),
        sum_trunc cov (fun c h => field_trunc a h) a0]
    refine Eq.trans e (Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ cap))
    calc
      ∑ c ∈ range 160, field 48 a c ≤ ∑ _c ∈ range 160, 2^120 := sum_le_sum fun c _ =>
        (field_lt 48 a c).le.trans (Nat.pow_le_pow_right (by decide) (by decide))
      _ = 160*2^120 := by rw [sum_const, card_range, smul_eq_mul]
  -- the sum of the inputs
  have hU : addFrom (fun _ X => X) xs 0 % A = ∑ c ∈ range 160, field 72 x c := by
    have e : addFrom (fun _ X => X) xs 0 ≡ ∑ c ∈ range 160, field 72 x c [MOD A] := by
      rw [addFrom_eq, len, sum_congr rfl entry]
      refine (sum_mod (fun r => horner_mod A _ (n+1)) p).trans ?_
      rw [regroup (fun c => field 72 (x % 2^(72*160)) c),
        sum_trunc cov (fun c h => field_trunc x h) u0]
    refine Eq.trans e (Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ cap))
    calc
      ∑ c ∈ range 160, field 72 x c ≤ ∑ _c ∈ range 160, 2^120 := sum_le_sum fun c _ =>
        (field_lt 72 x c).le.trans (Nat.pow_le_pow_right (by decide) (by decide))
      _ = 160*2^120 := by rw [sum_const, card_range, smul_eq_mul]
  rw [hA, Nat.add_sub_cancel, Nat.add_sub_cancel, hU]
  change dotGo _ (middle (48*p*n) (A+1) _) xs (a % 2^(48*160)) 0 0 = _
  have hc : Nat.mul 160 (Nat.pow 2 118) = 160*2^118 := by decide +kernel
  rw [dotGo_eq, len, Nat.zero_add, Nat.zero_add, middle_eq _ _ _ _ _ hc, hT, Nat.shiftRight_eq_div_pow, pow_mul 2 (48*p) n, hA, hD, Int.subNatNat_eq_coe]
  have o := offsets (2^71) (2^47) (field 72 x) (field 48 a) 160
  rw [show 2^71*2^47 = 2^118 from (pow_add 2 71 47).symm] at o
  rw [← o]
  exact sum_congr rfl fun c _ => by rw [fld_eq, fld_eq]

/-! ### The extra columns -/

theorem extra_eq {q h j k : ℕ} (hq : 1 ≤ q) (room : 48*2^120 < 2^(64*q)) (hk : k < h)
    {rs : List ℕ} (len : rs.length ≤ 48) (b : ℕ) :
    extra (64*q) (heavy (comb 64 (64*q) h) b j rs) (light (comb 64 (64*q) h) j rs)
        (addFrom (fun _ _ => 2^118) rs 0) (2^63 * addFrom (fun l _ => field 56 b l) rs 0) k =
      sumFrom (fun l r => fld 56 b l * fld 64 r (q*k+j)) rs 0 := by
  have wide : 64 ≤ 64*q := Nat.le_mul_of_pos_right 64 hq
  have words (r : ℕ) : r >>> (64*j) &&& comb 64 (64*q) h =
      Low (2^(64*q)) (fun k => field 64 r (q*k+j)) h := by
    rw [comb_eq (by omega), and_comb wide]
    refine congrArg (fun f => Low (2^(64*q)) f h) (funext fun k => ?_)
    rw [field_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show 64*j + 64*q*k = 64*(q*k+j) by ring]
  have read {F : ℕ → ℕ} (hF : ∀ i, F i < 2^(64*q)) :
      field (64*q) (Low (2^(64*q)) F h) k = F k := by
    rw [field_eq, pow_mul 2 (64*q) k]
    exact lane (Nat.two_pow_pos _) k hk hF
  have hP : heavy (comb 64 (64*q) h) b j rs = Low (2^(64*q)) (fun k =>
      ∑ l ∈ range rs.length, field 56 b l * field 64 (nth rs l) (q*k+j)) h := by
    change addFrom (fun l r => field 56 b l * (r >>> (64*j) &&& comb 64 (64*q) h)) rs 0 = _
    rw [addFrom_eq]
    simp only [words, Nat.zero_add, Low, mul_sum, sum_mul, Nat.mul_assoc]
    exact sum_comm
  have hT : light (comb 64 (64*q) h) j rs = Low (2^(64*q)) (fun k =>
      ∑ l ∈ range rs.length, field 64 (nth rs l) (q*k+j)) h := by
    change addFrom (fun _ r => r >>> (64*j) &&& comb 64 (64*q) h) rs 0 = _
    rw [addFrom_eq]
    simp only [words, Low, sum_mul]
    exact sum_comm
  have capP (i : ℕ) : ∑ l ∈ range rs.length, field 56 b l * field 64 (nth rs l) (q*i+j) <
      2^(64*q) := by
    refine lt_of_le_of_lt ?_ room
    calc
      _ ≤ ∑ _l ∈ range rs.length, 2^56*2^64 := sum_le_sum fun l _ =>
        Nat.mul_le_mul (field_lt 56 _ _).le (field_lt 64 _ _).le
      _ = rs.length*2^120 := by rw [sum_const, card_range, smul_eq_mul, ← pow_add]
      _ ≤ 48*2^120 := Nat.mul_le_mul_right _ len
  have capT (i : ℕ) : ∑ l ∈ range rs.length, field 64 (nth rs l) (q*i+j) < 2^(64*q) := by
    refine lt_of_le_of_lt ?_ room
    calc
      _ ≤ ∑ _l ∈ range rs.length, 2^120 := sum_le_sum fun l _ =>
        (field_lt 64 _ _).le.trans (Nat.pow_le_pow_right (by decide) (by decide))
      _ = rs.length*2^120 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 48*2^120 := Nat.mul_le_mul_right _ len
  change Int.subNatNat (field (64*q) _ k + _) (2^55 * field (64*q) _ k + _) = _
  rw [hP, hT, read capP, read capT, Int.subNatNat_eq_coe, addFrom_eq, addFrom_eq, sumFrom_eq]
  simp only [Nat.zero_add]
  rw [sum_const, card_range, smul_eq_mul]
  have o := offsets (2^55) (2^63) (field 56 b) (fun l => field 64 (nth rs l) (q*k+j)) rs.length
  rw [show 2^55*2^63 = 2^118 from (pow_add 2 55 63).symm] at o
  rw [← o]
  exact sum_congr rfl fun l _ => by rw [fld_eq, fld_eq]

/-! ### One value, one slot, one row -/

theorem prodZ_eq (x : ℕ) (g : ℤ) (b : ℕ) (z : Slot) (i : ℕ) : prodZ x g b z i =
    (cond (Nat.blt i 20) (∑ c ∈ range 160, fld 72 x c * fld 48 (nth z.a i) c) 0) +
      (g * fld 48 z.c i + sumFrom (fun l r => fld 56 b l * fld 64 r i) z.r 0) := by
  unfold prodZ
  rw [force_eq, sumZ_eq]
  rfl

structure Wide (v : Lanes) : Prop where
  p : 1 ≤ v.p
  cover : 160 ≤ v.p*v.m
  room : v.p*v.m*2^120 < 2^(48*v.p) - 1
  fields : v.q*v.h = 26
  q : 1 ≤ v.q
  room' : 48*2^120 < 2^(64*v.q)

theorem Lanes.wide_of_ok {v : Lanes} (h : v.ok = true) : Wide v := by
  unfold Lanes.ok at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, d, Nat.one_le_iff_ne_zero.mpr fun z => ?_, e⟩
  have d' : v.q*v.h = 26 := d
  rw [z, Nat.zero_mul] at d'
  exact absurd d' (by decide)

theorem slotP_eq {v : Lanes} (hv : Wide v) (x : ℕ) (g : ℤ) (b t wc : ℕ) (z : Slot)
    (len : z.r.length ≤ 48) {xs : List ℕ}
    (hx : xs = (List.range v.p).map fun r =>
      horner (2^(48*v.p)) (fun k => field 72 (x % 2^(72*160)) (v.p*k+r)) v.m) :
    slotP v (48*v.p*(v.m-1)) (2^(48*v.p)) (comb 48 (48*v.p) v.m) (comb 64 (64*v.q) v.h)
        (64*v.q) (2^47 * (addFrom (fun _ X => X) xs 0 % (2^(48*v.p)-1))) xs g b t wc z =
      each (fun i => rest t wc z.out i (prodZ x g b z i)) 26 := by
  have value (j k : ℕ) (hk : k < v.h) :
      Int.add (cond (Nat.blt (v.q*k+j) 20)
          (dotA (48*v.p*(v.m-1)) (2^(48*v.p)) (comb 48 (48*v.p) v.m)
            (2^47 * (addFrom (fun _ X => X) xs 0 % (2^(48*v.p)-1))) xs (nth z.a (v.q*k+j)))
          (Int.ofNat 0))
        (Int.add (Int.mul g (fld 48 z.c (v.q*k+j)))
          (extra (64*v.q) (heavy (comb 64 (64*v.q) v.h) b j z.r)
            (light (comb 64 (64*v.q) v.h) j z.r) (addFrom (fun _ _ => 2^118) z.r 0)
            (2^63 * addFrom (fun l _ => field 56 b l) z.r 0) k)) = prodZ x g b z (v.q*k+j) := by
    rw [prodZ_eq, dotA_eq hv.p hv.cover hv.room x _ hx, extra_eq hv.q hv.room' hk len b]
    rfl
  unfold slotP
  simp only [force_eq]
  rw [Bool.eq_iff_iff, each_iff, each_iff]
  constructor
  · intro all i hi
    have hj : i % v.q < v.q := Nat.mod_lt _ hv.q
    have hk : i / v.q < v.h := Nat.div_lt_of_lt_mul (hi.trans_eq hv.fields.symm)
    have r := each_iff.mp (all _ hj) _ hk
    have e : v.q*(i/v.q) + i%v.q = i := Nat.div_add_mod i v.q
    have s := value (i%v.q) _ hk
    rw [e] at s
    rw [← s]
    change rest t wc z.out (v.q*(i/v.q) + i%v.q) (Int.add (cond (Nat.blt (v.q*(i/v.q)+i%v.q) 20)
      (dotA _ _ _ _ xs (nth z.a (v.q*(i/v.q)+i%v.q))) _)
      (Int.add (Int.mul g (fld 48 z.c (v.q*(i/v.q)+i%v.q))) _)) = true at r
    rw [e] at r
    exact r
  · intro all j hj
    refine each_iff.mpr fun k hk => ?_
    have hi : v.q*k+j < 26 := by
      rw [← hv.fields]
      calc
        v.q*k+j < v.q*k+v.q := Nat.add_lt_add_left hj _
        _ = v.q*(k+1) := by ring
        _ ≤ v.q*v.h := Nat.mul_le_mul_left _ hk
    have r := all _ hi
    rw [← value j k hk] at r
    exact r

/-- The input words of the packed arm. -/
noncomputable def wordsOf (v : Lanes) (x : ℕ) : List ℕ := (List.range v.p).map fun r =>
  horner (2^(48*v.p)) (fun k => field 72 (x % 2^(72*160)) (v.p*k+r)) v.m

/-- Value `i` as the packed arm reads it: one middle lane, one scalar product, two lanes. -/
noncomputable def prodP (v : Lanes) (x : ℕ) (g : ℤ) (b : ℕ) (z : Slot) (i : ℕ) : ℤ :=
  (cond (Nat.blt i 20) (dotA (48*v.p*(v.m-1)) (2^(48*v.p)) (comb 48 (48*v.p) v.m)
    (2^47 * (addFrom (fun _ X => X) (wordsOf v x) 0 % (2^(48*v.p)-1))) (wordsOf v x)
    (nth z.a i)) 0) +
  (g * fld 48 z.c i + extra (64*v.q) (heavy (comb 64 (64*v.q) v.h) b (i%v.q) z.r)
    (light (comb 64 (64*v.q) v.h) (i%v.q) z.r) (addFrom (fun _ _ => 2^118) z.r 0)
    (2^63 * addFrom (fun l _ => field 56 b l) z.r 0) (i/v.q))

theorem prodP_eq {v : Lanes} (hv : v.ok = true) (x : ℕ) (g : ℤ) (b : ℕ) (z : Slot)
    (len : z.r.length ≤ 48) {i : ℕ} (hi : i < 26) : prodP v x g b z i = prodZ x g b z i := by
  have w := Lanes.wide_of_ok hv
  have hk : i / v.q < v.h := Nat.div_lt_of_lt_mul (hi.trans_eq w.fields.symm)
  rw [prodP, prodZ_eq, dotA_eq w.p w.cover w.room x _ (by rw [wordsOf]),
    extra_eq w.q w.room' hk len b, Nat.div_add_mod]

/-- If Lanes.ok passes, the two arms agree on every row whose slots have at most 48 extra columns. -/
theorem packed_eq_signed {v : Lanes} (hv : v.ok = true) (w : Row)
    (len : ∀ z ∈ w.slots, z.r.length ≤ 48) : packed v w = signed w := by
  have hv := Lanes.wide_of_ok hv
  unfold packed signed
  simp only [force_eq, listed_eq]
  refine eachFrom_congr 0 fun s z hz => ?_
  refine congrArg (fun b => cond (used w.use s) b true) ?_
  exact slotP_eq hv w.x w.g w.b w.t w.wc z (len z hz) rfl

/-! ### What a leaf gives -/

theorem count_eq (xs : List ℕ) : count xs = xs.length := by
  rw [count, addFrom_eq, sum_const, card_range, smul_eq_mul, Nat.mul_one]

theorem fits_slot {w : Row} (h : w.fits = true) : ∀ z ∈ w.slots, z.fits = true := by
  unfold Row.fits at h
  simp only [Bool.and_eq_true] at h
  intro z hz
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hz
  exact (eachFrom_iff 0).mp h.2.2.2.2.2 l hl

theorem fits_len {z : Slot} (h : z.fits = true) : z.a.length = 20 ∧ z.r.length = 48 := by
  unfold Slot.fits at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨(count_eq _).symm.trans h.1, (count_eq _).symm.trans h.2.1⟩

/-- An accepted leaf gives the signed test, evaluated nowhere, and full slots. -/
theorem leaf_signed {v : Lanes} {w : Row} (h : leaf v w = true) :
    signed w = true ∧ 1 ≤ w.use ∧ ∀ z ∈ w.slots, z.a.length = 20 ∧ z.r.length = 48 := by
  unfold leaf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, fits, pass⟩ := h
  have len (z : Slot) (hz : z ∈ w.slots) := fits_len (fits_slot fits z hz)
  refine ⟨?_, ?_, len⟩
  · rw [← packed_eq_signed ok w fun z hz => (len z hz).2.le]
    exact pass
  · unfold Row.fits at fits
    simp only [Bool.and_eq_true, Nat.ble_eq] at fits
    exact fits.2.2.2.1

end P9Leaf
