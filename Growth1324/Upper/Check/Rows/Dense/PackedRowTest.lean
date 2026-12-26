import Growth1324.Upper.Check.Rows.Dense.PackedStoreTest
import Growth1324.Upper.Check.Rows.Dense.RowTest

/-! The packed store test equals the signed one, for all sizes and all raw words.

`packed_eq_signed` has two premises: the closed width check `fitsLanes`, and at most `l` extra columns per slot. Nothing is
assumed about the raw words. The loops and the no-carry step come from `Growth1324.Upper.Check.Rows.Dense.PackedStoreTest`
and `Growth1324.Upper.Check.Rows.Dense.NoCarry`, which are stated for any base. -/
namespace RowLeaf
open Finset
open P9Leaf (horner nth sumFrom addFrom field fld comb Low Slot Row Lanes)

/-! ### Inner products over the columns of a row -/

theorem dotGo_eq (w M : ℕ) (fin : ℕ → ℕ → ℤ) : ∀ (xs : List ℕ) (a P T : ℕ),
    dotGo w M fin xs a P T =
      fin (P + ∑ r ∈ range xs.length, nth xs r * ((a >>> (w*r)) &&& M))
        (T + ∑ r ∈ range xs.length, ((a >>> (w*r)) &&& M))
  | [], _, _, _ => rfl
  | X :: xs, a, P, T => by
      have s (r : ℕ) : a >>> w >>> (w*r) = a >>> (w*(r+1)) := by
        rw [← Nat.shiftRight_add, show w+w*r = w*(r+1) by ring]
      change dotGo w M fin xs (a >>> w) (P + X*(a &&& M)) (T + (a &&& M)) = _
      rw [dotGo_eq w M fin xs, List.length_cons, sum_range_succ', sum_range_succ']
      simp only [s]
      change fin _ _ = fin (P + (∑ r ∈ range xs.length, nth xs r * ((a >>> (w*(r+1))) &&& M) +
        X * (a &&& M))) (T + (∑ r ∈ range xs.length, ((a >>> (w*(r+1))) &&& M) + (a &&& M)))
      congr 1 <;> ring

theorem middle_eq (z : Size) (n A gu P T : ℕ) : middle z n (A+1) gu P T =
    Int.subNatNat ((P >>> n) % (A+1) + cols z * (2^(z.wx-1) * 2^(z.wa-1)))
      (2^(z.wx-1) * (T % A) + gu) := rfl

theorem dotA_eq {z : Size} {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (cov : cols z ≤ p*m)
    (room : p*m*2^(z.wa+z.wx) < 2^(z.wa*p) - 1) (x a : ℕ) {xs : List ℕ}
    (hx : xs = (List.range p).map fun r =>
      horner (2^(z.wa*p)) (fun k => field z.wx (x % 2^(z.wx*cols z)) (p*k+r)) m) :
    dotA z (z.wa*p*(m-1)) (2^(z.wa*p)) (comb z.wa (z.wa*p) m)
        (2^(z.wa-1) * (addFrom (fun _ X => X) xs 0 % (2^(z.wa*p)-1))) xs a =
      ∑ c ∈ range (cols z), fld z.wx x c * fld z.wa a c := by
  have pos : 1 ≤ z.wa := by
    refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
    rw [h, Nat.zero_mul, Nat.pow_zero] at room
    exact absurd room (Nat.not_lt_zero _)
  change dotGo z.wa _ (middle z _ _ _) xs (a % 2^(z.wa*cols z)) 0 0 = _
  rw [dotGo_eq]
  generalize hC : cols z = C at *
  have mid (n A gu P T : ℕ) : middle z n (A+1) gu P T =
      Int.subNatNat ((P >>> n) % (A+1) + C * (2^(z.wx-1) * 2^(z.wa-1)))
        (2^(z.wx-1) * (T % A) + gu) := by
    rw [middle_eq, hC]
  generalize middle z = mid' at mid ⊢
  generalize z.wa = wa at *
  generalize z.wx = wx at *
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  obtain ⟨A, hA⟩ : ∃ A, 2^(wa*p) = A+1 :=
    ⟨2^(wa*p)-1, (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm⟩
  have wide : wa ≤ wa*p := Nat.le_mul_of_pos_right wa hp
  have len : xs.length = p := by rw [hx, List.length_map, List.length_range]
  have words (r : ℕ) : (a % 2^(wa*C)) >>> (wa*r) &&& comb wa (wa*p) (n+1) =
      Low (A+1) (fun k => field wa (a % 2^(wa*C)) (p*k+r)) (n+1) := by
    rw [P9Leaf.comb_eq (pos.trans wide), P9Leaf.and_comb wide, ← hA]
    refine congrArg (fun f => Low (2^(wa*p)) f (n+1)) (funext fun k => ?_)
    rw [P9Leaf.field_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show wa*r + wa*p*k = wa*(p*k+r) by ring]
  have entry (r : ℕ) (hr : r ∈ range p) : nth xs r =
      horner (A+1) (fun k => field wx (x % 2^(wx*C)) (p*k+r)) (n+1) := by
    rw [hx, P9Leaf.nth_map (mem_range.mp hr), hA]
  have big : p*(n+1)*2^(wa+wx) < A := by
    rw [hA] at room
    exact room
  have cap : C*2^(wa+wx) < A := lt_of_le_of_lt (Nat.mul_le_mul_right _ cov) big
  have u0 (c : ℕ) (h : C ≤ c) : field wx (x % 2^(wx*C)) c = 0 := P9Leaf.field_out x h
  have a0 (c : ℕ) (h : C ≤ c) : field wa (a % 2^(wa*C)) c = 0 := P9Leaf.field_out a h
  -- the middle lane
  have hD : (∑ r ∈ range p, nth xs r *
      ((a % 2^(wa*C)) >>> (wa*r) &&& comb wa (wa*p) (n+1))) / (A+1)^n % (A+1) =
      ∑ c ∈ range C, field wx x c * field wa a c := by
    have bound : p*((n+1)*(2^wa*2^wx)) ≤ A := by
      rw [← pow_add, ← Nat.mul_assoc]
      exact big.le
    rw [sum_congr rfl fun r hr => by rw [entry r hr, words r],
      P9Leaf.middle_lane (fun r i => (P9Leaf.field_lt wa _ _).le)
        (fun r i => (P9Leaf.field_lt wx _ _).le) bound,
      P9Leaf.regroup (fun c => field wx (x % 2^(wx*C)) c * field wa (a % 2^(wa*C)) c)]
    exact P9Leaf.sum_trunc cov
      (fun c h => by rw [P9Leaf.field_trunc x h, P9Leaf.field_trunc a h])
      fun c h => by rw [a0 c h, Nat.mul_zero]
  -- the sum of the coefficients
  have hT : (∑ r ∈ range p, ((a % 2^(wa*C)) >>> (wa*r) &&& comb wa (wa*p) (n+1))) % A =
      ∑ c ∈ range C, field wa a c := by
    have e : ∑ r ∈ range p, ((a % 2^(wa*C)) >>> (wa*r) &&& comb wa (wa*p) (n+1)) ≡
        ∑ c ∈ range C, field wa a c [MOD A] := by
      rw [sum_congr rfl fun r _ => words r]
      refine (P9Leaf.sum_mod (fun r => P9Leaf.low_mod A _ (n+1)) p).trans ?_
      rw [P9Leaf.regroup (fun c => field wa (a % 2^(wa*C)) c),
        P9Leaf.sum_trunc cov (fun c h => P9Leaf.field_trunc a h) a0]
    refine Eq.trans e (Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ cap))
    calc
      ∑ c ∈ range C, field wa a c ≤ ∑ _c ∈ range C, 2^(wa+wx) := sum_le_sum fun c _ =>
        (P9Leaf.field_lt wa a c).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      _ = C*2^(wa+wx) := by rw [sum_const, card_range, smul_eq_mul]
  -- the sum of the inputs
  have hU : addFrom (fun _ X => X) xs 0 % A = ∑ c ∈ range C, field wx x c := by
    have e : addFrom (fun _ X => X) xs 0 ≡ ∑ c ∈ range C, field wx x c [MOD A] := by
      rw [P9Leaf.addFrom_eq, len, sum_congr rfl entry]
      refine (P9Leaf.sum_mod (fun r => P9Leaf.horner_mod A _ (n+1)) p).trans ?_
      rw [P9Leaf.regroup (fun c => field wx (x % 2^(wx*C)) c),
        P9Leaf.sum_trunc cov (fun c h => P9Leaf.field_trunc x h) u0]
    refine Eq.trans e (Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ cap))
    calc
      ∑ c ∈ range C, field wx x c ≤ ∑ _c ∈ range C, 2^(wa+wx) := sum_le_sum fun c _ =>
        (P9Leaf.field_lt wx x c).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
      _ = C*2^(wa+wx) := by rw [sum_const, card_range, smul_eq_mul]
  rw [len, Nat.zero_add, Nat.zero_add, hA, Nat.add_sub_cancel, Nat.add_sub_cancel, hU, mid, hT,
    Nat.shiftRight_eq_div_pow, pow_mul 2 (wa*p) n, hA, hD, Int.subNatNat_eq_coe]
  have o := P9Leaf.offsets (2^(wx-1)) (2^(wa-1)) (field wx x) (field wa a) C
  rw [← o]
  exact sum_congr rfl fun c _ => by rw [P9Leaf.fld_eq, P9Leaf.fld_eq]

/-! ### The extra columns -/

theorem extra_eq {z : Size} {q h j k : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ z.wr)
    (room : z.l*2^(z.wb+z.wr) < 2^(z.wr*q)) (hk : k < h) {rs : List ℕ} (len : rs.length ≤ z.l)
    (b : ℕ) :
    extra z (z.wr*q) (heavy z (comb z.wr (z.wr*q) h) b j rs)
        (light z (comb z.wr (z.wr*q) h) j rs)
        (addFrom (fun _ _ => 2^(z.wb-1) * 2^(z.wr-1)) rs 0)
        (2^(z.wr-1) * addFrom (fun l _ => field z.wb b l) rs 0) k =
      sumFrom (fun l r => fld z.wb b l * fld z.wr r (q*k+j)) rs 0 := by
  change Int.subNatNat (field (z.wr*q) (addFrom (fun l r => field z.wb b l *
      (r >>> (z.wr*j) &&& comb z.wr (z.wr*q) h)) rs 0) k + _)
    (2^(z.wb-1) * field (z.wr*q) (addFrom (fun _ r =>
      r >>> (z.wr*j) &&& comb z.wr (z.wr*q) h) rs 0) k + _) = _
  generalize z.wr = w at *
  generalize z.wb = u at *
  generalize z.l = L at *
  have wide : w ≤ w*q := Nat.le_mul_of_pos_right w hq
  have words (r : ℕ) : r >>> (w*j) &&& comb w (w*q) h =
      Low (2^(w*q)) (fun k => field w r (q*k+j)) h := by
    rw [P9Leaf.comb_eq (hr.trans wide), P9Leaf.and_comb wide]
    refine congrArg (fun f => Low (2^(w*q)) f h) (funext fun k => ?_)
    rw [P9Leaf.field_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show w*j + w*q*k = w*(q*k+j) by ring]
  have read {F : ℕ → ℕ} (hF : ∀ i, F i < 2^(w*q)) : field (w*q) (Low (2^(w*q)) F h) k = F k := by
    rw [P9Leaf.field_eq, pow_mul 2 (w*q) k]
    exact P9Leaf.lane (Nat.two_pow_pos _) k hk hF
  have hP : addFrom (fun l r => field u b l * (r >>> (w*j) &&& comb w (w*q) h)) rs 0 =
      Low (2^(w*q)) (fun k =>
        ∑ l ∈ range rs.length, field u b l * field w (nth rs l) (q*k+j)) h := by
    rw [P9Leaf.addFrom_eq]
    simp only [words, Nat.zero_add, Low, mul_sum, sum_mul, Nat.mul_assoc]
    exact sum_comm
  have hT : addFrom (fun _ r => r >>> (w*j) &&& comb w (w*q) h) rs 0 =
      Low (2^(w*q)) (fun k => ∑ l ∈ range rs.length, field w (nth rs l) (q*k+j)) h := by
    rw [P9Leaf.addFrom_eq]
    simp only [words, Low, sum_mul]
    exact sum_comm
  have capP (i : ℕ) : ∑ l ∈ range rs.length, field u b l * field w (nth rs l) (q*i+j) <
      2^(w*q) := by
    refine lt_of_le_of_lt ?_ room
    calc
      _ ≤ ∑ _l ∈ range rs.length, 2^u*2^w := sum_le_sum fun l _ =>
        Nat.mul_le_mul (P9Leaf.field_lt u _ _).le (P9Leaf.field_lt w _ _).le
      _ = rs.length*2^(u+w) := by rw [sum_const, card_range, smul_eq_mul, ← pow_add]
      _ ≤ L*2^(u+w) := Nat.mul_le_mul_right _ len
  have capT (i : ℕ) : ∑ l ∈ range rs.length, field w (nth rs l) (q*i+j) < 2^(w*q) := by
    refine lt_of_le_of_lt ?_ room
    calc
      _ ≤ ∑ _l ∈ range rs.length, 2^(u+w) := sum_le_sum fun l _ =>
        (P9Leaf.field_lt w _ _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
      _ = rs.length*2^(u+w) := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ L*2^(u+w) := Nat.mul_le_mul_right _ len
  rw [hP, hT, read capP, read capT, Int.subNatNat_eq_coe, P9Leaf.addFrom_eq, P9Leaf.addFrom_eq,
    P9Leaf.sumFrom_eq]
  simp only [Nat.zero_add]
  rw [sum_const, card_range, smul_eq_mul]
  have o := P9Leaf.offsets (2^(u-1)) (2^(w-1)) (field u b)
    (fun l => field w (nth rs l) (q*k+j)) rs.length
  rw [← o]
  exact sum_congr rfl fun l _ => by rw [P9Leaf.fld_eq, P9Leaf.fld_eq]

/-! ### One value, one slot, one row -/

theorem prodZ_eq (z : Size) (x : ℕ) (g : ℤ) (b : ℕ) (y : Slot) (i : ℕ) : prodZ z x g b y i =
    (cond (Nat.blt i z.k) (∑ c ∈ range (cols z), fld z.wx x c * fld z.wa (nth y.a i) c) 0) +
      (g * fld z.wc y.c i + sumFrom (fun l r => fld z.wb b l * fld z.wr r i) y.r 0) := by
  unfold prodZ
  rw [P9Leaf.force_eq, P9Leaf.sumZ_eq]
  rfl

structure Wide (z : Size) (v : Lanes) : Prop where
  p : 1 ≤ v.p
  m : 1 ≤ v.m
  cover : cols z ≤ v.p*v.m
  room : v.p*v.m*2^(z.wa+z.wx) < 2^(z.wa*v.p) - 1
  fields : v.q*v.h = 26
  wr : 1 ≤ z.wr
  q : 1 ≤ v.q
  room' : z.l*2^(z.wb+z.wr) < 2^(z.wr*v.q)

theorem wide_of_fits {z : Size} {v : Lanes} (h : fitsLanes z v = true) : Wide z v := by
  unfold fitsLanes at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨a, a'⟩, b, c, d, e, f⟩ := h
  refine ⟨a, a', b, c, d, e, Nat.one_le_iff_ne_zero.mpr fun q => ?_, f⟩
  have d' : v.q*v.h = 26 := d
  rw [q, Nat.zero_mul] at d'
  exact absurd d' (by decide)

theorem slotP_eq {z : Size} {v : Lanes} (hv : Wide z v) (x : ℕ) (g : ℤ) (b t cap : ℕ) (y : Slot)
    (len : y.r.length ≤ z.l) {xs : List ℕ}
    (hx : xs = (List.range v.p).map fun r =>
      horner (2^(z.wa*v.p)) (fun k => field z.wx (x % 2^(z.wx*cols z)) (v.p*k+r)) v.m) :
    slotP z v (z.wa*v.p*(v.m-1)) (2^(z.wa*v.p)) (comb z.wa (z.wa*v.p) v.m)
        (comb z.wr (z.wr*v.q) v.h) (z.wr*v.q)
        (2^(z.wa-1) * (addFrom (fun _ X => X) xs 0 % (2^(z.wa*v.p)-1))) xs g b t cap y =
      P9Leaf.each (fun i => rest z t cap y.out i (prodZ z x g b y i)) 26 := by
  have value (j k : ℕ) (hk : k < v.h) :
      Int.add (cond (Nat.blt (v.q*k+j) z.k)
          (dotA z (z.wa*v.p*(v.m-1)) (2^(z.wa*v.p)) (comb z.wa (z.wa*v.p) v.m)
            (2^(z.wa-1) * (addFrom (fun _ X => X) xs 0 % (2^(z.wa*v.p)-1))) xs
            (nth y.a (v.q*k+j)))
          (Int.ofNat 0))
        (Int.add (Int.mul g (fld z.wc y.c (v.q*k+j)))
          (extra z (z.wr*v.q) (heavy z (comb z.wr (z.wr*v.q) v.h) b j y.r)
            (light z (comb z.wr (z.wr*v.q) v.h) j y.r)
            (addFrom (fun _ _ => 2^(z.wb-1) * 2^(z.wr-1)) y.r 0)
            (2^(z.wr-1) * addFrom (fun l _ => field z.wb b l) y.r 0) k)) =
        prodZ z x g b y (v.q*k+j) := by
    rw [prodZ_eq, dotA_eq hv.p hv.m hv.cover hv.room x _ hx, extra_eq hv.q hv.wr hv.room' hk len b]
    rfl
  unfold slotP
  simp only [P9Leaf.force_eq]
  rw [Bool.eq_iff_iff, P9Leaf.each_iff, P9Leaf.each_iff]
  constructor
  · intro all i hi
    have hj : i % v.q < v.q := Nat.mod_lt _ hv.q
    have hk : i / v.q < v.h := Nat.div_lt_of_lt_mul (hi.trans_eq hv.fields.symm)
    have r := P9Leaf.each_iff.mp (all _ hj) _ hk
    have e : v.q*(i/v.q) + i%v.q = i := Nat.div_add_mod i v.q
    have s := value (i%v.q) _ hk
    have o := (congrArg (rest z t cap y.out (v.q*(i/v.q)+i%v.q)) s).symm.trans r
    rw [e] at o
    exact o
  · intro all j hj
    refine P9Leaf.each_iff.mpr fun k hk => ?_
    have hi : v.q*k+j < 26 := by
      rw [← hv.fields]
      calc
        v.q*k+j < v.q*k+v.q := Nat.add_lt_add_left hj _
        _ = v.q*(k+1) := by ring
        _ ≤ v.q*v.h := Nat.mul_le_mul_left _ hk
    exact (congrArg (rest z t cap y.out (v.q*k+j)) (value j k hk)).trans (all _ hi)

/-- If fitsLanes passes, the two arms agree on every row whose slots have at most `l` extra columns. -/
theorem packed_eq_signed {z : Size} {v : Lanes} (hv : fitsLanes z v = true) (w : Row)
    (len : ∀ y ∈ w.slots, y.r.length ≤ z.l) : packed z v w = signed z w := by
  have hv := wide_of_fits hv
  unfold packed signed
  simp only [P9Leaf.force_eq, P9Leaf.listed_eq]
  refine P9Leaf.eachFrom_congr 0 fun s y hy => ?_
  refine congrArg (fun b => cond (P9Leaf.used w.use s) b true) ?_
  exact slotP_eq hv w.x w.g w.b w.t w.wc y (len y hy) rfl

/-! ### What a leaf gives -/

theorem fits_slot {z : Size} {w : Row} (h : fitsRow z w = true) :
    ∀ y ∈ w.slots, fitsSlot z y = true := by
  unfold fitsRow at h
  simp only [Bool.and_eq_true] at h
  intro y hy
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hy
  exact (P9Leaf.eachFrom_iff 0).mp h.2.2.2.2.2.1 l hl

theorem fits_len {z : Size} {y : Slot} (h : fitsSlot z y = true) :
    y.a.length = z.k ∧ y.r.length = z.l := by
  unfold fitsSlot at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨(P9Leaf.count_eq _).symm.trans h.1, (P9Leaf.count_eq _).symm.trans h.2.1⟩

/-- An accepted leaf gives the signed test, evaluated nowhere, a used slot, full slots and an
output range that an absent word misses. -/
theorem leaf_signed {z : Size} {v : Lanes} {w : Row} (h : leaf z v w = true) :
    signed z w = true ∧ 1 ≤ w.use ∧ (∀ y ∈ w.slots, y.a.length = z.k ∧ y.r.length = z.l) ∧
      w.wc < 2^(z.wo-1) := by
  unfold leaf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, fits, pass⟩ := h
  have len (y : Slot) (hy : y ∈ w.slots) := fits_len (fits_slot fits y hy)
  refine ⟨?_, ?_, len, ?_⟩
  · rw [← packed_eq_signed ok w fun y hy => (len y hy).2.le]
    exact pass
  · unfold fitsRow at fits
    simp only [Bool.and_eq_true, Nat.ble_eq] at fits
    exact fits.2.2.2.1
  · unfold fitsRow at fits
    simp only [Bool.and_eq_true, Nat.blt_eq] at fits
    exact fits.2.2.2.2.2.2

end RowLeaf
