import Growth1324.Upper.Check.Production.TableReaders
import Growth1324.Upper.Check.Contours.Close.SiteOrder
import Growth1324.Upper.Check.Contours.Close.RoundedProducts

/-! The close words of a site, computed from its features, the close matrix and the upward
table. Nothing is tested per site. The sign and carry guards follow from the field widths of
the three banks, and the production site test `Fused.siteWith` holds at every site. -/
namespace CloseRule
open Packed Folded Folded.Order Folded.Order.Arithmetic Signed Assembly SliceGuard
open TableCodec (Bank phi dotAt upAt wordOf modes)

/-! ## Coefficients -/

/-- Among the 26 features, indices 0 and 20 through 25 address the seven upward coefficients. -/
def upCoef (c : Bank) (r q : ℕ) : ℤ :=
  if q = 0 then c.int (7*r) else if 20 ≤ q then c.int (7*r+(q-19)) else 0

/-- Lanes are `m` rounded products, `m` zeros and one upward sum. The upward lane is scaled
by `2^30`, so one shift by 60 serves the whole word. -/
def coef (M c : Bank) (k m r q l : ℕ) : ℤ :=
  if l < m then (if q < k then M.int (8*k*l+(k*r+q)) else 0)
  else if l = 2*m then 2^30 * upCoef c r q else 0

/-- Block `j / (2m+1)` belongs to the reserve that `closeSource` names. -/
def field (M c : Bank) (k m q j : ℕ) : ℤ :=
  coef M c k m (closeSource (j / (2*m+1))).val q (j % (2*m+1))

def feature (φ : Bank) (i q : ℕ) : ℕ := φ.nat (26*i+q)

/-- The constants of a tier with `k` columns and `m` outputs. -/
def Kit.For (g : Kit) (M c : Bank) (k m : ℕ) : Prop :=
  g.Is 60 26 192 ((2*m+1)*7) (2^42) (2^127) (2^131) (2^161) (modes m) (field M c k m)

/-- The close word of site `i`. -/
def rule (g : Kit) (φ : Bank) (i : ℕ) : ℕ := word g 60 26 (feature φ i)

structure Widths (φ M c : Bank) : Prop where
  phi : φ.stride = 44
  close : M.stride = 128
  closeBias : M.bias = 2^127
  up : c.stride = 64
  upBias : c.bias = 2^63

variable {φ M c : Bank} {g : Kit} {k m i l r : ℕ}

/-! ## Ranges -/

theorem nat_range (b : Bank) (i : ℕ) : b.nat i < 2^b.stride := by
  unfold Bank.nat
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

theorem int_range (b : Bank) {s : ℕ} (hs : b.stride = s+1) (hb : b.bias = 2^s) (i : ℕ) :
    |b.int i| ≤ 2^s := by
  unfold Bank.int valueAt
  split
  · rw [hb,hs]
    have lt := Nat.mod_lt (b.part i >>> ((s+1)*(i % b.per))) (Nat.two_pow_pos (s+1))
    generalize b.part i >>> ((s+1)*(i % b.per)) % 2^(s+1) = v at lt ⊢
    have up : (v : ℤ) < 2^s * 2 := by exact_mod_cast (pow_succ 2 s) ▸ lt
    have lo := Int.natCast_nonneg v
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    positivity

variable (w : Widths φ M c)
include w

theorem feature_range (i q : ℕ) : |(feature φ i q : ℤ) - 2^42| ≤ 2^44 := by
  have lt := nat_range φ (26*i+q)
  rw [w.phi] at lt
  have up : (feature φ i q : ℤ) < 2^44 := by exact_mod_cast lt
  have lo := Int.natCast_nonneg (feature φ i q)
  rw [abs_le]
  constructor <;> linarith

theorem coef_range (k m r q l : ℕ) : |coef M c k m r q l| ≤ 2^127 := by
  have a := int_range M (s := 127) w.close w.closeBias
  have b := int_range c (s := 63) w.up w.upBias
  have u : |upCoef c r q| ≤ 2^63 := by
    unfold upCoef
    split_ifs
    · exact b _
    · exact b _
    · norm_num
  unfold coef
  split_ifs
  · exact a _
  · norm_num
  · rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^30)]
    linarith
  · norm_num

theorem lane_range (i j : ℕ) :
    |exact 26 (feature φ i) (2^42) (field M c k m) j| + base 60 ≤ base 60 * 2^131 := by
  have h := bound (K := 26) (x := feature φ i) (p := 2^42) (c := field M c k m) j
    (fun q _ => feature_range w i q) (by positivity) fun q _ => coef_range w k m _ q _
  have e : ((26 : ℕ) : ℤ) * (2^44 * 2^127) + base 60 ≤ base 60 * 2^131 := by
    norm_num [base]
  linarith

/-! ## The word -/

theorem rule_encodes (h : g.For M c k m) (i : ℕ) :
    Encodes 192 ((2*m+1)*7) (2^161)
      (fun j => rd 60 (modes m j) (exact 26 (feature φ i) (2^42) (field M c k m) j))
      (rule g φ i) :=
  encodes (by decide) h (fits (fun j _ => lane_range w i j) (by norm_num [base]))

theorem rule_fits (i : ℕ) : Fits 162 ((2*m+1)*7) fun j =>
    rd 60 (modes m j) (exact 26 (feature φ i) (2^42) (field M c k m) j) + 2^161 :=
  fun j _ => out (b := 2^131) (lane_range w i j) (by norm_num) (by norm_num [base])

theorem rule_lane (h : g.For M c k m) (i t l : ℕ) (ht : t < 7) (hl : l < 2*m+1) :
    valueAt 192 ((2*m+1)*t+l) (2^161) (rule g φ i) =
      rd 60 (if l = 2*m then .up else .nearest)
        (total 26 fun q => ((feature φ i q : ℤ) - 2^42) *
          coef M c k m (closeSource t).val q l) := by
  have lt : (2*m+1)*t+l < (2*m+1)*7 := by
    have a := Nat.mul_le_mul_left (2*m+1) (show t+1 ≤ 7 from ht)
    rw [Nat.mul_succ] at a
    omega
  have d : ((2*m+1)*t+l) / (2*m+1) = t := by
    rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hl,Nat.add_zero]
  have e : ((2*m+1)*t+l) % (2*m+1) = l := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
  rw [read (rule_encodes w h i) (widen (a := 162) (rule_fits w i)) lt]
  simp only [modes,exact,field,d,e]

omit w

/-! ## Lanes as the products of the rows -/

theorem total_extend {f : Vec} {a n : ℕ} (h : a ≤ n) (z : ∀ j, a ≤ j → f j = 0) :
    total n f = total a f := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n le ih => rw [total,ih,z n le,Int.add_zero]

theorem near_lane (hk : k ≤ 26) (hl : l < m) :
    (total 26 fun q => ((feature φ i q : ℤ) - 2^42) * coef M c k m r q l) =
      dotAt φ M k i r l := by
  rw [total_extend hk]
  · refine total_congr fun q hq => ?_
    rw [coef,ite_eq_left hl,ite_eq_left hq]
    rfl
  · intro q hq
    rw [coef,ite_eq_left hl,ite_eq_right (by omega),Int.mul_zero]

theorem up_lane : (total 26 fun q => ((feature φ i q : ℤ) - 2^42) * coef M c k m r q (2*m)) =
    2^30 * upAt φ c i r := by
  have no : ¬ 2*m < m := by omega
  simp only [coef,ite_eq_right no,ite_true,upCoef,upAt,phi,total,feature]
  norm_num
  ring

theorem mid_lane (lo : m ≤ l) (hi : l < 2*m) :
    (total 26 fun q => ((feature φ i q : ℤ) - 2^42) * coef M c k m r q l) = 0 := by
  rw [total_extend (Nat.zero_le _)]
  · rfl
  · intro q _
    rw [coef,ite_eq_right (by omega),ite_eq_right (by omega),Int.mul_zero]

/-! ## The rows of the consumer -/

theorem word_read {t count : ℕ} {f : Vec} {o : Mode} (ht : t ≤ 190) (hl : l < count)
    (hf : ∀ j, j < count → |f j| + base t ≤ 2^191) :
    result (select (RowSource.view (wordOf t count f o)) l) t = rd t o (f l) := by
  have e : base t * 2^(191-t) = 2^191 := by
    unfold base
    push_cast
    rw [← pow_add,show t+(191-t) = 191 by omega]
    norm_num
  have nn : Fits 192 count fun _ => delta t o := fun j _ => by
    have d := offset_lt t o
    have p : base t ≤ base 192 := by
      unfold base
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : t ≤ 192)
    exact ⟨d.1,d.2.trans_le p⟩
  have g (j : ℕ) (hj : j < count) : 0 ≤ f j + delta t o + base t * 2^(191-t) ∧
      f j + delta t o + base t * 2^(191-t) < base 192 :=
    room (m := fun _ => o) (l := 0) (by rw [e]; exact hf j hj) (by rw [e]; norm_num [base])
  change valueAt 192 l (2^(191-t)) (roundInt t (pack 192 count f)
    (pack 192 count fun _ => 2^(191-t)) (pack 192 count fun _ => delta t o).toNat
    (low 192 count t)) = _
  refine round_read (m := fun _ => o) (by omega) rfl rfl
    (Int.toNat_of_nonneg (pack_nonneg nn)) rfl ?_ g hl
  intro j hj
  have a := g j hj
  have d := offset_lt t o
  have b := abs_le.mp (show |f j| ≤ 2^191 - base t by linarith [hf j hj])
  have p := base_pos t
  dsimp only
  rw [e] at a ⊢
  constructor <;> linarith [a.2,b.1,d.1]

/-- What a tier must read for the rule to serve it. The first three fields are the shape of
the plan. The last two identify the nearest selections and upward amounts read from those banks. -/
structure Reads (D : Tier 16796) (φ M c : Bank) : Prop where
  a : D.pack.a = 162
  w : D.pack.w = 2*D.m+1
  bias : D.pack.bias = 2^161

  near : ∀ (l : Fin D.m) (z : Reserve 16796), D.R (D.idx l) z =
    select (RowSource.view (wordOf 60 D.m (dotAt φ M D.k z.2.val z.1.val) .nearest)) l.val
  up : ∀ z : Reserve 16796, amount D.t (D.rows z) =
    result (select (RowSource.view
      (wordOf 30 1 (fun _ => upAt φ c z.2.val z.1.val) .up)) 0) 30

theorem near_read (w : Widths φ M c) (hk : k ≤ 26) (i r : ℕ) (hl : l < m) :
    result (select (RowSource.view (wordOf 60 m (dotAt φ M k i r) .nearest)) l) 60 =
      rd 60 .nearest (dotAt φ M k i r l) := by
  refine word_read (by decide) hl fun j hj => ?_
  rw [← near_lane (c := c) hk hj]
  have h := bound (K := 26) (x := feature φ i) (p := 2^42) (c := fun q _ => coef M c k m r q j) 0
    (fun q _ => feature_range w i q) (by positivity) fun q _ => coef_range w k m r q j
  have e : ((26 : ℕ) : ℤ) * (2^44 * 2^127) + base 60 ≤ 2^191 := by norm_num [base]
  unfold exact at h
  linarith

theorem up_read (w : Widths φ M c) (i r : ℕ) :
    result (select (RowSource.view (wordOf 30 1 (fun _ => upAt φ c i r) .up)) 0) 30 =
      rd 30 .up (upAt φ c i r) := by
  refine word_read (by decide) (by decide) fun j _ => ?_
  have h := bound (K := 26) (x := feature φ i) (p := 2^42) (c := fun q _ => coef M c 0 0 r q 0) 0
    (fun q _ => feature_range w i q) (by positivity) fun q _ => coef_range w 0 0 r q 0
  have u := up_lane (φ := φ) (M := M) (c := c) (k := 0) (m := 0) (i := i) (r := r)
  have e : ((26 : ℕ) : ℤ) * (2^44 * 2^127) + base 30 ≤ 2^191 := by norm_num [base]
  unfold exact at h
  rw [Nat.mul_zero] at u
  rw [u,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^30)] at h
  have pos := abs_nonneg (upAt φ c i r)
  linarith

/-- The production site test passes at every site. No site is evaluated. -/
theorem rule_site {D : Tier 16796} (h : Reads D φ M c) (w : Widths φ M c)
    (kit : g.For M c D.k D.m) (i : Fin 16796) :
    Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
      i (rule g φ i.val) = true := by
  have hk : D.k ≤ 26 := by simpa using Fintype.card_le_of_embedding D.pick
  have lane (t l : ℕ) (ht : t < 7) (hl : l < 2*D.m+1) :
      digit D.pack (rule g φ i.val) (D.pack.w*t+l) = _ :=
    (show digit D.pack (rule g φ i.val) (D.pack.w*t+l) =
        valueAt 192 ((2*D.m+1)*t+l) (2^161) (rule g φ i.val) by
      rw [digit,h.a,h.w,h.bias]).trans (rule_lane w kit i.val t l ht hl)
  have good : Fused.maskedWord D.pack.a (D.pack.w*7) (rule g φ i.val) = true := by
    refine (Fused.masked_iff D.pack _ _).mpr ((good_iff _ _ _).mpr ?_)
    unfold Good
    rw [h.a,h.w,h.bias]
    exact ⟨_,rule_encodes w kit i.val,rule_fits w i.val⟩
  rw [Fused.siteWith,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨good,decide_eq_true fun j => ?_⟩,?_⟩
  · refine decide_eq_true fun t => ?_
    have hl := (D.idx.symm j).isLt
    have near := h.near (D.idx.symm j) (closeSource t.val,i)
    rw [Equiv.apply_symm_apply] at near
    rw [lane t.val _ t.isLt (by omega),ite_eq_right (by omega),near_lane hk hl]
    change _ = result (D.R j (closeSource t.val,i)) 60
    rw [near]
    exact (near_read w hk i.val _ hl).symm
  · refine decide_eq_true fun t => ?_
    rw [lane t.val _ t.isLt (by omega),ite_eq_left rfl,up_lane,up_scaled]
    change _ = amount D.t (D.rows (closeSource t.val,i))
    rw [h.up]
    exact (up_read w i.val _).symm

/-! ## Stored words -/

/-- A stored word that the site test accepts agrees with the rule in every tested lane. -/
theorem rule_only {D : Tier 16796} (h : Reads D φ M c) (w : Widths φ M c)
    (kit : g.For M c D.k D.m) (B : Book) (i : Fin 16796) {v : ℕ}
    (ok : Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7))
      (Fused.highMask D.pack.a (D.pack.w*7)) i v = true) :
    (v &&& Fused.laneMask D.pack (Fused.laneSel D)) =
      (rule g φ i.val &&& Fused.laneMask D.pack (Fused.laneSel D)) := by
  have wide : 2*D.m < D.pack.w := by rw [h.w]; omega
  have a := Fused.site_fast SiteIndex.numbering B (Contour.enter Contour.start) wide
    (Fused.highMask D.pack.a (D.pack.w*7)) i v
  have b := Fused.site_fast SiteIndex.numbering B (Contour.enter Contour.start) wide
    (Fused.highMask D.pack.a (D.pack.w*7)) i (rule g φ i.val)
  rw [ok] at a
  rw [rule_site h w kit i] at b
  have p := a.symm
  have q := b.symm
  simp only [Fused.siteFast,Bool.and_eq_true,decide_eq_true_eq] at p q
  exact p.2.2.trans q.2.2.symm

/-- Under the rule hypotheses, a mismatch in any nearest lane l < D.m of a block t < 7 forces rejection. -/
theorem rule_rejects {D : Tier 16796} (h : Reads D φ M c) (w : Widths φ M c)
    (kit : g.For M c D.k D.m) (i : Fin 16796) {v t l : ℕ} (ht : t < 7) (hl : l < D.m)
    (ne : valueAt 192 ((2*D.m+1)*t+l) (2^161) v ≠
      valueAt 192 ((2*D.m+1)*t+l) (2^161) (rule g φ i.val)) :
    Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
      i v = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  have a := ok
  have b := rule_site h w kit i
  rw [Fused.siteWith,Bool.and_eq_true,Bool.and_eq_true] at a b
  have p := of_decide_eq_true (of_decide_eq_true a.1.2 (D.idx ⟨l,hl⟩)) ⟨t,ht⟩
  have q := of_decide_eq_true (of_decide_eq_true b.1.2 (D.idx ⟨l,hl⟩)) ⟨t,ht⟩
  rw [Equiv.symm_apply_apply,digit,h.a,h.w,h.bias] at p q
  exact ne (p.trans q.symm)

end CloseRule
