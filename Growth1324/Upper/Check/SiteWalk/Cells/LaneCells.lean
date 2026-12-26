import Growth1324.Upper.Check.SiteWalk.Residual.WideLanes

/-! The matrix cells of a tier, one lane at a time.

`PayTab.matOK` sums a double product for every cell. Here one lane is one packed linear
combination of the columns of `A`, and one more of the rows of `Z`. Each cell is then a
comparison of single fields. A table maps row indices to packed rows, which may be
read more than once for a row. The kernel builds every packed word from the stored tables. -/
namespace PacketFields
open Packed Word22 Folded Folded.Order Folded.Order.Arithmetic Assembly
open TableCodec (Bank)
open CloseRule (cut pile fill)

/-! ## Evaluation -/

/-- Entry `j` of a packed row with 64-bit or 128-bit entries, respectively. -/
def short (w j : ℕ) : ℤ := valueAt 64 j (2^63) w
def long (w j : ℕ) : ℤ := valueAt 128 j (2^127) w

/-- The packed rows of one tier. `C` and `E` are the close and direct products of the rows. -/
structure Rows where
  A : ℕ → ℕ
  H : ℕ → ℕ
  Z : ℕ → ℕ
  S : ℕ
  W : ℕ → ℕ
  C : ℕ → ℕ
  E : ℕ → ℕ

variable (g : Rows) (k r z h : ℕ)

/-- `n` entries, given with their bias, in lanes of 256 bits. -/
def widen (n h : ℕ) (f : ℕ → ℕ) : ℤ :=
  ((pile 256 (fill n f) h 0 : ℕ) : ℤ) - pack 256 n fun _ => 2^63

def colA (d : ℕ) : ℤ := widen (8*k) h fun q => (g.A q >>> (64*d)) % 2^64
def rowZ (d : ℕ) : ℤ := widen (8*k) h fun q => (g.Z d >>> (64*q)) % 2^64

/-- All exact products of lane `l`. -/
def crossRow (l : ℕ) : ℕ :=
  (total (8*k) (fun d => long (g.W l) d * colA g k h d) + lift (8*k)).toNat

/-- In row `d` of `H`, sum columns `i%k + k*a` over `i/k ≤ a < 8`. -/
def tailH (i d : ℕ) : ℤ :=
  total 8 fun a => if i/k ≤ a then short (g.H d) (i%k + k*a) else 0

def lossRow (i : ℕ) : ℕ :=
  (total r (fun d => tailH g k i d * rowZ g k h d) + lift (8*k)).toNat

def exactAt (l q : ℕ) : ℤ :=
  if l < r then 2^80 * short (g.Z l) q
  else short g.S (l-r) *
    ((if (l-r)%k = q%k ∧ (l-r)/k ≤ q/k then 2^(40+z) else 0) -
      valueAt 256 q (2^200) (lossRow g k r h (l-r)))

def cellOK (l q : ℕ) : Bool :=
  let x := valueAt 256 q (2^200) (crossRow g k h l)
  let w := long (g.W l) q
  decide (w = exactAt g k r z h l q) &&
    (decide (long (g.C l) q = rd (30+z) .nearest x) &&
      decide (long (g.E l) q = rd (30+z) .nearest (2^10 * (424128020 * w) - x)))

def rowOK (l : ℕ) : Bool := each (cellOK g k r z h l) (8*k)

/-! ## Reads -/

theorem value_abs {s : ℕ} (j w : ℕ) : |valueAt (s+1) j (2^s) w| ≤ 2^s := by
  unfold valueAt
  have lt := Nat.mod_lt (w >>> ((s+1)*j)) (Nat.two_pow_pos (s+1))
  generalize w >>> ((s+1)*j) % 2^(s+1) = v at lt ⊢
  have up : (v : ℤ) < 2^s * 2 := by exact_mod_cast (pow_succ 2 s) ▸ lt
  have lo := Int.natCast_nonneg v
  rw [abs_le]
  constructor <;> linarith

theorem short_abs (w j : ℕ) : |short w j| ≤ 2^63 := value_abs j w
theorem long_abs (w j : ℕ) : |long w j| ≤ 2^127 := value_abs j w

theorem widen_eq {n h : ℕ} (tall : n ≤ 2^h) (f : ℕ → ℕ) :
    widen n h f = pack 256 n fun q => (f q : ℤ) - 2^63 := by
  have e : pack 256 n (fun q => (f q : ℤ)) =
      pack 256 n fun q => ((f q : ℤ) - 2^63) + 2^63 := pack_eq fun _ _ => by ring
  rw [widen,CloseRule.fill_eq tall,cast_digits,e,pack_add,add_sub_cancel_right]

theorem inside {n i j a t : ℕ} (hi : i < a) (hj : j < n) (h : n*a ≤ t) : n*i+j < t := by
  have b := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at b
  omega

/-- Lane `l` of a bank that is stored in one part. -/
theorem one_part {b : Bank} (st : b.stride = 128) (bi : b.bias = 2^127) {n l j : ℕ} (hj : j < n)
    (lt : n*l+j < b.total) (one : b.total ≤ b.per) :
    long (cut (b.part 0) (128*n) l) j = b.int (n*l+j) := by
  rw [long,Bank.int,ite_eq_left lt,valueAt,valueAt,field_cut _ _ _ _ _ hj,
    Nat.mod_eq_of_lt (lt.trans_le one),Bank.part,Bank.part,Nat.div_eq_of_lt (lt.trans_le one),
    Nat.zero_div,st,bi]

/-- Lane `l` of a bank that is stored in parts of `c` lanes. -/
def lane128 (b : Bank) (n c l : ℕ) : ℕ := cut (b.parts.get 0 b.depth (l/c)) (128*n) (l%c)

theorem in_parts {b : Bank} (st : b.stride = 128) (bi : b.bias = 2^127) {n c l j : ℕ}
    (per : b.per = n*c) (hj : j < n) (lt : n*l+j < b.total) :
    long (lane128 b n c l) j = b.int (n*l+j) := by
  have pos : 0 < n := Nat.zero_lt_of_lt hj
  have dv : (n*l+j)/n = l := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hj,Nat.add_zero]
  have md : (n*l+j)%n = j := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have q : (n*l+j)/b.per = l/c := by rw [per,← Nat.div_div_eq_div_mul,dv]
  have m : (n*l+j)%b.per = n*(l%c)+j := by rw [per,Nat.mod_mul,dv,md,Nat.add_comm]
  rw [long,lane128,Bank.int,ite_eq_left lt,valueAt,valueAt,field_cut _ _ _ _ _ hj,m,Bank.part,q,
    st,bi]

/-! ## The exact weights -/

theorem back_sum {k r : ℕ} (H Z : Table (Fin r) (Col k)) (z : ℕ) (c q : Col k) :
    (∑ u, back8 c u * complement H Z z u q) =
      (if c.2 = q.2 ∧ c.1.val ≤ q.1.val then 2^(40+z) else 0) -
        ∑ d, (∑ a : Fin 8, if c.1.val ≤ a.val then H d (a,c.2) else 0) * Z d q := by
  have first : (∑ u, back8 c u * (2^(40+z) * ident u q)) =
      if c.2 = q.2 ∧ c.1.val ≤ q.1.val then 2^(40+z) else 0 := by
    simp only [ident,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,back8,
      ite_mul,one_mul,zero_mul,ite_and]
  have tail (d : Fin r) : (∑ u, back8 c u * H d u) =
      ∑ a : Fin 8, if c.1.val ≤ a.val then H d (a,c.2) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [back8,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [complement,mul_sub,Finset.sum_sub_distrib]
  rw [first]
  refine congrArg _ ?_
  simp only [← tail,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => (mul_assoc _ _ _).symm

/-! ## What a packet must satisfy -/

/-- The physical number of a lane: `r` scalar lanes, then the channels in column order. -/
def laneNo {r k : ℕ} : Lane r k → ℕ := Sum.elim (fun d => d.val) fun c => r + pos c

/-- Tier `D` and its cache `M` read the rows `g` in lane order. -/
structure Binds {n : ℕ} (D : Tier n) (M : PayTab.Mat) (m : ℕ) : Prop where
  hk : D.k = k
  hr : D.r = r
  hm : D.m = m
  hz : D.z = z
  A : ∀ i j, D.A i j = short (g.A (pos i)) (pos j)
  H : ∀ d j, D.H d j = short (g.H d.val) (pos j)
  Z : ∀ d j, D.Z d j = short (g.Z d.val) (pos j)
  dual : ∀ j, D.dual j = short g.S (pos j)
  idx : ∀ l, laneNo (D.idx l) = l.val
  weight : ∀ p l q, l < m → q < 8*k → p.val = 8*k*l+q →
    PayTab.weight D M p = long (g.W l) q
  rounded : ∀ p l q, l < m → q < 8*k → p.val = 8*k*l+q →
    PayTab.rounded D M p = (long (g.C l) q,long (g.E l) q)

variable {g k r z h} {n m : ℕ} {D : Tier n} {M : PayTab.Mat}

theorem slot_val (l : Fin D.m) (q : Col D.k) :
    (Hoist.slots D (D.idx l,q)).val = 8*D.k*l.val + pos q := by
  change (finProdFinEquiv (D.idx.symm (D.idx l),finProdFinEquiv q)).val = _
  rw [Equiv.symm_apply_apply]
  exact Nat.add_comm _ _

/-- An accepted cell is a cell of the production test. -/
theorem cell_ok (b : Binds g k r z D M m) (cols : 8*k ≤ 2^8) (ranks : r ≤ 2^8) (tall : 8*k ≤ 2^h)
    (l : Fin D.m) (q : Col D.k) (ok : cellOK g k r z h l.val (pos q) = true) :
    PayTab.matOK D M (Hoist.slots D (D.idx l,q)) = true := by
  obtain ⟨rfl,rfl,rfl,rfl,hA,hH,hZ,hS,hI,hW,hR⟩ := b
  have ql : pos q < 8*D.k := (finProdFinEquiv q).isLt
  have wt (b : Col D.k) : PayTab.weight D M (Hoist.slots D (D.idx l,b)) =
      long (g.W l.val) (pos b) := hW _ _ _ l.isLt (finProdFinEquiv b).isLt (slot_val l b)
  have cross : valueAt 256 (pos q) (2^200) (crossRow g D.k h l.val) =
      Arithmetic.cross D.A (fun a b => PayTab.weight D M (Hoist.slots D (a,b))) q (D.idx l) := by
    unfold crossRow colA
    simp only [widen_eq tall]
    refine (lane ql cols (fun j _ => long_abs _ _) fun j _ i _ => short_abs (g.A i) j).trans ?_
    rw [Arithmetic.cross,← sum_pos]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [wt,hA,mul_comm]
  have orig : exactAt g D.k D.r D.z h l.val (pos q) = Hoist.original D (D.idx l) q := by
    have no := hI l
    unfold Hoist.original
    cases e : D.idx l with
    | inl d =>
      rw [e] at no
      change d.val = l.val at no
      change _ = 2^80 * D.Z d q
      rw [← no,exactAt,ite_eq_left d.isLt,hZ]
    | inr c =>
      rw [e] at no
      change D.r + pos c = l.val at no
      have kp : 0 < D.k := Nat.zero_lt_of_lt c.2.isLt
      have dv (c : Col D.k) : pos c / D.k = c.1.val ∧ pos c % D.k = c.2.val := by
        rw [pos_eq]
        exact ⟨by rw [Nat.add_mul_div_left _ _ kp,Nat.div_eq_of_lt c.2.isLt,Nat.zero_add],
          by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.2.isLt]⟩
      have tl (d : ℕ) (hd : d < D.r) : tailH g D.k (pos c) d =
          ∑ a : Fin 8, if c.1.val ≤ a.val then D.H ⟨d,hd⟩ (a,c.2) else 0 := by
        rw [tailH,← sum_fin,(dv c).1,(dv c).2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hH]
        rfl
      have loss : valueAt 256 (pos q) (2^200) (lossRow g D.k D.r h (pos c)) =
          ∑ d, (∑ a : Fin 8, if c.1.val ≤ a.val then D.H d (a,c.2) else 0) * D.Z d q := by
        unfold lossRow rowZ
        simp only [widen_eq tall]
        refine (lane ql ranks (fun j hj => ?_) fun j _ i _ => short_abs (g.Z j) i).trans ?_
        · have b : |tailH g D.k (pos c) j| ≤ (8 : ℕ)*2^63 := total_abs fun a ha => by
            split_ifs
            · exact short_abs _ _
            · norm_num
          exact b.trans (by norm_num)
        · rw [← sum_fin]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [tl _ d.isLt,hZ]
      change _ = D.dual c * ∑ u, back8 c u * complement D.H D.Z D.z u q
      rw [back_sum,← loss,hS,← no,exactAt,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        (dv c).1,(dv c).2,(dv q).1,(dv q).2]
      simp only [Fin.ext_iff]
  simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,c⟩ := ok
  simp only [PayTab.matOK,Equiv.symm_apply_apply,decide_eq_true_eq]
  refine ⟨(wt q).trans (a.trans orig),?_⟩
  rw [hR _ _ _ l.isLt ql (slot_val l q),b,c,cross,← wt]
  rfl

/-- **Every cell of the production test,** from the lanes. -/
theorem all_cells (b : Binds g k r z D M m) (cols : 8*k ≤ 2^8) (ranks : r ≤ 2^8)
    (tall : 8*k ≤ 2^h) (rows : ∀ l, l < m → rowOK g k r z h l = true) :
    SliceGuard.Runs (PayTab.matOK D M) := by
  refine SliceGuard.runs_iff.mpr fun p => ?_
  obtain ⟨⟨a,q⟩,rfl⟩ := (Hoist.slots D).surjective p
  obtain ⟨l,rfl⟩ := D.idx.surjective a
  exact cell_ok b cols ranks tall l q
    (each_iff.mp (rows l.val (b.hm ▸ l.isLt)) _ (b.hk ▸ (finProdFinEquiv q).isLt))

end PacketFields
