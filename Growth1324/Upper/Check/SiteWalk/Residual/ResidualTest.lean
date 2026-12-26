import Growth1324.Upper.Check.SiteWalk.Residual.WideLanes
import Growth1324.Upper.Check.Basis.Header

/-! The residual site test: the copy transfer and both rounding guards.

`BoundaryParts.transferAt` evaluates rational sums over twenty copies for each of 26 fields. With
the coordinates of `TableCodec.copyZ` its first clause is an identity, proved here once. What is
left is a pair of packed combinations, two comparisons for `eAt` and the feature checks. -/
namespace PacketFields
open Packed Word22 Assembly Coefficient
open TableCodec (Bank copyH copyU copyZ embed phi)
open CloseRule (cut)

/-! ## Evaluation -/

/-- The copy tables: ten projections, their common diagonal, the rounded inverse and the vector. -/
structure Copies where
  H : Bank
  S : Bank
  G : Bank
  W : Bank
  s : ℤ

/-- The features of sites `a` to `a+n-1`, cut out of part `p` of the bank. -/
def block (φ : Bank) (p a n : ℕ) : ℕ :=
  (φ.parts.get 0 φ.depth p >>> (44*(26*a-φ.per*p))) % 2^(44*(26*n))

def feat (B s j : ℕ) : ℤ := (((cut B (44*26) s >>> (44*j)) % 2^44 : ℕ) : ℤ) - 2^42

variable (c : Copies) (B s : ℕ)

def gcol (j : ℕ) : ℤ := pack 256 10 fun a => c.G.int (10*a+j)
def hrow (d : ℕ) : ℤ := pack 256 10 fun j => c.H.int (10*d+j)

def urow : ℕ := (total 10 (fun j => feat B s (10+j) * gcol c j) + lift 10).toNat
def uAt (a : ℕ) : ℤ := (valueAt 256 a (2^200) (urow c B s) + 2^39) / 2^40
def nrow : ℕ := (total 10 (fun d => uAt c B s d * hrow c d) + lift 10).toNat
def numAt (j : ℕ) : ℤ := 2^40 * feat B s (10+j) - valueAt 256 j (2^200) (nrow c B s)

def eAt : ℤ := feat B s 0 * c.W.int 0 + total 6 fun j => feat B s (20+j) * c.W.int (1+j)

def signsOK : Bool :=
  decide (feat B s 0 = 2^40) && (each (fun j => decide (0 ≤ feat B s (20+j))) 6 &&
    decide (total 19 (fun j => ((feat B s (1+j)).natAbs : ℤ)) ≤ 2^42))

def copyOK : Bool :=
  decide (0 ≤ eAt c B s) && decide (2^80 * (c.s^2 * total 10 (fun a => uAt c B s a ^ 2) +
    total 10 (fun j => numAt c B s j ^ 2)) ≤ eAt c B s ^ 2 * c.s^2)

def siteTest : Bool := signsOK B s && copyOK c B s

/-- The ten diagonal entries are one nonzero number. -/
def diagOK : Bool := decide (c.s ≠ 0) && each (fun j => decide (c.S.int j = c.s)) 10

/-! ## Reads -/

theorem feat_eq {φ : Bank} {p a n s j : ℕ} (st : φ.stride = 44) (hs : s < n) (hj : j < 26)
    (lo : φ.per*p ≤ 26*a) (hi : 26*(a+n) ≤ φ.per*(p+1)) (size : 26*(a+n) ≤ φ.total) :
    feat (block φ p a n) s j = phi φ (a+s) j := by
  have k1 : 26*(a+s)+j < 26*(a+n) := by omega
  have dv : (26*(a+s)+j) / φ.per = p := by
    have e0 := Nat.mul_comm φ.per p
    have e1 := Nat.mul_comm φ.per (p+1)
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have md : (26*(a+s)+j) % φ.per = 26*(a+s)+j - φ.per*p := by
    have h := Nat.div_add_mod (26*(a+s)+j) φ.per
    rw [dv] at h
    omega
  rw [feat,phi,Bank.nat,ite_eq_left (k1.trans_le size),Bank.part,dv,md,st,field_cut _ _ _ _ _ hj]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [block,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hb : b < 44
  · have u : 44*(26*s+j)+b < 44*(26*n) := by omega
    have v : 44*(26*a-φ.per*p)+(44*(26*s+j)+b) = 44*(26*(a+s)+j-φ.per*p)+b := by omega
    simp only [hb,u,v,decide_true,Bool.true_and]
  · simp only [hb,decide_false,Bool.false_and]

theorem feat_abs (B s j : ℕ) : |feat B s j| ≤ 2^44 := by
  have h : (cut B (44*26) s >>> (44*j)) % 2^44 < 2^44 := Nat.mod_lt _ (by positivity)
  rw [feat,abs_le]
  constructor <;> omega

structure Sized (c : Copies) : Prop where
  H : c.H.stride = 63+1 ∧ c.H.bias = 2^63
  G : c.G.stride = 63+1 ∧ c.G.bias = 2^63

theorem u_lane (w : Sized c) {a : ℕ} (ha : a < 10) : valueAt 256 a (2^200) (urow c B s) =
    total 10 fun j => feat B s (10+j) * c.G.int (10*a+j) := by
  unfold urow gcol
  exact lane (n := 10) (K := 10) (a := fun j => feat B s (10+j)) (f := fun j a => c.G.int (10*a+j))
    ha (by decide) (fun j _ => (feat_abs B s (10+j)).trans (by norm_num))
    fun _ _ _ _ => CloseRule.int_range c.G w.G.1 w.G.2 _

theorem u_abs (w : Sized c) {a : ℕ} (ha : a < 10) : |uAt c B s a| ≤ 2^127 := by
  have b : |total 10 fun j => feat B s (10+j) * c.G.int (10*a+j)| ≤ (10 : ℕ)*(2^44*2^63) :=
    total_abs fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (feat_abs B s _) (CloseRule.int_range c.G w.G.1 w.G.2 _) (abs_nonneg _)
        (by positivity)
  rw [uAt,u_lane c B s w ha]
  generalize total 10 (fun j => feat B s (10+j) * c.G.int (10*a+j)) = x at b ⊢
  norm_num [abs_le] at b ⊢
  constructor <;> omega

theorem n_lane (w : Sized c) {j : ℕ} (hj : j < 10) : valueAt 256 j (2^200) (nrow c B s) =
    total 10 fun d => uAt c B s d * c.H.int (10*d+j) := by
  unfold nrow hrow
  exact lane (n := 10) (K := 10) (a := uAt c B s) (f := fun d j => c.H.int (10*d+j))
    hj (by decide) (fun _ hd => u_abs c B s w hd)
    fun _ _ _ _ => CloseRule.int_range c.H w.H.1 w.H.2 _

variable {c : Copies} {B s : ℕ} {φ : Bank} {i : ℕ}

theorem u_eq (w : Sized c) (hf : ∀ j, j < 26 → feat B s j = phi φ i j) {a : ℕ} (ha : a < 10) :
    uAt c B s a = copyU φ c.G 10 i a := by
  have e : (total 10 fun j => feat B s (10+j) * c.G.int (10*a+j)) =
      total (20-10) fun j => c.G.int ((20-10)*a+j) * phi φ i (10+j) :=
    CloseRule.total_congr fun j hj => by rw [hf _ (by omega),mul_comm]
  rw [uAt,u_lane c B s w ha,e,copyU]

/-- The numerator for the last ten coordinates of `copyZ`, with denominator `2^40` times the diagonal. -/
def rest (c : Copies) (φ : Bank) (i j : ℕ) : ℤ :=
  2^40 * phi φ i (10+j) - total 10 fun d => c.H.int (10*d+j) * copyU φ c.G 10 i d

theorem num_eq (w : Sized c) (hf : ∀ j, j < 26 → feat B s j = phi φ i j) {j : ℕ} (hj : j < 10) :
    numAt c B s j = rest c φ i j := by
  have e : (total 10 fun d => uAt c B s d * c.H.int (10*d+j)) =
      total 10 fun d => c.H.int (10*d+j) * copyU φ c.G 10 i d :=
    CloseRule.total_congr fun d hd => by rw [u_eq w hf hd,mul_comm]
  rw [numAt,n_lane c B s w hj,rest,hf _ (by omega),e]

/-! ## The copy transfer -/

theorem sum_over {n : ℕ} (f : Fin n → ℚ) (a : ℚ) : ∑ p, f p / a = (∑ p, f p) / a := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem cast_total (n : ℕ) (f : ℕ → ℤ) : ((total n f : ℤ) : ℚ) = ∑ p : Fin n, (f p.val : ℚ) := by
  rw [← sum_fin,Int.cast_sum]

theorem z_low (H S G : Bank) (i : ℕ) (a : Fin 10) :
    copyZ φ H S G 10 10 i (Fin.castAdd 10 a).val = (copyU φ G 10 i a.val : ℚ) / 2^40 := by
  rw [copyZ,ite_eq_left (show (Fin.castAdd 10 a).val < 10 from a.isLt)]
  rfl

theorem z_high (c : Copies) (i : ℕ) (a : Fin 10) :
    copyZ φ c.H c.S c.G 10 10 i (Fin.natAdd 10 a).val =
      (rest c φ i a.val : ℚ) / ((2^40 * c.S.int a.val : ℤ) : ℚ) := by
  rw [copyZ,ite_eq_right (show ¬ (Fin.natAdd 10 a).val < 10 by simp),
    show (Fin.natAdd 10 a).val - 10 = a.val by simp]
  rfl

/-- With all ten diagonal entries nonzero, the twenty copies rebuild the dropped fields exactly. -/
theorem copy_mix (live : ∀ j, j < 10 → c.S.int j ≠ 0) (i : ℕ) (j : Field) :
    ∑ a : Fin (10+10), dyad 40 (copyH c.H c.S 10 10 a.val) j * copyZ φ c.H c.S c.G 10 10 i a.val =
      if 10 ≤ j.val ∧ j.val < 20 then (phi φ i j.val : ℚ) / 2^40 else 0 := by
  by_cases hj : 10 ≤ j.val ∧ j.val < 20
  · rw [ite_eq_left hj,Fin.sum_univ_add]
    obtain ⟨q,hq,e⟩ : ∃ q, q < 10 ∧ j.val = 10+q := ⟨j.val-10,by omega,by omega⟩
    have low (a : Fin 10) : dyad 40 (copyH c.H c.S 10 10 (Fin.castAdd 10 a).val) j *
        copyZ φ c.H c.S c.G 10 10 i (Fin.castAdd 10 a).val =
        ((c.H.int (10*a.val+q) * copyU φ c.G 10 i a.val : ℤ) : ℚ) / 2^80 := by
      rw [z_low,dyad,copyH,ite_eq_left hj,
        ite_eq_left (show (Fin.castAdd 10 a).val < 10 from a.isLt),
        show (20-10)*(Fin.castAdd 10 a).val+(j.val-10) = 10*a.val+q by rw [Fin.val_castAdd]; omega]
      push_cast
      ring
    have high (a : Fin 10) : dyad 40 (copyH c.H c.S 10 10 (Fin.natAdd 10 a).val) j *
        copyZ φ c.H c.S c.G 10 10 i (Fin.natAdd 10 a).val =
        if a = ⟨q,hq⟩ then (rest c φ i q : ℚ) / 2^80 else 0 := by
      rw [z_high,dyad,copyH,ite_eq_left hj,
        ite_eq_right (show ¬ (Fin.natAdd 10 a).val < 10 by simp),
        show (Fin.natAdd 10 a).val - 10 = a.val by simp,show j.val-10 = q by omega]
      by_cases ha : a.val = q
      · rw [ite_eq_left ha,ite_eq_left (Fin.ext ha),ha]
        have ne : (c.S.int q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (live q hq)
        push_cast
        field_simp
        ring
      · rw [ite_eq_right ha,ite_eq_right fun z => ha (congrArg Fin.val z)]
        simp
    simp only [low,high,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [sum_over,← cast_total 10 fun a => c.H.int (10*a+q) * copyU φ c.G 10 i a,rest,e]
    push_cast
    ring
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [dyad,copyH,ite_eq_right hj]
    simp

theorem copy_sq (hS : ∀ j, j < 10 → c.S.int j = c.s) (hs : c.s ≠ 0) (i : ℕ) :
    ∑ a : Fin (10+10), copyZ φ c.H c.S c.G 10 10 i a.val ^ 2 =
      ((c.s^2 * total 10 (fun a => copyU φ c.G 10 i a ^ 2) +
        total 10 (fun j => rest c φ i j ^ 2) : ℤ) : ℚ) / (2^80 * (c.s : ℚ)^2) := by
  have ne : (c.s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  have low (a : Fin 10) : copyZ φ c.H c.S c.G 10 10 i (Fin.castAdd 10 a).val ^ 2 =
      ((copyU φ c.G 10 i a.val ^ 2 : ℤ) : ℚ) / 2^80 := by
    rw [z_low]
    push_cast
    ring
  have high (a : Fin 10) : copyZ φ c.H c.S c.G 10 10 i (Fin.natAdd 10 a).val ^ 2 =
      ((rest c φ i a.val ^ 2 : ℤ) : ℚ) / (2^80 * (c.s : ℚ)^2) := by
    rw [z_high,hS _ a.isLt]
    push_cast
    rw [div_pow]
    ring
  rw [Fin.sum_univ_add]
  simp only [low,high]
  rw [sum_over,sum_over,← cast_total 10 fun a => copyU φ c.G 10 i a ^ 2,
    ← cast_total 10 fun j => rest c φ i j ^ 2]
  push_cast
  field_simp

/-- The transfer of the packet is the one that the copy tables give. -/
structure Moves {n : ℕ} (φ : Bank) (c : Copies) (M : Transfer n) : Prop where
  size : M.m = 10+10
  axes : ∀ a : Fin M.m, M.H a = dyad 40 (copyH c.H c.S 10 10 a.val)
  upper : M.V = dyad 40 (embed c.W 0)
  parts : ∀ i (a : Fin M.m), M.z i a = copyZ φ c.H c.S c.G 10 10 i.val a.val

theorem eval_upper {f : Row} (hf : ∀ j : Field, f j = (phi φ i j.val : ℚ) / 2^40) (W : Bank) :
    eval f (dyad 40 (embed W 0)) = ((phi φ i 0 * W.int 0 +
      total 6 (fun j => phi φ i (20+j) * W.int (1+j)) : ℤ) : ℚ) / 2^80 := by
  have term (j : Field) : f j * dyad 40 (embed W 0) j = (((fun j : ℕ => phi φ i j *
      (if j = 0 then W.int 0 else if 20 ≤ j then W.int (j-19) else 0)) j.val : ℤ) : ℚ) / 2^80 := by
    rw [hf,dyad,embed,Nat.zero_add]
    push_cast
    ring
  rw [eval,Finset.sum_congr rfl fun j _ => term j,sum_over,
    ← cast_total 26 fun j => phi φ i j *
      (if j = 0 then W.int 0 else if 20 ≤ j then W.int (j-19) else 0)]
  simp [total,add_assoc]

theorem transfer_ok {n : ℕ} {M : Transfer n} {P : Policy} {f : Row} {i : Fin n} (h : Moves φ c M)
    (hw : P.width = 10) (hf : ∀ j : Field, f j = (phi φ i.val j.val : ℚ) / 2^40)
    (hs : c.s ≠ 0) (hS : ∀ j, j < 10 → c.S.int j = c.s) {e : ℤ}
    (he : e = phi φ i.val 0 * c.W.int 0 + total 6 fun j => phi φ i.val (20+j) * c.W.int (1+j))
    (sign : 0 ≤ e) (size : 2^80 * (c.s^2 * total 10 (fun a => copyU φ c.G 10 i.val a ^ 2) +
      total 10 (fun j => rest c φ i.val j ^ 2)) ≤ e^2 * c.s^2) :
    BoundaryParts.transferAt P M f i = true := by
  obtain ⟨m,MH,V,z,dest,label⟩ := M
  obtain ⟨hm,hH,hV,hz⟩ := h
  dsimp only at hm hH hV hz
  subst hm
  have ev := eval_upper hf c.W
  rw [← he,← hV] at ev
  refine decide_eq_true ⟨fun j => ?_,?_,?_⟩
  · rw [lost,hw,Coefficient.mix]
    simp only [hH,hz]
    rw [copy_mix (fun j hj => by rw [hS j hj]; exact hs),hf]
  · change 0 ≤ eval f V
    rw [ev]
    exact div_nonneg (by exact_mod_cast sign) (by positivity)
  · change Coefficient.sq (z i) ≤ eval f V ^ 2
    rw [ev,Coefficient.sq]
    simp only [hz]
    rw [copy_sq hS hs]
    have ne : (0 : ℚ) < (c.s : ℚ)^2 := by positivity
    have big := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℚ)).mpr size)
      (show (0 : ℚ) ≤ 2^80 by positivity)
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_of_eq_of_le ?_ (big.trans_eq ?_) <;> push_cast <;> ring

/-! ## Both rounding guards -/

theorem policy_ok {P : Policy} (lo : 0 < P.width) (hi : P.width ≤ 20) (off : P.offset = 2)
    {f : Row} {F : ℕ → ℤ} (hf : ∀ j : Field, f j = (F j.val : ℚ) / 2^40) (one : F 0 = 2^40)
    (sign : ∀ j, j < 6 → 0 ≤ F (20+j)) (small : total 19 (fun j => ((F (1+j)).natAbs : ℤ)) ≤ 2^42) :
    siteOK P f = true := by
  let g (j : ℕ) : ℤ := if j = 0 then -2^42 else if j < 20 then ((F j).natAbs : ℤ) else 0
  have term (j : Field) : budget P f j ≤ (g j.val : ℚ) / 2^81 := by
    rw [budget]
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl,off]
      norm_num [g,ExactGap.price,ExactGap.U]
    have v0 : ¬ j.val = 0 := fun z => h0 (Fin.ext z)
    have nn : (0 : ℚ) ≤ (g j.val : ℚ) / 2^81 := by
      refine div_nonneg (Int.cast_nonneg ?_) (by positivity)
      simp only [g,ite_eq_right v0]
      split_ifs <;> positivity
    rw [ite_eq_right h0]
    split_ifs with hj
    · refine le_of_eq ?_
      simp only [g,ite_eq_right v0,ite_eq_left (hj.trans_le hi)]
      rw [hf,abs_div,tick,ExactGap.U,Int.natCast_natAbs]
      push_cast
      rw [abs_of_pos (show (0 : ℚ) < 2^40 by positivity)]
      ring
    · exact nn
  refine decide_eq_true ⟨lo,hi,?_,fun j hj => ?_,(Finset.sum_le_sum fun j _ => term j).trans ?_⟩
  · rw [hf]
    change (F 0 : ℚ) / 2^40 = 1
    rw [one]
    norm_num
  · rw [hf]
    have h := sign (j.val-20) (by omega)
    rw [Nat.add_sub_cancel' hj] at h
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  · rw [sum_over,← cast_total 26]
    have b : total 26 g ≤ 0 := by
      simp only [total] at small
      simp only [total,g]
      norm_num at small ⊢
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr b) (by positivity)

end PacketFields
