module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.FixedLogarithm
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.Limbs

/-! # Weighted sums of stored rows with two packed multiplications per row

The twelve numbers of a stored row go into one natural number with limbs of 192 bits.
A row then costs one logarithm and one multiplication for the ends, and one for the widths, once for the promoted and
once for the stopped row. Accumulation is exact after division in `logN`. The ends are integers of unit `10^-20`, the logarithm is an
integer of unit `2^-66`, and only the published cells are rounded outward.

`Load` says what the three running numbers mean. `part_sound` adds one row. A negative logarithm is taken with its
absolute value and the row with its sign changed, so no signed arithmetic occurs.

The error of the logarithms: a stored end is at most `2^70` units, about 11.8, and a logarithm is off by at most `2^-65`.
So the error from the logarithms is at most `n * 11.81 * 2^-65`, below `1e-13` for 300000 rows. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq dig dig_add dig_mul dig_sub dig_congr)
open Arith.Pack.Stored (Rec Row RecFacts)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192

/-! ## 1. The twelve numbers of a row -/

def at12 (x : Row) : ℕ → C20
  | 0 => x.v.empty | 1 => x.v.single | 2 => x.v.val | 3 => x.v.l | 4 => x.v.tree | 5 => x.v.ll
  | 6 => x.s.empty | 7 => x.s.single | 8 => x.s.val | 9 => x.s.l | 10 => x.s.tree | 11 => x.s.ll
  | _ => .zero

/-- The value and the slope of the six coordinates of a function along the line. -/
def num12 (A : ℝ → Packed) : ℕ → ℝ
  | 0 => feed A 0 actual.marker | 1 => feed A 1 actual.marker | 2 => feed A 2 actual.marker
  | 3 => feed A 3 actual.marker | 4 => feed A 4 actual.marker | 5 => feed A 5 actual.marker
  | 6 => deriv (feed A 0) actual.marker | 7 => deriv (feed A 1) actual.marker | 8 => deriv (feed A 2) actual.marker
  | 9 => deriv (feed A 3) actual.marker | 10 => deriv (feed A 4) actual.marker | 11 => deriv (feed A 5) actual.marker
  | _ => 0

/-- The speed times an exact zero is an exact zero. -/
theorem speed_zero : rescaleSpeed 8*Compact.Cell.zero = (Compact.Cell.zero : C20) := by decide +kernel

theorem jets_val (x : Row) (i : Fin 6) : (termsOf x.jets).val i = slot x.v i := by fin_cases i <;> rfl

theorem jets_slope (x : Row) (i : Fin 6) : (termsOf x.jets).slope i = slot x.s i := by
  have e : (termsOf x.jets).slope i = slot x.s i+rescaleSpeed 8*Compact.Cell.zero := by fin_cases i <;> rfl
  rw [e,speed_zero]
  exact cell_eq (Int.add_zero _) (Int.add_zero _) (Bool.and_true _)

theorem row_twelve {x : Row} {A : ℝ → Packed} (h : TermFacts (termsOf x.jets) A) :
    ∀ k < 12, Bound (at12 x k) (num12 A k) := by
  have v (i : Fin 6) : Bound (slot x.v i) (feed A i actual.marker) := jets_val x i ▸ h.val i
  have s (i : Fin 6) : Bound (slot x.s i) (deriv (feed A i) actual.marker) := jets_slope x i ▸ h.slope i
  intro k hk
  interval_cases k
  exacts [v 0,v 1,v 2,v 3,v 4,v 5,s 0,s 1,s 2,s 3,s 4,s 5]

def pack12 (g : C20 → ℕ) (x : Row) : ℕ :=
  Nat.add (g x.v.empty) (Nat.mul (Nat.pow 2 192) (Nat.add (g x.v.single) (Nat.mul (Nat.pow 2 192)
    (Nat.add (g x.v.val) (Nat.mul (Nat.pow 2 192) (Nat.add (g x.v.l) (Nat.mul (Nat.pow 2 192)
      (Nat.add (g x.v.tree) (Nat.mul (Nat.pow 2 192) (Nat.add (g x.v.ll) (Nat.mul (Nat.pow 2 192)
        (Nat.add (g x.s.empty) (Nat.mul (Nat.pow 2 192) (Nat.add (g x.s.single) (Nat.mul (Nat.pow 2 192)
          (Nat.add (g x.s.val) (Nat.mul (Nat.pow 2 192) (Nat.add (g x.s.l) (Nat.mul (Nat.pow 2 192)
            (Nat.add (g x.s.tree) (Nat.mul (Nat.pow 2 192) (g x.s.ll))))))))))))))))))))))

theorem dig_twelve (w : ℕ) (f : ℕ → ℕ) : dig w 12 f =
    f 0+2^w*(f 1+2^w*(f 2+2^w*(f 3+2^w*(f 4+2^w*(f 5+2^w*(f 6+2^w*(f 7+2^w*(f 8+2^w*(f 9+2^w*(f 10+2^w*(f 11))))))))))) := by
  simp only [dig,Finset.sum_range_succ,Finset.sum_range_zero]
  ring

theorem pack_dig (g : C20 → ℕ) (x : Row) : pack12 g x = dig 192 12 fun k ↦ g (at12 x k) := by
  rw [dig_twelve]
  rfl

/-! ## 2. Ends as natural numbers -/

/-- The offset `2^70` of every stored end. -/
def offN : ℕ := Nat.pow 2 70
/-- Twice the offset. -/
def topN : ℕ := Nat.pow 2 71

def raise : ℤ → ℕ
  | .ofNat n => Nat.add n offN
  | .negSucc n => Nat.sub offN (Nat.succ n)

def loN (c : C20) : ℕ := raise c.lo
def hiN (c : C20) : ℕ := raise c.hi

/-- The flag is set, the lower end is at least `-2^70` and the upper end is at most `2^70`. -/
def smallC (c : C20) : Bool :=
  c.ok && (match c.lo with | .ofNat _ => true | .negSucc n => Nat.blt n offN) &&
    (match c.hi with | .ofNat n => Nat.ble n offN | .negSucc _ => true)

def smallV (v : Vec C20) : Bool :=
  smallC v.empty && (smallC v.single && (smallC v.val && (smallC v.l && (smallC v.tree && smallC v.ll))))

theorem raise_cast {z : ℤ} (h : -(offN:ℤ) ≤ z) : ((raise z : ℕ) : ℤ) = z+offN := by
  cases z with
  | ofNat n => exact Nat.cast_add _ _
  | negSucc n =>
    have k : n+1 ≤ offN := by
      rw [Int.negSucc_eq] at h
      omega
    change ((offN-(n+1) : ℕ) : ℤ) = _
    rw [Nat.cast_sub k,Int.negSucc_eq]
    push_cast
    ring

theorem small_ends {c : C20} (h : smallC c = true) : -(offN:ℤ) ≤ c.lo ∧ c.hi ≤ offN := by
  obtain ⟨lo,hi,ok⟩ := c
  simp only [smallC,Bool.and_eq_true] at h
  refine ⟨?_,?_⟩
  · cases lo with
    | ofNat n => exact (neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg n)
    | negSucc n =>
      have k : n < offN := by simpa using h.1.2
      change -(offN:ℤ) ≤ Int.negSucc n
      rw [Int.negSucc_eq]
      omega
  cases hi with
  | ofNat n => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h.2)
  | negSucc n => exact (Int.negSucc_lt_zero n).le.trans (Int.natCast_nonneg _)

/-- What the two natural numbers of a small cell say about the number inside the cell. -/
theorem small_read {c : C20} {r : ℝ} (b : Bound c r) (h : smallC c = true) : loN c ≤ hiN c ∧ hiN c ≤ topN ∧
    ((loN c : ℕ) : ℝ)-offN ≤ r*10^20 ∧ r*10^20 ≤ ((hiN c : ℕ) : ℝ)-offN := by
  obtain ⟨p,q⟩ := small_ends h
  have s : ((Compact.scale (12+8) : ℤ) : ℝ) = 10^20 := by norm_num [Compact.scale]
  obtain ⟨u,v⟩ := b.mem
  rw [s] at u v
  have le : c.lo ≤ c.hi := by exact_mod_cast u.trans v
  have a := raise_cast p
  have d := raise_cast (p.trans le)
  have a' : ((loN c : ℕ) : ℝ) = (c.lo:ℝ)+offN := by exact_mod_cast a
  have d' : ((hiN c : ℕ) : ℝ) = (c.hi:ℝ)+offN := by exact_mod_cast d
  have two : topN = 2*offN := by decide +kernel
  refine ⟨?_,?_,by rw [a']; linarith,by rw [d']; linarith⟩
  · have : ((loN c : ℕ) : ℤ) ≤ ((hiN c : ℕ) : ℤ) := by
      change ((raise c.lo : ℕ) : ℤ) ≤ ((raise c.hi : ℕ) : ℤ)
      omega
    exact_mod_cast this
  have : ((hiN c : ℕ) : ℤ) ≤ ((topN : ℕ) : ℤ) := by
    change ((raise c.hi : ℕ) : ℤ) ≤ _
    rw [two]
    push_cast
    omega
  exact_mod_cast this

theorem small_row {x : Row} (h : (smallV x.v && smallV x.s) = true) : ∀ k < 12, smallC (at12 x k) = true := by
  simp only [smallV,Bool.and_eq_true] at h
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,b₁,b₂,b₃,b₄,b₅,b₆⟩ := h
  intro k hk
  interval_cases k <;> assumption

/-! ## 3. The meaning of the running numbers -/

/-- `A` holds the lower ends, `R` the widths, `T` the absolute logarithms, all weighted and added over `n` rows. `F` are
the exact sums and `M` is the exact sum of the absolute logarithms. -/
structure Load (A R T n : ℕ) (F : ℕ → ℝ) (M : ℝ) : Prop where
  ex : ∃ α ρ : ℕ → ℕ, A = dig 192 12 α ∧ R = dig 192 12 ρ ∧ ∀ k < 12, α k ≤ T*topN ∧ ρ k ≤ T*topN ∧
    (α k:ℝ)-(offN*T+2*offN*n) ≤ F k*(2^66*10^20) ∧ F k*(2^66*10^20) ≤ (α k:ℝ)+ρ k-offN*T+2*offN*n
  mass : |M*2^66-(T:ℝ)| ≤ 2*(n:ℝ)

theorem Load.zero : Load 0 0 0 0 (fun _ ↦ 0) 0 := by
  refine ⟨⟨fun _ ↦ 0,fun _ ↦ 0,by simp [dig],by simp [dig],fun k _ ↦ ?_⟩,by simp⟩
  simp

/-- One row with weight `μ`, whose integer is `L`. -/
theorem Load.step {A R T n : ℕ} {F : ℕ → ℝ} {M : ℝ} (h : Load A R T n F M) {L : ℕ} {l u : ℕ → ℕ} {μ : ℝ} {v : ℕ → ℝ}
    (near : |μ*2^66-(L:ℝ)| ≤ 2) (lu : ∀ k < 12, l k ≤ u k ∧ u k ≤ topN)
    (mem : ∀ k < 12, (l k:ℝ)-offN ≤ v k*10^20 ∧ v k*10^20 ≤ (u k:ℝ)-offN) :
    Load (A+L*dig 192 12 l) (R+L*(dig 192 12 u-dig 192 12 l)) (T+L) (n+1) (fun k ↦ F k+μ*v k) (M+μ) := by
  obtain ⟨⟨α,ρ,eA,eR,q⟩,ms⟩ := h
  refine ⟨⟨fun k ↦ α k+L*l k,fun k ↦ ρ k+L*(u k-l k),?_,?_,fun k hk ↦ ?_⟩,?_⟩
  · rw [eA,dig_mul,dig_add]
  · rw [eR,dig_sub fun k hk ↦ (lu k hk).1,dig_mul,dig_add]
  · obtain ⟨a,b,c,d⟩ := q k hk
    obtain ⟨le,top⟩ := lu k hk
    obtain ⟨x,y⟩ := mem k hk
    have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have two : (topN:ℝ) = 2*offN := by exact_mod_cast (show topN = 2*offN by decide +kernel)
    have O : (0:ℝ) ≤ offN := Nat.cast_nonneg _
    have top' : (u k:ℝ) ≤ 2*offN := two ▸ (by exact_mod_cast top)
    have l0 : (0:ℝ) ≤ l k := Nat.cast_nonneg _
    have ay : |v k*10^20| ≤ (offN:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
    have e : |(μ*2^66-L)*(v k*10^20)| ≤ 2*(offN:ℝ) := by
      rw [abs_mul]
      exact mul_le_mul near ay (abs_nonneg _) (by norm_num)
    obtain ⟨e₁,e₂⟩ := abs_le.mp e
    have x' := mul_le_mul_of_nonneg_left x L0
    have y' := mul_le_mul_of_nonneg_left y L0
    refine ⟨?_,?_,?_,?_⟩
    · rw [add_mul]
      exact Nat.add_le_add a (Nat.mul_le_mul_left L (le.trans top))
    · rw [add_mul]
      exact Nat.add_le_add b (Nat.mul_le_mul_left L ((Nat.sub_le _ _).trans top))
    · push_cast
      nlinarith only [c,x',e₁]
    push_cast [Nat.cast_sub le]
    nlinarith only [d,y',e₂]
  obtain ⟨a,b⟩ := abs_le.mp ms
  obtain ⟨c,d⟩ := abs_le.mp near
  push_cast
  exact abs_le.mpr ⟨by linarith only [a,c],by linarith only [b,d]⟩

/-! ## 4. One row -/

/-- `2^71` in all twelve limbs. -/
def topP : ℕ := Nat.div (Nat.mul topN (Nat.pred (Nat.pow 2 2304))) (Nat.pred (Nat.pow 2 192))

theorem topP_dig : topP = dig 192 12 fun _ ↦ topN := by decide +kernel

/-- Add `log (a/b)` times the row `x`. A rate that is not positive, a ratio outside the range of the series, a cell
without its flag, a lower end below `-2^70` or an upper end above `2^70` gives `false`. -/
def addPart (a b : ℤ) (x : Row) (A R T : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  match a, b with
  | .ofNat a, .ofNat b =>
    (Nat.ble 1 a && Nat.ble 1 b) && ((smallV x.v && smallV x.s) &&
      nf (pack12 loN x) fun l ↦ nf (pack12 hiN x) fun u ↦ nf (Nat.add a b) fun s ↦
        cond (Nat.ble b a)
          (nf (Nat.sub a b) fun D ↦ Nat.ble (Nat.mul 16 D) s && nf (logN D s) fun L ↦
            nf (Nat.add A (Nat.mul L l)) fun A ↦ nf (Nat.add R (Nat.mul L (Nat.sub u l))) fun R ↦
              nf (Nat.add T L) fun T ↦ k A R T)
          (nf (Nat.sub b a) fun D ↦ Nat.ble (Nat.mul 16 D) s && nf (logN D s) fun L ↦
            nf (Nat.add A (Nat.mul L (Nat.sub topP u))) fun A ↦ nf (Nat.add R (Nat.mul L (Nat.sub u l))) fun R ↦
              nf (Nat.add T L) fun T ↦ k A R T))
  | _, _ => false

theorem part_sound {a b : ℤ} {x : Row} {v : ℕ → ℝ} (hv : ∀ k < 12, Bound (at12 x k) (v k)) {A R T n : ℕ} {F : ℕ → ℝ}
    {M : ℝ} (h : Load A R T n F M) {k : ℕ → ℕ → ℕ → Bool} (ok : addPart a b x A R T k = true) :
    ∃ A' R' T', k A' R' T' = true ∧
      Load A' R' T' (n+1) (fun i ↦ F i+Real.log ((a:ℝ)/b)*v i) (M+|Real.log ((a:ℝ)/b)|) := by
  unfold addPart at ok
  split at ok
  swap
  · exact absurd ok Bool.false_ne_true
  rename_i a b
  simp only [nf_eq,Bool.and_eq_true (Nat.ble 1 a && _),Bool.and_eq_true (Nat.ble 1 a),
    Bool.and_eq_true (smallV x.v && _)] at ok
  obtain ⟨⟨ha,hb⟩,sm,ok⟩ := ok
  have ha : 0 < a := Nat.le_of_ble_eq_true ha
  have hb : 0 < b := Nat.le_of_ble_eq_true hb
  have r := fun i hi ↦ small_read (hv i hi) (small_row sm i hi)
  have pa : (1:ℝ) ≤ a := by exact_mod_cast ha
  have pb : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ca : ((Int.ofNat a : ℤ) : ℝ) = a := Int.cast_natCast a
  have cb : ((Int.ofNat b : ℤ) : ℝ) = b := Int.cast_natCast b
  rw [ca,cb]
  rw [pack_dig,pack_dig] at ok
  cases e : Nat.ble b a with
  | true =>
    simp only [e,cond,Bool.and_eq_true] at ok
    obtain ⟨g,ok⟩ := ok
    have le : b ≤ a := Nat.le_of_ble_eq_true e
    have near := log_near hb le (Nat.le_of_ble_eq_true g)
    have pos : 0 ≤ Real.log ((a:ℝ)/b) := Real.log_nonneg ((one_le_div (by linarith)).mpr (by exact_mod_cast le))
    refine ⟨_,_,_,ok,?_⟩
    rw [abs_of_nonneg pos]
    exact h.step near (fun i hi ↦ ⟨(r i hi).1,(r i hi).2.1⟩) fun i hi ↦ (r i hi).2.2
  | false =>
    simp only [e,cond,Bool.and_eq_true] at ok
    obtain ⟨g,ok⟩ := ok
    have le : a ≤ b := by
      by_contra n
      exact absurd (Nat.ble_eq.mpr (Nat.le_of_not_le n)) (by rw [e]; exact Bool.false_ne_true)
    have near := log_near' ha le (Nat.le_of_ble_eq_true g)
    have neg : Real.log ((a:ℝ)/b) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr (by exact_mod_cast le))
    refine ⟨_,_,_,ok,?_⟩
    rw [abs_of_nonpos neg]
    have two : (topN:ℝ) = 2*offN := by exact_mod_cast (show topN = 2*offN by decide +kernel)
    have st := h.step (L := logN (b-a) (a+b)) (l := fun i ↦ topN-hiN (at12 x i)) (u := fun i ↦ topN-loN (at12 x i))
      (v := fun i ↦ -v i) near (fun i hi ↦ ⟨Nat.sub_le_sub_left (r i hi).1 _,Nat.sub_le _ _⟩) fun i hi ↦ by
        obtain ⟨p,q,s,t⟩ := r i hi
        rw [Nat.cast_sub q,Nat.cast_sub (p.trans q),two]
        constructor <;> linarith
    have eA : dig 192 12 (fun i ↦ topN-hiN (at12 x i)) = topP-dig 192 12 fun i ↦ hiN (at12 x i) := by
      rw [topP_dig,dig_sub fun i hi ↦ (r i hi).2.1]
    have eR : dig 192 12 (fun i ↦ topN-loN (at12 x i))-dig 192 12 (fun i ↦ topN-hiN (at12 x i)) =
        dig 192 12 (fun i ↦ hiN (at12 x i))-dig 192 12 fun i ↦ loN (at12 x i) := by
      rw [dig_sub fun i hi ↦ Nat.sub_le_sub_left (r i hi).1 _,dig_sub fun i hi ↦ (r i hi).1]
      refine dig_congr fun i hi ↦ ?_
      have := r i hi
      omega
    rw [eR,eA] at st
    simp only [mul_neg,neg_mul,neg_neg] at st
    exact st

end
end Domino.Motif.Eight.Trajectory.SlopePage
