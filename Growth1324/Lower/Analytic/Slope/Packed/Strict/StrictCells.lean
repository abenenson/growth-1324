module

public import Growth1324.Lower.Analytic.Labels.Values.ValueSeries
public import Growth1324.Lower.Analytic.Slope.Rows.PackedSeries

/-! # Strict cells

An interval cell `Num` is stored with natural numbers in one of four forms: zero,
nonnegative, nonpositive, or spanning zero. Each result is evaluated (`nf`) before it is passed on. So the kernel never
carries an expression in place of a number, and a product of two definite cells costs two products and two divisions.

A sum of cells is kept as four natural numbers `a b c d`. It stands for the cell from `a-d` to `b-c`. Every statement
comparing operations gives equality under its stated hypotheses, including safety for division. Nothing is widened. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det
open Pack (nf nf_eq)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Cells -/

/-- `pos m M` is `[m,M]`, `neg m M` is `[-M,-m]`, `mix l h` is `[-l,h]`. -/
inductive Cl where
  | zero
  | pos (m M : ℕ)
  | neg (m M : ℕ)
  | mix (l h : ℕ)

namespace Cl
def lo : Cl → ℤ
  | zero => 0
  | pos m _ => m
  | neg _ M => -M
  | mix l _ => -l
def hi : Cl → ℤ
  | zero => 0
  | pos _ M => M
  | neg m _ => -m
  | mix _ h => h
def Wf : Cl → Prop
  | zero => True
  | pos m M => m ≤ M
  | neg m M => m ≤ M
  | mix _ _ => True
/-- The sign is definite, so that the cell may be a divisor. -/
def Safe : Cl → Prop
  | zero => False
  | pos m _ => 0 < m
  | neg m _ => 0 < m
  | mix _ _ => False
end Cl

def cell (l h : ℤ) : Num := ⟨⟨l,h,true⟩⟩
def Cl.num (c : Cl) : Num := cell c.lo c.hi

theorem Cl.le {c : Cl} (h : c.Wf) : c.lo ≤ c.hi := by
  cases c <;> simp only [Cl.Wf,Cl.lo,Cl.hi] at * <;> omega

theorem Cl.safe_num {c : Cl} (h : c.Safe) : c.num.Safe := by
  cases c with
  | zero => exact h.elim
  | pos m M => exact .inl (Int.natCast_pos.mpr h)
  | neg m M => exact .inr (by have : 0 < m := h; change -(m:ℤ) < 0; omega)
  | mix l h' => exact h.elim

theorem Cl.num_safe {c : Cl} (w : c.Wf) (h : c.num.Safe) : c.Safe := by
  cases c with
  | zero =>
    have : (0:ℤ) < 0 ∨ (0:ℤ) < 0 := h
    omega
  | pos m M =>
    have : (0:ℤ) < m ∨ (M:ℤ) < 0 := h
    change 0 < m
    omega
  | neg m M =>
    have : (0:ℤ) < -M ∨ -(m:ℤ) < 0 := h
    change 0 < m
    omega
  | mix l h' =>
    have : (0:ℤ) < -l ∨ (h':ℤ) < 0 := h
    omega

/-! ## 2. The unit, and rounding -/

def unit : ℕ := 10000000000000000000000000000000
def unit1 : ℕ := 9999999999999999999999999999999

theorem unit_scale : ((unit : ℕ) : ℤ) = 10^31 := by norm_num [unit]
theorem unit_pos : 0 < unit := by norm_num [unit]
theorem unit1_eq : unit1 = unit-1 := by norm_num [unit,unit1]

/-- Rounding down a negative quotient rounds its size up. -/
theorem neg_div (X : ℕ) {u : ℕ} (hu : 0 < u) : (-(X:ℤ))/(u:ℤ) = -(((X+(u-1))/u : ℕ) : ℤ) := by
  have a := Nat.div_mul_le_self (X+(u-1)) u
  have b := Nat.lt_div_mul_add (a := X+(u-1)) hu
  generalize (X+(u-1))/u = q at *
  have p : (0:ℤ) < u := by exact_mod_cast hu
  have a' : (q:ℤ)*u ≤ X+u-1 := by
    have : q*u+1 ≤ X+u := by omega
    have : ((q*u+1 : ℕ):ℤ) ≤ ((X+u : ℕ):ℤ) := by exact_mod_cast this
    push_cast at this
    linarith
  have b' : (X:ℤ) ≤ q*u := by
    have : X ≤ q*u := by omega
    exact_mod_cast this
  refine le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul p).mpr ?_)) ((Int.le_ediv_iff_mul_le p).mpr ?_)
  · linarith [show (-(q:ℤ)+1)*u = -(q*u)+u by ring]
  linarith [show -(q:ℤ)*u = -(q*u) by ring]

/-! ## 3. Forced steps -/

section Steps
variable {R : Type}

def sel (b : Bool) (x y : R) : R := Bool.rec (motive := fun _ ↦ R) y x b

/-- For `a ≤ b` and `c ≤ d`, the cell from `a-d` to `b-c`. -/
def mk4 (a b c d : ℕ) (k : Cl → R) : R :=
  sel (Nat.ble d a) (nf (Nat.sub b c) fun M ↦ sel (Nat.beq M 0) (k .zero) (nf (Nat.sub a d) fun m ↦ k (.pos m M)))
    (nf (Nat.sub d a) fun M ↦ sel (Nat.ble b c) (nf (Nat.sub c b) fun m ↦ k (.neg m M))
      (nf (Nat.sub b c) fun h ↦ k (.mix M h)))

/-- One cell is added to a sum. -/
def acc (x : Cl) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k a b c d) (fun m M ↦ nf (Nat.add a m) fun a ↦ nf (Nat.add b M) fun b ↦ k a b c d)
    (fun m M ↦ nf (Nat.add c m) fun c ↦ nf (Nat.add d M) fun d ↦ k a b c d)
    (fun l h ↦ nf (Nat.add b h) fun b ↦ nf (Nat.add d l) fun d ↦ k a b c d) x

def posT (m M m' M' a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  nf (Nat.add a (Nat.div (Nat.mul m m') unit)) fun a ↦
    nf (Nat.add b (Nat.div (Nat.add (Nat.mul M M') unit1) unit)) fun b ↦ k a b c d
def negT (m M m' M' a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  nf (Nat.add c (Nat.div (Nat.mul m m') unit)) fun c ↦
    nf (Nat.add d (Nat.div (Nat.add (Nat.mul M M') unit1) unit)) fun d ↦ k a b c d
def mixT (L H a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  nf (Nat.add b (Nat.div (Nat.add H unit1) unit)) fun b ↦
    nf (Nat.add d (Nat.div (Nat.add L unit1) unit)) fun d ↦ k a b c d
def nmax (x y : ℕ) : ℕ := sel (Nat.ble x y) y x

def byPos (m M : ℕ) (y : Cl) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k a b c d) (fun m' M' ↦ posT m M m' M' a b c d k)
    (fun m' M' ↦ negT m M m' M' a b c d k) (fun l h ↦ mixT (Nat.mul M l) (Nat.mul M h) a b c d k) y
def byNeg (m M : ℕ) (y : Cl) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k a b c d) (fun m' M' ↦ negT m M m' M' a b c d k)
    (fun m' M' ↦ posT m M m' M' a b c d k) (fun l h ↦ mixT (Nat.mul M h) (Nat.mul M l) a b c d k) y
def byMix (l h : ℕ) (y : Cl) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k a b c d) (fun _ M' ↦ mixT (Nat.mul l M') (Nat.mul h M') a b c d k)
    (fun _ M' ↦ mixT (Nat.mul h M') (Nat.mul l M') a b c d k)
    (fun l' h' ↦ mixT (nmax (Nat.mul l h') (Nat.mul h l')) (nmax (Nat.mul l l') (Nat.mul h h')) a b c d k) y

/-- The rounded product of two cells is added to a sum. -/
def term (x y : Cl) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k a b c d) (fun m M ↦ byPos m M y a b c d k) (fun m M ↦ byNeg m M y a b c d k)
    (fun l h ↦ byMix l h y a b c d k) x

def flip (x : Cl) : Cl := Cl.rec (motive := fun _ ↦ Cl) .zero (fun m M ↦ .neg m M) (fun m M ↦ .pos m M) (fun l h ↦ .mix h l) x

def up (X u : ℕ) : ℕ := Nat.div (Nat.add X (Nat.sub u 1)) u

/-- Division by the positive cell from `u` to `U`. -/
def quotP (x : Cl) (u U : ℕ) (k : Cl → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k .zero)
    (fun m M ↦ nf (Nat.div (Nat.mul m unit) U) fun f ↦ nf (up (Nat.mul M unit) u) fun c ↦ k (.pos f c))
    (fun m M ↦ nf (Nat.div (Nat.mul m unit) U) fun f ↦ nf (up (Nat.mul M unit) u) fun c ↦ k (.neg f c))
    (fun l h ↦ nf (up (Nat.mul l unit) u) fun f ↦ nf (up (Nat.mul h unit) u) fun c ↦ k (.mix f c)) x

def quot (x y : Cl) (k : Cl → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k .zero) (fun u U ↦ quotP x u U k) (fun u U ↦ quotP (flip x) u U k) (fun _ _ ↦ k .zero) y
end Steps

/-! ## 4. The steps are the interval operations -/

theorem sel_true {R : Type} (x y : R) : sel true x y = x := rfl
theorem sel_false {R : Type} (x y : R) : sel false x y = y := rfl
theorem nmax_eq (x y : ℕ) : nmax x y = max x y := by
  by_cases h : x ≤ y
  · rw [nmax,Nat.ble_eq.mpr h,sel_true,max_eq_right h]
  rw [nmax,Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),sel_false,max_eq_left (Nat.le_of_not_le h)]

/-- `f` passes on the sum `(a,b,c,d)` with the cell from `l` to `h` added. -/
def Adds (f : ∀ {R : Type}, (ℕ → ℕ → ℕ → ℕ → R) → R) (a b c d : ℕ) (l h : ℤ) : Prop :=
  ∃ a' b' c' d' : ℕ, (∀ (R : Type) (k : ℕ → ℕ → ℕ → ℕ → R), f k = k a' b' c' d') ∧ a' ≤ b' ∧ c' ≤ d' ∧
    (a':ℤ)-d' = a-d+l ∧ (b':ℤ)-c' = b-c+h

theorem mk4_spec {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) : ∃ r : Cl, (∀ (R : Type) (k : Cl → R), mk4 a b c d k = k r) ∧
    r.Wf ∧ r.lo = (a:ℤ)-d ∧ r.hi = (b:ℤ)-c := by
  by_cases h : d ≤ a
  · have e : Nat.ble d a = true := Nat.ble_eq.mpr h
    by_cases z : b-c = 0
    · refine ⟨.zero,fun R k ↦ ?_,trivial,?_,?_⟩
      · simp only [mk4,nf_eq,e,sel_true]
        rw [show Nat.sub b c = 0 from z]
        rfl
      · change (0:ℤ) = _
        omega
      change (0:ℤ) = _
      omega
    refine ⟨.pos (a-d) (b-c),fun R k ↦ ?_,?_,?_,?_⟩
    · simp only [mk4,nf_eq,e,sel_true]
      rw [show Nat.beq (Nat.sub b c) 0 = false from Bool.eq_false_iff.mpr fun t ↦ z (Nat.eq_of_beq_eq_true t)]
      rfl
    · change a-d ≤ b-c
      omega
    · change ((a-d : ℕ):ℤ) = _
      omega
    change ((b-c : ℕ):ℤ) = _
    omega
  have e : Nat.ble d a = false := Bool.eq_false_iff.mpr fun t ↦ h (Nat.ble_eq.mp t)
  by_cases z : b ≤ c
  · refine ⟨.neg (c-b) (d-a),fun R k ↦ ?_,?_,?_,?_⟩
    · simp only [mk4,nf_eq,e,sel_false,Nat.ble_eq.mpr z,sel_true]
      rfl
    · change c-b ≤ d-a
      omega
    · change -((d-a : ℕ):ℤ) = _
      omega
    change -((c-b : ℕ):ℤ) = _
    omega
  refine ⟨.mix (d-a) (b-c),fun R k ↦ ?_,trivial,?_,?_⟩
  · simp only [mk4,nf_eq,e,sel_false,Bool.eq_false_iff.mpr fun t ↦ z (Nat.ble_eq.mp t)]
    rfl
  · change -((d-a : ℕ):ℤ) = _
    omega
  change ((b-c : ℕ):ℤ) = _
  omega

theorem acc_spec {x : Cl} (w : x.Wf) {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) :
    Adds (fun {_} ↦ acc x a b c d) a b c d x.lo x.hi := by
  cases x with
  | zero => exact ⟨a,b,c,d,fun R k ↦ rfl,ab,cd,(add_zero _).symm,(add_zero _).symm⟩
  | pos m M =>
    have w : m ≤ M := w
    refine ⟨a+m,b+M,c,d,fun R k ↦ ?_,by omega,cd,?_,?_⟩
    · simp only [acc,nf_eq]
      rfl
    all_goals simp only [Cl.lo,Cl.hi]; omega
  | neg m M =>
    have w : m ≤ M := w
    refine ⟨a,b,c+m,d+M,fun R k ↦ ?_,ab,by omega,?_,?_⟩
    · simp only [acc,nf_eq]
      rfl
    all_goals simp only [Cl.lo,Cl.hi]; omega
  | mix l h =>
    refine ⟨a,b+h,c,d+l,fun R k ↦ ?_,by omega,by omega,?_,?_⟩
    · simp only [acc,nf_eq]
      rfl
    all_goals simp only [Cl.lo,Cl.hi]; omega

/-- Ends of the interval product. -/
def tlo (x y : Cl) : ℤ := (x.num*y.num).cell.lo
def thi (x y : Cl) : ℤ := (x.num*y.num).cell.hi

theorem num_mul (x y : Cl) : x.num*y.num = cell (tlo x y) (thi x y) := rfl

theorem tlo_eq (x y : Cl) : tlo x y =
    min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))/10000000000000000000000000000000 := by
  change _/((10:ℤ)^31) = _
  norm_num
  rfl
theorem thi_eq (x y : Cl) : thi x y =
    -(-max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))/10000000000000000000000000000000) := by
  change -(_/((10:ℤ)^31)) = _
  norm_num
  rfl

theorem posT_spec {x y : Cl} {m M m' M' a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) (w : m*m' ≤ M*M')
    (l : tlo x y = ((m*m'/unit : ℕ):ℤ)) (h : thi x y = (((M*M'+unit1)/unit : ℕ):ℤ)) :
    Adds (fun {_} ↦ posT m M m' M' a b c d) a b c d (tlo x y) (thi x y) := by
  have q : m*m'/unit ≤ (M*M'+unit1)/unit := Nat.div_le_div_right (w.trans (Nat.le_add_right _ _))
  refine ⟨a+m*m'/unit,b+(M*M'+unit1)/unit,c,d,fun R k ↦ ?_,by omega,cd,by rw [l]; omega,by rw [h]; omega⟩
  simp only [posT,nf_eq]
  rfl

theorem negT_spec {x y : Cl} {m M m' M' a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) (w : m*m' ≤ M*M')
    (l : tlo x y = -(((M*M'+unit1)/unit : ℕ):ℤ)) (h : thi x y = -((m*m'/unit : ℕ):ℤ)) :
    Adds (fun {_} ↦ negT m M m' M' a b c d) a b c d (tlo x y) (thi x y) := by
  have q : m*m'/unit ≤ (M*M'+unit1)/unit := Nat.div_le_div_right (w.trans (Nat.le_add_right _ _))
  refine ⟨a,b,c+m*m'/unit,d+(M*M'+unit1)/unit,fun R k ↦ ?_,ab,by omega,by rw [l]; omega,by rw [h]; omega⟩
  simp only [negT,nf_eq]
  rfl

theorem mixT_spec {x y : Cl} {L H a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d)
    (l : tlo x y = -(((L+unit1)/unit : ℕ):ℤ)) (h : thi x y = (((H+unit1)/unit : ℕ):ℤ)) :
    Adds (fun {_} ↦ mixT L H a b c d) a b c d (tlo x y) (thi x y) := by
  refine ⟨a,b+(H+unit1)/unit,c,d+(L+unit1)/unit,fun R k ↦ ?_,ab.trans (Nat.le_add_right _ _),
    cd.trans (Nat.le_add_right _ _),by rw [l]; omega,by rw [h]; omega⟩
  simp only [mixT,nf_eq]
  rfl

theorem term_spec {x y : Cl} (hx : x.Wf) (hy : y.Wf) {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) :
    Adds (fun {_} ↦ term x y a b c d) a b c d (tlo x y) (thi x y) := by
  have none (e : tlo x y = 0) (e' : thi x y = 0) (r : ∀ (R : Type) (k : ℕ → ℕ → ℕ → ℕ → R), term x y a b c d k = k a b c d) :
      Adds (fun {_} ↦ term x y a b c d) a b c d (tlo x y) (thi x y) :=
    ⟨a,b,c,d,r,ab,cd,by rw [e,add_zero],by rw [e',add_zero]⟩
  cases x with
  | zero => exact none (by simp [tlo_eq,Cl.lo,Cl.hi]) (by simp [thi_eq,Cl.lo,Cl.hi]) fun _ _ ↦ rfl
  | pos m M =>
    have hx : m ≤ M := hx
    cases y with
    | zero => exact none (by simp [tlo_eq,Cl.lo,Cl.hi]) (by simp [thi_eq,Cl.lo,Cl.hi]) fun _ _ ↦ rfl
    | pos m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left m hy
      have q := Nat.mul_le_mul_right m' hx
      have r := Nat.mul_le_mul_right M' hx
      have s := Nat.mul_le_mul_left M hy
      exact posT_spec ab cd (p.trans r) (by simp only [tlo_eq,Cl.lo,Cl.hi,unit]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,unit,unit1]; omega)
    | neg m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left m hy
      have q := Nat.mul_le_mul_right m' hx
      have r := Nat.mul_le_mul_right M' hx
      have s := Nat.mul_le_mul_left M hy
      exact negT_spec ab cd (p.trans r) (by simp only [tlo_eq,Cl.lo,Cl.hi,mul_neg,unit,unit1]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,mul_neg,unit]; omega)
    | mix l' h' =>
      have q := Nat.mul_le_mul_right l' hx
      have r := Nat.mul_le_mul_right h' hx
      exact mixT_spec ab cd (by simp only [tlo_eq,Cl.lo,Cl.hi,mul_neg,unit,unit1,Nat.mul_eq]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,mul_neg,unit,unit1,Nat.mul_eq]; omega)
  | neg m M =>
    have hx : m ≤ M := hx
    cases y with
    | zero => exact none (by simp [tlo_eq,Cl.lo,Cl.hi]) (by simp [thi_eq,Cl.lo,Cl.hi]) fun _ _ ↦ rfl
    | pos m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left m hy
      have q := Nat.mul_le_mul_right m' hx
      have r := Nat.mul_le_mul_right M' hx
      have s := Nat.mul_le_mul_left M hy
      exact negT_spec ab cd (p.trans r) (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,unit,unit1]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,unit]; omega)
    | neg m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left m hy
      have q := Nat.mul_le_mul_right m' hx
      have r := Nat.mul_le_mul_right M' hx
      have s := Nat.mul_le_mul_left M hy
      exact posT_spec ab cd (p.trans r) (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1]; omega)
    | mix l' h' =>
      have q := Nat.mul_le_mul_right l' hx
      have r := Nat.mul_le_mul_right h' hx
      exact mixT_spec ab cd (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq]; omega)
  | mix l h =>
    cases y with
    | zero => exact none (by simp [tlo_eq,Cl.lo,Cl.hi]) (by simp [thi_eq,Cl.lo,Cl.hi]) fun _ _ ↦ rfl
    | pos m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left l hy
      have q := Nat.mul_le_mul_left h hy
      exact mixT_spec ab cd (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,unit,unit1,Nat.mul_eq]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,unit,unit1,Nat.mul_eq]; omega)
    | neg m' M' =>
      have hy : m' ≤ M' := hy
      have p := Nat.mul_le_mul_left l hy
      have q := Nat.mul_le_mul_left h hy
      exact mixT_spec ab cd (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq]; omega)
    | mix l' h' =>
      have p : (0:ℤ) ≤ (l:ℤ)*l' := by positivity
      have q : (0:ℤ) ≤ (h:ℤ)*h' := by positivity
      have r : (0:ℤ) ≤ (l:ℤ)*h' := by positivity
      have s : (0:ℤ) ≤ (h:ℤ)*l' := by positivity
      exact mixT_spec ab cd
        (by simp only [tlo_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq,nmax_eq]; omega)
        (by simp only [thi_eq,Cl.lo,Cl.hi,neg_mul,mul_neg,neg_neg,unit,unit1,Nat.mul_eq,nmax_eq]; omega)

/-! ## 5. Division -/

theorem flip_num (x : Cl) : (flip x).num = cell (-x.hi) (-x.lo) := by
  cases x with
  | zero => rfl
  | pos m M => rfl
  | neg m M => simp only [flip,Cl.num,Cl.lo,Cl.hi,neg_neg]
  | mix l h => simp only [flip,Cl.num,Cl.lo,Cl.hi,neg_neg]

theorem flip_wf {x : Cl} (w : x.Wf) : (flip x).Wf := by
  cases x <;> exact w

theorem div_cell {l h u U : ℤ} (p : 0 < u) : cell l h/cell u U =
    cell (min (l*(unit:ℤ)/u) (l*(unit:ℤ)/U)) (-min (-h*(unit:ℤ)/u) (-h*(unit:ℤ)/U)) := by
  change (if 0 < u then (⟨(⟨l,h,true⟩ : Compact.Cell 31)/⟨u,U,true⟩⟩ : Num) else _) = _
  rw [ite_eq_left p,unit_scale]
  change (⟨⟨_,_,true && true && decide (0 < u)⟩⟩ : Num) = _
  rw [decide_eq_true p]
  rfl

theorem div_cell_neg {l h u U : ℤ} (p : 0 < u) (le : u ≤ U) : cell l h/cell (-U) (-u) = cell (-h) (-l)/cell u U := by
  have n : ¬0 < -U := by omega
  have e : cell l h/cell (-U) (-u) = cell (-h) (-l)/cell (- -u) (- -U) := by
    change (if 0 < -U then _ else (⟨(⟨-h,-l,true⟩ : Compact.Cell 31)/⟨- -u,- -U,true⟩⟩ : Num)) =
      (if 0 < - -u then (⟨(⟨-h,-l,true⟩ : Compact.Cell 31)/⟨- -u,- -U,true⟩⟩ : Num) else _)
    rw [ite_eq_right n,ite_eq_left (by omega)]
  rw [e,neg_neg,neg_neg]

theorem min_floor (X : ℕ) {u U : ℕ} (p : 0 < u) (le : u ≤ U) :
    min ((X:ℤ)/(u:ℤ)) ((X:ℤ)/(U:ℤ)) = ((X/U : ℕ):ℤ) := by
  rw [← Int.natCast_ediv,← Int.natCast_ediv]
  exact min_eq_right (by exact_mod_cast Nat.div_le_div_left le p)

theorem min_ceil (X : ℕ) {u U : ℕ} (p : 0 < u) (le : u ≤ U) :
    min ((-(X:ℤ))/(u:ℤ)) ((-(X:ℤ))/(U:ℤ)) = -(((X+(u-1))/u : ℕ):ℤ) := by
  rw [← neg_div X p]
  refine min_eq_left ((Int.le_ediv_iff_mul_le (by exact_mod_cast p.trans_le le)).mpr ?_)
  have p' : (0:ℤ) < u := by exact_mod_cast p
  have a := Int.ediv_mul_le (-(X:ℤ)) p'.ne'
  have s : (-(X:ℤ))/(u:ℤ) ≤ 0 := by
    rw [neg_div X p]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
  have t : (u:ℤ) ≤ U := by exact_mod_cast le
  nlinarith [mul_nonneg_of_nonpos_of_nonpos s (sub_nonpos.mpr t)]

theorem quotP_spec {x : Cl} (w : x.Wf) {u U : ℕ} (p : 0 < u) (le : u ≤ U) :
    ∃ q : Cl, (∀ (R : Type) (k : Cl → R), quotP x u U k = k q) ∧ q.Wf ∧ x.num/cell u U = q.num := by
  have E := div_cell (l := x.lo) (h := x.hi) (u := u) (U := U) (by exact_mod_cast p)
  have mono {m M : ℕ} (h : m ≤ M) : m*unit/U ≤ (M*unit+(u-1))/u :=
    (Nat.div_le_div (Nat.mul_le_mul_right unit h) le p.ne').trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  cases x with
  | zero =>
    refine ⟨.zero,fun R k ↦ rfl,trivial,E.trans ?_⟩
    simp [Cl.lo,Cl.hi,Cl.num]
  | pos m M =>
    refine ⟨.pos (m*unit/U) ((M*unit+(u-1))/u),fun R k ↦ ?_,mono w,E.trans ?_⟩
    · simp only [quotP,nf_eq]
      rfl
    simp only [Cl.lo,Cl.hi,Cl.num,neg_mul,← Nat.cast_mul]
    rw [min_floor _ p le,min_ceil _ p le,neg_neg]
  | neg m M =>
    refine ⟨.neg (m*unit/U) ((M*unit+(u-1))/u),fun R k ↦ ?_,mono w,E.trans ?_⟩
    · simp only [quotP,nf_eq]
      rfl
    simp only [Cl.lo,Cl.hi,Cl.num,neg_mul,neg_neg,← Nat.cast_mul]
    rw [min_floor _ p le,min_ceil _ p le]
  | mix l h =>
    refine ⟨.mix ((l*unit+(u-1))/u) ((h*unit+(u-1))/u),fun R k ↦ ?_,trivial,E.trans ?_⟩
    · simp only [quotP,nf_eq]
      rfl
    simp only [Cl.lo,Cl.hi,Cl.num,neg_mul,← Nat.cast_mul]
    rw [min_ceil _ p le,min_ceil _ p le,neg_neg]

theorem quot_spec {x y : Cl} (w : x.Wf) (wy : y.Wf) (s : y.Safe) :
    ∃ q : Cl, (∀ (R : Type) (k : Cl → R), quot x y k = k q) ∧ q.Wf ∧ x.num/y.num = q.num := by
  cases y with
  | zero => exact s.elim
  | pos u U => exact quotP_spec w s wy
  | neg u U =>
    obtain ⟨q,e,f,g⟩ := quotP_spec (flip_wf w) s wy
    refine ⟨q,e,f,?_⟩
    rw [← g,flip_num]
    exact div_cell_neg (by exact_mod_cast s) (by exact_mod_cast wy)
  | mix l h => exact s.elim

end
end Domino.Motif.Eight.Arith.Strict
