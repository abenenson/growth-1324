import Growth1324.Upper.Check.Basis.PackedDifference
import Growth1324.Upper.Check.Walks.SharedColumns

namespace BasisZ
open Assembly Coefficient

structure Tables (n l : ℕ) where
  σF : ℕ
  σR : ℕ
  βX : ℤ
  βY : ℤ
  F : Fin 8 → Fin l → FreeRound.Vec
  R : Fin 8 → Fin l → FreeRound.Vec
  X : Fin 8 → Fin l → Fin n → ℤ
  Y : Fin 8 → Fin l → Fin n → ℤ

variable {n : ℕ} (D : Tier n) (T : Tables n D.l)

def expansion : Expansion D :=
  ⟨fun r l => dyad T.σF (T.F r l), fun r l => dyad T.σR (T.R r l)⟩

def Binds : Prop :=
  (∀ z l, D.extra z l = (T.X z.1 l z.2 : ℚ) / 2^(40 + T.σF)) ∧
  (∀ z l, D.major z l = (T.Y z.1 l z.2 : ℚ) / 2^(40 + T.σR))

theorem evalDyad (φ v : FreeRound.Vec) (σ : ℕ) :
    eval (unpack φ) (dyad σ v) = (FreeRound.dot v φ : ℚ) / 2^(40 + σ) := by
  simp only [eval,unpack,ExactGap.price,dyad,FreeRound.dot,ExactGap.U,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm,← div_eq_mul_inv,mul_comm (φ j : ℚ)]

def extendZ (g : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then g ⟨i,h⟩ else 0

variable (C : PayShare.Columns)

def column (β : ℤ) (v : FreeRound.Vec) (g : Fin n → ℤ) :=
  BasisPack.check 152 n β C.thin (PayPack.mix C.thin PayPack.offset C.phiThin v) (extendZ g)

def space (β : ℤ) (v : FreeRound.Vec) (g : Fin n → ℤ) :=
  BasisPack.room 152 β (PayPack.mix C.thin PayPack.offset C.phiThin v)
    (PayShift.balanced 152 β n (extendZ g))

def Source (b : PayCheck.Book n) :=
  PayPack.Ones 152 n C.thin ∧
    PayPack.ColumnsFit 152 n PayPack.offset C.phiThin (PayPack.extend b.φ)

theorem source_group {f : Fin n → FreeRound.Vec} {b : PayCheck.Book n}
    (hg : PayShare.group C b.φ f = true) : Source C b := by
  rw [PayShare.fallback] at hg
  simp only [PayShare.multiply,Bool.and_eq_true,PayCheck.all_sites] at hg
  exact ⟨PayPack.onesSpec hg.1.2,PayPack.columnSpec hg.2.2.1⟩

theorem column_iff {b : PayCheck.Book n} (hc : Source C b) (β : ℤ)
    (v : FreeRound.Vec) (g : Fin n → ℤ) (σ : ℕ) (a : Fin n → ℚ)
    (bind : ∀ i, a i = (g i : ℚ) / 2^(40+σ)) :
    column C β v g = true ↔ space C β v g ∧
      ∀ i, eval (unpack (b.φ i)) (dyad σ v) = a i := by
  rw [column,BasisPack.check_iff hc.1 (PayPack.mixSpec hc.1 hc.2 v)]
  apply and_congr_right
  intro _
  simp only [evalDyad,bind,div_left_inj₀ (by positivity : (2:ℚ)^(40+σ) ≠ 0),Int.cast_inj]
  constructor
  · intro h i
    have e := h i.val i.isLt
    rw [PayPack.atIndex,extendZ,dite_eq_left i.isLt] at e
    exact e
  intro h i hi
  rw [extendZ,dite_eq_left hi,PayPack.extend,dite_eq_left hi]
  exact h ⟨i,hi⟩

def check {l : ℕ} (a : Tables n l) (c : PayShare.Columns) :=
  PayCheck.every fun r : Fin 8 => PayCheck.every fun j : Fin l =>
    column c a.βX (a.F r j) (a.X r j) && column c a.βY (a.R r j) (a.Y r j)

def Room {l : ℕ} (a : Tables n l) (c : PayShare.Columns) :=
  ∀ r j, space c a.βX (a.F r j) (a.X r j) ∧ space c a.βY (a.R r j) (a.Y r j)

theorem basis_iff {b : PayCheck.Book n} (hc : Source C b) (hb : Binds D T) :
    check T C = true ↔ Room T C ∧ basis b D (expansion D T) = true := by
  have hx (r : Fin 8) (j : Fin D.l) := column_iff C hc T.βX (T.F r j) (T.X r j)
    T.σF (fun i => D.extra (r,i) j) (fun i => hb.1 (r,i) j)
  have hy (r : Fin 8) (j : Fin D.l) := column_iff C hc T.βY (T.R r j) (T.Y r j)
    T.σR (fun i => D.major (r,i) j) (fun i => hb.2 (r,i) j)
  simp only [check,PayCheck.all_sites,Bool.and_eq_true,hx,hy,basis,expansion]
  constructor
  · exact fun h => ⟨fun r j => ⟨(h r j).1.1,(h r j).2.1⟩,
      fun i => decide_eq_true fun r j => ⟨(h r j).1.2 i,(h r j).2.2 i⟩⟩
  exact fun ⟨a,h⟩ r j => ⟨⟨(a r j).1,fun i => (of_decide_eq_true (h i) r j).1⟩,
    ⟨(a r j).2,fun i => (of_decide_eq_true (h i) r j).2⟩⟩

theorem basis_of_check {b : PayCheck.Book n} (hc : Source C b) (hb : Binds D T)
    (h : check T C = true) : basis b D (expansion D T) = true :=
  ((basis_iff D T C hc hb).mp h).2

theorem shared_of_check {b : PayCheck.Book n} {tiers : Bool → Tier n} {P : Bool → Policy}
    (a : (t : Bool) → Tables n (tiers t).l) (hc : Source C b)
    (hs : ∀ t, sites b (P t) = true) (hb : ∀ t, Binds (tiers t) (a t))
    (h : ∀ t, check (a t) C = true) :
    Coefficient.shared b tiers P (fun t => expansion (tiers t) (a t)) = true :=
  decide_eq_true fun t => ⟨hs t, basis_of_check _ _ C hc (hb t) (h t)⟩

end BasisZ
