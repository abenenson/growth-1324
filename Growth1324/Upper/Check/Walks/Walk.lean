import Growth1324.Upper.Check.Payments.Rows.TransitionMass

/-! One forward pass over eleven supplied cells. The initial site and the
first close are different coordinates. The last cell closes unconditionally. -/
namespace PayWalk
open Contour ExactGap PayCheck PayPack

structure Walk (n : ℕ) where
  origin : Fin n
  cells : Vector (Fin n × ℤ) 11

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (w : Walk n)

def entry (s : State) : Fin n × ℤ := (e (finish s), num q s)

def scan : (k t : ℕ) → t + k < 11 → State → Bool
  | 0, t, h, s => decide (w.cells[t] = entry e q s)
  | k+1, t, h, s =>
    decide (w.cells[t] = entry e q s) && scan k (t+1) (by omega) (advance s)

def walkOK (i : Fin n) (a : Walk n) : Bool :=
  decide (a.origin = i) && scan e q a 10 0 (by decide) (Scan.init e i)
/-- A scan passes exactly when the `k+1` cells starting at `t` match the entries for successive advances from `s`. -/
theorem scan_iff (k t : ℕ) (h : t+k < 11) (s : State) :
    scan e q w k t h s = true ↔
      ∀ u, (hu : u ≤ k) → w.cells[t+u]'(by omega) = entry e q (advance^[u] s) := by
  induction k generalizing t s with
  | zero =>
    rw [scan,decide_eq_true_eq]
    constructor
    · intro p u hu
      obtain rfl : u = 0 := by omega
      exact p
    exact fun p => p 0 le_rfl
  | succ k ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩ (_|u) hu
      · exact head
      simpa only [Nat.add_right_comm t 1 u, Nat.add_assoc, Nat.add_comm 1 u,
        Function.iterate_succ_apply] using tail u (Nat.le_of_succ_le_succ hu)
    intro all
    refine ⟨all 0 (Nat.zero_le _),fun u hu => ?_⟩
    simpa only [Nat.add_assoc, Nat.add_comm 1 u, Function.iterate_succ_apply] using
      all (u+1) (Nat.succ_le_succ hu)

def canonical (i : Fin n) : Walk n :=
  ⟨i,Vector.ofFn fun t => entry e q (advance^[t.val] (Scan.init e i))⟩

theorem walk_iff (i : Fin n) : walkOK e q i w = true ↔ w = canonical e q i := by
  rw [walkOK,Bool.and_eq_true,decide_eq_true_eq,scan_iff]
  cases w with
  | mk a v =>
    change (a = i ∧ _) ↔ Walk.mk a v = _
    rw [canonical,Walk.mk.injEq]
    apply and_congr_right
    intro _
    constructor
    · intro all
      apply Vector.ext
      intro u hu
      rw [Vector.getElem_ofFn]
      simpa only [Nat.zero_add] using all u (by omega)
    intro eq u hu
    subst v
    simp only [Vector.getElem_ofFn,Nat.zero_add]

theorem cell_eq {i : Fin n} (ok : walkOK e q i w = true) (t : Fin 11) :
    w.cells[t.val] = entry e q (advance^[t.val] (Scan.init e i)) := by
  rw [(walk_iff e q w i).mp ok,canonical,Vector.getElem_ofFn]

def powers : Vector ℤ 11 := Vector.ofFn fun t => Q^t.val

theorem power_eq (k : ℕ) (h : k < 11) : powers[k] = Q^k := by
  rw [powers,Vector.getElem_ofFn]

def accumFrom (f : Fin n → ℤ) : (k t : ℕ) → t+k < 11 → ℤ
  | 0, t, h => f w.cells[t].1
  | k+1, t, h =>
    let a := w.cells[t]
    (Q-a.2)*f a.1*powers[k] + a.2*accumFrom f k (t+1) (by omega)

theorem accum_eq (f : Fin n → ℤ) (k t : ℕ) (h : t+k < 11) (s : State)
    (ok : scan e q w k t h s = true) :
    accumFrom w f k t h = accum e q f k s := by
  induction k generalizing t s with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    rw [accumFrom,ok]
    rfl
  | succ k ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [accumFrom,ok.1,power_eq,ih _ _ _ ok.2]
    rfl

def psiFrom (φ : Fin n → FreeRound.Vec) (i : Fin n) (a : Walk n) : FreeRound.Vec :=
  fun j => Q * powers[10] * φ i j - (Q-A)*accumFrom a (fun x => φ x j) 10 0 (by decide)

theorem psiFrom_eq (b : Book n) {i : Fin n} (ok : walkOK e q i w = true) (j : Fin 26) :
    psiFrom b.φ i w j = psiAt e q b i j := by
  unfold psiFrom psiAt
  rw [power_eq,accum_eq e q w _ _ _ _ _ (Bool.and_eq_true_iff.mp ok).2]

end PayWalk
