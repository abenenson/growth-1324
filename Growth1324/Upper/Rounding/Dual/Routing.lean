import Growth1324.Upper.Rounding.Dual.Residual
import Growth1324.Upper.Rounding.Packed.Projection

noncomputable section
namespace Folded
open Signed Signed.Gap.RealGap ScanToken Contour

variable {n : ℕ} (e : Site ≃ Fin n) (b : Scan.Bias)

/-- Exact continuation at interior states, using the same edge list as Scan.B. -/
def run (Y : Vec (Reserve n)) (r : Fin 8) (s : State) :=
  row Y (edges (Scan.reserveMachine e b) 10 (r,s))

theorem boundary (Y : Vec (Reserve n)) (r : Fin 8) (i : Fin n) :
    run e b Y r (Scan.init e i) = token (Scan.B e b) Y (r,i) := by
  rfl

def takeClose {A : Type} [Zero A] (Y : Fin 8 → A) (r : Fin 8) :=
  (Floor.dec r).elim 0 Y
/-- The exact reserve continuation combines the next open value and the close payment, with zero payment when the close is forbidden. -/
theorem recurrence (Y : Vec (Reserve n)) (r : Fin 8) (s : State) :
    run e b Y r s =
      (b.q s : ℝ) * run e b Y (Floor.inc r) (advance s) +
      (1 - (b.q s : ℝ)) * takeClose (fun t => Y (t,e (finish s))) r := by
  let M := Scan.reserveMachine e b
  have h : Stable M 10 (r,s) := Scan.combined e b _
  have h' : Stable M 11 (r,s) := by
    unfold Stable
    rw [Function.iterate_succ_apply' M.up 10, show M.up (M.up^[10] (r,s)) = M.up^[10] (r,s) from h]
    exact h
  have eq := (histories M Y _ h).unique (histories M Y _ h')
  change row Y (edges M 10 (r,s)) = _
  rw [eq, ScanToken.recurrence, add_comm]
  have close : pay Y (M.dest (r,s)) = takeClose (fun t => Y (t,e (finish s))) r := by
    change pay Y ((Floor.dec r).map (fun t => (t,e (finish s)))) = _
    unfold pay takeClose
    cases Floor.dec r <;> rfl
  rw [close]
  rfl

theorem loop_copy (Y : Vec (Reserve n)) (s : State) (h : advance s = s) :
    run e b Y 7 s = Y (7,e (finish s)) := by
  have eq := recurrence e b Y 7 s
  rw [h, show Floor.inc 7 = 7 from rfl] at eq
  change run e b Y 7 s = _ + (1-(b.q s : ℝ)) * Y (7,e (finish s)) at eq
  have hn : 0 < 1 - (b.q s : ℝ) := sub_pos.mpr (by exact_mod_cast b.hi s)
  apply mul_left_cancel₀ hn.ne'
  linarith only [eq]

theorem zero_close {A : Type} [Zero A] (Y : Fin 8 → A) : takeClose Y 0 = 0 := by
  rfl

theorem top_close {A : Type} [Zero A] (Y : Fin 8 → A) : takeClose Y 7 = Y 7 := by
  rfl

section
open Packed
variable {a w q up close z offsets mask l : ℕ} {bias : ℤ} {m : ℕ → Mode}
  {x y : Packed.Vec}

/-- The seven pre-shift close blocks carry destinations 0,1,2,3,4,5,7. -/
def closeSource (t : ℕ) : Fin 8 := if t = 6 then 7 else Floor.cap t

theorem aligned (r : Fin 8) (hl : l < w) (Y : Fin 8 → ℤ)
    (bind : ∀ t, t < 7 → y (w*t+l) = Y (closeSource t)) :
    rise w 7 x (w*r.val+l) = x (w*(Floor.inc r).val+l) ∧
    fall w y (w*r.val+l) = takeClose Y r := by
  obtain ⟨hu,hd⟩ := slot (x := x) (y := y) (r := 7) (j := r.val) (by omega) hl
  refine ⟨hu, ?_⟩
  rw [hd]
  by_cases hz : r.val = 0
  · simp [hz, takeClose, Floor.dec]
  rw [ite_eq_right hz, bind _ (by omega)]
  by_cases ht : r.val = 7
  · simp [takeClose, Floor.dec, ht, closeSource]
  simp [takeClose, Floor.dec, ht, hz, closeSource, show r.val - 1 ≠ 6 by omega]
/-- With matching close slots, encodings and packing bounds, each reserve field gives the rounded mixture of its open and close values. -/
theorem eight_read (r : Fin 8) (hℓ : l < w) (Y : Fin 8 → ℤ)
    (bind : ∀ t, t < 7 → y (w*t+l) = Y (closeSource t))
    (ha : 0 < a) (hq : q < Q)
    (hx : Encodes (30+a) (w*7+w) bias x up)
    (hy : Encodes (30+a) (w*7) bias y close)
    (hz : Encodes (30+a) w bias (fun _ => 0) z)
    (vx : Fits a (w*7+w) (fun j => x j + bias)) (vy : Fits a (w*7) (fun j => y j + bias))
    (vb : 0 ≤ bias ∧ bias < base a)
    (ho : (offsets : ℤ) = pack (30+a) (w*7+w) (fun j => delta 30 (m j)))
    (hl : mask = low (30+a) (w*7+w) 30) :
    valueAt (30+a) (w*r.val+l) bias (Packed.token ((30+a)*w) 7 q up close z offsets mask) =
      rd 30 (m (w*r.val+l)) (mix q (x (w*(Floor.inc r).val+l)) (takeClose Y r)) := by
  have hi : w*r.val+l < w*7+w :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left w (by omega)) hℓ
  obtain ⟨hu,hd⟩ := aligned (x := x) r hℓ Y bind
  rw [token_read ha hq hx hy hz vx vy vb ho hl hi, hu, hd]

end
end Folded

