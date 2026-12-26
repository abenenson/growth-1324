import Growth1324.Upper.Reader.States

/-! Ballot prefixes above the oldest surviving open. Empty means stop,
available at the root and after a close. An open requires a continuation. -/
open Contour
namespace SiteIndex

inductive Path : ℕ → ℕ → Word → Prop
  | stop {a h} : Path a h []
  | shut {a h w} : Path a h w → Path a (h+1) (false :: w)
  | rise {a h w} : w ≠ [] → Path a (h+1) w → Path (a+1) h (true :: w)

theorem budget {a h w} (p : Path a h w) : w.length ≤ 2*a+h ∧ size w ≤ a := by
  induction p with
  | stop => simp [size]
  | shut _ ih => simp [size] at *; omega
  | rise _ _ ih => simp [size] at *; omega

/-- One plus the number of nonempty continuations on a+h ≤ 9.
The triangular recurrence below certifies every entry in use. -/
def slots : ℕ → ℕ → ℕ
  | 0, h => h+1
  | 1, h => match h with
    | 0 => 2 | 1 => 5 | 2 => 9 | 3 => 14 | 4 => 20 | 5 => 27 | 6 => 35 | 7 => 44 | _ => 54
  | 2, h => match h with
    | 0 => 5 | 1 => 14 | 2 => 28 | 3 => 48 | 4 => 75 | 5 => 110 | 6 => 154 | _ => 208
  | 3, h => match h with
    | 0 => 14 | 1 => 42 | 2 => 90 | 3 => 165 | 4 => 275 | 5 => 429 | _ => 637
  | 4, h => match h with
    | 0 => 42 | 1 => 132 | 2 => 297 | 3 => 572 | 4 => 1001 | _ => 1638
  | 5, h => match h with
    | 0 => 132 | 1 => 429 | 2 => 1001 | 3 => 2002 | _ => 3640
  | 6, h => match h with
    | 0 => 429 | 1 => 1430 | 2 => 3432 | _ => 7072
  | 7, h => match h with
    | 0 => 1430 | 1 => 4862 | _ => 11934
  | 8, h => if h = 0 then 4862 else 16796
  | _, _ => 16796

def left (a h : ℕ) := if h = 0 then 0 else slots a (h-1)

theorem splitCount (a h : ℕ) (b : a+h ≤ 9) :
    slots a h = left a h + (if a = 0 then 1 else slots (a-1) (h+1)) ∧ 0 < slots a h := by
  have table : ∀ i j : Fin 10, i.val + j.val ≤ 9 →
      slots i.val j.val = left i.val j.val +
        (if i.val = 0 then 1 else slots (i.val-1) (j.val+1)) ∧
      0 < slots i.val j.val := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨h,by omega⟩ b

theorem leftSucc (a h : ℕ) : left a (h+1) = slots a h := by simp [left]

def index : ℕ → ℕ → Word → ℕ
  | _, _, [] => 0
  | a, h, false :: w => 1 + index a (h-1) w
  | a, h, true :: w => left a h + index (a-1) (h+1) w

def readIndex : ℕ → ℕ → ℕ → ℕ → Word
  | 0, _, _, _ => []
  | fuel+1, a, h, i =>
    if i = 0 then [] else
    let k := left a h
    if i ≤ k then false :: readIndex fuel a (h-1) (i-1)
    else true :: readIndex fuel (a-1) (h+1) (i-k)

theorem encode {a h w} (p : Path a h w) (b : a+h ≤ 9)
    (fuel : ℕ) (t : 2*a+h ≤ fuel) :
    index a h w < slots a h ∧ (index a h w = 0 ↔ w = []) ∧
      readIndex fuel a h (index a h w) = w := by
  induction p generalizing fuel with
  | stop =>
    refine ⟨(splitCount _ _ b).2,by simp [index],?_⟩
    cases fuel <;> simp [index,readIndex]
  | @shut a h w _ ih =>
    obtain _ | fuel := fuel
    · omega
    obtain ⟨lt,_,inv⟩ := ih (by omega) fuel (by omega)
    have eq := (splitCount _ _ b).1
    rw [leftSucc] at eq
    have pos : 0 < (if a = 0 then 1 else slots (a-1) (h+1+1)) := by
      split
      · decide
      exact (splitCount _ _ (by omega)).2
    rw [index,Nat.add_sub_cancel]
    refine ⟨by omega,by simp,?_⟩
    rw [readIndex,ite_eq_right (by omega)]
    simp only [leftSucc,ite_eq_left (show 1 + index a h w ≤ slots a h by omega),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel,inv]
  | @rise a h w ne _ ih =>
    obtain _ | fuel := fuel
    · omega
    obtain ⟨lt,z,inv⟩ := ih (by omega) fuel (by omega)
    have pos := mt z.mp ne
    have eq := (splitCount _ _ b).1
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at eq
    rw [index,Nat.add_sub_cancel]
    have nz : left (a+1) h + index a (h+1) w ≠ 0 := by omega
    refine ⟨by omega,by simp [pos],?_⟩
    rw [readIndex,ite_eq_right nz]
    simp only [ite_eq_right (show ¬left (a+1) h + index a (h+1) w ≤ left (a+1) h by omega),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel,inv]

theorem decode (fuel a h i : ℕ) (b : a+h ≤ 9) (t : 2*a+h ≤ fuel) (lt : i < slots a h) :
    Path a h (readIndex fuel a h i) ∧ index a h (readIndex fuel a h i) = i := by
  induction fuel generalizing a h i with
  | zero =>
    have ha : a = 0 := by omega
    have hh : h = 0 := by omega
    subst a h
    change i < 1 at lt
    exact ⟨.stop,show 0 = i by omega⟩
  | succ fuel ih =>
    rw [readIndex]
    split
    · subst i
      exact ⟨.stop,rfl⟩
    dsimp only
    split
    · rename_i low
      cases h with
      | zero => simp [left] at low; omega
      | succ h =>
        rw [leftSucc] at low
        obtain ⟨p,eq⟩ := ih a h (i-1) (by omega) (by omega) (by omega)
        simp only [Nat.add_sub_cancel,index,eq]
        exact ⟨.shut p,by omega⟩
    · rename_i hi
      have eq := (splitCount _ _ b).1
      cases a with
      | zero => change slots 0 h = left 0 h + 1 at eq; omega
      | succ a =>
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at eq ⊢
        obtain ⟨p,r⟩ := ih a (h+1) (i-left (a+1) h) (by omega) (by omega) (by omega)
        refine ⟨.rise ?_ p,?_⟩
        · intro empty
          rw [empty,index] at r
          omega
        rw [index,Nat.add_sub_cancel,r]
        omega

end SiteIndex
