import Growth1324.Upper.Prices.Shape

open Signed (Reserve)
open Signed.Gap.RealGap Scan ReturnLaw Graph.Binding.Mask
open Contour (Site)
noncomputable section
namespace RootBinding

variable {n : ℕ} (e : Site ≃ Fin n) (b : Bias) (α : ℚ) (P : ℕ → Fin n → ℝ)

/-- The top frame is the next forest to resume. Its saved reserve combines
with the child's final reserve before the first sibling gap. -/
def frames (l : ℕ) : Graph.Stack → Reserve n → ℝ
  | [], j => P l j.2
  | (f,s)::st, j => eval e b α (unpack f) (frames l st) (Floor.join (Floor.cap s) j.1,j.2)

def sol (k : Graph.Key) (r : ℕ) (i : Fin n) :=
  eval e b α (unpack k.active) (frames e b α P k.label k.saved) (Floor.cap r,i)

def after (l : ℕ) (x y : Graph.Forest) (st : Graph.Stack) (a : Fin 8) (i : Fin n) :=
  eval e b α (unpack x) (fun t ↦ eval e b α (unpack y) (frames e b α P l st)
    (Floor.join a t.1,t.2)) (0,i)

theorem clipped (a : Fin 8) : Floor.cap a.val = a := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ a.isLt)

theorem merge (s : ℕ) (a : Fin 8) :
    Floor.cap (min 7 (s + a.val)) = Floor.join (Floor.cap s) a := by
  apply Fin.ext
  simp only [Floor.join,Floor.cap]
  omega

theorem save (l : ℕ) (y : Graph.Forest) (st : Graph.Stack) (a : Fin 8) (j : Reserve n) :
    frames e b α P l (Graph.save y st a.val) j =
      eval e b α (unpack y) (frames e b α P l st) (Floor.join a j.1,j.2) := by
  cases y with
  | z =>
    cases st with
    | nil => rfl
    | cons fr st =>
      obtain ⟨f,s⟩ := fr
      change frames e b α P l ((f,min 7 (s+a.val))::st) j =
        frames e b α P l ((f,s)::st) (Floor.join a j.1,j.2)
      rw [frames,frames,merge,Floor.associate]
  | n c d =>
    rw [Graph.save,frames,clipped]

theorem resume (l : ℕ) (x : Graph.Forest) (st : Graph.Stack) (i : Fin n) :
    payoff (sol e b α P) P (Graph.resume l x st) i =
      eval e b α (unpack x) (frames e b α P l st) (0,i) := by
  cases x with
  | z =>
    cases st with
    | nil => rfl
    | cons fr st =>
      obtain ⟨f,s⟩ := fr
      change eval e b α (unpack f) (frames e b α P l st) (Floor.cap s,i) =
        eval e b α (unpack f) (frames e b α P l st) (Floor.join (Floor.cap s) 0,i)
      have h (a : Fin 8) : Floor.join a 0 = a := clipped a
      rw [h]
  | n c d => rfl

theorem transition (l : ℕ) (x y : Graph.Forest) (st : Graph.Stack) (a : Fin 8) (i : Fin n) :
    payoff (sol e b α P) P (Graph.stop ⟨l,.n x y,st⟩ a.val) i =
      after e b α P l x y st a i := by
  rw [Graph.stop,resume,after]
  exact congrArg (fun K ↦ eval e b α (unpack x) K (0,i)) (funext (save e b α P l y st a))

def inputs (k : Graph.Key) (j : Reserve n) :=
  payoff (sol e b α P) P (Graph.stop k j.1.val) j.2

variable {α} (ha : 0 < α) (hb : α ≤ 1)
include ha hb

theorem equation (k : Graph.Key) (hk : Graph.Valid k) (a : Fin 8) (i : Fin n) :
    sol e b α P k a.val i = value α (B e b) (inputs e b α P k) (a,i) := by
  obtain ⟨l,x,st⟩ := k
  cases x with
  | z => exact False.elim (Graph.proper_active hk.1 rfl)
  | n x y =>
    simp only [sol,clipped,unpack]
    rw [ReturnLaw.node e b ha hb]
    apply congrArg (fun K ↦ value α (B e b) K (a,i))
    funext j
    exact (transition e b α P l x y st j.1 j.2).symm

end RootBinding
