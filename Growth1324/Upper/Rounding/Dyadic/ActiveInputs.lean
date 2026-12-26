import Growth1324.Upper.Rounding.Dyadic.DirectCoefficients

/-! Finite checks against the actual traversal and active reserve indices. -/
namespace Folded.Order.Arithmetic
open Contour Error Signed

variable {J K L : Type} [Fintype J] [Fintype K] {n : ℕ}
    (P : Plan) (e : Site ≃ Fin n) (pick : K ↪ Fin 26) (B : Book) (tree : Tree)

def rawClose (A : Table J J) (C : Table L J) (s : ℕ) (k : L) (row : K → J) (i : Fin n) :=
  biased (literal e pick B i) (fun j => closeCoeff A C s (row j) k)

def rawDirect (A : Table J J) (C : Table L J) (s : ℕ) (k : L) (row : K → J) (i : Fin n) :=
  biased (literal e pick B i) (fun j => directCoeff A C s (row j) k)

/-- Check the claimed boundary checkpoint by membership in the computed trace. -/
def checkpoint (f : Update) (i : Fin n) (word : ℕ) :=
  decide ((Scan.init e i,word) ∈ trace tree (fun _ => P.root) f)

theorem checkpoint_eq {B : Book} {tree : Tree} (h : check B tree = true)
    (f : Update) (i : Fin n) (word : ℕ) (ok : checkpoint P e tree f i word = true) :
    words P h f (Scan.init e i) = word := by
  unfold checkpoint at ok
  exact (traversal h (fun _ => P.root) f).choose_spec.2.1 _ (of_decide_eq_true ok)

def check8 (A : Table (Fin 8 × K) (Fin 8 × K)) (C : Table L (Fin 8 × K))
    (s : ℕ) (k : L) (l : ℕ) (R : Reserve n → Slice) (D : Reserve n → Boundary)
    (word : Fin n → ℕ) (x : Reserve n → ℤ) : Bool :=
  decide (channel8 P e B tree l .nearest (fun z => result (R z) 60) = true ∧
    ∀ i : Fin n, checkpoint P e tree (next8 P) i (word i) = true ∧
      ∀ r : Fin 8, readOK (R (r,i)) 60
        (rawClose e pick B A C s k (fun j => (r,j)) i) = true ∧
        boundaryOK (D (r,i)) (rawDirect e pick B A C s k (fun j => (r,j)) i)
          (digit P (word i) (index P l r)) (x (r,i)) = true)

def check1 (A : Table K K) (C : Table L K) (s : ℕ) (k : L) (l : ℕ)
    (R : Fin n → Slice) (D : Fin n → Boundary) (word : Fin n → ℕ) (x : Fin n → ℤ) : Bool :=
  decide (channel1 P e B tree l .nearest (fun i => result (R i) 60) = true ∧
    ∀ i : Fin n, checkpoint P e tree (next1 P) i (word i) = true ∧
      readOK (R i) 60 (rawClose e pick B A C s k id i) = true ∧
      boundaryOK (D i) (rawDirect e pick B A C s k id i) (digit P (word i) l) (x i) = true)

variable {B : Book} {tree : Tree} (h : check B tree = true)

theorem inputs_eight {A : Table (Fin 8 × K) (Fin 8 × K)} {C : Table L (Fin 8 × K)}
    {T : Mat (Fin 8 × K) (Fin 8 × K)} {U : Mat L (Fin 8 × K)}
    {s : ℕ} {k : L} {l : ℕ} {R : Reserve n → Slice} {D : Reserve n → Boundary}
    {word : Fin n → ℕ} {x : Reserve n → ℤ}
    (hT : ∀ i d, Rep 40 (A i d) (T i d)) (hU : ∀ k d, Rep (50+s) (C k d) (U k d))
    (ok : check8 P e pick B tree A C s k l R D word x = true) :
    Inputs8 P e pick h T U k x := by
  unfold check8 at ok
  obtain ⟨hc,hs⟩ := of_decide_eq_true ok
  refine ⟨l,_,hc,?_,?_⟩
  · rintro ⟨r,i⟩
    exact product_at A C e pick B s hT hU (fun j => (r,j)) k i (read_ok ((hs i).2 r).1)
  intro r i
  unfold out8
  rw [checkpoint_eq P e h (next8 P) i _ (hs i).1]
  exact direct_at A C e pick B s hT hU (fun j => (r,j)) k i ((hs i).2 r).2

theorem inputs_free {A : Table K K} {C : Table L K} {T : Mat K K} {U : Mat L K}
    {s : ℕ} {k : L} {l : ℕ} {R : Fin n → Slice} {D : Fin n → Boundary}
    {word : Fin n → ℕ} {x : Fin n → ℤ}
    (hT : ∀ i d, Rep 40 (A i d) (T i d)) (hU : ∀ k d, Rep (50+s) (C k d) (U k d))
    (ok : check1 P e pick B tree A C s k l R D word x = true) :
    Inputs1 P e pick h T U k x := by
  unfold check1 at ok
  obtain ⟨hc,hs⟩ := of_decide_eq_true ok
  refine ⟨l,_,hc,?_,?_⟩
  · intro i
    exact product_at A C e pick B s hT hU id k i (read_ok (hs i).2.1)
  intro i
  unfold out1
  rw [checkpoint_eq P e h (next1 P) i _ (hs i).1]
  exact direct_at A C e pick B s hT hU id k i (hs i).2.2

end Folded.Order.Arithmetic
