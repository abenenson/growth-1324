import Growth1324.Upper.Rounding.Order.OpenTree

/-! Propagate strict field budgets down the computed tree. -/
noncomputable section
namespace Folded.Order
open Packed Contour Error

structure Plan where
  a : ℕ
  w : ℕ
  bias : ℤ
  modes : ℕ → Mode
  offsets : ℕ
  mask : ℕ
  zero : ℕ
  root : ℕ
  close : State → Literal → ℕ

variable {B : Book} {T : Tree} (P : Plan)

def width := P.w*7+P.w

def digit (word j : ℕ) := valueAt (30+P.a) j P.bias word

def Good (n word : ℕ) : Prop :=
  ∃ v, Encodes (30+P.a) n P.bias v word ∧ Fits P.a n (fun j => v j + P.bias)

def Offsets (n : ℕ) : Prop :=
  0 < P.a ∧
  (P.offsets : ℤ) = pack (30+P.a) n (fun j => delta 30 (P.modes j)) ∧
  P.mask = low (30+P.a) n 30

def Room8 (B : Book) : Prop :=
  Offsets P (width P) ∧
  Encodes (30+P.a) P.w P.bias (fun _ => 0) P.zero ∧
  (0 ≤ P.bias ∧ P.bias < base P.a) ∧ Good P (width P) P.root ∧
  ∀ s, Good P (P.w*7) (P.close s (expected B s))

def Room1 (B : Book) : Prop :=
  Offsets P P.w ∧ Good P P.w P.root ∧
  ∀ s, Good P P.w (P.close s (expected B s))

def next8 (s : State) (x : Literal) (up : ℕ) :=
  Packed.token ((30+P.a)*P.w) 7 x.q up (P.close s x) P.zero P.offsets P.mask

def next1 (s : State) (x : Literal) (up : ℕ) :=
  Packed.step x.q up (P.close s x) P.offsets P.mask

abbrev Update := State → Literal → ℕ → ℕ

def words (h : check B T = true) (f : Update) :=
  (traversal h (fun _ => P.root) f).choose

theorem read_words (h : check B T = true) (f : Update) (s : State) :
    (s, words P h f s) ∈ trace T (fun _ => P.root) f ∧
    words P h f s =
      if s = ao then P.root else f s (expected B s) (words P h f (advance s)) := by
  have spec := (traversal h (fun _ => P.root) f).choose_spec
  exact ⟨spec.1 s,spec.2.2 s⟩

/-- The induction runs backwards from the first fixed open.
No validity of interior checkpoints is assumed. -/
theorem propagate (h : check B T = true) (f : Update) (n : ℕ) (root : Good P n P.root)
    (preserve : ∀ s v, Good P n v → Good P n (f s (expected B s) v)) (s : State) :
    Good P n (words P h f s) := by
  have all (k : ℕ) (i : State) (endAt : advance^[k] i = ao) : Good P n (words P h f i) := by
    induction k generalizing i with
    | zero =>
      change i = ao at endAt
      rw [(read_words P h f i).2, ite_eq_left endAt]
      exact root
    | succ k ih =>
      rw [(read_words P h f i).2]
      split
      · exact root
      exact preserve i _ (ih (advance i) endAt)
  exact all 10 s ((fixed_iff _).mp (stable s))

theorem strict_q {b : Scan.Bias} (hw : Parsed b B.q) (s : State) : B.q s < Q := by
  have := (hw s).2
  omega

variable {b : Scan.Bias}

theorem safe8 (h : check B T = true) (hw : Parsed b B.q) (room : Room8 P B) (s : State) :
    Good P (width P) (words P h (next8 P) s) := by
  obtain ⟨⟨ha,ho,hl⟩,hz,vb,hr,close⟩ := room
  refine propagate P h _ _ hr ?_ s
  rintro i v ⟨x,hx,vx⟩
  obtain ⟨y,hy,vy⟩ := close i
  exact ⟨Packed.next P.w 7 (B.q i) P.modes x y,
    token_ok ha (strict_q hw i) hx hy hz vx vy vb ho hl,
    token_fits (strict_q hw i) vx vy vb⟩

theorem safe1 (h : check B T = true) (hw : Parsed b B.q) (room : Room1 P B) (s : State) :
    Good P P.w (words P h (next1 P) s) := by
  obtain ⟨⟨ha,ho,hl⟩,hr,close⟩ := room
  refine propagate P h _ _ hr ?_ s
  rintro i v ⟨x,hx,vx⟩
  obtain ⟨y,hy,vy⟩ := close i
  exact ⟨fun j => rd 30 (P.modes j) (mix (B.q i) (x j) (y j)),
    step_ok (strict_q hw i) hx hy vx vy ho hl ha, step_fits (strict_q hw i) vx vy P.modes⟩

def index (l : ℕ) (r : Fin 8) := P.w*r.val+l

def source (x : Literal) (t : ℕ) := x.layout[t]?.getD 6

theorem source_eq (B : Book) (s : State) (t : ℕ) (ht : t < 7) :
    source (expected B s) t = closeSource t := by
  have cases7 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases cases7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The only external field equalities here concern the seven input slots. -/
theorem read8 (s : State) (hw : Parsed b B.q) (room : Room8 P B)
    {up l : ℕ} (safe : Good P (width P) up) (hl : l < P.w)
    (Y : Fin 8 → ℤ) (bind : ∀ t, t < 7 →
      digit P (P.close s (expected B s)) (P.w*t+l) = Y (source (expected B s) t)) (r : Fin 8) :
    digit P (next8 P s (expected B s) up) (index P l r) =
    rd 30 (P.modes (index P l r)) (mix (B.q s)
      (digit P up (index P l (Floor.inc r))) (takeClose Y r)) := by
  obtain ⟨⟨ha,ho,hm⟩,hz,vb,_,close⟩ := room
  obtain ⟨x,hx,vx⟩ := safe
  obtain ⟨y,hy,vy⟩ := close s
  have by' (t : ℕ) (ht : t < 7) : y (P.w*t+l) = Y (closeSource t) := by
    have lt : P.w*t+l < P.w*7 := by
      have le := Nat.mul_le_mul_left P.w ht
      rw [Nat.mul_succ] at le
      omega
    rw [← read hy (widen vy) lt, ← source_eq B s t ht]
    exact bind t ht
  have lt : P.w*(Floor.inc r).val+l < width P :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hl
  unfold digit index
  rw [read hx (widen vx) lt]
  exact eight_read r hl Y by' ha (strict_q hw s) hx hy hz vx vy vb ho hm

theorem read1 (s : State) (hw : Parsed b B.q) (room : Room1 P B)
    {up l : ℕ} (safe : Good P P.w up) (hl : l < P.w) :
    digit P (next1 P s (expected B s) up) l =
    rd 30 (P.modes l) (mix (B.q s) (digit P up l) (digit P (P.close s (expected B s)) l)) := by
  obtain ⟨⟨ha,ho,hm⟩,_,close⟩ := room
  obtain ⟨x,hx,vx⟩ := safe
  obtain ⟨y,hy,vy⟩ := close s
  unfold digit
  rw [read hx (widen vx) hl, read hy (widen vy) hl]
  exact read (step_ok (strict_q hw s) hx hy vx vy ho hm ha)
    (widen (step_fits (strict_q hw s) vx vy P.modes)) hl

end Folded.Order
