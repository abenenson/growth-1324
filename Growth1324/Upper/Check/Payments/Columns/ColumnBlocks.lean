import Growth1324.Upper.Check.Walks.ShiftedFields

/-! Check a packed column in blocks of consecutive states.

`part` rebuilds one block and compares it with bits cut out of the stored word, so the column is
stored once. `cellOK` is the joining check: the block sizes add up to the number of states, the
word has no bits past the last field, and the recorded size is the largest block size.
Together with the two size bounds in `joinOK`, they give `PayShift.source` and `PayShift.column`. -/
namespace PayBlocks
open PayPack Packed

/-- The largest absolute entry among the first `n`, and zero for `n = 0`. -/
def peak : ℕ → Packed.Vec → ℤ
  | 0, _ => 0
  | n+1, f => max |f 0| (peak n fun i => f (i+1))

theorem peak_nonneg (n : ℕ) (f : Packed.Vec) : 0 ≤ peak n f := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_of_le_left (abs_nonneg _)

theorem peak_append (n m : ℕ) (f : Packed.Vec) :
    peak (n+m) f = max (peak n f) (peak m fun i => f (n+i)) := by
  induction n generalizing f with
  | zero =>
    have e : (fun i => f (0+i)) = f := funext fun i => congrArg f (Nat.zero_add i)
    rw [Nat.zero_add,e]
    change peak m f = max 0 (peak m f)
    exact (max_eq_right (peak_nonneg m f)).symm
  | succ n ih =>
    have e : (fun i => f (n+i+1)) = fun i => f (n+1+i) := by
      funext i
      exact congrArg f (by omega)
    rw [Nat.succ_add,peak,peak,ih,e]
    exact (max_assoc _ _ _).symm

/-- The size in a cell is exact. `PayPack.treeSpec` states only that it is a bound. -/
theorem tree_peak (s : ℕ) (β : ℤ) (fuel n : ℕ) (f : Packed.Vec) (size : n ≤ fuel) :
    (tree s β fuel n f).2 = peak n f := by
  induction fuel generalizing n f with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ fuel ih =>
    rw [tree]
    split
    · subst n; rfl
    split
    · subst n
      change |f 0| = max |f 0| 0
      exact (max_eq_left (abs_nonneg (f 0))).symm
    dsimp only [PayPack.combine]
    rw [ih (n/2) f (by omega),ih (n-n/2) _ (by omega),← peak_append,
      Nat.add_sub_of_le (by omega : n/2 ≤ n)]

theorem build_spec (s : ℕ) (β : ℤ) (f : Packed.Vec) (m a : ℕ) :
    PayShift.build s β f m m a =
      (pack s m (fun i => f (a+i) + β),peak m fun i => f (a+i)) := by
  rw [PayShift.build_eq]
  exact Prod.ext (treeSpec s β m m _ le_rfl).1 (tree_peak s β m m _ le_rfl)

/-- A block is its number of states and its largest absolute entry. -/
abbrev Plan := List (ℕ × ℤ)

def size : Plan → ℕ
  | [] => 0
  | p::l => p.1 + size l

def top : Plan → ℤ
  | [] => 0
  | p::l => max p.2 (top l)

theorem top_nonneg : ∀ l : Plan, 0 ≤ top l
  | [] => le_rfl
  | _::l => le_max_of_le_right (top_nonneg l)

/-- Fields `a` to `a+m-1` of a stored word. -/
def cut (s : ℕ) (w : ℤ) (a m : ℕ) : ℤ :=
  Int.ofNat (Nat.shiftRight w.toNat (s*a) % Nat.pow 2 (s*m))

/-- One block, built by the function of the full check. -/
def part (s : ℕ) (β : ℤ) (f : Packed.Vec) (w : ℤ) (a m : ℕ) (b : ℤ) : Bool :=
  decide (PayShift.build s β f m m a = (cut s w a m,b))

/-- Every block from state `a` on. Each conjunct can come from its own theorem or module. -/
def Parts (s : ℕ) (β : ℤ) (f : Packed.Vec) (w : ℤ) : ℕ → Plan → Prop
  | _, [] => True
  | a, p::l => part s β f w a p.1 p.2 = true ∧ Parts s β f w (a+p.1) l

def cellOK (s n : ℕ) (c : Cell) (l : Plan) : Bool :=
  decide (size l = n ∧ 0 ≤ c.1 ∧ c.1 < base (s*n) ∧ top l = c.2)

/-- The joining check of a column: `cellOK` and the two size limits of `PayShift.source`. -/
def joinOK (s n : ℕ) (β : ℤ) (c : Cell) (l : Plan) : Bool :=
  cellOK s n c l && decide (c.2 ≤ β ∧ c.2 + β < base s)

variable {s n : ℕ} {β : ℤ} {f : Packed.Vec} {c : Cell} {l : Plan}

/-- The low `a+m` fields of a word are its low `a` fields and the next `m`. -/
theorem low_append (s w a m : ℕ) :
    w % 2^(s*(a+m)) = w % 2^(s*a) + 2^(s*a) * (Nat.shiftRight w (s*a) % Nat.pow 2 (s*m)) := by
  have shift : Nat.shiftRight w (s*a) = w / 2^(s*a) := Nat.shiftRight_eq_div_pow w (s*a)
  have power : Nat.pow 2 (s*m) = 2^(s*m) := rfl
  rw [shift,power,Nat.mul_add,pow_add]
  exact Nat.mod_mul

/-- Accepted blocks after `a` states extend a correct word and size of those states. -/
theorem parts_from {w : ℤ} (a : ℕ) (h : Parts s β f w a l)
    (e : ((w.toNat % 2^(s*a) : ℕ) : ℤ) = pack s a (fun i => f i + β)) :
    ((w.toNat % 2^(s*(a+size l)) : ℕ) : ℤ) = pack s (a+size l) (fun i => f i + β) ∧
      max (peak a f) (top l) = peak (a+size l) f := by
  induction l generalizing a with
  | nil =>
    simp only [size,top,Nat.add_zero]
    exact ⟨e,max_eq_left (peak_nonneg _ _)⟩
  | cons p l ih =>
    obtain ⟨hp,hl⟩ : part s β f w a p.1 p.2 = true ∧ Parts s β f w (a+p.1) l := h
    have q : PayShift.build s β f p.1 p.1 a = (cut s w a p.1,p.2) := of_decide_eq_true hp
    rw [build_spec] at q
    have word : pack s p.1 (fun i => f (a+i) + β) = cut s w a p.1 := congrArg Prod.fst q
    have high : (peak p.1 fun i => f (a+i)) = p.2 := congrArg Prod.snd q
    have bits : cut s w a p.1 =
        ((Nat.shiftRight w.toNat (s*a) % Nat.pow 2 (s*p.1) : ℕ) : ℤ) := rfl
    have power : base (s*a) = ((2^(s*a) : ℕ) : ℤ) := rfl
    have z := ih (a+p.1) hl (by
      rw [low_append,Packed.append,word,← e,Int.natCast_add,Int.natCast_mul,bits,power])
    rw [Nat.add_assoc] at z
    rw [size,top]
    refine ⟨z.1,?_⟩
    rw [← z.2,peak_append a p.1 f,high]
    exact (max_assoc _ _ _).symm

/-- Accepted blocks and the joining check give the cell of the full builder. -/
theorem cell_of_blocks (h : Parts s β f c.1 0 l) (ok : cellOK s n c l = true) :
    c = PayShift.balanced s β n f := by
  obtain ⟨len,lo,hi,eq⟩ := of_decide_eq_true ok
  obtain ⟨z,t⟩ := parts_from 0 h (by simp [pack])
  rw [Nat.zero_add,len] at z t
  have small : c.1.toNat < 2^(s*n) := (Int.toNat_lt lo).mpr hi
  rw [Nat.mod_eq_of_lt small,Int.toNat_of_nonneg lo] at z
  have start : peak 0 f = 0 := rfl
  rw [start,max_eq_right (top_nonneg l),eq] at t
  rw [PayShift.balanced,build_spec]
  simp only [Nat.zero_add]
  exact Prod.ext z t

theorem source_of_blocks (h : Parts s β f c.1 0 l) (ok : joinOK s n β c l = true) :
    PayShift.source s n β f c = true := by
  rw [joinOK,Bool.and_eq_true] at ok
  rw [PayShift.source,decide_eq_true_eq]
  exact ⟨cell_of_blocks h ok.1,of_decide_eq_true ok.2⟩

/-- A column is accepted if all its blocks and the joining check are, for any stride, bias,
features and block sizes. -/
theorem column_of_blocks {n : ℕ} (s : ℕ) (β : ℤ) (a : Fin n → FreeRound.Vec) (r : Row)
    (j : Fin 26) (l : Plan) (h : Parts s β (fun i => extend a i j) (r j).1 0 l)
    (ok : joinOK s n β (r j) l = true) : PayShift.column s β a r j = true :=
  source_of_blocks h ok

/-- The unit word in blocks. Its bias is zero, so the size limits of a column do not apply. -/
theorem ones_of_blocks {o : ℤ} (h : Parts s 0 (fun _ => 1) o 0 l)
    (ok : cellOK s n (o,top l) l = true) : PayShift.ones s n o = true := by
  rw [PayShift.ones,decide_eq_true_eq]
  exact congrArg Prod.fst (cell_of_blocks (c := (o,top l)) h ok)

end PayBlocks
