import Growth1324.Upper.Check.Rows.Reads.ReadReceipt

open Packed Assembly Coefficient BlockZ
namespace BatchZ

/-- Concatenate low and high parts without inspecting any digits. -/
theorem appendWord (s a b : ℕ) (f : Packed.Vec) :
    pack s (a+b) f = pack s a f + base s ^ a * pack s b (fun i => f (i+a)) := by
  induction a generalizing f with
  | zero => simp [pack]
  | succ a ih =>
    rw [Nat.succ_add,pack,pack,ih (fun i => f (i+1)),pow_succ]
    simp only [Nat.add_assoc]
    ring

def leaf (s k : ℕ) (f : Packed.Vec) := if k = 1 then f 0 else pack s k f

theorem leafEq (s k : ℕ) (f : Packed.Vec) : leaf s k f = pack s k f := by
  by_cases e : k = 1
  · simp [leaf,e,pack]
  rw [leaf,ite_eq_right e]

/-- Halve while depth remains and the length exceeds one. The leaf fallback is exact at every length. -/
def tree (s : ℕ) : ℕ → ℕ → Packed.Vec → ℤ
  | 0, k, f => leaf s k f
  | h+1, k, f =>
    if k ≤ 1 then leaf s k f else
      let a := k / 2
      tree s h a f + base s ^ a * tree s h (k-a) (fun i => f (i+a))

theorem treeEq (s h k : ℕ) (f : Packed.Vec) : tree s h k f = pack s k f := by
  induction h generalizing k f with
  | zero => exact leafEq s k f
  | succ h ih =>
    rw [tree]
    split
    · exact leafEq s k f
    dsimp only
    rw [ih,ih,← appendWord,Nat.add_sub_of_le (by omega)]

variable {k n : ℕ}

def extend (f : Fin k → ℤ) (i : ℕ) : ℤ := if h : i < k then f ⟨i,h⟩ else 0
def gather (s : ℕ) (f : Fin k → ℤ) := tree s 6 k (extend f)

def lookup {α : Type} (v : Vector α k) (j : Fin k) := v[j.val]

theorem lookupEq {α : Type} (f : Fin k → α) : lookup (Vector.ofFn f) = f := by
  funext j
  simp [lookup]

variable (D : Tier n) (s : ℕ) (x : Fin k → Key D → ℤ)

/-- Materialize 8 × D.k input columns, a scalar column and D.l extra columns. -/
def columns : Vector (Vector ℤ D.k) 8 × ℤ × Vector ℤ D.l :=
  let X := Vector.ofFn fun r : Fin 8 => Vector.ofFn fun j : Fin D.k => gather s fun b => x b (.inl (r,j))
  let G := gather s fun b => x b (.inr (.inl ()))
  let B := Vector.ofFn fun l : Fin D.l => gather s fun b => x b (.inr (.inr l))
  (X,G,B)

def atKey (v : Vector (Vector ℤ D.k) 8 × ℤ × Vector ℤ D.l) : Key D → ℤ :=
  Sum.elim (fun c => v.1[c.1.val][c.2.val]) (Sum.elim (fun _ => v.2.1) (lookup v.2.2))

theorem columnsEq (j : Key D) :
    atKey D (columns D s x) j = pack s k (extend fun b => x b j) := by
  rcases j with ⟨r,l⟩|(_|l) <;> simp [atKey,columns,lookup,gather,treeEq]

variable (d : Data D) (S : ReadZ.Layout D) (r : Fin 8) (i : Field)

/-- Skip the A dot when S.inv i is none. A checked inverse gives this outside the embedding. -/
def product (v : Key D → ℤ) :=
  (S.inv i).elim 0 (fun j => ∑ c, v (.inl c) * D.A (r,j) c) +
    (v (.inr (.inl ())) * D.c r i + ∑ l, v (.inr (.inr l)) * d.R r l i)

theorem productEq (hi : ReadZ.inverse D S = true) (v : Key D → ℤ) :
    product D d S r i v = lin v (matrix D d r) i := by
  simp only [product,lin,Fintype.sum_sum_type,Fintype.sum_unique,matrix,
    Sum.elim_inl,Sum.elim_inr,project,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (f := fun c j => if i = D.pick j then v (.inl c) * D.A (r,j) c else 0)]
  rw [← ReadZ.select D S (fun j => ∑ c, v (.inl c) * D.A (r,j) c) hi i]
  refine congrArg (fun z : ℤ => z + (v (.inr (.inl ())) * D.c r i + ∑ l, v (.inr (.inr l)) * d.R r l i)) ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = D.pick j <;> simp [h]

theorem productPack (hi : ReadZ.inverse D S = true) :
    product D d S r i (atKey D (columns D s x)) =
      pack s k (extend fun b => lin (x b) (matrix D d r) i) := by
  rw [productEq D d S r i hi]
  unfold lin
  simp only [columnsEq,mul_comm _ (matrix D d r _ i),← pack_mul,packSum]
  apply pack_eq
  intro j hj
  simp only [extend,dite_eq_left hj]

end BatchZ
