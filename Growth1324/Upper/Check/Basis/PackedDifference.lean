import Growth1324.Upper.Check.Walks.ShiftedFields

namespace BasisPack
open PayPack Packed

/-- Neither operand needs canonical unsigned digits. Only the difference is bounded. -/
theorem unique {s n : ℕ} {f g : Packed.Vec}
    (room : ∀ i, i < n → |f i - g i| < base s) (eq : pack s n f = pack s n g) :
    ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pack,pack] at eq
    have dv : base s ∣ f 0 - g 0 := by
      refine ⟨pack s n (fun i => g (i+1)) - pack s n (fun i => f (i+1)), ?_⟩
      rw [mul_sub]
      omega
    have head := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd dv (room 0 (by omega)))
    rw [head] at eq
    have tail := mul_left_cancel₀ (base_pos s).ne' (add_left_cancel eq)
    rintro (_|i) hi
    · exact head
    exact ih (f := fun j => f (j+1)) (g := fun j => g (j+1))
      (fun j hj => room _ (by omega)) tail i (by omega)

def room (s : ℕ) (β : ℤ) (m t : Cell) : Prop :=
  t.2 ≤ β ∧ m.2 + t.2 < base s

def compareCell (s : ℕ) (β o : ℤ) (m t : Cell) :=
  decide (t.2 ≤ β ∧ m.2 + t.2 < base s ∧ m.1 + β * o = t.1)

def check (s n : ℕ) (β o : ℤ) (m : Cell) (g : Packed.Vec) :=
  compareCell s β o m (PayShift.balanced s β n g)

theorem check_iff {s n : ℕ} {β o : ℤ} {m : Cell} {f g : Packed.Vec}
    (ho : Ones s n o) (hm : Tracks s n m f) :
    check s n β o m g = true ↔
      room s β m (PayShift.balanced s β n g) ∧ ∀ i, i < n → f i = g i := by
  have ht := treeSpec s β n n g le_rfl
  rw [check,PayShift.balanced_eq,compareCell,decide_eq_true_eq,hm.1,constPack ho,ht.1,
    pack_add,add_left_inj]
  constructor
  · rintro ⟨lo,hi,eq⟩
    refine ⟨⟨lo,hi⟩,unique (fun i lim => ?_) eq⟩
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (hm.2 i lim) (ht.2 i lim))) hi
  rintro ⟨⟨lo,hi⟩,eq⟩
  exact ⟨lo,hi,pack_eq eq⟩

end BasisPack
