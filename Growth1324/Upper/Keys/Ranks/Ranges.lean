module
prelude
public import Growth1324.Upper.Keys.Ranks.Offsets

@[expose] public section
namespace Graph.Binding

/-- A leaf accepts at most one index. Running out of fuel fails closed. -/
def checkRange (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, n => if n = 0 then true else decide (n = 1) && p lo
  | f+1, lo, n =>
    checkRange p f lo (n/2) && checkRange p f (lo+n/2) (n-n/2)

variable {p : Nat → Bool} {f a n i j : Nat}
/-- The range test passes exactly when its length fits `2^f` and every index in `[a,a+n)` passes. -/
theorem checkRange_iff : checkRange p f a n = true ↔
    n ≤ 2^f ∧ ∀ x, a ≤ x → x < a+n → p x = true := by
  induction f generalizing a n with
  | zero =>
    rw [checkRange,Nat.pow_zero]
    split
    · exact iff_of_true rfl ⟨by omega,fun _ _ _ => by omega⟩
    · rw [Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨Nat.le_refl _,fun x hx hy => (show x = a by omega).symm ▸ h⟩
      · rintro ⟨hn,h⟩
        exact ⟨by omega,h a (Nat.le_refl _) (by omega)⟩
  | succ f ih =>
    rw [checkRange,Bool.and_eq_true,ih,ih,Nat.pow_succ]
    constructor
    · rintro ⟨⟨_,l⟩,⟨_,r⟩⟩
      refine ⟨by omega,?_⟩
      intro x hx hy
      by_cases left : x < a+n/2
      · exact l x hx left
      · exact r x (by omega) (by omega)
    · rintro ⟨_,h⟩
      exact ⟨⟨by omega,fun x hx _ => h x hx (by omega)⟩,
        ⟨by omega,fun x _ _ => h x (by omega) (by omega)⟩⟩

theorem checkRange_sound (h : checkRange p f a n = true) :
    ∀ x, a ≤ x → x < a+n → p x = true := by
  exact (checkRange_iff.mp h).2

def lo (j : Nat) := 4065*j
def len (j : Nat) := min 4065 (520198 - lo j)

theorem shard_bounds (hj : j < 128) :
    0 < len j ∧ len j ≤ 2^12 ∧ lo j + len j ≤ 520198 := by
  unfold len lo
  change 0 < _ ∧ _ ≤ 4096 ∧ _
  omega

theorem inside : (j < 128 ∧ lo j ≤ i ∧ i < lo j + len j) ↔
    i < 520198 ∧ i/4065 = j := by
  unfold len lo
  omega

theorem cover (hi : i < 520198) :
    ∃ j, j < 128 ∧ lo j ≤ i ∧ i < lo j + len j := by
  exact ⟨i/4065,inside.mpr ⟨hi,rfl⟩⟩

def shardOK (p : Nat → Bool) (j : Nat) :=
  decide (j < 128) && checkRange p 12 (lo j) (len j)

def allShards (p : Nat → Bool) := (List.range 128).all (shardOK p)

theorem join_shards (h : ∀ j, j < 128 → shardOK p j = true) :
    allShards p = true := by
  exact List.all_eq_true.mpr fun j hj => h j (List.mem_range.mp hj)
/-- All 128 shards pass exactly when `p` holds at every index below 520198. -/
theorem allShards_iff : allShards p = true ↔ ∀ i, i < 520198 → p i = true := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,hlo,hhi⟩ := cover hi
    have ok := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    exact checkRange_sound (Bool.and_eq_true_iff.mp ok).2 i hlo hhi
  · intro h
    apply join_shards
    intro j hj
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj,checkRange_iff.mpr
      ⟨(shard_bounds hj).2.1,fun i l u => h i (inside.mp ⟨hj,l,u⟩).1⟩⟩

end Graph.Binding
