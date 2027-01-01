module

public import Growth1324.Lower.MaskedJoins.Mask
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps
open Growth1324.Forest.Cuts (rank rank_mono)
noncomputable section
open scoped Classical

/-- The last strict ancestor in preorder, returned as a one-based rank
(zero at a root). The argument n is the number of preceding opens. -/
def parentRank (I : Forest) (n : Nat) : Nat :=
  Nat.findGreatest (fun k => ∃ a z, k = a+1 ∧ Pre I a z ∧ n < z) n

/-- The count of retained ranks up to and including that parent is its
predecessor rank after projection, with zero for promotion. -/
def projected (I : Forest) (b : Bits) (n : Nat) := rank b true (parentRank I n)

def Fits (I D : Forest) (b : Bits) : Prop :=
  ∀ l n q, Occ b true l n → Post D q l → projected I b n ≤ q

variable {I D F : Forest} {n q e : Nat} {b : Bits}

theorem projected_le :
    projected I b n ≤ q ↔ ∀ a z, Pre I a z → a < n → n < z → rank b true (a+1) ≤ q := by
  unfold projected parentRank
  constructor
  · intro h a z p lo hi
    exact le_trans (rank_mono _ _ (Nat.le_findGreatest lo ⟨a, z, rfl, p, hi⟩)) h
  · intro h
    let P := fun k => ∃ a z, k = a+1 ∧ Pre I a z ∧ n < z
    by_cases eq : Nat.findGreatest P n = 0
    · rw [eq]
      exact Nat.zero_le _
    obtain ⟨a, z, ha, pre, hi⟩ :=
      (Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest P n = _)).2.1 eq
    have lo := Nat.findGreatest_le (P := P) n
    rw [ha] at lo ⊢
    exact h a z pre lo hi

theorem fits_iff (len : b.length = size I) (num : b.count true = size D) :
    Fits I D b ↔ Legal I D (spell b) := by
  have j : Join I D (spell b) :=
    ⟨(spell_counts b).1.trans len, (spell_counts b).2.trans num⟩
  constructor
  · intro h
    apply guard_legal j
    intro q l t post yt a z i pre xi lo hi
    obtain ⟨n, o⟩ := occ_exists (post.bound.trans_eq num.symm)
    obtain ⟨r, yr, eq⟩ := y_position o
    obtain rfl := occ_unique yt yr
    rw [eq] at lo hi
    rw [before_x xi]
    exact projected_le.mp (h _ _ _ o post) _ _ pre lo hi
  · intro h l n q o post
    apply projected_le.mpr
    intro a z pre lo hi
    obtain ⟨t, yt, eq⟩ := y_position o
    obtain ⟨i, xi⟩ := occ_exists ((lo.trans hi).trans_le (pre.bound.trans_eq j.1.symm))
    rw [← before_x xi]
    exact legal_guard h _ _ _ post yt _ _ _ pre xi (eq.symm ▸ lo) (eq.symm ▸ hi)

/-- In each tree every positive offset is compulsory. The root is
compulsory exactly while the remaining root quota is positive. -/
def Required : Forest → Nat → Bits → Prop
  | [], _, _ => True
  | x :: H, e, b =>
    (∀ k < half x, (0 < k ∨ 0 < e) → b[k]? = some true) ∧
    Required H (e-1) (b.drop (half x))

def Eligible (I : Forest) (e : Nat) (b : Bits) (D : Forest) : Prop :=
  b.length = size I ∧ b.count true = size D ∧ Required I e b ∧ Fits I D b

theorem required_first (h : Required I e b) (ne : I ≠ []) (pos : 0 < e) :
    b[0]? = some true := by
  cases I with
  | nil => contradiction
  | cons x H => exact h.1 0 (tree_counts x).2.2 (.inr pos)

theorem eligible_iff :
    Eligible I e b D ↔ Required I e b ∧ Legal I D (spell b) := by
  constructor
  · rintro ⟨l, n, r, f⟩
    exact ⟨r, (fits_iff l n).mp f⟩
  · rintro ⟨r, h⟩
    have j := join_iff.mpr h.1
    have l := (spell_counts b).1.symm.trans j.1
    have n := (spell_counts b).2.symm.trans j.2
    exact ⟨l, n, r, (fits_iff l n).mpr h⟩

/-- The outer index is the entire mask, including all optional root choices.
The inner index is the child forest alone. -/
abbrev Options (I : Forest) (e : Nat) (b : Bits) := {D : Forest // Eligible I e b D}

def optionCode (d : Options I e b) : List.Vector Bool (b.count true + b.count true) :=
  ⟨row d.val, by
    have h := Growth1324.Forest.Cuts.binary_length (row d.val)
    rw [row_count, row_count] at h
    rw [d.property.2.1]
    omega⟩

instance optionsFintype : Fintype (Options I e b) :=
  Fintype.ofInjective optionCode fun _ _ h =>
    Subtype.ext (row_injective (congrArg Subtype.val h))

abbrev Choices (I : Forest) (e : Nat) :=
  Σ b : List.Vector Bool (size I), Options I e b.val

def C {R : Type*} [AddCommMonoid R] (I : Forest) (e : Nat) (weight : Forest → R) : R :=
  ∑ d : Choices I e, weight d.2.val

def emit (d : Choices I e) : Forest × Bits := (d.2.val, spell d.1.val)

theorem emit_injective : Function.Injective (emit (I := I) (e := e)) := by
  rintro ⟨b, d⟩ ⟨c, f⟩ h
  have eq : b = c := Subtype.ext (spell_injective (congrArg Prod.snd h))
  subst c
  have df : d = f := Subtype.ext (congrArg Prod.fst h)
  subst f
  rfl

end
end Growth1324.Lower.MaskedJoins
