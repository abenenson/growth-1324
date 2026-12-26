module

public import Growth1324.Lower.Staircase.HalfTurn
public import Growth1324.Lower.Staircase.BoundedWeight

/-! # Joint profile kernel and its mixed difference

Keep the original gap numbers on both sides. Deleting the leading
vertex and promoting its children amounts to increasing the lower bound
by one. The complete suffix test is invariant under clipping.
-/
@[expose] public section
namespace Domino.Profile
open Finset Transfer
open scoped Classical
noncomputable section
attribute [local instance] fintypePerm
variable {m n k : ℕ}

/-- Absolute placement interval in a profile with last gap m. -/
structure Slice (m : ℕ) where
  lo : ℕ
  hi : ℕ
  stop : ℕ → ℕ

def full (p : Cell m false) : Slice m := ⟨0,m,cut p⟩

def Slice.read (a : Slice m) (q : Cell n false) :=
  univ.filter (fun u : Placement m n ↦
    (∀ i, a.lo ≤ (u.val i).val ∧ (u.val i).val ≤ a.hi) ∧
    ∀ i j, j < i → q.val i < q.val j → a.stop (u.val i).val ≤ (u.val j).val)

theorem full_count (p : Cell m false) (q : Cell n false) :
    ((full p).read q).card = multiplicity p q := by
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext u
  rw [Slice.read,mem_filter,mem_filter]
  have h (i : Fin n) : (u.val i).val ≤ m := Nat.le_of_lt_succ (u.val i).isLt
  simp [full,Valid,h]

variable {a a' : Slice m} {b b' : Slice k} {z : ℝ}

def Slice.drop (a : Slice m) : Slice m := {a with lo := a.lo + 1}

/-- With the empty profile, the difference operator is the identity. -/
def Slice.tail (a : Slice m) (q : Cell n false) :=
  if a.lo < a.hi then a.drop.read q else ∅

def Slice.hit (a : Slice m) (q : Cell n false) :=
  a.read q \ a.tail q

theorem Slice.tail_sub (a : Slice m) (q : Cell n false) : a.tail q ⊆ a.read q := by
  unfold tail
  split
  · intro u hu
    obtain ⟨h,hu,hv⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨h,fun i ↦ ⟨(Nat.le_succ _).trans (hu i).1,(hu i).2⟩,hv⟩
  exact empty_subset _

theorem Slice.mem_hit (q : Cell n false) (u : Placement m n) :
    u ∈ a.hit q ↔ u ∈ a.read q ∧ (a.lo ≥ a.hi ∨ ∃ i, (u.val i).val = a.lo) := by
  rw [hit,mem_sdiff]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
  rw [tail]
  split
  · rename_i lt
    rw [or_iff_right (not_le.mpr lt)]
    constructor
    · intro bad
      by_contra! none
      exact bad (mem_filter.mpr ⟨mem_univ _,fun i ↦
        ⟨Nat.lt_of_le_of_ne (h₁ i).1 (Ne.symm (none i)),(h₁ i).2⟩,h₂⟩)
    rintro ⟨i,hi⟩ hu
    have hh : a.lo+1 ≤ (u.val i).val := ((mem_filter.mp hu).2.1 i).1
    omega
  · rename_i h
    simp [le_of_not_gt h]

/-- A larger complete-suffix profile has smaller cuts. -/
structure Dominates (a' a : Slice m) : Prop where
  lo : a'.lo = a.lo
  hi : a'.hi = a.hi
  stop : ∀ i, a.lo ≤ i → i ≤ a.hi → a'.stop i ≤ a.stop i

theorem Dominates.read (h : Dominates a' a) (q : Cell n false) :
    a.read q ⊆ a'.read q := by
  intro u hu
  obtain ⟨he,hf,hg⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨he,by rw [h.lo,h.hi]; exact hf,fun i j ji ij ↦
    (h.stop _ (hf i).1 (hf i).2).trans (hg i j ji ij)⟩

theorem Dominates.hit (h : Dominates a' a) (q : Cell n false) :
    a.hit q ⊆ a'.hit q := by
  intro u hu
  rw [Slice.mem_hit] at hu ⊢
  rw [h.lo,h.hi]
  exact ⟨h.read q hu.1,hu.2⟩

variable (z) (s : Finset ℕ)

abbrev Counts := (n : ℕ) → Cell n false → ℝ

def Slice.all (a : Slice m) : Counts := fun _ q ↦ (a.read q).card
def Slice.less (a : Slice m) : Counts := fun _ q ↦ (a.tail q).card
def Slice.delta (a : Slice m) : Counts := fun _ q ↦ (a.hit q).card

theorem Slice.diff (a : Slice m) : a.all - a.less = a.delta := by
  funext n q
  change ((a.read q).card:ℝ) - (a.tail q).card = ((a.hit q).card:ℝ)
  rw [hit,card_sdiff_of_subset (a.tail_sub q),Nat.cast_sub (card_le_card (a.tail_sub q))]

def joint (f g : Counts) : ℝ :=
  ∑ n ∈ s, z^n * ∑ q : Cell n false, f n q * g n (mirror q)

theorem joint_full (p : Cell m false) (q : Cell k false) :
    joint z s (full p).all (full (mirror q)).all = connector z s p q := by
  unfold joint connector
  apply sum_congr rfl
  intro n _
  apply congrArg
  apply sum_congr rfl
  intro u _
  rw [Slice.all,Slice.all,full_count,full_count,← mirror_count]

/-- Include both single-step factors after summing ties. The positive
denominator case is one application. `mixed` allows any real `d` and `interaction_mono` assumes `0 ≤ d`. -/
def interaction (d : ℝ) (f g : Counts) :=
  joint z s f g / d + joint z s f 1 / d * (joint z s g 1 / d)

theorem mixed (a : Slice m) (b : Slice k) (d : ℝ) :
    interaction z s d a.all b.all - interaction z s d a.less b.all -
      interaction z s d a.all b.less + interaction z s d a.less b.less =
      interaction z s d a.delta b.delta := by
  rw [← a.diff,← b.diff]
  simp only [interaction,joint,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem interaction_mono {z d : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (ha : Dominates a' a) (hb : Dominates b' b) :
    0 ≤ interaction z s d a.delta b.delta ∧
    interaction z s d a.delta b.delta ≤ interaction z s d a'.delta b'.delta := by
  have nn (f g : Counts) (hf : ∀ i u, 0 ≤ f i u) (hg : ∀ i u, 0 ≤ g i u) :
      0 ≤ joint z s f g := sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hz _)
        (sum_nonneg fun _ _ ↦ mul_nonneg (hf _ _) (hg _ _))
  have mono (f g f' g' : Counts) (hf : ∀ i u, 0 ≤ f' i u) (hg : ∀ i u, 0 ≤ g i u)
      (hl : ∀ i u, f i u ≤ f' i u) (hr : ∀ i u, g i u ≤ g' i u) :
      joint z s f g ≤ joint z s f' g' :=
    sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦
      mul_le_mul (hl _ _) (hr _ _) (hg _ _) (hf _ _)) (pow_nonneg hz _)
  have dn {l : ℕ} (v : Slice l) (i : ℕ) (u : Cell i false) : 0 ≤ v.delta i u :=
    Nat.cast_nonneg _
  have one (i : ℕ) (u : Cell i false) : 0 ≤ (1:Counts) i u := zero_le_one
  have le {l : ℕ} {v v' : Slice l} (h : Dominates v' v) (i : ℕ) (u : Cell i false) :
      v.delta i u ≤ v'.delta i u := Nat.cast_le.mpr (card_le_card (h.hit u))
  constructor
  · exact add_nonneg (div_nonneg (nn _ _ (dn _) (dn _)) hd)
      (mul_nonneg (div_nonneg (nn _ _ (dn _) one) hd) (div_nonneg (nn _ _ (dn _) one) hd))
  exact add_le_add (div_le_div_of_nonneg_right (mono _ _ _ _ (dn _) (dn _) (le ha) (le hb)) hd)
    (mul_le_mul
      (div_le_div_of_nonneg_right (mono _ _ _ _ (dn _) one (le ha) (fun _ _ ↦ le_rfl)) hd)
      (div_le_div_of_nonneg_right (mono _ _ _ _ (dn _) one (le hb) (fun _ _ ↦ le_rfl)) hd)
      (div_nonneg (nn _ _ (dn _) one) hd) (div_nonneg (nn _ _ (dn _) one) hd))

end
end Domino.Profile
