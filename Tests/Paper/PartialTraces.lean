module

public import Growth1324.Forest.EdgeBound
public import Tests.Paper.OneLimit

@[expose] public section

/-! # The lower bound, the number of partial traces

A word is a list of letters. In a sign word `true` is the sign + and `false` is the sign −. In an interleaving `true` is
the letter X and `false` is the letter Y. Places in a word are counted from 0. -/

open Growth1324.Forest Trace
open Domino (stanleyWilf1324)

namespace PaperLower

/-! ## Definitions -/

/-- The sign + at the place i and the sign − at the later place j are matched like brackets: between them stand as many
signs − as signs +, and no beginning of the word between them has more signs − than signs +. -/
def Matched (w : Bits) (i j : ℕ) : Prop :=
  i < j ∧ w[i]? = some true ∧ w[j]? = some false ∧ Balanced (interior w i j)

/-- The letter at the place a of the interleaving s belongs to the sign at the place i of the sign word w. Both are x,
and before both stand equally many x. -/
def Belongs (x : Bool) (s w : Bits) (a i : ℕ) : Prop :=
  s[a]? = some x ∧ w[i]? = some x ∧ (s.take a).count x = (w.take i).count x

/-- The first of the two conditions, for a letter X and a letter Y at the place b of s. The X belongs to the sign at the
place i of the sign word u. It is unmatched, or it has a proper descendant whose X comes after the Y. A matched pair
is a vertex, and a pair inside it is a descendant. -/
def FirstCondition (u s : Bits) (i b : ℕ) : Prop :=
  (∀ j, ¬ Matched u i j) ∨
    ∃ j k l c, Matched u i j ∧ Matched u k l ∧ i < k ∧ l < j ∧ Belongs true s u c k ∧ b < c

/-- The second of the two conditions, for a letter X at the place a of s and a letter Y. The Y belongs to the sign at the
place j of the sign word v. It is unmatched, or it has a proper descendant whose Y comes before the X. -/
def SecondCondition (v s : Bits) (j a : ℕ) : Prop :=
  (∀ i, ¬ Matched v i j) ∨
    ∃ i k l c, Matched v i j ∧ Matched v k l ∧ i < k ∧ l < j ∧ Belongs false s v c l ∧ c < a

/-- A partial trace on D rows with t signs in all rows together. -/
@[ext] structure PartialTrace (D t : ℕ) where
  /-- the D sign words -/
  signs : Fin D → Bits
  /-- the D-1 interleavings -/
  words : Fin (D - 1) → Bits
  total : ∑ i, (signs i).length = t
  /-- An interleaving has one X for each + of its row and one Y for each − of the next row. -/
  letters : ∀ i, (h : i + 1 < D) →
    (words ⟨i,by omega⟩).count true = (signs ⟨i,by omega⟩).count true ∧
    (words ⟨i,by omega⟩).count false = (signs ⟨i + 1,h⟩).count false
  /-- For each X that comes before a Y the two conditions do not both hold. -/
  allowed : ∀ i, (h : i + 1 < D) → ∀ a b j k, a < b →
    Belongs true (words ⟨i,by omega⟩) (signs ⟨i,by omega⟩) a j →
    Belongs false (words ⟨i,by omega⟩) (signs ⟨i + 1,h⟩) b k →
    ¬ (FirstCondition (signs ⟨i,by omega⟩) (words ⟨i,by omega⟩) j b ∧
      SecondCondition (signs ⟨i + 1,h⟩) (words ⟨i,by omega⟩) k a)

/-! ## The traces of the library -/

variable {D t : ℕ}

theorem belongs_of {z : Bundle.Triple} {x : Bool} {a i : ℕ} (h : Bundle.Aligned z x a i) :
    Belongs x z.shuffle (Bundle.track z x) a i := by
  obtain ⟨k,p,q⟩ := h
  obtain ⟨p,e⟩ := occ_iff.mp p
  obtain ⟨q,f⟩ := occ_iff.mp q
  exact ⟨p,q,e.trans f.symm⟩

theorem test_of {u v s : Bits} (letters : s.count true = u.count true ∧ s.count false = v.count false)
    (allowed : ∀ a b j k, a < b → Belongs true s u a j → Belongs false s v b k →
      ¬ (FirstCondition u s j b ∧ SecondCondition v s k a)) : Bundle.PartialTest ⟨u,v,s⟩ := by
  refine ⟨⟨letters.1.symm,letters.2.symm⟩,fun a b j k lt x y both ↦
    allowed a b j k lt (belongs_of x) (belongs_of y) ⟨?_,?_⟩⟩
  · rcases both.1 with free | ⟨c,k,q,r,lt,al,p,p',ik,rq⟩
    · exact .inl fun q m ↦ free.2 ⟨q,pair_iff.mpr m⟩
    · exact .inr ⟨q,k,r,c,pair_iff.mp p,pair_iff.mp p',ik,rq,belongs_of al,lt⟩
  · rcases both.2 with free | ⟨c,k,q,r,lt,al,p,p',ik,rq⟩
    · exact .inl fun q m ↦ free.2 ⟨q,pair_iff.mpr m⟩
    · exact .inr ⟨q,r,k,c,pair_iff.mp p,pair_iff.mp p',ik,rq,belongs_of al,lt⟩

namespace PartialTrace

def row (x : PartialTrace D t) (i : ℕ) : Bits := if h : i < D then x.signs ⟨i,h⟩ else []
def join (x : PartialTrace D t) (i : ℕ) : Bits := if h : i < D - 1 then x.words ⟨i,h⟩ else []

theorem row_eq (x : PartialTrace D t) {i : ℕ} (h : i < D) : x.row i = x.signs ⟨i,h⟩ := dite_eq_left h
theorem join_eq (x : PartialTrace D t) {i : ℕ} (h : i < D - 1) : x.join i = x.words ⟨i,h⟩ := dite_eq_left h

theorem mem (x : PartialTrace D t) : Strip.weave D x.row x.join ∈ Strip.B D t := by
  rw [Strip.mem_B]
  constructor
  · refine Eq.trans ?_ x.total
    rw [Strip.size,← Fin.sum_univ_eq_sum_range fun i ↦ (Strip.cells _ i).length]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Strip.cells_weave _ _ i.isLt,x.row_eq i.isLt]
  · intro i h
    rw [Strip.triple,Strip.cells_weave _ _ (by omega),Strip.cells_weave _ _ h,Strip.joins_weave _ _ h,
      x.row_eq (by omega),x.row_eq h,x.join_eq (by omega)]
    exact test_of (x.letters i h) (x.allowed i h)

theorem weave_injective : Function.Injective fun x : PartialTrace D t ↦ Strip.weave D x.row x.join := by
  intro x y e
  have e : Strip.weave D x.row x.join = Strip.weave D y.row y.join := e
  refine PartialTrace.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [← x.row_eq i.isLt,← y.row_eq i.isLt,← Strip.cells_weave x.row x.join i.isLt,e,
      Strip.cells_weave _ _ i.isLt]
  · have h : i.val + 1 < D := by omega
    rw [← x.join_eq i.isLt,← y.join_eq i.isLt,← Strip.joins_weave x.row x.join h,e,Strip.joins_weave _ _ h]

end PartialTrace

/-! ## The proposition -/

/-- The proposition on the number of partial traces. For D ≥ 1 and t ≥ 0 there are finitely many partial traces on D rows
with t signs, and their number B_t(D) is at most (t+1)^(3D-1) L^(t/2). The exponent t/2 is a real number. -/
theorem proposition_count (hD : 1 ≤ D) (t : ℕ) :
    Finite (PartialTrace D t) ∧
      (Nat.card (PartialTrace D t) : ℝ) ≤ ((t : ℝ) + 1) ^ (3 * D - 1) * stanleyWilf1324 ^ ((t : ℝ) / 2) := by
  let f (x : PartialTrace D t) : Strip.B D t := ⟨_,x.mem⟩
  have inj : Function.Injective f := fun _ _ e ↦ PartialTrace.weave_injective (congrArg Subtype.val e)
  refine ⟨Finite.of_injective f inj,?_⟩
  have le : Nat.card (PartialTrace D t) ≤ (Strip.B D t).card :=
    (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_eq_card_toFinset _ |>.trans (by simp))
  rw [EdgeBound.strip_eq] at le
  rw [← limit_eq]
  exact (Nat.cast_le.mpr le).trans (EdgeBound.card_le hD t)

end PaperLower

/-- info: 'PaperLower.proposition_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_count
