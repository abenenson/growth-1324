module

public import Tests.Paper.SplitProjections
public import Growth1324.Lower.TreeCoefficients.Recurrence

@[expose] public section

/-! # The lower bound, the recursion for the coefficients

This file proves the recursion for the sums Z(A,D) and E(Π,D). -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents Finset
open Growth1324.Lower.TreeCoefficients (graft splitX Rule smallRoot)

namespace PaperLower
noncomputable section

/-! ## Definitions -/

/-- The forests F with two sets M and M' of vertices such that (F,M) has the split X-projection P and (F,M') has the
Y-projection D. -/
abbrev SplitMarks (P : Forest × Forest) (D : Forest) := Σ F : Forest,
  {M : Bits // M.length = size F ∧ IsSplit F M P} × {M : Bits // M.length = size F ∧ projectY F M = D}

/-- E(Π,D) is the part of Z(Π₁Π₂,D) that belongs to the splitting Π, the sum of p^(2|F|) over these forests and pairs
of sets. -/
def sumE (p : ℝ) (P : Forest × Forest) (D : Forest) : ℝ := ∑' u : SplitMarks P D, p ^ (2 * size u.1)

/-- The two exceptions. A rule r is a tuple (ε,ε',A',D',Π',R') with the entries r.x, r.y, r.A, r.D, r.P and r.R. -/
def Exceptional (r : Rule) : Prop :=
  r.x = false ∧ r.y = false ∧ ((r.A = [] ∧ r.D = []) ∨ (r.P = ([],[]) ∧ r.R = []))

/-- The tuples (ε,ε',A',D',Π',R') that give Π and D in the formula for the projections, without the two exceptions. -/
def terms (P : Forest × Forest) (D : Forest) : Set Rule :=
  {r | joinX r.x r.A r.P = P ∧ joinY r.y r.D r.R = D ∧ ¬ Exceptional r}

open scoped Classical in
theorem mem_terms {P : Forest × Forest} {D : Forest} {r : Rule} :
    r ∈ terms P D ↔ r ∈ Rule.residual P D := by
  rw [Rule.residual,Finset.mem_erase,Finset.mem_erase,Rule.mem_rules]
  change (r.out = P ∧ r.dest = D ∧ ¬ Exceptional r) ↔ _
  constructor
  · rintro ⟨h,h',no⟩
    refine ⟨?_,?_,h,h'⟩
    · rintro rfl
      exact no ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩
    · rintro rfl
      exact no ⟨rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨child,rem,h,h'⟩
    refine ⟨h,h',?_⟩
    obtain ⟨x,y,A,B,⟨L,R⟩,G⟩ := r
    rintro ⟨rfl,rfl,⟨a,b⟩ | ⟨a,b⟩⟩
    · dsimp only at a b
      subst a b
      apply rem
      rw [← h,← h']
      simp [Rule.remOnly,Rule.out,Rule.dest,TreeCoefficients.nextX,TreeCoefficients.nextY,
        TreeCoefficients.graft_nil,TreeCoefficients.graft_empty,reflect_nil,reflect_twice]
    · dsimp only at a b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      subst b
      apply child
      rw [← h,← h']
      simp [Rule.childOnly,Rule.out,Rule.dest,TreeCoefficients.nextX,TreeCoefficients.nextY,
        TreeCoefficients.graft_nil,TreeCoefficients.graft_empty,reflect_nil,reflect_twice]

theorem terms_finite (P : Forest × Forest) (D : Forest) : (terms P D).Finite :=
  (Rule.residual P D).finite_toSet.subset fun _ h ↦ mem_terms.mp h

/-- A_e = (A_{≤e},A_{>e}), the first e trees of A and the others. -/
def cutAt (A : Forest) (e : ℕ) : Forest × Forest := (A.take e,A.drop e)

/-- B_e(A,D) is the sum of p² Z(A',D') E(Π',R') over the tuples (ε,ε',A',D',Π',R') that give Π = A_e and D, without
the two exceptions. -/
def sumB (p : ℝ) (A D : Forest) (e : ℕ) : ℝ :=
  ∑ r ∈ (terms_finite (cutAt A e) D).toFinset, p ^ 2 * (sumZ p r.A r.D * sumE p r.P r.R)

/-! ## Comparison with the library -/

variable {p : ℝ}

def splitDraw {P : Forest × Forest} {D : Forest} (u : SplitMarks P D) : TreeCoefficients.Draw :=
  ⟨u.1,u.2.1.val,u.2.2.val,u.2.1.property.1,u.2.2.property.1⟩

theorem splitDraw_inj {P : Forest × Forest} {D : Forest} :
    Function.Injective (splitDraw (P := P) (D := D)) := by
  rintro ⟨F,x,y⟩ ⟨G,v,w⟩ h
  have hf : F = G := congrArg TreeCoefficients.Draw.forest h
  subst G
  have hx : x = v := Subtype.ext (congrArg TreeCoefficients.Draw.left h)
  have hy : y = w := Subtype.ext (congrArg TreeCoefficients.Draw.right h)
  rw [hx,hy]

theorem sumE_sum (hp : 0 < p) (hq : p < 1 / 2) (P : Forest × Forest) (D : Forest) :
    HasSum (fun u : SplitMarks P D ↦ p ^ (2 * size u.1)) (TreeCoefficients.E p P D) := by
  have hs : ∀ d, d ∉ Set.range (splitDraw (P := P) (D := D)) → TreeCoefficients.aug p P D d = 0 := by
    intro d hd
    apply ite_eq_right
    rintro ⟨hx,hy⟩
    exact hd ⟨⟨d.forest,⟨d.left,d.hl,(split_iff d.hl).mpr hx⟩,⟨d.right,d.hr,hy⟩⟩,rfl⟩
  refine ((splitDraw_inj.hasSum_iff hs).mpr (TreeCoefficients.sum_E hp hq P D)).congr_fun ?_
  intro u
  have hx : (splitDraw u).parts = P := (split_iff u.2.1.property.1).mp u.2.1.property.2
  have hy : (splitDraw u).Y = D := u.2.2.property.2
  rw [Function.comp_apply,TreeCoefficients.aug,TreeCoefficients.term,ite_eq_left (And.intro hx hy)]
  exact pow_mul p 2 (size u.1)

theorem sumZ_eq (hp : 0 < p) (hq : p < 1 / 2) (A D : Forest) : sumZ p A D = TreeCoefficients.Z p A D :=
  (sumZ_sum hp hq A D).tsum_eq

theorem sumE_eq (hp : 0 < p) (hq : p < 1 / 2) (P : Forest × Forest) (D : Forest) :
    sumE p P D = TreeCoefficients.E p P D :=
  (sumE_sum hp hq P D).tsum_eq

theorem terms_residual (P : Forest × Forest) (D : Forest) :
    (terms_finite P D).toFinset = Rule.residual P D := by
  ext r
  rw [Set.Finite.mem_toFinset,mem_terms]

theorem sumB_eq (hp : 0 < p) (hq : p < 1 / 2) (A D : Forest) (e : ℕ) :
    sumB p A D e = TreeCoefficients.B p A D e := by
  rw [sumB,terms_residual]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sumZ_eq hp hq,sumE_eq hp hq]
  rfl

/-- The formula that forgets the splitting. For 0 < p < 1/2 the sums E(Π,D) converge, and
Z(A,D) = E(A_0,D) + ⋯ + E(A_t,D) for t = t(A). -/
theorem formula_forget (hp : 0 < p) (hq : p < 1 / 2) (A D : Forest) :
    (∀ P : Forest × Forest, Summable fun u : SplitMarks P D ↦ p ^ (2 * size u.1)) ∧
      sumZ p A D = ∑ e ∈ range (A.length + 1), sumE p (cutAt A e) D := by
  refine ⟨fun P ↦ (sumE_sum hp hq P D).summable,?_⟩
  rw [sumZ_eq hp hq,← TreeCoefficients.forget hp hq A D]
  exact sum_congr rfl fun e _ ↦ (sumE_eq hp hq _ D).symm

/-- The proposition on the coefficients. Let 1/4 ≤ p < 1/2 and κ = Z(∅,∅).
(i) All sums Z(A,D) and E(Π,D) converge.
(ii) κ = E((∅,∅),∅) = (1-√(1-4p²))/(2p²) and κ = 1+p²κ².
(iii) 1-2p²κ > 0 and 1-p²κ > 0.
(iv) If A and D are not both empty, then Z(A,D) = (B_0(A,D) + ⋯ + B_t(A,D))/(1-2p²κ) with t = t(A), and
E(A_e,D) = (B_e(A,D) + [e = t(A)] p²κ Z(A,D))/(1-p²κ) for 0 ≤ e ≤ t(A).
(v) If (ε,ε',A',D',Π',R') is one of the tuples of B_e(A,D), then |A'|+|D'| < |A|+|D| and
|Π₁'Π₂'|+|R'| < |A|+|D|. Moreover |A'| and |Π₁'Π₂'| are at most |A|, and |D'| and |R'| are at most |D|. -/
theorem proposition_coeff (lo : 1 / 4 ≤ p) (hi : p < 1 / 2) :
    ((∀ A D, Summable fun u : Marks A D ↦ p ^ (2 * size u.1)) ∧
      ∀ P D, Summable fun u : SplitMarks P D ↦ p ^ (2 * size u.1)) ∧
    (sumE p ([],[]) [] = sumZ p [] [] ∧ sumZ p [] [] = (1 - √(1 - 4 * p ^ 2)) / (2 * p ^ 2) ∧
      sumZ p [] [] = 1 + p ^ 2 * sumZ p [] [] ^ 2) ∧
    (0 < 1 - 2 * p ^ 2 * sumZ p [] [] ∧ 0 < 1 - p ^ 2 * sumZ p [] []) ∧
    ∀ A D : Forest, ¬ (A = [] ∧ D = []) →
      sumZ p A D = (∑ e ∈ range (A.length + 1), sumB p A D e) / (1 - 2 * p ^ 2 * sumZ p [] []) ∧
      ∀ e ≤ A.length,
        sumE p (cutAt A e) D =
          (sumB p A D e + if e = A.length then p ^ 2 * sumZ p [] [] * sumZ p A D else 0) /
            (1 - p ^ 2 * sumZ p [] []) ∧
        ∀ r ∈ terms (cutAt A e) D,
          (size r.A + size r.D < size A + size D ∧ size (r.P.1 ++ r.P.2) + size r.R < size A + size D) ∧
          size r.A ≤ size A ∧ size (r.P.1 ++ r.P.2) ≤ size A ∧ size r.D ≤ size D ∧ size r.R ≤ size D := by
  have pos : 0 < p := by linarith
  have kappa : sumZ p [] [] = smallRoot p := (sumZ_eq pos hi [] []).trans (Rule.at_zero lo hi).1
  rw [kappa]
  refine ⟨⟨fun A D ↦ (sumZ_sum pos hi A D).summable,fun P D ↦ (sumE_sum pos hi P D).summable⟩,
    ⟨(sumE_eq pos hi _ _).trans (Rule.at_zero lo hi).2,rfl,TreeCoefficients.smallRoot_eq lo hi⟩,
    TreeCoefficients.smallRoot_denoms lo hi,fun A D ne ↦ ?_⟩
  have hn : 0 < size A + size D := by
    by_contra zero
    exact ne ⟨empty_of_size (by omega),empty_of_size (by omega)⟩
  obtain ⟨eqZ,eqE⟩ := TreeCoefficients.recurrence lo hi hn
  constructor
  · rw [sumZ_eq pos hi,eqZ]
    exact congrArg (· / _) (sum_congr rfl fun e _ ↦ (sumB_eq pos hi A D e).symm)
  · intro e he
    constructor
    · rw [sumE_eq pos hi,sumB_eq pos hi,sumZ_eq pos hi]
      exact eqE e he
    · intro r hr
      have h := Rule.smaller (mem_terms.mp hr)
      have whole : (cutAt A e).1 ++ (cutAt A e).2 = A := List.take_append_drop e A
      rw [TreeCoefficients.deg,whole] at h
      exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

end
end PaperLower

/-- info: 'PaperLower.formula_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.formula_forget

/-- info: 'PaperLower.proposition_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_coeff
